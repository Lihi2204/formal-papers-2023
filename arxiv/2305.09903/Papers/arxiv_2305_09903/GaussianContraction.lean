module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahab Asoodeh and Mario Diaz,
"Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for Non-Convex Losses",
arXiv:2305.09903 (v1), https://arxiv.org/abs/2305.09903.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2305.09903/README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Gaussian Contraction Function, Pairwise Gaussian Event Excess, and DP-SGD Update Geometry

This module formalizes the analytic, probabilistic, and geometric foundations of
arXiv:2305.09903 (*Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for
Non-Convex Losses* by Shahab Asoodeh and Mario Diaz):

1. **Gaussian Contraction Function $\theta_\varepsilon(r)$ and Analytic Calculus**
   (Section II.B, Proposition 1, lines 185–193):
   definition of $\theta_\varepsilon(r) = Q(\varepsilon / r - r / 2) -
   e^\varepsilon Q(\varepsilon / r + r / 2)$ (with $\theta_\varepsilon(0) = 0$), the Gaussian
   density identity $e^\varepsilon \phi(\varepsilon / r + r / 2) = \phi(\varepsilon / r - r / 2)$,
   exact partial derivatives with respect to $r$ and $\varepsilon$, right-continuity at $0$,
   strict monotonicity in $r \ge 0$, strict antitonicity in $\varepsilon$, and range bounds
   $0 \le \theta_\varepsilon(r) < Q(\varepsilon / r - r / 2) < 1$.
2. **1D and $d$-Dimensional Gaussian Measure Foundations for Proposition 1**
   (`\label{Proposition:ContractionCoefficientGaussianKernel}`, lines 180–194):
   the 1D Neyman–Pearson upper tail achievement and event excess bound for
   $\mathcal{N}(r, 1)$ versus $\mathcal{N}(0, 1)$, the $d$-dimensional isotropic Gaussian measure
   `gaussianMeasure` and Markov kernel `gaussianKernel` ($\mathsf{K}_{\mathrm{G}}^\sigma(x) =
   \mathcal{N}(x, \sigma^2 \mathbf{I}_d)$), 1D directional projection and orthogonal-complement
   reconstruction pushforward laws, and the $d$-dimensional pairwise Gaussian event excess theorem
   $(\mathsf{K}_{\mathrm{G}}^\sigma(x_1))(A) -
   e^\varepsilon (\mathsf{K}_{\mathrm{G}}^\sigma(x_2))(A) \le
   \theta_\varepsilon(\|x_1 - x_2\| / \sigma)$ with sharpness on a half-space.
3. **Appendix A (`\label{Appendix:ConversionPrivacyLossBounds}`, lines 458–485): Privacy Loss
   Bounds and $(\varepsilon, \delta)$ Conversion**:
   the finite-horizon DP-SGD privacy bound `dpSgdPrivacyBound`, its geometric-sum representation,
   monotonicity in $T$, convergence to `dpSgdAsymptoticBound` $< 1$, the exact inversion threshold
   $\theta_\varepsilon(r) \le \delta / (p + (1 - p)\delta)$ (Eq. (22)), and the closed-form
   standard Gaussian quantile upper bound `epsQuantileUpperBound` (Eq. (23)).
4. **Gradient Clipping, Ball Projections, DP-SGD Batch Updates, Lemma 2
   (`\label{Lemma:ProjectedDPSGDDomain}`), and Regularized Radius
   (`\label{eq:RegularizedRadious}`)**:
   gradient clipping `clip`, closed-ball projection `ballProj`, projected DP-SGD batch update
   `projectedBatchUpdate`, Lemma 2 bounding the diameter of the batch-updated domain by
   $\mathrm{dia}(\mathcal{W}) + 2\eta C$, regularized DP-SGD batch update
   `regularizedBatchUpdate`, and the regularized radius recurrence `regularizedRadius`.

## Main declarations

- `Papers.«arxiv-2305.09903».theta`,
  `Papers.«arxiv-2305.09903».exp_mul_gaussianPDFReal_add_eq_sub`,
  `Papers.«arxiv-2305.09903».hasDerivAt_theta_right`,
  `Papers.«arxiv-2305.09903».hasDerivAt_theta_left`,
  `Papers.«arxiv-2305.09903».continuousOn_theta_Ici`,
  `Papers.«arxiv-2305.09903».strictMonoOn_theta_Ici`,
  `Papers.«arxiv-2305.09903».strictAnti_theta_left`,
  `Papers.«arxiv-2305.09903».theta_lt_gaussianQ`,
  `Papers.«arxiv-2305.09903».theta_lt_one`.
- `Papers.«arxiv-2305.09903».gaussianReal_sub_exp_mul_Ioi_eq_theta`,
  `Papers.«arxiv-2305.09903».gaussianReal_sub_exp_mul_le_theta`,
  `Papers.«arxiv-2305.09903».gaussianMeasure`,
  `Papers.«arxiv-2305.09903».gaussianKernel`,
  `Papers.«arxiv-2305.09903».gaussianKernel_sub_exp_mul_le_theta`,
  `Papers.«arxiv-2305.09903».exists_measurableSet_gaussianKernel_sub_exp_mul_eq_theta`.
- `Papers.«arxiv-2305.09903».dpSgdPrivacyBound`,
  `Papers.«arxiv-2305.09903».dpSgdAsymptoticBound`,
  `Papers.«arxiv-2305.09903».epsQuantileUpperBound`,
  `Papers.«arxiv-2305.09903».eps_le_eps_star_of_theta_eq`,
  `Papers.«arxiv-2305.09903».eps_star_lt_epsQuantileUpperBound`.
- `Papers.«arxiv-2305.09903».clip`,
  `Papers.«arxiv-2305.09903».ballProj`,
  `Papers.«arxiv-2305.09903».projectedBatchUpdate`,
  `Papers.«arxiv-2305.09903».norm_projectedBatchUpdate_sub_le`,
  `Papers.«arxiv-2305.09903».iSup_norm_projectedBatchUpdate_sub_le`,
  `Papers.«arxiv-2305.09903».regularizedBatchUpdate`,
  `Papers.«arxiv-2305.09903».regularizedRadius`.

## Source correspondence

`arXiv.tex`:
- Equation `\label{eq:DefClipping}` (line 81): `clip`, `clip_def`, `norm_clip_le`.
- Equation `\label{eq:IntroMainResult}` (line 107) and Theorems 1–2 (lines 293–327):
  `dpSgdPrivacyBound`, `dpSgdPrivacyBound_eq_geom_sum`, `dpSgdAsymptoticBound_lt_one`.
- Proposition 1 `\label{Proposition:ContractionCoefficientGaussianKernel}` (lines 185–193):
  `theta`, `gaussianMeasure`, `gaussianKernel`, `gaussianReal_sub_exp_mul_Ioi_eq_theta`,
  `gaussianReal_sub_exp_mul_le_theta`, `gaussianKernel_sub_exp_mul_le_theta`,
  `exists_measurableSet_gaussianKernel_sub_exp_mul_eq_theta`.
- Equation `\label{eq:DefPsiBProjected}` (line 253) and Lemma 2
  `\label{Lemma:ProjectedDPSGDDomain}` (lines 259–266, proof lines 513–524):
  `projectedBatchUpdate`, `norm_projectedBatchUpdate_sub_self_le`,
  `norm_projectedBatchUpdate_sub_le`, `iSup_norm_projectedBatchUpdate_sub_le`.
- Equations `\label{eq:DefPsiBRegularized}` (line 348) and `\label{eq:RegularizedRadious}`
  (line 365): `ballProj`, `regularizedBatchUpdate`, `regularizedRadius`,
  `norm_regularizedBatchUpdate_le`, `regularizedRadius_succ`.
- Appendix A `\label{Appendix:ConversionPrivacyLossBounds}` (Equations `\label{eq:eps_UB1}` and
  `\label{eq:eps_UB2}`, lines 458–485): `dpSgdAsymptoticBound`,
  `tendsto_dpSgdPrivacyBound_atTop`, `dpSgdAsymptoticBound_le_iff`, `epsQuantileUpperBound`,
  `eps_le_eps_star_of_theta_eq`, `eps_star_lt_epsQuantileUpperBound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_09903

/-! ### 1. Gaussian Contraction Function $\theta_\varepsilon(r)$ and Analytic Calculus -/

/-- The Gaussian hockey-stick contraction function
$\theta_\varepsilon(r) = Q(\varepsilon / r - r / 2) - e^\varepsilon Q(\varepsilon / r + r / 2)$
for $r \neq 0$, continuously extended by $\theta_\varepsilon(0) = 0$ (Proposition 1). -/
def theta (ε r : ℝ) : ℝ :=
  if r = 0 then 0
  else gaussianQ (ε / r - r / 2) - Real.exp ε * gaussianQ (ε / r + r / 2)

/-- Defining formula for `theta`. -/
theorem theta_def (ε r : ℝ) :
    theta ε r =
      if r = 0 then 0
      else gaussianQ (ε / r - r / 2) - Real.exp ε * gaussianQ (ε / r + r / 2) :=
  rfl

/-- At $r = 0$, $\theta_\varepsilon(0) = 0$. -/
@[simp, grind =]
theorem theta_zero_right (ε : ℝ) : theta ε 0 = 0 := by
  simp [theta]

/-- Formula for $\theta_\varepsilon(r)$ when $r \neq 0$. -/
theorem theta_of_ne_zero {ε r : ℝ} (hr : r ≠ 0) :
    theta ε r = gaussianQ (ε / r - r / 2) - Real.exp ε * gaussianQ (ε / r + r / 2) := by
  simp [theta, hr]

/-- Formula for $\theta_\varepsilon(r)$ when $r > 0$. -/
theorem theta_of_pos {ε r : ℝ} (hr : 0 < r) :
    theta ε r = gaussianQ (ε / r - r / 2) - Real.exp ε * gaussianQ (ε / r + r / 2) :=
  theta_of_ne_zero hr.ne'

/-- At $\varepsilon = 0$, $\theta_0(r) = Q(-r / 2) - Q(r / 2)$ for all $r \in \mathbb{R}$. -/
@[simp, grind =]
theorem theta_zero_left (r : ℝ) :
    theta 0 r = gaussianQ (-r / 2) - gaussianQ (r / 2) := by
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [theta_of_ne_zero hr, zero_div, zero_sub, zero_add, Real.exp_zero, one_mul, neg_div]

/-- The Gaussian density identity $e^\varepsilon \phi(\varepsilon / r + r / 2) =
\phi(\varepsilon / r - r / 2)$ for $r \neq 0$, which underlies the derivative formulas for
$\theta_\varepsilon(r)$. -/
theorem exp_mul_gaussianPDFReal_add_eq_sub {ε r : ℝ} (hr : r ≠ 0) :
    Real.exp ε * gaussianPDFReal 0 1 (ε / r + r / 2) =
      gaussianPDFReal 0 1 (ε / r - r / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : ε + -((ε / r + r / 2) ^ 2 / 2) = -((ε / r - r / 2) ^ 2 / 2) := by
    field_simp [hr]
    ring
  calc
    Real.exp ε * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((ε / r + r / 2) ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp ε * Real.exp (-((ε / r + r / 2) ^ 2 / 2))) := by
      ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((ε / r - r / 2) ^ 2 / 2)) := by
      rw [← Real.exp_add, hexp]

/-- Partial derivative of $\theta_\varepsilon(r)$ with respect to $r > 0$:
$\frac{\partial}{\partial r} \theta_\varepsilon(r) = \phi(\varepsilon / r - r / 2)$. -/
theorem hasDerivAt_theta_right (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (theta ε) (gaussianPDFReal 0 1 (ε / r - r / 2)) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have h_inv : HasDerivAt (fun x : ℝ ↦ ε / x) (-ε / r ^ 2) r := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hr_ne).const_mul ε
  have h_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) r := by
    simpa using (hasDerivAt_id r).div_const 2
  have h1 : HasDerivAt (fun x : ℝ ↦ gaussianQ (ε / x - x / 2))
      (-gaussianPDFReal 0 1 (ε / r - r / 2) * (-ε / r ^ 2 - 1 / 2)) r :=
    (hasDerivAt_gaussianQ (ε / r - r / 2)).comp r (h_inv.sub h_half)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp ε * gaussianQ (ε / x + x / 2))
      (Real.exp ε * (-gaussianPDFReal 0 1 (ε / r + r / 2) * (-ε / r ^ 2 + 1 / 2))) r :=
    ((hasDerivAt_gaussianQ (ε / r + r / 2)).comp r (h_inv.add h_half)).const_mul (Real.exp ε)
  have h_comb : HasDerivAt
      (fun x : ℝ ↦ gaussianQ (ε / x - x / 2) - Real.exp ε * gaussianQ (ε / x + x / 2))
      (gaussianPDFReal 0 1 (ε / r - r / 2)) r := by
    refine (h1.sub h2).congr_deriv ?_
    have hpdf := exp_mul_gaussianPDFReal_add_eq_sub (ε := ε) hr_ne
    calc
      -gaussianPDFReal 0 1 (ε / r - r / 2) * (-ε / r ^ 2 - 1 / 2) -
          Real.exp ε * (-gaussianPDFReal 0 1 (ε / r + r / 2) * (-ε / r ^ 2 + 1 / 2)) =
        -gaussianPDFReal 0 1 (ε / r - r / 2) * (-ε / r ^ 2 - 1 / 2) +
          (Real.exp ε * gaussianPDFReal 0 1 (ε / r + r / 2)) * (-ε / r ^ 2 + 1 / 2) := by
        ring
      _ = gaussianPDFReal 0 1 (ε / r - r / 2) := by
        rw [hpdf]
        ring
  refine h_comb.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr_ne] with x hx
  exact theta_of_ne_zero hx

/-- Partial derivative of $\theta_\varepsilon(r)$ with respect to $\varepsilon$ for $r > 0$:
$\frac{\partial}{\partial \varepsilon} \theta_\varepsilon(r) =
-e^\varepsilon Q(\varepsilon / r + r / 2)$. -/
theorem hasDerivAt_theta_left {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    HasDerivAt (fun u ↦ theta u r) (-Real.exp ε * gaussianQ (ε / r + r / 2)) ε := by
  have hr_ne : r ≠ 0 := hr.ne'
  have h_div : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) ε := by
    simpa using (hasDerivAt_id ε).div_const r
  have h1 : HasDerivAt (fun u : ℝ ↦ gaussianQ (u / r - r / 2))
      (-gaussianPDFReal 0 1 (ε / r - r / 2) * (1 / r)) ε :=
    (hasDerivAt_gaussianQ (ε / r - r / 2)).comp ε (h_div.sub_const (r / 2))
  have h2 : HasDerivAt (fun u : ℝ ↦ gaussianQ (u / r + r / 2))
      (-gaussianPDFReal 0 1 (ε / r + r / 2) * (1 / r)) ε :=
    (hasDerivAt_gaussianQ (ε / r + r / 2)).comp ε (h_div.add_const (r / 2))
  have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp u * gaussianQ (u / r + r / 2))
      (Real.exp ε * gaussianQ (ε / r + r / 2) +
        Real.exp ε * (-gaussianPDFReal 0 1 (ε / r + r / 2) * (1 / r))) ε :=
    (Real.hasDerivAt_exp ε).mul h2
  have h_eq : (fun u ↦ theta u r) =
      fun u ↦ gaussianQ (u / r - r / 2) - Real.exp u * gaussianQ (u / r + r / 2) :=
    funext fun u ↦ theta_of_pos hr
  rw [h_eq]
  refine (h1.sub h3).congr_deriv ?_
  have hpdf := exp_mul_gaussianPDFReal_add_eq_sub (ε := ε) hr_ne
  calc
    -gaussianPDFReal 0 1 (ε / r - r / 2) * (1 / r) -
        (Real.exp ε * gaussianQ (ε / r + r / 2) +
          Real.exp ε * (-gaussianPDFReal 0 1 (ε / r + r / 2) * (1 / r))) =
      -gaussianPDFReal 0 1 (ε / r - r / 2) * (1 / r) +
        (Real.exp ε * gaussianPDFReal 0 1 (ε / r + r / 2)) * (1 / r) -
        Real.exp ε * gaussianQ (ε / r + r / 2) := by
      ring
    _ = -Real.exp ε * gaussianQ (ε / r + r / 2) := by
      rw [hpdf]
      ring

/-- Right limit of $\theta_\varepsilon(r)$ as $r \to 0^+$ for $\varepsilon \ge 0$. -/
theorem tendsto_theta_nhdsGT_zero {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (theta ε) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hcont : Continuous (theta 0) := by
      rw [funext theta_zero_left]
      fun_prop
    have h0 : Tendsto (theta 0) (𝓝 0) (𝓝 (theta 0 0)) := hcont.continuousAt.tendsto
    rw [theta_zero_right] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · have h_inv : Tendsto (fun r : ℝ ↦ ε / r) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact Filter.Tendsto.const_mul_atTop hε_pos tendsto_inv_nhdsGT_zero
    have h_half : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Continuous fun r : ℝ ↦ r / 2 := by fun_prop
      have ht : Tendsto (fun r : ℝ ↦ r / 2) (𝓝 0) (𝓝 ((0 : ℝ) / 2)) :=
        h0.continuousAt.tendsto
      rw [zero_div] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have h_sub : Tendsto (fun r : ℝ ↦ ε / r - r / 2) (𝓝[>] 0) atTop := by
      simp_rw [sub_eq_add_neg]
      exact Filter.Tendsto.atTop_add h_inv (by simpa using h_half.neg)
    have h_add : Tendsto (fun r : ℝ ↦ ε / r + r / 2) (𝓝[>] 0) atTop :=
      Filter.Tendsto.atTop_add h_inv h_half
    have hq1 : Tendsto (fun r : ℝ ↦ gaussianQ (ε / r - r / 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp h_sub
    have hq2 : Tendsto (fun r : ℝ ↦ gaussianQ (ε / r + r / 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp h_add
    have h_diff : Tendsto
        (fun r : ℝ ↦ gaussianQ (ε / r - r / 2) - Real.exp ε * gaussianQ (ε / r + r / 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hq1.sub (hq2.const_mul (Real.exp ε))
    refine h_diff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (theta_of_pos hr).symm

/-- For $\varepsilon \ge 0$, $\theta_\varepsilon$ is continuous on $[0, \infty)$. -/
theorem continuousOn_theta_Ici {ε : ℝ} (hε : 0 ≤ ε) :
    ContinuousOn (theta ε) (Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, by simpa [theta_zero_right] using tendsto_theta_nhdsGT_zero hε⟩
  · exact (hasDerivAt_theta_right ε hr_pos).continuousAt.continuousWithinAt

/-- For $\varepsilon \ge 0$, $\theta_\varepsilon$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_theta_Ici {ε : ℝ} (hε : 0 ≤ ε) :
    StrictMonoOn (theta ε) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuousOn_theta_Ici hε)
    (f' := fun r ↦ gaussianPDFReal 0 1 (ε / r - r / 2))
    (fun r hr ↦ ?_) (fun r _ ↦ ?_)
  · rw [interior_Ici] at hr
    exact (hasDerivAt_theta_right ε hr).hasDerivWithinAt
  · exact gaussianPDFReal_pos 0 1 (ε / r - r / 2) one_ne_zero

/-- For $\varepsilon \ge 0$, $\theta_\varepsilon$ is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_theta_Ici {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOn (theta ε) (Ici 0) :=
  (strictMonoOn_theta_Ici hε).monotoneOn

/-- For $r > 0$, $\varepsilon \mapsto \theta_\varepsilon(r)$ is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_theta_left {r : ℝ} (hr : 0 < r) :
    StrictAnti (fun u ↦ theta u r) := by
  refine strictAnti_of_hasDerivAt_neg (fun ε ↦ hasDerivAt_theta_left hr ε) (fun ε ↦ ?_)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos ε)) (gaussianQ_pos (ε / r + r / 2))

/-- For $\varepsilon \ge 0$ and $r \ge 0$, $\theta_\varepsilon(r) \ge 0$. -/
theorem theta_nonneg {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    0 ≤ theta ε r := by
  rw [← theta_zero_right ε]
  exact monotoneOn_theta_Ici hε (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr

/-- For $\varepsilon \ge 0$ and $r > 0$, $\theta_\varepsilon(r) > 0$. -/
theorem theta_pos {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    0 < theta ε r := by
  rw [← theta_zero_right ε]
  exact strictMonoOn_theta_Ici hε (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

/-- For $r > 0$, $\theta_\varepsilon(r) < Q(\varepsilon / r - r / 2)$ (Appendix A, line 475). -/
theorem theta_lt_gaussianQ {ε r : ℝ} (hr : 0 < r) :
    theta ε r < gaussianQ (ε / r - r / 2) := by
  rw [theta_of_pos hr]
  have hpos : 0 < Real.exp ε * gaussianQ (ε / r + r / 2) :=
    mul_pos (Real.exp_pos ε) (gaussianQ_pos (ε / r + r / 2))
  linarith

/-- For $\varepsilon \ge 0$ and $r \ge 0$, $\theta_\varepsilon(r) < 1$. -/
theorem theta_lt_one {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    theta ε r < 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [theta_zero_right]
    exact zero_lt_one
  · exact ((strictAnti_theta_left hr_pos).antitone hε).trans_lt
      ((theta_lt_gaussianQ hr_pos).trans (gaussianQ_lt_one _))

/-! ### 2. 1D and $d$-Dimensional Gaussian Measure Foundations for Proposition 1 -/

/-- For $r > 0$, the threshold half-line $(\varepsilon / r + r / 2, \infty)$ achieves the
1D Gaussian hockey-stick excess $\theta_\varepsilon(r)$ between $\mathcal{N}(r, 1)$ and
$\mathcal{N}(0, 1)$. -/
theorem gaussianReal_sub_exp_mul_Ioi_eq_theta {ε r : ℝ} (hr : 0 < r) :
    (gaussianReal r 1).real (Ioi (ε / r + r / 2)) -
      Real.exp ε * (gaussianReal 0 1).real (Ioi (ε / r + r / 2)) = theta ε r := by
  have h1 : (gaussianReal r 1).real (Ioi (ε / r + r / 2)) = gaussianQ (ε / r - r / 2) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf r one_ne_zero,
      gaussianQ_eq_cdf_neg]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    congr 1
    ring
  rw [h1, ← gaussianQ_eq_measureReal_Ioi, theta_of_pos hr]

private lemma measureReal_gaussianReal_one_eq_integral_indicator (m : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (gaussianReal m 1).real S = ∫ x, S.indicator (gaussianPDFReal m 1) x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ ↦ gaussianPDFReal_nonneg m 1 x),
    ← integral_indicator hS]

private lemma gaussianReal_sub_exp_mul_eq_integral_indicator (ε r : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (gaussianReal r 1).real S - Real.exp ε * (gaussianReal 0 1).real S =
      ∫ x, S.indicator
        (fun x ↦ gaussianPDFReal r 1 x - Real.exp ε * gaussianPDFReal 0 1 x) x := by
  rw [measureReal_gaussianReal_one_eq_integral_indicator r hS,
    measureReal_gaussianReal_one_eq_integral_indicator 0 hS, ← integral_const_mul,
    ← integral_sub ((integrable_gaussianPDFReal r 1).indicator hS)
      (((integrable_gaussianPDFReal 0 1).indicator hS).const_mul (Real.exp ε))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S <;> simp [hx]

/-- 1D Neyman–Pearson Gaussian event excess inequality: for $r > 0$ and any measurable set
$A \subseteq \mathbb{R}$,
$(\mathcal{N}(r, 1))(A) - e^\varepsilon (\mathcal{N}(0, 1))(A) \le \theta_\varepsilon(r)$. -/
theorem gaussianReal_sub_exp_mul_le_theta {ε r : ℝ} (hr : 0 < r) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (gaussianReal r 1).real A - Real.exp ε * (gaussianReal 0 1).real A ≤ theta ε r := by
  rw [← gaussianReal_sub_exp_mul_Ioi_eq_theta hr,
    gaussianReal_sub_exp_mul_eq_integral_indicator ε r hA,
    gaussianReal_sub_exp_mul_eq_integral_indicator ε r measurableSet_Ioi]
  have hint : Integrable
      (fun x ↦ gaussianPDFReal r 1 x - Real.exp ε * gaussianPDFReal 0 1 x) :=
    (integrable_gaussianPDFReal r 1).sub
      ((integrable_gaussianPDFReal 0 1).const_mul (Real.exp ε))
  refine integral_mono (hint.indicator hA) (hint.indicator measurableSet_Ioi) fun x ↦ ?_
  have h_eq : gaussianPDFReal r 1 x - Real.exp ε * gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(x - r) ^ 2 / 2) - Real.exp (ε - x ^ 2 / 2)) := by
    rw [gaussianPDFReal_def, TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [NNReal.coe_one, mul_one]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - r) ^ 2 / 2) -
          Real.exp ε * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(x - r) ^ 2 / 2) - Real.exp ε * Real.exp (-(x ^ 2 / 2))) := by
        ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(x - r) ^ 2 / 2) - Real.exp (ε - x ^ 2 / 2)) := by
        rw [← Real.exp_add, show ε + -(x ^ 2 / 2) = ε - x ^ 2 / 2 by ring]
  have h_exp_diff : -(x - r) ^ 2 / 2 - (ε - x ^ 2 / 2) = r * (x - (ε / r + r / 2)) := by
    field_simp [hr.ne']
    ring
  by_cases hx : x ∈ Ioi (ε / r + r / 2)
  · have hx_lt : ε / r + r / 2 < x := mem_Ioi.mp hx
    have h_nonneg : 0 ≤ gaussianPDFReal r 1 x - Real.exp ε * gaussianPDFReal 0 1 x := by
      rw [h_eq]
      have h_le : ε - x ^ 2 / 2 ≤ -(x - r) ^ 2 / 2 := by
        have : 0 < -(x - r) ^ 2 / 2 - (ε - x ^ 2 / 2) := by
          rw [h_exp_diff]
          exact mul_pos hr (sub_pos.mpr hx_lt)
        linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr h_le))
    rw [indicator_of_mem hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
    · rw [indicator_of_notMem hxA]
      exact h_nonneg
  · have hx_le : x ≤ ε / r + r / 2 := not_lt.mp (fun h ↦ hx (mem_Ioi.mpr h))
    have h_nonpos : gaussianPDFReal r 1 x - Real.exp ε * gaussianPDFReal 0 1 x ≤ 0 := by
      rw [h_eq]
      have h_le : -(x - r) ^ 2 / 2 ≤ ε - x ^ 2 / 2 := by
        have : -(x - r) ^ 2 / 2 - (ε - x ^ 2 / 2) ≤ 0 := by
          rw [h_exp_diff]
          exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hx_le)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr h_le))
    rw [indicator_of_notMem hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      exact h_nonpos
    · rw [indicator_of_notMem hxA]

/-- Isotropic $d$-dimensional Gaussian measure $\mathcal{N}(x, \sigma^2 \mathbf{I}_d)$ on
`EuclideanSpace ℝ (Fin d)`, defined as the pushforward of `stdGaussian` under
$z \mapsto x + \sigma z$. -/
def gaussianMeasure (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x + σ • z)

/-- Defining formula for `gaussianMeasure`. -/
theorem gaussianMeasure_def (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMeasure d σ x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x + σ • z) :=
  rfl

instance isProbabilityMeasure_gaussianMeasure (d : ℕ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianMeasure d σ x) := by
  rw [gaussianMeasure_def]
  infer_instance

/-- Isotropic $d$-dimensional Gaussian Markov kernel
$\mathsf{K}_{\mathrm{G}}^\sigma(x) = \mathcal{N}(x, \sigma^2 \mathbf{I}_d)$ on
`EuclideanSpace ℝ (Fin d)` (Section II.B, line 183). -/
def gaussianKernel (d : ℕ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ
    Kernel.const (EuclideanSpace ℝ (Fin d))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ σ • z))).map
    (fun p ↦ p.1 + p.2)

/-- Defining formula for `gaussianKernel`. -/
theorem gaussianKernel_def (d : ℕ) (σ : ℝ) :
    gaussianKernel d σ =
      (Kernel.id ×ₖ
        Kernel.const (EuclideanSpace ℝ (Fin d))
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ σ • z))).map
        (fun p ↦ p.1 + p.2) :=
  rfl

instance isMarkovKernel_gaussianKernel (d : ℕ) (σ : ℝ) :
    IsMarkovKernel (gaussianKernel d σ) := by
  rw [gaussianKernel_def]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Evaluating `gaussianKernel d σ` at $x$ yields `gaussianMeasure d σ x`. -/
@[simp, grind =]
theorem gaussianKernel_apply (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d σ x = gaussianMeasure d σ x := by
  rw [gaussianKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), gaussianMeasure_def]
  rfl

private lemma map_inner_stdGaussian {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ⟪u, z⟫) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ cexp (↑t * ↑⟪u, z⟫ * I)) =
      fun z ↦ cexp (↑⟪z, t • u⟫ * I) := by
    ext z
    congr 2
    rw [inner_smul_right, real_inner_comm]
    push_cast
    ring
  rw [h_eq, ← charFun_apply, charFun_stdGaussian, norm_smul, hu, mul_one,
    Real.norm_eq_abs]
  have ht2 : (↑|t| : ℂ) ^ 2 = (↑t : ℂ) ^ 2 := by exact_mod_cast sq_abs t
  rw [ht2]
  simp [neg_div]

/-- 1D directional projection law for `gaussianMeasure`: along a unit vector $u$ ($\|u\| = 1$)
with $\sigma \neq 0$, projecting $\mathcal{N}(x_2 + (\sigma m) u, \sigma^2 \mathbf{I}_d)$ via
$w \mapsto \sigma^{-1} \langle u, w - x_2 \rangle$ yields $\mathcal{N}(m, 1)$. -/
theorem map_gaussianMeasure_inner_sub {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x₂ : EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    (gaussianMeasure d σ (x₂ + (σ * m) • u)).map (fun w ↦ σ⁻¹ * ⟪u, w - x₂⟫) =
      gaussianReal m 1 := by
  rw [gaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have h_inner_self : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h_comp : (fun w : EuclideanSpace ℝ (Fin d) ↦ σ⁻¹ * ⟪u, w - x₂⟫) ∘
      (fun z ↦ x₂ + (σ * m) • u + σ • z) =
      (fun s : ℝ ↦ m + s) ∘ (fun z ↦ ⟪u, z⟫) := by
    ext z
    simp only [Function.comp_apply]
    have hsub : x₂ + (σ * m) • u + σ • z - x₂ = (σ * m) • u + σ • z := by abel
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, h_inner_self]
    field_simp [hσ]
  rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), map_inner_stdGaussian hu,
    gaussianReal_map_const_add, zero_add]

/-- 1D directional projection law for `gaussianKernel d σ x₁` onto the unit displacement vector
$u = \|x_1 - x_2\|^{-1} (x_1 - x_2)$ when $x_1 \neq x_2$ and $\sigma > 0$. -/
theorem map_gaussianKernel_proj_first {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    (gaussianKernel d σ x₁).map
      (fun w ↦ σ⁻¹ * ⟪‖x₁ - x₂‖⁻¹ • (x₁ - x₂), w - x₂⟫) =
      gaussianReal (‖x₁ - x₂‖ / σ) 1 := by
  have hnorm_ne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin d) := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hx₁ : x₂ + (σ * (‖x₁ - x₂‖ / σ)) • u = x₁ := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ hσ.ne', smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul,
      add_sub_cancel]
  rw [gaussianKernel_apply]
  have h := map_gaussianMeasure_inner_sub hσ.ne' hu x₂ (‖x₁ - x₂‖ / σ)
  rwa [hx₁] at h

/-- 1D directional projection law for `gaussianKernel d σ x₂` onto the unit displacement vector
$u = \|x_1 - x_2\|^{-1} (x_1 - x_2)$ when $x_1 \neq x_2$ and $\sigma > 0$. -/
theorem map_gaussianKernel_proj_second {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    (gaussianKernel d σ x₂).map
      (fun w ↦ σ⁻¹ * ⟪‖x₁ - x₂‖⁻¹ • (x₁ - x₂), w - x₂⟫) =
      gaussianReal 0 1 := by
  have hnorm_ne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin d) := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hx₂ : x₂ + (σ * 0) • u = x₂ := by simp
  rw [gaussianKernel_apply]
  have h := map_gaussianMeasure_inner_sub hσ.ne' hu x₂ 0
  rwa [hx₂] at h

private lemma map_prod_gaussianReal_stdGaussian_unit {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • u + (p.2 - ⟪u, p.2⟫ • u)) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have h_inner (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      cexp (↑⟪p.1 • u + (p.2 - ⟪u, p.2⟫ • u), t⟫ * I) =
        cexp (↑p.1 * ↑⟪u, t⟫ * I) * cexp (↑⟪p.2, t - ⟪u, t⟫ • u⟫ * I) := by
    rw [← Complex.exp_add]
    congr 1
    have h1 : ⟪p.1 • u + (p.2 - ⟪u, p.2⟫ • u), t⟫ =
        p.1 * ⟪u, t⟫ + ⟪p.2, t - ⟪u, t⟫ • u⟫ := by
      rw [inner_add_left, inner_smul_left, inner_sub_left, inner_smul_left,
        inner_sub_right, inner_smul_right, real_inner_comm t u, real_inner_comm p.2 u]
      simp
      ring
    rw [h1]
    push_cast
    ring
  simp_rw [h_inner]
  rw [integral_prod_mul (fun s : ℝ ↦ cexp (↑s * ↑⟪u, t⟫ * I))
    (fun z : EuclideanSpace ℝ (Fin d) ↦ cexp (↑⟪z, t - ⟪u, t⟫ • u⟫ * I))]
  have h_first : (∫ s : ℝ, cexp (↑s * ↑⟪u, t⟫ * I) ∂gaussianReal 0 1) =
      charFun (gaussianReal 0 1) ⟪u, t⟫ := by
    rw [charFun_apply_real]
    congr 1
    ext s
    ring_nf
  rw [h_first, ← charFun_apply, charFun_gaussianReal, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  have h_norm : ⟪u, t⟫ ^ 2 + ‖t - ⟪u, t⟫ • u‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm t u]
    ring
  congr 1
  simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one, one_mul, zero_sub]
  have h_norm_c : (↑(⟪u, t⟫ ^ 2) : ℂ) + ↑(‖t - ⟪u, t⟫ • u‖ ^ 2) = ↑(‖t‖ ^ 2) := by
    exact_mod_cast h_norm
  push_cast at h_norm_c ⊢
  linear_combination -h_norm_c / 2

/-- Orthogonal-complement reconstruction law for `gaussianMeasure`: for any unit vector $u$
($\|u\| = 1$), $\sigma \in \mathbb{R}$, $x_2 \in \mathbb{R}^d$, and $m \in \mathbb{R}$, pushing
forward $\mathcal{N}(m, 1) \otimes \mathcal{N}(0, \mathbf{I}_d)$ under
$(s, z) \mapsto x_2 + (\sigma s) u + \sigma (z - \langle u, z \rangle u)$ yields
$\mathcal{N}(x_2 + (\sigma m) u, \sigma^2 \mathbf{I}_d)$. -/
theorem map_prod_gaussianReal_stdGaussian_orth {d : ℕ} (σ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x₂ : EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    ((gaussianReal m 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        x₂ + (σ * p.1) • u + σ • (p.2 - ⟪u, p.2⟫ • u)) =
      gaussianMeasure d σ (x₂ + (σ * m) • u) := by
  have hm : gaussianReal m 1 = (gaussianReal 0 1).map (fun s ↦ m + s) := by
    rw [gaussianReal_map_const_add, zero_add]
  have hid : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map id := by
    simp
  conv_lhs =>
    rw [hm, hid, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
  have h_comp :
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        x₂ + (σ * p.1) • u + σ • (p.2 - ⟪u, p.2⟫ • u)) ∘
        Prod.map (fun s ↦ m + s) id =
      (fun z ↦ (x₂ + (σ * m) • u) + σ • z) ∘
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • u + (p.2 - ⟪u, p.2⟫ • u)) := by
    ext p : 1
    change x₂ + (σ * (m + p.1)) • u + σ • (p.2 - ⟪u, p.2⟫ • u) =
      (x₂ + (σ * m) • u) + σ • (p.1 • u + (p.2 - ⟪u, p.2⟫ • u))
    module
  rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_prod_gaussianReal_stdGaussian_unit hu, gaussianMeasure_def]

/-- Orthogonal-complement reconstruction law for `gaussianKernel d σ x₁` when $x_1 \neq x_2$ and
$\sigma > 0$. -/
theorem map_prod_gaussianReal_stdGaussian_reconstruct_first {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    ((gaussianReal (‖x₁ - x₂‖ / σ) 1).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        x₂ + (σ * p.1) • (‖x₁ - x₂‖⁻¹ • (x₁ - x₂)) +
          σ • (p.2 - ⟪‖x₁ - x₂‖⁻¹ • (x₁ - x₂), p.2⟫ • (‖x₁ - x₂‖⁻¹ • (x₁ - x₂)))) =
      gaussianKernel d σ x₁ := by
  have hnorm_ne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin d) := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hx₁ : x₂ + (σ * (‖x₁ - x₂‖ / σ)) • u = x₁ := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ hσ.ne', smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul,
      add_sub_cancel]
  rw [gaussianKernel_apply]
  have h := map_prod_gaussianReal_stdGaussian_orth σ hu x₂ (‖x₁ - x₂‖ / σ)
  rwa [hx₁] at h

/-- Orthogonal-complement reconstruction law for `gaussianKernel d σ x₂` when $x_1 \neq x_2$. -/
theorem map_prod_gaussianReal_stdGaussian_reconstruct_second {d : ℕ} (σ : ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    ((gaussianReal 0 1).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        x₂ + (σ * p.1) • (‖x₁ - x₂‖⁻¹ • (x₁ - x₂)) +
          σ • (p.2 - ⟪‖x₁ - x₂‖⁻¹ • (x₁ - x₂), p.2⟫ • (‖x₁ - x₂‖⁻¹ • (x₁ - x₂)))) =
      gaussianKernel d σ x₂ := by
  have hnorm_ne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  let u : EuclideanSpace ℝ (Fin d) := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hx₂ : x₂ + (σ * 0) • u = x₂ := by simp
  rw [gaussianKernel_apply]
  have h := map_prod_gaussianReal_stdGaussian_orth σ hu x₂ 0
  rwa [hx₂] at h

private lemma prod_measureReal_eq_integral_snd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ z, μ.real ((fun s ↦ (s, z)) ⁻¹' S) ∂ν := by
  rw [measureReal_def, Measure.prod_apply_symm hS,
    ← integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
      (ae_of_all _ fun z ↦ measure_lt_top μ _)]
  simp only [measureReal_def]

/-- $d$-dimensional pairwise Gaussian event excess upper bound (Proposition 1):
for $\sigma > 0$, $\varepsilon \ge 0$, any points $x_1, x_2 \in \mathbb{R}^d$, and any measurable
set $A \subseteq \mathbb{R}^d$,
$$(\mathsf{K}_{\mathrm{G}}^\sigma(x_1))(A) - e^\varepsilon (\mathsf{K}_{\mathrm{G}}^\sigma(x_2))(A)
  \le \theta_\varepsilon\!\left(\frac{\|x_1 - x_2\|}{\sigma}\right).$$ -/
theorem gaussianKernel_sub_exp_mul_le_theta {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : ℝ) (hε : 0 ≤ ε) (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (gaussianKernel d σ x₁).real A - Real.exp ε * (gaussianKernel d σ x₂).real A ≤
      theta ε (‖x₁ - x₂‖ / σ) := by
  by_cases hne : x₁ = x₂
  · subst hne
    simp only [sub_self, norm_zero, zero_div, theta_zero_right]
    have h_one_le : (1 : ℝ) ≤ Real.exp ε := Real.one_le_exp hε
    have h_nonneg : 0 ≤ (gaussianKernel d σ x₁).real A := measureReal_nonneg
    nlinarith
  · set r : ℝ := ‖x₁ - x₂‖ / σ
    have hr : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hσ
    let u : EuclideanSpace ℝ (Fin d) := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
    let F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ x₂ + (σ * p.1) • u + σ • (p.2 - ⟪u, p.2⟫ • u)
    have hF_meas : Measurable F := by fun_prop
    have hFA : MeasurableSet (F ⁻¹' A) := hA.preimage hF_meas
    rw [← map_prod_gaussianReal_stdGaussian_reconstruct_first hσ hne,
      ← map_prod_gaussianReal_stdGaussian_reconstruct_second σ hne,
      map_measureReal_apply hF_meas hA, map_measureReal_apply hF_meas hA,
      prod_measureReal_eq_integral_snd _ _ hFA,
      prod_measureReal_eq_integral_snd _ _ hFA]
    have hint1 : Integrable
        (fun z ↦ (gaussianReal r 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine Integrable.of_bound
        ((measurable_measure_prodMk_right hFA).ennreal_toReal.aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans probReal_univ.le
    have hint2 : Integrable
        (fun z ↦ (gaussianReal 0 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine Integrable.of_bound
        ((measurable_measure_prodMk_right hFA).ennreal_toReal.aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans probReal_univ.le
    rw [← integral_const_mul, ← integral_sub hint1 (hint2.const_mul (Real.exp ε))]
    have h_pointwise (z : EuclideanSpace ℝ (Fin d)) :
        (gaussianReal r 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)) -
          Real.exp ε * (gaussianReal 0 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)) ≤
          theta ε r :=
      gaussianReal_sub_exp_mul_le_theta hr (hFA.preimage (by fun_prop))
    calc
      (∫ z, ((gaussianReal r 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)) -
          Real.exp ε * (gaussianReal 0 1).real ((fun s ↦ (s, z)) ⁻¹' (F ⁻¹' A)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        ∫ _z, theta ε r ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        integral_mono (hint1.sub (hint2.const_mul (Real.exp ε)))
          (integrable_const (theta ε r)) h_pointwise
      _ = theta ε r := by
        simp

/-- Sharpness of Proposition 1: for $\sigma > 0$, $\varepsilon \ge 0$, and $x_1 \neq x_2$ in
$\mathbb{R}^d$, there exists a measurable half-space $A \subseteq \mathbb{R}^d$ achieving
$$(\mathsf{K}_{\mathrm{G}}^\sigma(x_1))(A) - e^\varepsilon (\mathsf{K}_{\mathrm{G}}^\sigma(x_2))(A)
  = \theta_\varepsilon\!\left(\frac{\|x_1 - x_2\|}{\sigma}\right).$$ -/
theorem exists_measurableSet_gaussianKernel_sub_exp_mul_eq_theta {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : ℝ) (hε : 0 ≤ ε) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (hne : x₁ ≠ x₂) :
    ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
      (gaussianKernel d σ x₁).real A - Real.exp ε * (gaussianKernel d σ x₂).real A =
        theta ε (‖x₁ - x₂‖ / σ) := by
  set r : ℝ := ‖x₁ - x₂‖ / σ
  have hr : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hσ
  let P : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ σ⁻¹ * ⟪‖x₁ - x₂‖⁻¹ • (x₁ - x₂), w - x₂⟫
  have hP : Measurable P := by fun_prop
  have hA : MeasurableSet (P ⁻¹' Ioi (ε / r + r / 2)) := measurableSet_Ioi.preimage hP
  refine ⟨P ⁻¹' Ioi (ε / r + r / 2), hA,
    le_antisymm (gaussianKernel_sub_exp_mul_le_theta hσ ε hε x₁ x₂ hA) ?_⟩
  rw [← map_measureReal_apply hP measurableSet_Ioi,
    ← map_measureReal_apply hP measurableSet_Ioi,
    map_gaussianKernel_proj_first hσ hne,
    map_gaussianKernel_proj_second hσ hne,
    gaussianReal_sub_exp_mul_Ioi_eq_theta hr]

/-! ### 3. Appendix A: Privacy Loss Bounds and $(\varepsilon, \delta)$ Conversion -/

/-- Finite-horizon $(\varepsilon, \delta)$-differential privacy upper bound for projected
DP-SGD after $T$ iterations (Main Theorem, Theorems 1 and 2, Eq. (5), and Appendix A):
$$\delta_T = \frac{1 - [(1 - p)\theta]^T}{1 - (1 - p)\theta}\, p\theta.$$ -/
def dpSgdPrivacyBound (p θ : ℝ) (T : ℕ) : ℝ :=
  (1 - ((1 - p) * θ) ^ T) / (1 - (1 - p) * θ) * (p * θ)

/-- Defining formula for `dpSgdPrivacyBound`. -/
theorem dpSgdPrivacyBound_def (p θ : ℝ) (T : ℕ) :
    dpSgdPrivacyBound p θ T =
      (1 - ((1 - p) * θ) ^ T) / (1 - (1 - p) * θ) * (p * θ) :=
  rfl

/-- Asymptotic ($T \to \infty$) differential privacy upper bound for projected DP-SGD
(Appendix A, line 470):
$$\delta_\infty = \frac{p\theta}{1 - (1 - p)\theta}.$$ -/
def dpSgdAsymptoticBound (p θ : ℝ) : ℝ :=
  p * θ / (1 - (1 - p) * θ)

/-- Defining formula for `dpSgdAsymptoticBound`. -/
theorem dpSgdAsymptoticBound_def (p θ : ℝ) :
    dpSgdAsymptoticBound p θ = p * θ / (1 - (1 - p) * θ) :=
  rfl

/-- Geometric-series representation of `dpSgdPrivacyBound` when $(1 - p)\theta \neq 1$. -/
theorem dpSgdPrivacyBound_eq_geom_sum {p θ : ℝ} (h : (1 - p) * θ ≠ 1) (T : ℕ) :
    dpSgdPrivacyBound p θ T = ∑ t ∈ Finset.range T, p * θ * ((1 - p) * θ) ^ t := by
  have hsub : 1 - (1 - p) * θ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [← Finset.mul_sum, geom_sum_eq h, dpSgdPrivacyBound_def]
  rw [show (((1 - p) * θ) ^ T - 1) / ((1 - p) * θ - 1) =
    (1 - ((1 - p) * θ) ^ T) / (1 - (1 - p) * θ) by
      rw [div_eq_div_iff (sub_ne_zero.mpr h) hsub]; ring]
  ring

/-- `dpSgdPrivacyBound p θ` is monotone nondecreasing in the number of iterations $T$ when
$p \in [0, 1]$ and $\theta \in [0, 1)$ (Appendix A, line 470). -/
theorem monotone_dpSgdPrivacyBound {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Monotone (dpSgdPrivacyBound p θ) := by
  have hq0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have hq1 : (1 - p) * θ < 1 := by
    calc
      (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
      _ < 1 := by simpa using hθ1
  intro T₁ T₂ hT
  rw [dpSgdPrivacyBound_eq_geom_sum hq1.ne, dpSgdPrivacyBound_eq_geom_sum hq1.ne]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ ↦ ?_
  exact mul_nonneg (mul_nonneg hp0 hθ0) (pow_nonneg hq0 t)

/-- At every finite horizon $T \in \mathbb{N}$, `dpSgdPrivacyBound p θ T` is bounded above by the
asymptotic limit `dpSgdAsymptoticBound p θ`. -/
theorem dpSgdPrivacyBound_le_asymptotic {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (T : ℕ) :
    dpSgdPrivacyBound p θ T ≤ dpSgdAsymptoticBound p θ := by
  have hq0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have hq1 : (1 - p) * θ < 1 := by
    calc
      (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
      _ < 1 := by simpa using hθ1
  have hden : 0 < 1 - (1 - p) * θ := sub_pos.mpr hq1
  rw [dpSgdPrivacyBound_def, dpSgdAsymptoticBound_def, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hden]
  have hpow : 0 ≤ ((1 - p) * θ) ^ T := pow_nonneg hq0 T
  have hpθ : 0 ≤ p * θ := mul_nonneg hp0 hθ0
  nlinarith

/-- The asymptotic privacy upper bound `dpSgdAsymptoticBound p θ` is at most $\theta$, and hence
strictly less than $1$, whenever $p \in [0, 1]$ and $\theta \in [0, 1)$ (Section I.A, line 112). -/
theorem dpSgdAsymptoticBound_lt_one {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    dpSgdAsymptoticBound p θ < 1 := by
  have hq0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have hden : 0 < 1 - (1 - p) * θ := by
    have hpθ : 0 ≤ p * θ := mul_nonneg hp0 hθ0
    linarith
  have h_le_θ : dpSgdAsymptoticBound p θ ≤ θ := by
    rw [dpSgdAsymptoticBound_def, div_le_iff₀ hden]
    have hdiff : θ * (1 - (1 - p) * θ) - p * θ = (1 - p) * θ * (1 - θ) := by ring
    have h_nonneg : 0 ≤ (1 - p) * θ * (1 - θ) :=
      mul_nonneg hq0 (sub_nonneg.mpr hθ1.le)
    linarith
  exact h_le_θ.trans_lt hθ1

/-- Exponential convergence of `dpSgdPrivacyBound p θ T` to `dpSgdAsymptoticBound p θ` as
$T \to \infty$ (Appendix A, line 470). -/
theorem tendsto_dpSgdPrivacyBound_atTop {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (dpSgdPrivacyBound p θ) atTop (𝓝 (dpSgdAsymptoticBound p θ)) := by
  have hq0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have hq1 : (1 - p) * θ < 1 := by
    calc
      (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
      _ < 1 := by simpa using hθ1
  have hpow : Tendsto (fun T : ℕ ↦ ((1 - p) * θ) ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto
      (fun T : ℕ ↦ (1 - ((1 - p) * θ) ^ T) / (1 - (1 - p) * θ) * (p * θ))
      atTop (𝓝 ((1 - 0) / (1 - (1 - p) * θ) * (p * θ))) :=
    ((tendsto_const_nhds.sub hpow).div_const (1 - (1 - p) * θ)).mul_const (p * θ)
  have heq : (1 - 0) / (1 - (1 - p) * θ) * (p * θ) = dpSgdAsymptoticBound p θ := by
    rw [dpSgdAsymptoticBound_def]
    ring
  rwa [heq] at hlim

/-- Equivalence between the asymptotic privacy condition
$\frac{p\theta}{1 - (1 - p)\theta} \le \delta$ and the contraction threshold
$\theta \le \frac{\delta}{p + (1 - p)\delta}$ (Appendix A, line 474). -/
theorem dpSgdAsymptoticBound_le_iff {p θ δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 ≤ δ) :
    dpSgdAsymptoticBound p θ ≤ δ ↔ θ ≤ δ / (p + (1 - p) * δ) := by
  have hq1 : (1 - p) * θ < 1 := by
    calc
      (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
      _ < 1 := by simpa using hθ1
  have hden1 : 0 < 1 - (1 - p) * θ := sub_pos.mpr hq1
  have hden2 : 0 < p + (1 - p) * δ :=
    add_pos_of_pos_of_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1) hδ)
  rw [dpSgdAsymptoticBound_def, div_le_iff₀ hden1, le_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-- Closed-form standard Gaussian quantile upper bound on $\varepsilon$ for a target
$\delta \in (0, 1)$ (Appendix A, Eq. (23)):
$$\overline{\varepsilon}_\delta(r, p) =
  r \left[\frac{r}{2} + \Phi^{-1}\!\left(\frac{p(1 - \delta)}{p + (1 - p)\delta}\right)\right].$$ -/
def epsQuantileUpperBound (r p δ : ℝ) : ℝ :=
  r * (r / 2 + (gaussianReal 0 1).quantile (p * (1 - δ) / (p + (1 - p) * δ)))

/-- Defining formula for `epsQuantileUpperBound`. -/
theorem epsQuantileUpperBound_def (r p δ : ℝ) :
    epsQuantileUpperBound r p δ =
      r * (r / 2 + (gaussianReal 0 1).quantile (p * (1 - δ) / (p + (1 - p) * δ))) :=
  rfl

/-- Implicit conversion upper bound (Appendix A, Eq. (22)): if $\varepsilon^*_\delta$ solves
$\theta_{\varepsilon^*_\delta}(r) = \frac{\delta}{p + (1 - p)\delta}$ for $r > 0$, then any
$\varepsilon$ with $\theta_\varepsilon(r) \ge \frac{\delta}{p + (1 - p)\delta}$ satisfies
$\varepsilon \le \varepsilon^*_\delta$. -/
theorem eps_le_eps_star_of_theta_eq {r p δ ε ε_star : ℝ} (hr : 0 < r)
    (h_star : theta ε_star r = δ / (p + (1 - p) * δ))
    (h_eps : δ / (p + (1 - p) * δ) ≤ theta ε r) :
    ε ≤ ε_star :=
  (strictAnti_theta_left hr).le_iff_ge.mp (h_star.trans_le h_eps)

/-- For every $\varepsilon \ge \varepsilon^*_\delta$ (where $\theta_{\varepsilon^*_\delta}(r) =
\frac{\delta}{p + (1 - p)\delta}$) and every iteration count $T \in \mathbb{N}$, the finite-horizon
privacy bound satisfies `dpSgdPrivacyBound p (theta ε r) T ≤ δ`. -/
theorem dpSgdPrivacyBound_le_of_eps_star_le {r p δ ε ε_star : ℝ} (hr : 0 < r)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h_star : theta ε_star r = δ / (p + (1 - p) * δ))
    (h_le : ε_star ≤ ε) (T : ℕ) :
    dpSgdPrivacyBound p (theta ε r) T ≤ δ := by
  have hθ0 : 0 ≤ theta ε r := theta_nonneg hε hr.le
  have hθ1 : theta ε r < 1 := theta_lt_one hε hr.le
  have hθ_le : theta ε r ≤ δ / (p + (1 - p) * δ) :=
    ((strictAnti_theta_left hr).antitone h_le).trans_eq h_star
  exact (dpSgdPrivacyBound_le_asymptotic hp0.le hp1 hθ0 hθ1 T).trans
    ((dpSgdAsymptoticBound_le_iff hp0 hp1 hθ0 hθ1 hδ).mpr hθ_le)

/-- At the closed-form Gaussian quantile bound `epsQuantileUpperBound r p δ`, the contraction
function is strictly below the target threshold $\frac{\delta}{p + (1 - p)\delta}$
(Appendix A, lines 475–478). -/
theorem theta_epsQuantileUpperBound_lt {r p δ : ℝ} (hr : 0 < r)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    theta (epsQuantileUpperBound r p δ) r < δ / (p + (1 - p) * δ) := by
  set u : ℝ := p * (1 - δ) / (p + (1 - p) * δ)
  have hden : 0 < p + (1 - p) * δ :=
    add_pos_of_pos_of_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1) hδ0.le)
  have hu_pos : 0 < u := div_pos (mul_pos hp0 (sub_pos.mpr hδ1)) hden
  have hu_lt_one : u < 1 := by
    dsimp only [u]
    rw [div_lt_iff₀ hden]
    linarith
  have h_one_sub : 1 - u = δ / (p + (1 - p) * δ) := by
    dsimp only [u]
    rw [sub_div' hden.ne']
    congr 1
    ring
  have h_arg : epsQuantileUpperBound r p δ / r - r / 2 = (gaussianReal 0 1).quantile u := by
    rw [epsQuantileUpperBound_def, mul_div_cancel_left₀ _ hr.ne']
    ring
  calc
    theta (epsQuantileUpperBound r p δ) r <
        gaussianQ (epsQuantileUpperBound r p δ / r - r / 2) :=
      theta_lt_gaussianQ hr
    _ = 1 - u := by
      rw [h_arg, gaussianQ_quantile_gaussianReal ⟨hu_pos, hu_lt_one⟩]
    _ = δ / (p + (1 - p) * δ) := h_one_sub

/-- Closed-form Gaussian quantile upper bound on $\varepsilon^*_\delta$ (Appendix A, Eq. (23)):
if $\theta_{\varepsilon^*_\delta}(r) = \frac{\delta}{p + (1 - p)\delta}$ for $r > 0$,
$p \in (0, 1]$, and $\delta \in (0, 1)$, then
$$\varepsilon^*_\delta <
  r \left[\frac{r}{2} + \Phi^{-1}\!\left(\frac{p(1 - \delta)}{p + (1 - p)\delta}\right)\right].$$ -/
theorem eps_star_lt_epsQuantileUpperBound {r p δ ε_star : ℝ} (hr : 0 < r)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_star : theta ε_star r = δ / (p + (1 - p) * δ)) :
    ε_star < epsQuantileUpperBound r p δ := by
  have hlt : theta (epsQuantileUpperBound r p δ) r < theta ε_star r := by
    rw [h_star]
    exact theta_epsQuantileUpperBound_lt hr hp0 hp1 hδ0 hδ1
  exact (strictAnti_theta_left hr).lt_iff_gt.mp hlt

/-! ### 4. Gradient Clipping, Projections, DP-SGD Batch Updates, Lemma 2, and Regularized Radius -/

/-- Gradient clipping operator $\mathrm{Clip}_C(v) = \min\{1, C / \|v\|\}\, v$ on
`EuclideanSpace ℝ (Fin d)` (Section I.A, Eq. (2)). -/
def clip {d : ℕ} (C : ℝ) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  min 1 (C / ‖v‖) • v

/-- Defining formula for `clip`. -/
theorem clip_def {d : ℕ} (C : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    clip C v = min 1 (C / ‖v‖) • v :=
  rfl

/-- Clipping preserves the origin. -/
@[simp, grind =]
theorem clip_zero {d : ℕ} (C : ℝ) :
    clip C (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [clip]

/-- If $\|v\| \le C$ with $C \ge 0$, then $\mathrm{Clip}_C(v) = v$. -/
theorem clip_of_norm_le {d : ℕ} {C : ℝ} (hC : 0 ≤ C) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ C) :
    clip C v = v := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · rw [norm_le_zero_iff.mp hv, clip_zero]
  · by_cases hv0 : v = 0
    · subst hv0
      exact clip_zero C
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h_one_le : 1 ≤ C / ‖v‖ := (one_le_div hnorm_pos).mpr hv
      rw [clip_def, min_eq_left h_one_le, one_smul]

/-- For $C \ge 0$, $\|\mathrm{Clip}_C(v)\| \le C$ for every $v \in \mathbb{R}^d$ (Appendix B,
line 514). -/
theorem norm_clip_le {d : ℕ} {C : ℝ} (hC : 0 ≤ C) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clip C v‖ ≤ C := by
  by_cases hv0 : v = 0
  · subst hv0
    simpa [clip_zero] using hC
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hmin_nonneg : 0 ≤ min 1 (C / ‖v‖) :=
      le_min zero_le_one (div_nonneg hC hnorm_pos.le)
    rw [clip_def, norm_smul, Real.norm_of_nonneg hmin_nonneg]
    calc
      min 1 (C / ‖v‖) * ‖v‖ ≤ (C / ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_right 1 (C / ‖v‖)) hnorm_pos.le
      _ = C := div_mul_cancel₀ C hnorm_pos.ne'

/-- For $C \ge 0$, `clip C` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_clip {d : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    Continuous (clip (d := d) C) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv0 : v = 0
  · subst hv0
    rw [ContinuousAt, clip_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
      (by simpa using (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto)
    have hmin_nonneg : 0 ≤ min 1 (C / ‖w‖) :=
      le_min zero_le_one (div_nonneg hC (norm_nonneg w))
    rw [clip_def, norm_smul, Real.norm_of_nonneg hmin_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg w) (min_le_left 1 (C / ‖w‖))
  · have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have h_div : ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ C / ‖w‖) v :=
      continuousAt_const.div continuous_norm.continuousAt hnorm_ne
    exact (continuousAt_const.min h_div).smul continuousAt_id

/-- `clip C` is Borel measurable on `EuclideanSpace ℝ (Fin d)` for every $C \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_clip {d : ℕ} (C : ℝ) :
    Measurable (clip (d := d) C) := by
  unfold clip
  fun_prop

/-- Closed-ball orthogonal projection $\Pi_r : \mathbb{R}^d \to \mathbb{B}_d(r)$ onto the closed
Euclidean ball of radius $r$ centered at the origin (Section III.C, line 362). -/
def ballProj {d : ℕ} (r : ℝ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  clip r w

/-- Defining formula for `ballProj`. -/
theorem ballProj_def {d : ℕ} (r : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ballProj r w = clip r w :=
  rfl

/-- For $r \ge 0$, $\|\Pi_r(w)\| \le r$ for every $w \in \mathbb{R}^d$. -/
theorem norm_ballProj_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (w : EuclideanSpace ℝ (Fin d)) :
    ‖ballProj r w‖ ≤ r :=
  norm_clip_le hr w

/-- For $r \ge 0$, $\Pi_r(w) \in \mathbb{B}_d(r)$ (`Metric.closedBall 0 r`) for every
$w \in \mathbb{R}^d$. -/
theorem ballProj_mem_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w : EuclideanSpace ℝ (Fin d)) :
    ballProj r w ∈ Metric.closedBall 0 r := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_ballProj_le hr w

/-- For $r \ge 0$ and $w \in \mathbb{B}_d(r)$, $\Pi_r(w) = w$. -/
theorem ballProj_of_mem_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.closedBall 0 r) :
    ballProj r w = w := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact clip_of_norm_le hr hw

/-- For $r \ge 0$, `ballProj r` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_ballProj {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    Continuous (ballProj (d := d) r) :=
  continuous_clip hr

/-- `ballProj r` is Borel measurable on `EuclideanSpace ℝ (Fin d)` for every $r \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_ballProj {d : ℕ} (r : ℝ) :
    Measurable (ballProj (d := d) r) :=
  measurable_clip r

/-- Projected DP-SGD batch update function
$\psi_B(w) = w - \frac{\eta}{|B|} \sum_{i \in B} \mathrm{Clip}_C(\nabla \ell(w, x_i))$
(Section III.A, Eq. (12), `\label{eq:DefPsiBProjected}`). -/
def projectedBatchUpdate {d n : ℕ} {X : Type*} (η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - (η / (B.card : ℝ)) • ∑ i ∈ B, clip C (gradLoss w (x i))

/-- Defining formula for `projectedBatchUpdate`. -/
theorem projectedBatchUpdate_def {d n : ℕ} {X : Type*} (η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    projectedBatchUpdate η C gradLoss x B w =
      w - (η / (B.card : ℝ)) • ∑ i ∈ B, clip C (gradLoss w (x i)) :=
  rfl

/-- `projectedBatchUpdate` is measurable whenever each sample gradient $w \mapsto \nabla \ell(w, a)$
is measurable. -/
theorem measurable_projectedBatchUpdate {d n : ℕ} {X : Type*} (η C : ℝ)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x : Fin n → X) (B : Finset (Fin n)) :
    Measurable (projectedBatchUpdate η C gradLoss x B) := by
  unfold projectedBatchUpdate
  exact measurable_id.sub
    ((Finset.measurable_sum B fun i _ ↦ (measurable_clip C).comp (hgrad (x i))).const_smul
      (η / (B.card : ℝ)))

/-- If two datasets $x, x'$ agree on every index $i \in B$, then their batch update functions
$\psi_B$ coincide (Appendix B, lines 555 and 595). -/
theorem projectedBatchUpdate_eq_of_forall_mem {d n : ℕ} {X : Type*} (η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    {x x' : Fin n → X} {B : Finset (Fin n)} (h : ∀ i ∈ B, x i = x' i) :
    projectedBatchUpdate η C gradLoss x B = projectedBatchUpdate η C gradLoss x' B := by
  ext w : 1
  simp only [projectedBatchUpdate_def]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Single-step displacement bound $\|\psi_B(w) - w\| \le \eta C$ for $\eta, C \ge 0$
(Appendix B, proof of Lemma 2, line 516). -/
theorem norm_projectedBatchUpdate_sub_self_le {d n : ℕ} {X : Type*} {η C : ℝ}
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    ‖projectedBatchUpdate η C gradLoss x B w - w‖ ≤ η * C := by
  rw [projectedBatchUpdate_def, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (div_nonneg hη (Nat.cast_nonneg B.card))]
  by_cases hB : B.card = 0
  · simp [hB, mul_nonneg hη hC]
  · have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    calc
      (η / (B.card : ℝ)) * ‖∑ i ∈ B, clip C (gradLoss w (x i))‖ ≤
          (η / (B.card : ℝ)) * ∑ i ∈ B, ‖clip C (gradLoss w (x i))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le B _) (div_nonneg hη hB_pos.le)
      _ ≤ (η / (B.card : ℝ)) * ∑ _i ∈ B, C :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_clip_le hC (gradLoss w (x i)))
          (div_nonneg hη hB_pos.le)
      _ = η * C := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hB_pos.ne']

/-- **Lemma 2 (`\label{Lemma:ProjectedDPSGDDomain}`, pointwise form across two datasets)**:
for any bounded set $W \subseteq \mathbb{R}^d$, $\eta \ge 0$, $C \ge 0$, datasets $x, x'$,
batches $B_1, B_2 \subseteq [n]$, and parameters $w_1, w_2 \in W$,
$$\|\psi'_{B_2}(w_2) - \psi_{B_1}(w_1)\| \le \mathrm{dia}(W) + 2\eta C.$$ -/
theorem norm_projectedBatchUpdate_sub_le {d n : ℕ} {X : Type*}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x x' : Fin n → X) (B₁ B₂ : Finset (Fin n))
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ‖projectedBatchUpdate η C gradLoss x' B₂ w₂ -
      projectedBatchUpdate η C gradLoss x B₁ w₁‖ ≤
      Metric.diam W + 2 * η * C := by
  have h_decomp :
      projectedBatchUpdate η C gradLoss x' B₂ w₂ -
        projectedBatchUpdate η C gradLoss x B₁ w₁ =
      (projectedBatchUpdate η C gradLoss x' B₂ w₂ - w₂) +
        (w₂ - w₁) +
        (w₁ - projectedBatchUpdate η C gradLoss x B₁ w₁) := by
    abel
  have h1 := norm_projectedBatchUpdate_sub_self_le hη hC gradLoss x' B₂ w₂
  have h2 : ‖w₂ - w₁‖ ≤ Metric.diam W := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hW hw₂ hw₁
  have h3 : ‖w₁ - projectedBatchUpdate η C gradLoss x B₁ w₁‖ ≤ η * C := by
    rw [norm_sub_rev]
    exact norm_projectedBatchUpdate_sub_self_le hη hC gradLoss x B₁ w₁
  calc
    ‖projectedBatchUpdate η C gradLoss x' B₂ w₂ -
        projectedBatchUpdate η C gradLoss x B₁ w₁‖ ≤
        ‖(projectedBatchUpdate η C gradLoss x' B₂ w₂ - w₂) + (w₂ - w₁)‖ +
          ‖w₁ - projectedBatchUpdate η C gradLoss x B₁ w₁‖ := by
      rw [h_decomp]
      exact norm_add_le _ _
    _ ≤ ‖projectedBatchUpdate η C gradLoss x' B₂ w₂ - w₂‖ + ‖w₂ - w₁‖ +
          ‖w₁ - projectedBatchUpdate η C gradLoss x B₁ w₁‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ Metric.diam W + 2 * η * C := by
      linarith

/-- **Lemma 2 (`\label{Lemma:ProjectedDPSGDDomain}`, supremum form, lines 259–266)**:
under projected DP-SGD on a bounded nonempty domain $W \subseteq \mathbb{R}^d$ with $\eta \ge 0$
and $C \ge 0$,
$$\sup_{B_1, B_2 \subseteq [n]} \sup_{w_1, w_2 \in W} \|\psi_{B_2}(w_2) - \psi_{B_1}(w_1)\|
  \le \mathrm{dia}(W) + 2\eta C.$$ -/
theorem iSup_norm_projectedBatchUpdate_sub_le {d n : ℕ} {X : Type*}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W) (hW_ne : W.Nonempty)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) :
    (⨆ (B₁ : Finset (Fin n)) (B₂ : Finset (Fin n)) (w₁ ∈ W) (w₂ ∈ W),
      ‖projectedBatchUpdate η C gradLoss x B₂ w₂ -
        projectedBatchUpdate η C gradLoss x B₁ w₁‖) ≤
      Metric.diam W + 2 * η * C := by
  rcases hW_ne with ⟨w₀, hw₀⟩
  have h_diam_nonneg : 0 ≤ Metric.diam W := by
    have h0 := Metric.dist_le_diam_of_mem hW hw₀ hw₀
    rwa [dist_self] at h0
  have h_bound_pos : 0 ≤ Metric.diam W + 2 * η * C :=
    add_nonneg h_diam_nonneg (by positivity)
  refine ciSup_le fun B₁ ↦ ciSup_le fun B₂ ↦ ?_
  refine Real.iSup_le (fun w₁ ↦ Real.iSup_le (fun hw₁ ↦ Real.iSup_le (fun w₂ ↦
    Real.iSup_le (fun hw₂ ↦
      norm_projectedBatchUpdate_sub_le hW hη hC gradLoss x x B₁ B₂ hw₁ hw₂) h_bound_pos)
    h_bound_pos) h_bound_pos) h_bound_pos

/-- Regularized DP-SGD batch update function
$\psi_B(w) = (1 - \lambda)w - \frac{\eta}{|B|} \sum_{i \in B} \mathrm{Clip}_C(\nabla \ell(w, x_i))$
(Section III.C, Eq. (17), `\label{eq:DefPsiBRegularized}`). -/
def regularizedBatchUpdate {d n : ℕ} {X : Type*} (lam η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - lam) • w - (η / (B.card : ℝ)) • ∑ i ∈ B, clip C (gradLoss w (x i))

/-- Defining formula for `regularizedBatchUpdate`. -/
theorem regularizedBatchUpdate_def {d n : ℕ} {X : Type*} (lam η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    regularizedBatchUpdate lam η C gradLoss x B w =
      (1 - lam) • w - (η / (B.card : ℝ)) • ∑ i ∈ B, clip C (gradLoss w (x i)) :=
  rfl

/-- `regularizedBatchUpdate` is measurable whenever each sample gradient
$w \mapsto \nabla \ell(w, a)$ is measurable. -/
theorem measurable_regularizedBatchUpdate {d n : ℕ} {X : Type*} (lam η C : ℝ)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x : Fin n → X) (B : Finset (Fin n)) :
    Measurable (regularizedBatchUpdate lam η C gradLoss x B) := by
  unfold regularizedBatchUpdate
  exact (measurable_id.const_smul (1 - lam)).sub
    ((Finset.measurable_sum B fun i _ ↦ (measurable_clip C).comp (hgrad (x i))).const_smul
      (η / (B.card : ℝ)))

/-- If two datasets $x, x'$ agree on every index $i \in B$, then their regularized batch update
functions $\psi_B$ coincide (Appendix B, line 690). -/
theorem regularizedBatchUpdate_eq_of_forall_mem {d n : ℕ} {X : Type*} (lam η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    {x x' : Fin n → X} {B : Finset (Fin n)} (h : ∀ i ∈ B, x i = x' i) :
    regularizedBatchUpdate lam η C gradLoss x B =
      regularizedBatchUpdate lam η C gradLoss x' B := by
  ext w : 1
  simp only [regularizedBatchUpdate_def]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Norm bound on the regularized batch update (Appendix B, lines 631 and 675):
for $\lambda \in [0, 1]$, $\eta \ge 0$, $C \ge 0$, and $\|w\| \le r$,
$$\|\psi_B(w)\| \le (1 - \lambda) r + \eta C.$$ -/
theorem norm_regularizedBatchUpdate_le {d n : ℕ} {X : Type*}
    {lam η C r : ℝ} (hlam1 : lam ≤ 1) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (B : Finset (Fin n)) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ r) :
    ‖regularizedBatchUpdate lam η C gradLoss x B w‖ ≤ (1 - lam) * r + η * C := by
  have h_eq : regularizedBatchUpdate lam η C gradLoss x B w =
      (1 - lam) • w + (projectedBatchUpdate η C gradLoss x B w - w) := by
    simp [regularizedBatchUpdate_def, projectedBatchUpdate_def, sub_eq_add_neg]
  rw [h_eq]
  calc
    ‖(1 - lam) • w + (projectedBatchUpdate η C gradLoss x B w - w)‖ ≤
        ‖(1 - lam) • w‖ + ‖projectedBatchUpdate η C gradLoss x B w - w‖ :=
      norm_add_le _ _
    _ ≤ (1 - lam) * r + η * C := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1)]
      exact add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hlam1))
        (norm_projectedBatchUpdate_sub_self_le hη hC gradLoss x B w)

/-- Coupling ball radius sequence for regularized DP-SGD (Section III.C, Eq. (20),
`\label{eq:RegularizedRadious}`):
$$r_t = (\eta C + \kappa \sigma) \frac{1 - (1 - \lambda)^t}{\lambda}.$$ -/
def regularizedRadius (lam η C κ σ : ℝ) (t : ℕ) : ℝ :=
  (η * C + κ * σ) * ((1 - (1 - lam) ^ t) / lam)

/-- Defining formula for `regularizedRadius`. -/
theorem regularizedRadius_def (lam η C κ σ : ℝ) (t : ℕ) :
    regularizedRadius lam η C κ σ t =
      (η * C + κ * σ) * ((1 - (1 - lam) ^ t) / lam) :=
  rfl

/-- At $t = 0$, $r_0 = 0$. -/
@[simp, grind =]
theorem regularizedRadius_zero (lam η C κ σ : ℝ) :
    regularizedRadius lam η C κ σ 0 = 0 := by
  simp [regularizedRadius]

/-- For $\lambda \in (0, 1]$ and $\eta, C, \kappa, \sigma \ge 0$, $r_t \ge 0$ for all
$t \in \mathbb{N}$. -/
theorem regularizedRadius_nonneg {lam η C κ σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (t : ℕ) :
    0 ≤ regularizedRadius lam η C κ σ t := by
  rw [regularizedRadius_def]
  have hpow : (1 - lam) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hlam1) (by linarith)
  exact mul_nonneg (add_nonneg (mul_nonneg hη hC) (mul_nonneg hκ hσ))
    (div_nonneg (sub_nonneg.mpr hpow) hlam0.le)

/-- Radius recurrence $(1 - \lambda) r_t + \eta C + \sigma \kappa = r_{t+1}$ for $\lambda \neq 0$
(Appendix B, line 635). -/
theorem regularizedRadius_succ {lam η C κ σ : ℝ} (hlam : lam ≠ 0) (t : ℕ) :
    (1 - lam) * regularizedRadius lam η C κ σ t + η * C + σ * κ =
      regularizedRadius lam η C κ σ (t + 1) := by
  rw [regularizedRadius_def, regularizedRadius_def, pow_succ]
  field_simp [hlam]
  ring

/-- Shifted radius recurrence $(1 - \lambda) r_t + \eta C = r_{t+1} - \sigma \kappa$ for
$\lambda \neq 0$ (Appendix B, line 675). -/
theorem regularizedRadius_sub_mul {lam η C κ σ : ℝ} (hlam : lam ≠ 0) (t : ℕ) :
    (1 - lam) * regularizedRadius lam η C κ σ t + η * C =
      regularizedRadius lam η C κ σ (t + 1) - σ * κ := by
  linarith [regularizedRadius_succ (η := η) (C := C) (κ := κ) (σ := σ) hlam t]

end Papers.arxiv_2305_09903

end
