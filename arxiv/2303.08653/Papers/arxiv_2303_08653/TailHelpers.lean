module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiafeng Chen,
   "On the robustness of posterior means", arXiv:2303.08653 (v2),
   https://arxiv.org/abs/2303.08653v2. Original paper copyright (c) 2023 Jiafeng Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.StudentT.Moments

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.StudentT.Cdf

/-!
# Gaussian Tail Bounds, Polynomial Prior Tails, and Layer-Cake Integral Estimates

This module develops the analytical and measure-theoretic tail machinery used to bound posterior
second moments uniformly across observation noise scales:

1. Complementary standard Gaussian cumulative distribution upper bounds (`gaussianQ` and
   `1 - cdf (gaussianReal 0 1)`) and scaled two-sided Gaussian tail bounds for
   `gaussianReal μ (σ ^ 2).toNNReal`.
2. The two-sided polynomial tail condition `HasTwoSidedPowerTail`, its open and closed half-line
   measure characterizations, reflection invariance under `Neg.neg`, and the Markov moment-to-tail
   implication from finite absolute $k$-th moments.
3. Second-moment and first-moment layer-cake identities, Gaussian upper-tail quadratic integrals,
   left-tail tilted Gaussian density integrals, symmetric hyperbolic-cosine Gaussian integral
   bounds on `[-u, u]`, and convergent power-tail integrals above the cutoff `tailCutoff`.
4. Verification of `HasTwoSidedPowerTail` on the heavy-tailed Student-$t$ law
   `TauCeti.Probability.studentTMeasure 4` (which has zero exponential moments and infinite fourth
   moment).

## Main declarations

- `one_sub_cdf_gaussianReal_zero_one_le_half_exp`,
  `measureReal_Ioi_gaussianReal_sq_eq_gaussianQ`,
  `measureReal_Iio_neg_gaussianReal_sq_eq_gaussianQ`,
  `measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ_sub`,
  `measureReal_abs_gt_gaussianReal_le_exp_sub`,
  `measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ`,
  `measureReal_abs_gt_gaussianReal_le_exp`: standard and scaled Gaussian tail identities and
  exponential upper bounds.
- `HasTwoSidedPowerTail`, `hasTwoSidedPowerTail_def`, `hasTwoSidedPowerTail_iff`,
  `HasTwoSidedPowerTail.measureReal_Ioi_le`, `HasTwoSidedPowerTail.measureReal_Iic_neg_le`,
  `HasTwoSidedPowerTail.measureReal_Iio_neg_le`, `HasTwoSidedPowerTail.measureReal_Ici_le`,
  `HasTwoSidedPowerTail.map_neg`, `hasTwoSidedPowerTail_of_integral_abs_rpow_le`,
  `hasTwoSidedPowerTail_of_integral_abs_rpow_lt`: polynomial prior-tail API, reflection invariance,
  and Markov moment-to-tail bridge.
- `integral_sq_eq_integral_Ioi_measureReal`, `integral_sq_eq_two_mul_integral_Ioi_abs`,
  `integral_sq_eq_two_mul_add_upper_lower`, `integral_Ioi_mul_measureReal_Iio_neg_eq_map_neg`,
  `integral_Ioi_one_sub_cdf_eq_integral_max`, `integral_Ioi_one_sub_cdf_le_integral_abs`,
  `integral_Ioi_one_sub_cdf_le_sqrt_integral_sq`: layer-cake tail identities and first-moment
  survival bounds.
- `integral_Ioi_mul_measureReal_Ioi_half_gaussianReal_le`,
  `integral_Iic_half_exp_mul_gaussianPDFReal_le`,
  `integral_Iic_half_exp_mul_gaussianPDFReal_le_sq_div`,
  `integral_Icc_exp_mul_gaussianPDFReal_le_inv_sqrt_mul_exp`,
  `integral_Icc_exp_mul_gaussianPDFReal_le_exp`, `tailCutoff`,
  `integral_Ioi_tailCutoff_mul_exp_neg_sq_le`,
  `integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le_div`: Gaussian and power-tail integral bounds
  for the small-signal and large-signal regimes.
- `hasTwoSidedPowerTail_studentTMeasure_four`, `hasTwoSidedPowerTail_studentTMeasure_four_three`,
  `not_integrable_pow_four_studentTMeasure_four`: heavy-tailed Student-$t$ benchmarks with
  polynomial tails and divergent fourth and exponential moments.

## Source correspondence

- `\label{lemma:millsratio}`: `one_sub_cdf_gaussianReal_zero_one_le_half_exp`,
  `ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`,
  `measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ`,
  `measureReal_abs_gt_gaussianReal_le_exp`.
- `\label{eq:g1_cond}`: `HasTwoSidedPowerTail`, `hasTwoSidedPowerTail_def`,
  `hasTwoSidedPowerTail_iff`, `HasTwoSidedPowerTail.map_neg`,
  `hasTwoSidedPowerTail_of_integral_abs_rpow_le`,
  `hasTwoSidedPowerTail_of_integral_abs_rpow_lt`, `hasTwoSidedPowerTail_studentTMeasure_four`.
- `\label{thm:main}`:
  `integral_sq_eq_integral_Ioi_measureReal`, `integral_sq_eq_two_mul_integral_Ioi_abs`,
  `integral_sq_eq_two_mul_add_upper_lower`, `integral_Ioi_one_sub_cdf_eq_integral_max`,
  `integral_Ioi_one_sub_cdf_le_integral_abs`,
  `integral_Ioi_mul_measureReal_Ioi_half_gaussianReal_le`,
  `integral_Iic_half_exp_mul_gaussianPDFReal_le`,
  `integral_Iic_half_exp_mul_gaussianPDFReal_le_sq_div`,
  `integral_Icc_exp_mul_gaussianPDFReal_le_exp`, `tailCutoff`,
  `integral_Ioi_tailCutoff_mul_exp_neg_sq_le`,
  `integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08653

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal ENNReal

/-! ### Standard and scaled Gaussian tail bounds -/

/-- Upper bound on the standard Gaussian complementary cumulative distribution function on
$[0, \infty)$: for every $x \ge 0$, $1 - \Phi(x) \le \frac{1}{2}\,e^{-x^2 / 2}$. -/
theorem one_sub_cdf_gaussianReal_zero_one_le_half_exp {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (gaussianReal 0 1) x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [← gaussianQ_eq_one_sub_cdf]
  exact gaussianQ_le_half_mul_exp_neg_sq_div_two hx

private lemma toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'

private lemma sqrt_coe_toNNReal_sq {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.sqrt (((σ ^ 2).toNNReal : ℝ)) = σ := by
  rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_sq hσ]

/-- For $X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$, the upper tail probability
$\mathbb{P}(X > u)$ equals $Q((u - \mu) / \sigma)$. -/
theorem measureReal_Ioi_gaussianReal_sq_eq_gaussianQ (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi u) = gaussianQ ((u - μ) / σ) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ (toNNReal_sq_ne_zero hσ) u,
    sqrt_coe_toNNReal_sq hσ.le, gaussianQ_eq_cdf_neg]
  congr 1
  ring

/-- For $X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$, the strict lower tail probability
$\mathbb{P}(X < -u)$ equals $Q((u + \mu) / \sigma)$. -/
theorem measureReal_Iio_neg_gaussianReal_sq_eq_gaussianQ (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Iio (-u)) = gaussianQ ((u + μ) / σ) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := toNNReal_sq_ne_zero hσ
  have : NullSingletonClass (gaussianReal μ (σ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv (-u),
    sqrt_coe_toNNReal_sq hσ.le, gaussianQ_eq_cdf_neg,
    show -((u + μ) / σ) = (-u - μ) / σ by ring]

/-- Two-sided tail bound for $X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$:
$\mathbb{P}(|X| > u) \le 2\,Q((u - |\mu|) / \sigma)$ for every $u \in \mathbb{R}$. -/
theorem measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ_sub
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real {x : ℝ | u < |x|} ≤
      2 * gaussianQ ((u - |μ|) / σ) := by
  have hset : {x : ℝ | u < |x|} = Set.Ioi u ∪ Set.Iio (-u) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hupper : gaussianQ ((u - μ) / σ) ≤ gaussianQ ((u - |μ|) / σ) :=
    antitone_gaussianQ <| (div_le_div_iff_of_pos_right hσ).mpr (by linarith [le_abs_self μ])
  have hlower : gaussianQ ((u + μ) / σ) ≤ gaussianQ ((u - |μ|) / σ) :=
    antitone_gaussianQ <| (div_le_div_iff_of_pos_right hσ).mpr (by linarith [neg_le_abs μ])
  calc
    (gaussianReal μ (σ ^ 2).toNNReal).real {x : ℝ | u < |x|}
        ≤ (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi u) +
            (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Iio (-u)) := by
          rw [hset]
          exact measureReal_union_le _ _
    _ = gaussianQ ((u - μ) / σ) + gaussianQ ((u + μ) / σ) := by
          rw [measureReal_Ioi_gaussianReal_sq_eq_gaussianQ μ hσ u,
            measureReal_Iio_neg_gaussianReal_sq_eq_gaussianQ μ hσ u]
    _ ≤ 2 * gaussianQ ((u - |μ|) / σ) := by linarith

/-- Two-sided Chernoff tail bound for $X \sim \mathcal{N}(\mu, \sigma^2)$ when $\sigma > 0$ and
$(u - |\mu|) / \sigma \ge 0$:
$\mathbb{P}(|X| > u) \le \exp(-((u - |\mu|) / \sigma)^2 / 2)$. -/
theorem measureReal_abs_gt_gaussianReal_le_exp_sub
    {μ σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ (u - |μ|) / σ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real {x : ℝ | u < |x|} ≤
      Real.exp (-((u - |μ|) / σ) ^ 2 / 2) := by
  have h1 := measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ_sub μ hσ u
  have h2 := gaussianQ_le_half_mul_exp_neg_sq_div_two hu
  linarith

/-- Scaled two-sided Gaussian tail bound in the small-signal regime $|\mu| \le \sigma$ and
$2\sigma \le u$: $\mathbb{P}(|X| > u) \le 2\,Q(u / (2\sigma))$. -/
theorem measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ
    {μ σ u : ℝ} (hσ : 0 < σ) (hμ : |μ| ≤ σ) (hu : 2 * σ ≤ u) :
    (gaussianReal μ (σ ^ 2).toNNReal).real {x : ℝ | u < |x|} ≤
      2 * gaussianQ (u / (2 * σ)) := by
  have harg : u / (2 * σ) ≤ (u - |μ|) / σ := by
    rw [show u / (2 * σ) = (u / 2) / σ by ring]
    exact (div_le_div_iff_of_pos_right hσ).mpr (by linarith)
  exact (measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ_sub μ hσ u).trans
    (mul_le_mul_of_nonneg_left (antitone_gaussianQ harg) zero_le_two)

/-- Scaled two-sided Gaussian exponential tail bound in the small-signal regime $|\mu| \le \sigma$
and $2\sigma \le u$: $\mathbb{P}(|X| > u) \le \exp(-(u / (2\sigma))^2 / 2)$. -/
theorem measureReal_abs_gt_gaussianReal_le_exp
    {μ σ u : ℝ} (hσ : 0 < σ) (hμ : |μ| ≤ σ) (hu : 2 * σ ≤ u) :
    (gaussianReal μ (σ ^ 2).toNNReal).real {x : ℝ | u < |x|} ≤
      Real.exp (-(u / (2 * σ)) ^ 2 / 2) := by
  have h1 := measureReal_abs_gt_gaussianReal_le_two_mul_gaussianQ hσ hμ hu
  have hpos : 0 ≤ u / (2 * σ) := div_nonneg (by linarith) (by positivity)
  have h2 := gaussianQ_le_half_mul_exp_neg_sq_div_two hpos
  linarith

/-! ### Two-sided polynomial tail condition -/

/-- Two-sided polynomial tail condition for a real measure `G` with constant `C` and exponent `k`:
for every $s > 0$, $\max(1 - F_G(s), F_G(-s)) \le C s^{-k}$, where $F_G$ denotes
`ProbabilityTheory.cdf G`. -/
def HasTwoSidedPowerTail (G : Measure ℝ) (C k : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → max (1 - cdf G s) (cdf G (-s)) ≤ C * s ^ (-k)

/-- Defining formula for `HasTwoSidedPowerTail`. -/
theorem hasTwoSidedPowerTail_def (G : Measure ℝ) (C k : ℝ) :
    HasTwoSidedPowerTail G C k =
      ∀ s : ℝ, 0 < s → max (1 - cdf G s) (cdf G (-s)) ≤ C * s ^ (-k) := by
  rfl

@[simp, grind =]
lemma hasTwoSidedPowerTail_iff {G : Measure ℝ} {C k : ℝ} :
    HasTwoSidedPowerTail G C k ↔
      ∀ s : ℝ, 0 < s → max (1 - cdf G s) (cdf G (-s)) ≤ C * s ^ (-k) := by
  rfl

/-- Any constant `C` witnessing `HasTwoSidedPowerTail G C k` is nonnegative. -/
theorem HasTwoSidedPowerTail.nonneg_const {G : Measure ℝ} {C k : ℝ}
    (h : HasTwoSidedPowerTail G C k) : 0 ≤ C := by
  have h1 := (le_max_right (1 - cdf G 1) (cdf G (-1))).trans (h 1 one_pos)
  rw [Real.one_rpow, mul_one] at h1
  exact (cdf_nonneg G (-1)).trans h1

/-- Upper survival bound $1 - F_G(s) \le C s^{-k}$ for $s > 0$ from `HasTwoSidedPowerTail`. -/
theorem HasTwoSidedPowerTail.one_sub_cdf_le {G : Measure ℝ} {C k : ℝ}
    (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    1 - cdf G s ≤ C * s ^ (-k) :=
  (le_max_left _ _).trans (h s hs)

/-- Lower cumulative bound $F_G(-s) \le C s^{-k}$ for $s > 0$ from `HasTwoSidedPowerTail`. -/
theorem HasTwoSidedPowerTail.cdf_neg_le {G : Measure ℝ} {C k : ℝ}
    (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    cdf G (-s) ≤ C * s ^ (-k) :=
  (le_max_right _ _).trans (h s hs)

/-- Upper open-ray mass bound $G((s, \infty)) \le C s^{-k}$ for $s > 0$ under a probability
measure satisfying `HasTwoSidedPowerTail G C k`. -/
theorem HasTwoSidedPowerTail.measureReal_Ioi_le {G : Measure ℝ} [IsProbabilityMeasure G]
    {C k : ℝ} (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    G.real (Set.Ioi s) ≤ C * s ^ (-k) := by
  rw [G.measureReal_Ioi_eq_one_sub_cdf]
  exact h.one_sub_cdf_le hs

/-- Lower closed-ray mass bound $G((-\infty, -s]) \le C s^{-k}$ for $s > 0$ under a probability
measure satisfying `HasTwoSidedPowerTail G C k`. -/
theorem HasTwoSidedPowerTail.measureReal_Iic_neg_le {G : Measure ℝ} [IsProbabilityMeasure G]
    {C k : ℝ} (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    G.real (Set.Iic (-s)) ≤ C * s ^ (-k) := by
  rw [← cdf_eq_real]
  exact h.cdf_neg_le hs

/-- Lower open-ray mass bound $G((-\infty, -s)) \le C s^{-k}$ for $s > 0$ under a probability
measure satisfying `HasTwoSidedPowerTail G C k`. -/
theorem HasTwoSidedPowerTail.measureReal_Iio_neg_le {G : Measure ℝ} [IsProbabilityMeasure G]
    {C k : ℝ} (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    G.real (Set.Iio (-s)) ≤ C * s ^ (-k) :=
  (measureReal_mono Set.Iio_subset_Iic_self).trans (h.measureReal_Iic_neg_le hs)

/-- Upper closed-ray mass bound $G([s, \infty)) \le C s^{-k}$ for $s > 0$ under a probability
measure satisfying `HasTwoSidedPowerTail G C k`, obtained by left-continuity of the power bound
along $(0, s) \to s$. -/
theorem HasTwoSidedPowerTail.measureReal_Ici_le {G : Measure ℝ} [IsProbabilityMeasure G]
    {C k : ℝ} (h : HasTwoSidedPowerTail G C k) {s : ℝ} (hs : 0 < s) :
    G.real (Set.Ici s) ≤ C * s ^ (-k) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ C * u ^ (-k)) s :=
    continuousAt_const.mul (Real.continuousAt_rpow_const s (-k) (Or.inl hs.ne'))
  have htend : Tendsto (fun u : ℝ ↦ C * u ^ (-k)) (𝓝[<] s) (𝓝 (C * s ^ (-k))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend <| Filter.eventually_of_mem (Ioo_mem_nhdsLT hs) fun u hu ↦ ?_
  have hsub : Set.Ici s ⊆ Set.Ioi u := fun x hx ↦ hu.2.trans_le hx
  exact (measureReal_mono hsub).trans (h.measureReal_Ioi_le hu.1)

/-- `HasTwoSidedPowerTail` is preserved under pushforward along negation on $\mathbb{R}$ for every
probability measure `G` (including measures with atoms). -/
theorem HasTwoSidedPowerTail.map_neg {G : Measure ℝ} [IsProbabilityMeasure G]
    {C k : ℝ} (h : HasTwoSidedPowerTail G C k) :
    HasTwoSidedPowerTail (G.map Neg.neg) C k := by
  intro s hs
  refine max_le ?_ ?_
  · rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply measurable_neg measurableSet_Ioi,
      show Neg.neg ⁻¹' Set.Ioi s = Set.Iio (-s) by ext x; simp]
    exact h.measureReal_Iio_neg_le hs
  · rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic (-s) = Set.Ici s by ext x; simp]
    exact h.measureReal_Ici_le hs

/-- **Markov moment-to-tail inequality**: if a probability measure `G` has finite $k$-th absolute
moment ($k > 0$) bounded by $m$, then `G` satisfies `HasTwoSidedPowerTail G m k`. -/
theorem hasTwoSidedPowerTail_of_integral_abs_rpow_le {G : Measure ℝ} [IsProbabilityMeasure G]
    {k m : ℝ} (hk : 0 < k) (hint : Integrable (fun θ : ℝ ↦ |θ| ^ k) G)
    (hm : ∫ θ, |θ| ^ k ∂G ≤ m) :
    HasTwoSidedPowerTail G m k := by
  intro s hs
  have hsk_pos : 0 < s ^ k := Real.rpow_pos_of_pos hs k
  have hmarkov : s ^ k * G.real {θ : ℝ | s ^ k ≤ |θ| ^ k} ≤ m :=
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all G fun θ ↦ Real.rpow_nonneg (abs_nonneg θ) k) hint (s ^ k)).trans hm
  have htail : G.real {θ : ℝ | s ^ k ≤ |θ| ^ k} ≤ m * s ^ (-k) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀' hsk_pos]
    exact hmarkov
  refine max_le ?_ ?_
  · rw [← G.measureReal_Ioi_eq_one_sub_cdf]
    have hsub : Set.Ioi s ⊆ {θ : ℝ | s ^ k ≤ |θ| ^ k} := fun θ hθ ↦ by
      rw [Set.mem_Ioi] at hθ
      rw [Set.mem_ofPred]
      exact Real.rpow_le_rpow hs.le (hθ.le.trans (le_abs_self θ)) hk.le
    exact (measureReal_mono hsub).trans htail
  · rw [cdf_eq_real]
    have hsub : Set.Iic (-s) ⊆ {θ : ℝ | s ^ k ≤ |θ| ^ k} := fun θ hθ ↦ by
      rw [Set.mem_Iic] at hθ
      rw [Set.mem_ofPred]
      have hs_abs : s ≤ |θ| := by linarith [neg_le_abs θ]
      exact Real.rpow_le_rpow hs.le hs_abs hk.le
    exact (measureReal_mono hsub).trans htail

/-- Strict-moment form of `hasTwoSidedPowerTail_of_integral_abs_rpow_le`: if
$\int |\theta|^k\,\mathrm{d}G < m$ with $k > 0$, then `HasTwoSidedPowerTail G m k`. -/
theorem hasTwoSidedPowerTail_of_integral_abs_rpow_lt {G : Measure ℝ} [IsProbabilityMeasure G]
    {k m : ℝ} (hk : 0 < k) (hint : Integrable (fun θ : ℝ ↦ |θ| ^ k) G)
    (hm : ∫ θ, |θ| ^ k ∂G < m) :
    HasTwoSidedPowerTail G m k :=
  hasTwoSidedPowerTail_of_integral_abs_rpow_le hk hint hm.le

/-! ### Layer-cake identities for first and second moments -/

private lemma integrableOn_Ioi_measureReal_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun t : ℝ ↦ μ.real {a : α | t < f a}) (Set.Ioi (0 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ μ.real {a : α | t < f a})
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ h ↦ lt_of_le_of_lt hst h).ennreal_toReal.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hlt : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a : α | t < f a} < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt μ hnn hf.aemeasurable]
    exact hf.lintegral_lt_top
  refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans_lt hlt
  have hfin : μ {a : α | t < f a} < ⊤ := hf.measure_gt_lt_top ht
  rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hfin.ne]

/-- If $\theta \mapsto \theta^2$ is integrable under `μ`, then the quadratic tail function
$t \mapsto \mu(\{\theta \mid \theta^2 > t\})$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_measureReal_sq_gt {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {θ : ℝ | t < θ ^ 2}) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_measureReal_lt hint (ae_of_all μ sq_nonneg)

/-- Quadratic layer-cake identity: for every real measure `μ` with integrable second moment,
$\int \theta^2\,\mathrm{d}\mu = \int_0^\infty \mu(\{\theta \mid \theta^2 > t\})\,\mathrm{d}t$. -/
theorem integral_sq_eq_integral_Ioi_measureReal {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    ∫ θ, θ ^ 2 ∂μ = ∫ t in Set.Ioi (0 : ℝ), μ.real {θ : ℝ | t < θ ^ 2} :=
  hint.integral_eq_integral_meas_lt (ae_of_all μ sq_nonneg)

private lemma sq_gt_eq_abs_gt_of_pos {s : ℝ} (hs : 0 < s) :
    {θ : ℝ | s ^ 2 < θ ^ 2} = {θ : ℝ | s < |θ|} := by
  ext θ
  simp [sq_lt_sq, abs_of_pos hs]

/-- If $\theta \mapsto \theta^2$ is integrable under `μ`, then
$s \mapsto s\,\mu(\{\theta \mid |\theta| > s\})$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_mul_measureReal_abs_gt {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    IntegrableOn (fun s : ℝ ↦ s * μ.real {θ : ℝ | s < |θ|}) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t ↦ μ.real {θ : ℝ | t < θ ^ 2}
  have hg : IntegrableOn (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) • g (s ^ (2 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_rpow_iff' g two_ne_zero).mpr (integrableOn_Ioi_measureReal_sq_gt hint)
  refine hg.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  dsimp only [g]
  rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_two, smul_eq_mul,
    sq_gt_eq_abs_gt_of_pos hs]

/-- Polarized layer-cake identity for the second moment via the substitution $t = s^2$:
$\int \theta^2\,\mathrm{d}\mu =
2 \int_0^\infty s\,\mu(\{\theta \mid |\theta| > s\})\,\mathrm{d}s$. -/
theorem integral_sq_eq_two_mul_integral_Ioi_abs {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    ∫ θ, θ ^ 2 ∂μ = 2 * ∫ s in Set.Ioi (0 : ℝ), s * μ.real {θ : ℝ | s < |θ|} := by
  let g : ℝ → ℝ := fun t ↦ μ.real {θ : ℝ | t < θ ^ 2}
  rw [integral_sq_eq_integral_Ioi_measureReal hint,
    ← integral_comp_rpow_Ioi_of_pos (g := g) two_pos, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  dsimp only [g]
  rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_two, smul_eq_mul,
    sq_gt_eq_abs_gt_of_pos hs, mul_assoc]

/-- If $\theta \mapsto \theta^2$ is integrable under `μ`, then the upper-tail moment integrand
$s \mapsto s\,\mu((s, \infty))$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_mul_measureReal_Ioi {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    IntegrableOn (fun s : ℝ ↦ s * μ.real (Set.Ioi s)) (Set.Ioi (0 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ s * μ.real (Set.Ioi s))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_id.mul
      ((Antitone.measurable fun _ _ hst ↦ measure_mono (Set.Ioi_subset_Ioi hst)).ennreal_toReal))
      |>.aestronglyMeasurable
  refine (integrableOn_Ioi_mul_measureReal_abs_gt hint).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg hs.le measureReal_nonneg)]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) hs.le
  · exact fun θ (hθ : s < θ) ↦ hθ.trans_le (le_abs_self θ)
  · rw [← sq_gt_eq_abs_gt_of_pos hs]
    exact (hint.measure_gt_lt_top (sq_pos_of_pos hs)).ne

/-- If $\theta \mapsto \theta^2$ is integrable under `μ`, then the lower-tail moment integrand
$s \mapsto s\,\mu((-\infty, -s))$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_mul_measureReal_Iio_neg {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    IntegrableOn (fun s : ℝ ↦ s * μ.real (Set.Iio (-s))) (Set.Ioi (0 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ s * μ.real (Set.Iio (-s)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_id.mul
      ((Antitone.measurable fun _ _ hst ↦
        measure_mono (Set.Iio_subset_Iio (neg_le_neg hst))).ennreal_toReal))
      |>.aestronglyMeasurable
  refine (integrableOn_Ioi_mul_measureReal_abs_gt hint).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg hs.le measureReal_nonneg)]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) hs.le
  · exact fun θ (hθ : θ < -s) ↦ (lt_neg.mp hθ).trans_le (neg_le_abs θ)
  · rw [← sq_gt_eq_abs_gt_of_pos hs]
    exact (hint.measure_gt_lt_top (sq_pos_of_pos hs)).ne

/-- Decomposition of the second moment into upper and lower tail integrals:
$\int \theta^2\,\mathrm{d}\mu = 2\bigl(\int_0^\infty s\,\mu((s, \infty))\,\mathrm{d}s +
\int_0^\infty s\,\mu((-\infty, -s))\,\mathrm{d}s\bigr)$. -/
theorem integral_sq_eq_two_mul_add_upper_lower {μ : Measure ℝ}
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    ∫ θ, θ ^ 2 ∂μ =
      2 * ((∫ s in Set.Ioi (0 : ℝ), s * μ.real (Set.Ioi s)) +
        ∫ s in Set.Ioi (0 : ℝ), s * μ.real (Set.Iio (-s))) := by
  rw [integral_sq_eq_two_mul_integral_Ioi_abs hint,
    ← integral_add (integrableOn_Ioi_mul_measureReal_Ioi hint)
      (integrableOn_Ioi_mul_measureReal_Iio_neg hint)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hfin : μ {θ : ℝ | s < |θ|} ≠ ⊤ := by
    rw [← sq_gt_eq_abs_gt_of_pos hs]
    exact (hint.measure_gt_lt_top (sq_pos_of_pos hs)).ne
  have hset : {θ : ℝ | s < |θ|} = Set.Ioi s ∪ Set.Iio (-s) := by
    ext θ
    simp only [Set.mem_ofPred, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi s) (Set.Iio (-s)) :=
    Set.disjoint_left.mpr fun θ (h1 : s < θ) (h2 : θ < -s) ↦ by linarith
  have h1 : μ (Set.Ioi s) ≠ ⊤ :=
    measure_ne_top_of_subset (by rw [hset]; exact Set.subset_union_left) hfin
  have h2 : μ (Set.Iio (-s)) ≠ ⊤ :=
    measure_ne_top_of_subset (by rw [hset]; exact Set.subset_union_right) hfin
  rw [hset, measureReal_union hdisj measurableSet_Iio h1 h2, mul_add]

/-- The lower-tail quadratic integral of `μ` equals the upper-tail quadratic integral of the
reflected measure `μ.map Neg.neg`. -/
theorem integral_Ioi_mul_measureReal_Iio_neg_eq_map_neg (μ : Measure ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), s * μ.real (Set.Iio (-s)) =
      ∫ s in Set.Ioi (0 : ℝ), s * (μ.map Neg.neg).real (Set.Ioi s) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi,
    show Neg.neg ⁻¹' Set.Ioi s = Set.Iio (-s) by ext θ; simp]

/-- For any real probability measure `μ` with integrable first moment, the survival function
$s \mapsto 1 - F_\mu(s)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IntegrableOn (fun s : ℝ ↦ 1 - cdf μ s) (Set.Ioi (0 : ℝ)) := by
  have hmax : Integrable (fun θ : ℝ ↦ max θ 0) μ := hint.sup (integrable_zero ℝ ℝ μ)
  refine (integrableOn_Ioi_measureReal_lt hmax
    (ae_of_all μ fun θ ↦ le_max_right θ 0)).congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  dsimp only
  have hset : {θ : ℝ | s < max θ 0} = Set.Ioi s := by
    ext θ
    simp [lt_max_iff, hs.not_gt]
  rw [hset, μ.measureReal_Ioi_eq_one_sub_cdf]

/-- First-moment layer-cake identity for the positive part: for a probability measure `μ` with
integrable first moment,
$\int_0^\infty (1 - F_\mu(s))\,\mathrm{d}s = \int \max(\theta, 0)\,\mathrm{d}\mu$. -/
theorem integral_Ioi_one_sub_cdf_eq_integral_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    ∫ s in Set.Ioi (0 : ℝ), (1 - cdf μ s) = ∫ θ, max θ 0 ∂μ := by
  have hmax : Integrable (fun θ : ℝ ↦ max θ 0) μ := hint.sup (integrable_zero ℝ ℝ μ)
  rw [hmax.integral_eq_integral_meas_lt (ae_of_all μ fun θ ↦ le_max_right θ 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hset : {θ : ℝ | s < max θ 0} = Set.Ioi s := by
    ext θ
    simp [lt_max_iff, hs.not_gt]
  rw [hset, μ.measureReal_Ioi_eq_one_sub_cdf]

/-- Upper-tail survival integral bounded by the first absolute moment:
$\int_0^\infty (1 - F_\mu(s))\,\mathrm{d}s \le \int |\theta|\,\mathrm{d}\mu$. -/
theorem integral_Ioi_one_sub_cdf_le_integral_abs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    ∫ s in Set.Ioi (0 : ℝ), (1 - cdf μ s) ≤ ∫ θ, |θ| ∂μ := by
  rw [integral_Ioi_one_sub_cdf_eq_integral_max hint]
  exact integral_mono (hint.sup (integrable_zero ℝ ℝ μ)) hint.norm
    fun θ ↦ max_le (le_abs_self θ) (abs_nonneg θ)

/-- Cauchy–Schwarz / Jensen bound
$\int |\theta|\,\mathrm{d}\mu \le \sqrt{\int \theta^2\,\mathrm{d}\mu}$ for any probability
measure `μ` with integrable second moment. -/
theorem integral_abs_le_sqrt_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    ∫ θ, |θ| ∂μ ≤ Real.sqrt (∫ θ, θ ^ 2 ∂μ) := by
  have hmem : MemLp (fun θ : ℝ ↦ |θ|) 2 μ :=
    (memLp_two_iff_integrable_sq continuous_abs.measurable.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hint)
  have hvar : 0 ≤ variance (fun θ : ℝ ↦ |θ|) μ := variance_nonneg _ μ
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Combined survival-to-second-moment bound: for any probability measure `μ` with integrable
second moment,
$\int_0^\infty (1 - F_\mu(s))\,\mathrm{d}s \le \sqrt{\int \theta^2\,\mathrm{d}\mu}$. -/
theorem integral_Ioi_one_sub_cdf_le_sqrt_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) :
    ∫ s in Set.Ioi (0 : ℝ), (1 - cdf μ s) ≤ Real.sqrt (∫ θ, θ ^ 2 ∂μ) := by
  have hid : Integrable id μ :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint).integrable
      one_le_two
  exact (integral_Ioi_one_sub_cdf_le_integral_abs hid).trans (integral_abs_le_sqrt_integral_sq hint)

/-! ### Gaussian upper-tail quadratic integral and tilted Gaussian density integrals -/

/-- For every $\mu, \sigma \in \mathbb{R}$, the rescaled Gaussian upper-tail integrand
$s \mapsto s\,\mathbb{P}_{X \sim \mathcal{N}(\mu, \sigma^2)}(X > s / 2)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_mul_measureReal_Ioi_half_gaussianReal (μ σ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s * (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi (s / 2)))
      (Set.Ioi (0 : ℝ)) := by
  set ν : Measure ℝ := gaussianReal μ (σ ^ 2).toNNReal
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  let g : ℝ → ℝ := fun u ↦ u * ν.real (Set.Ioi u)
  have hg : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_Ioi_mul_measureReal_Ioi hsq
  have hhalf : IntegrableOn (fun s : ℝ ↦ g ((1 / 2 : ℝ) * s)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa using hg)
  refine IntegrableOn.congr_fun (hhalf.const_mul 2) (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only [g]
  ring_nf

/-- Rescaled Gaussian upper-tail quadratic integral bound: for every $\mu, \sigma \in \mathbb{R}$,
$\int_0^\infty s\,\mathbb{P}_{X \sim \mathcal{N}(\mu, \sigma^2)}(X > s / 2)\,\mathrm{d}s \le
2(\mu^2 + \sigma^2)$. -/
theorem integral_Ioi_mul_measureReal_Ioi_half_gaussianReal_le (μ σ : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), s * (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi (s / 2)) ≤
      2 * (μ ^ 2 + σ ^ 2) := by
  set ν : Measure ℝ := gaussianReal μ (σ ^ 2).toNNReal
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  let h : ℝ → ℝ := fun u ↦ u * ν.real {x : ℝ | u < |x|}
  have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) := integrableOn_Ioi_mul_measureReal_abs_gt hsq
  have hhalf_int : IntegrableOn (fun s : ℝ ↦ 2 * h ((1 / 2 : ℝ) * s)) (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_Ioi_comp_mul_left_iff h 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa using hh_int)).const_mul 2
  have hmono : ∫ s in Set.Ioi (0 : ℝ), s * ν.real (Set.Ioi (s / 2)) ≤
      ∫ s in Set.Ioi (0 : ℝ), 2 * h ((1 / 2 : ℝ) * s) := by
    refine setIntegral_mono_on (integrableOn_Ioi_mul_measureReal_Ioi_half_gaussianReal μ σ)
      hhalf_int measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [h]
    rw [show 2 * (1 / 2 * s * ν.real {x : ℝ | 1 / 2 * s < |x|}) =
      s * ν.real {x : ℝ | s / 2 < |x|} by ring_nf]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : s / 2 < x) ↦ hx.trans_le (le_abs_self x)) hs.le
  have heval : ∫ s in Set.Ioi (0 : ℝ), 2 * h ((1 / 2 : ℝ) * s) = 2 * (μ ^ 2 + σ ^ 2) := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi h 0 (by norm_num : (0 : ℝ) < 1 / 2),
      mul_zero, smul_eq_mul,
      show 2 * ((1 / 2 : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), h x) =
        2 * (2 * ∫ x in Set.Ioi (0 : ℝ), h x) by norm_num,
      ← integral_sq_eq_two_mul_integral_Ioi_abs hsq,
      TauCeti.Probability.integral_sq_gaussianReal μ (σ ^ 2).toNNReal,
      Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
    ring
  exact hmono.trans_eq heval

private lemma integrableOn_Iic_exp_mul_sub {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (c * (x - a))) (Set.Iic a) := by
  have hpres : MeasurePreserving (fun x : ℝ ↦ -x) volume volume := Measure.measurePreserving_neg _
  have hIci : IntegrableOn (fun y : ℝ ↦ Real.exp (c * (-y - a))) (Set.Ici (-a)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun
      ((exp_neg_integrableOn_Ioi (-a) hc).const_mul (Real.exp (-c * a)))
      (fun y _ ↦ ?_) measurableSet_Ioi
    rw [← Real.exp_add]
    ring_nf
  have hpre := (hpres.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hIci
  have hset : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-a) = Set.Iic a := by
    ext x
    simp
  rw [hset] at hpre
  refine IntegrableOn.congr_fun hpre (fun x _ ↦ ?_) measurableSet_Iic
  dsimp only [Function.comp_apply]
  ring_nf

private lemma integral_Iic_exp_mul_sub {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x in Set.Iic a, Real.exp (c * (x - a)) = c⁻¹ := by
  have hderiv : ∀ x ∈ Set.Iic a,
      HasDerivAt (fun t : ℝ ↦ c⁻¹ * Real.exp (c * (t - a))) (Real.exp (c * (x - a))) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ c * (t - a)) c x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul c
    exact (hd.exp.const_mul c⁻¹).congr_deriv (by field_simp [hc.ne'])
  have htend : Tendsto (fun t : ℝ ↦ c⁻¹ * Real.exp (c * (t - a))) atBot (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ c * (t - a)) atBot atBot :=
      Tendsto.const_mul_atBot hc (tendsto_atBot_add_const_right _ (-a) tendsto_id)
    have hcomp := ((Real.tendsto_exp_atBot.comp hlin).const_mul c⁻¹).congr fun _ ↦ rfl
    rwa [mul_zero] at hcomp
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Iic_exp_mul_sub hc a) htend]
  simp

private lemma gaussianPDFReal_sq_le_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ (σ ^ 2).toNNReal x ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    sqrt_coe_toNNReal_sq hσ.le, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(((x - μ) / σ) ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((x - μ) / σ) ^ 2 / 2)) / σ
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 / σ := by gcongr
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by rw [mul_one, div_eq_mul_inv, mul_inv]

/-- Integrability over $(-\infty, s / 2]$ of the tilted Gaussian integrand
$x \mapsto \exp(x^2 / (2\sigma^2))\,\exp(-(x - s)^2 / (2\sigma^2))\,
f_{\mathcal{N}(\mu, \sigma^2)}(x)$ for $s > 0$ and $\sigma > 0$. -/
theorem integrableOn_Iic_half_exp_mul_gaussianPDFReal {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (μ : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          gaussianPDFReal μ (σ ^ 2).toNNReal x)
      (Set.Iic (s / 2)) := by
  have hc : 0 < s / σ ^ 2 := by positivity
  have hmaj : IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp ((s / σ ^ 2) * (x - s / 2)))
      (Set.Iic (s / 2)) :=
    (integrableOn_Iic_exp_mul_sub hc (s / 2)).const_mul _
  have hm : Measurable
      (fun x : ℝ ↦
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          gaussianPDFReal μ (σ ^ 2).toNNReal x) := by
    fun_prop
  refine hmaj.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
  have hnn : 0 ≤ Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
      gaussianPDFReal μ (σ ^ 2).toNNReal x :=
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ x)
  rw [Real.norm_of_nonneg hnn, ← Real.exp_add,
    show x ^ 2 / (2 * σ ^ 2) + -(x - s) ^ 2 / (2 * σ ^ 2) = (s / σ ^ 2) * (x - s / 2) by
      field_simp [hσ.ne']; ring,
    mul_comm (Real.exp _) (gaussianPDFReal _ _ x)]
  exact mul_le_mul_of_nonneg_right (gaussianPDFReal_sq_le_inv μ hσ x) (Real.exp_nonneg _)

/-- Left-tail tilted Gaussian integral bound: for $s > 0$, $\sigma > 0$, and $\mu \in \mathbb{R}$,
$\int_{-\infty}^{s/2} e^{x^2 / (2\sigma^2)}\,e^{-(x - s)^2 / (2\sigma^2)}\,
f_{\mathcal{N}(\mu, \sigma^2)}(x)\,\mathrm{d}x \le (2\pi)^{-1/2} \sigma / s$. -/
theorem integral_Iic_half_exp_mul_gaussianPDFReal_le {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (μ : ℝ) :
    ∫ x in Set.Iic (s / 2),
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * σ / s := by
  have hc : 0 < s / σ ^ 2 := by positivity
  have hmaj_int : IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp ((s / σ ^ 2) * (x - s / 2)))
      (Set.Iic (s / 2)) :=
    (integrableOn_Iic_exp_mul_sub hc (s / 2)).const_mul _
  calc
    ∫ x in Set.Iic (s / 2),
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          gaussianPDFReal μ (σ ^ 2).toNNReal x
        ≤ ∫ x in Set.Iic (s / 2),
            (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp ((s / σ ^ 2) * (x - s / 2)) := by
          refine setIntegral_mono_on (integrableOn_Iic_half_exp_mul_gaussianPDFReal hs hσ μ)
            hmaj_int measurableSet_Iic fun x _ ↦ ?_
          rw [← Real.exp_add,
            show x ^ 2 / (2 * σ ^ 2) + -(x - s) ^ 2 / (2 * σ ^ 2) =
              (s / σ ^ 2) * (x - s / 2) by field_simp [hσ.ne']; ring,
            mul_comm (Real.exp _) (gaussianPDFReal _ _ x)]
          exact mul_le_mul_of_nonneg_right (gaussianPDFReal_sq_le_inv μ hσ x) (Real.exp_nonneg _)
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (s / σ ^ 2)⁻¹ := by
          rw [integral_const_mul, integral_Iic_exp_mul_sub hc (s / 2)]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * σ / s := by
          field_simp [hs.ne', hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  exact inv_le_one_of_one_le₀ h1

/-- Large-signal left-tail tilted Gaussian integral bound: when $s > 0$, $1 \le \sigma$, and
$\sigma \le |\mu|$, the integral over $(-\infty, s / 2]$ is at most $\mu^2 / s$. -/
theorem integral_Iic_half_exp_mul_gaussianPDFReal_le_sq_div {s σ μ : ℝ}
    (hs : 0 < s) (hσ1 : 1 ≤ σ) (hμ : σ ≤ |μ|) :
    ∫ x in Set.Iic (s / 2),
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
      μ ^ 2 / s := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  refine (integral_Iic_half_exp_mul_gaussianPDFReal_le hs hσ μ).trans ?_
  refine div_le_div_of_nonneg_right ?_ hs.le
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * σ ≤ σ := by
    nlinarith [inv_sqrt_two_pi_le_one]
  have h2 : σ ≤ σ ^ 2 := by nlinarith
  have h3 : σ ^ 2 ≤ μ ^ 2 := by
    rw [← sq_abs μ]
    nlinarith
  linarith

/-! ### Symmetric hyperbolic-cosine Gaussian integral bound -/

private lemma exp_add_exp_neg_eq_abs (r : ℝ) :
    Real.exp r + Real.exp (-r) = Real.exp |r| + Real.exp (-|r|) := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, neg_neg, add_comm]

private lemma exp_add_exp_neg_le_of_abs_le {p q : ℝ} (hpq : |p| ≤ |q|) :
    Real.exp p + Real.exp (-p) ≤ Real.exp q + Real.exp (-q) := by
  rw [exp_add_exp_neg_eq_abs p, exp_add_exp_neg_eq_abs q]
  set A : ℝ := |p|
  set B : ℝ := |q|
  have hA : 0 ≤ A := abs_nonneg p
  have hprod : 0 ≤ (Real.exp B - Real.exp A) * (1 - Real.exp (-(A + B))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hpq))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hident : (Real.exp B - Real.exp A) * (1 - Real.exp (-(A + B))) =
      (Real.exp B + Real.exp (-B)) - (Real.exp A + Real.exp (-A)) := by
    have h1 : Real.exp B * Real.exp (-(A + B)) = Real.exp (-A) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp A * Real.exp (-(A + B)) = Real.exp (-B) := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  linarith

/-- On every compact symmetric interval $[-u, u]$, the quadratically tilted Gaussian integrand
$x \mapsto \exp(x^2 / (2\sigma^2))\,f_{\mathcal{N}(\mu, \sigma^2)}(x)$ is integrable. -/
theorem integrableOn_Icc_exp_mul_gaussianPDFReal (μ σ u : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x)
      (Set.Icc (-u) u) := by
  have hcont : Continuous
      (fun x : ℝ ↦ Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / (2 * σ ^ 2))).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal μ (σ ^ 2).toNNReal (n := 0)).continuous
  exact hcont.integrableOn_Icc

/-- Sharp symmetric interval bound in the small-signal regime $|\mu| \le \sigma$: for $\sigma > 0$
and $u \ge 0$,
$\int_{-u}^{u} e^{x^2 / (2\sigma^2)}\,f_{\mathcal{N}(\mu, \sigma^2)}(x)\,\mathrm{d}x \le
(2\pi)^{-1/2}\,e^{u / \sigma}$. -/
theorem integral_Icc_exp_mul_gaussianPDFReal_le_inv_sqrt_mul_exp
    {μ σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hμ : |μ| ≤ σ) :
    ∫ x in Set.Icc (-u) u,
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (u / σ) := by
  set a : ℝ := μ / σ ^ 2
  have hpt : ∀ x : ℝ,
      Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (a * x) := by
    intro x
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      sqrt_coe_toNNReal_sq hσ.le, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp_eq : Real.exp (x ^ 2 / (2 * σ ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((x - μ) / σ) ^ 2 / 2)) / σ) =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) * Real.exp (a * x) := by
      have hsum : x ^ 2 / (2 * σ ^ 2) + -(((x - μ) / σ) ^ 2 / 2) =
          -μ ^ 2 / (2 * σ ^ 2) + a * x := by
        dsimp only [a]
        field_simp [hσ.ne']
        ring
      calc
        Real.exp (x ^ 2 / (2 * σ ^ 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((x - μ) / σ) ^ 2 / 2)) / σ)
            = ((Real.sqrt (2 * Real.pi))⁻¹ / σ) *
                (Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(((x - μ) / σ) ^ 2 / 2))) := by ring
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ / σ) *
                (Real.exp (-μ ^ 2 / (2 * σ ^ 2)) * Real.exp (a * x)) := by
              rw [← Real.exp_add, ← Real.exp_add, hsum]
        _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
                Real.exp (a * x) := by
              rw [div_eq_mul_inv, ← mul_inv]
              ring
    rw [hexp_eq]
    have hμ_exp : Real.exp (-μ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg μ)) (by positivity))
    calc
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) * Real.exp (a * x)
          ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * 1 * Real.exp (a * x) := by gcongr
      _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (a * x) := by rw [mul_one]
  have hstep1 : ∫ x in Set.Icc (-u) u,
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * ∫ x in (-u)..u, Real.exp (a * x) := by
    calc
      ∫ x in Set.Icc (-u) u,
          Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x
          ≤ ∫ x in Set.Icc (-u) u, (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (a * x) := by
            refine setIntegral_mono (integrableOn_Icc_exp_mul_gaussianPDFReal μ σ u)
              ((by fun_prop : Continuous fun x : ℝ ↦
                (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (a * x)).integrableOn_Icc) hpt
      _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * ∫ x in (-u)..u, Real.exp (a * x) := by
            rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith : -u ≤ u)]
  have hsym : ∫ x in (-u)..u, Real.exp (-(a * x)) = ∫ x in (-u)..u, Real.exp (a * x) := by
    have hcomp :=
      intervalIntegral.integral_comp_neg (fun y : ℝ ↦ Real.exp (a * y)) (a := -u) (b := u)
    simpa [mul_neg, neg_neg] using hcomp
  have hcosh_le : ∀ x : ℝ,
      Real.exp (a * x) + Real.exp (-(a * x)) ≤ Real.exp (x / σ) + Real.exp (-(x / σ)) := by
    intro x
    refine exp_add_exp_neg_le_of_abs_le ?_
    rw [abs_mul, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hσ), abs_of_pos hσ]
    have hdiv : |μ| / σ ^ 2 ≤ 1 / σ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hσ) hσ]
      nlinarith
    calc
      |μ| / σ ^ 2 * |x| ≤ 1 / σ * |x| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg x)
      _ = |x| / σ := by ring
  have hint_pos : ∫ x in (-u)..u, Real.exp (x / σ) =
      σ * Real.exp (u / σ) - σ * Real.exp (-u / σ) := by
    have hd : ∀ x ∈ Set.uIcc (-u) u,
        HasDerivAt (fun t : ℝ ↦ σ * Real.exp (t / σ)) (Real.exp (x / σ)) x := by
      intro x _
      exact (((hasDerivAt_id' x).div_const σ).exp.const_mul σ).congr_deriv
        (by field_simp [hσ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x / σ)).intervalIntegrable _ _), neg_div]
  have hint_neg : ∫ x in (-u)..u, Real.exp (-(x / σ)) =
      -σ * Real.exp (-(u / σ)) - -σ * Real.exp (u / σ) := by
    have hd : ∀ x ∈ Set.uIcc (-u) u,
        HasDerivAt (fun t : ℝ ↦ -σ * Real.exp (-(t / σ))) (Real.exp (-(x / σ))) x := by
      intro x _
      exact (((hasDerivAt_id' x).div_const σ).fun_neg.exp.const_mul (-σ)).congr_deriv
        (by field_simp [hσ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / σ))).intervalIntegrable _ _),
      neg_div, neg_neg]
  have hint_a : ∫ x in (-u)..u, Real.exp (a * x) ≤ σ * Real.exp (u / σ) := by
    have h2 : 2 * ∫ x in (-u)..u, Real.exp (a * x) =
        ∫ x in (-u)..u, (Real.exp (a * x) + Real.exp (-(a * x))) := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (a * x)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(a * x))).intervalIntegrable _ _),
        hsym, two_mul]
    have hmono : ∫ x in (-u)..u, (Real.exp (a * x) + Real.exp (-(a * x))) ≤
        ∫ x in (-u)..u, (Real.exp (x / σ) + Real.exp (-(x / σ))) :=
      intervalIntegral.integral_mono_on (by linarith : -u ≤ u)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x _ ↦ hcosh_le x
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x / σ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / σ))).intervalIntegrable _ _),
      hint_pos, hint_neg] at hmono
    have hexp_pos : 0 < Real.exp (-(u / σ)) := Real.exp_pos _
    rw [neg_div] at hint_pos hmono
    nlinarith
  calc
    ∫ x in Set.Icc (-u) u,
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x
        ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (σ * Real.exp (u / σ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hint_a (by positivity))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (u / σ) := by
          rw [mul_inv]
          field_simp [hσ.ne']

/-- Symmetric interval bound in the small-signal regime $|\mu| \le \sigma$: for $\sigma > 0$ and
$u \ge 0$,
$\int_{-u}^{u} e^{x^2 / (2\sigma^2)}\,f_{\mathcal{N}(\mu, \sigma^2)}(x)\,\mathrm{d}x \le
e^{u / \sigma}$. -/
theorem integral_Icc_exp_mul_gaussianPDFReal_le_exp
    {μ σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hμ : |μ| ≤ σ) :
    ∫ x in Set.Icc (-u) u,
        Real.exp (x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal μ (σ ^ 2).toNNReal x ≤
      Real.exp (u / σ) := by
  refine (integral_Icc_exp_mul_gaussianPDFReal_le_inv_sqrt_mul_exp hσ hu hμ).trans ?_
  nlinarith [inv_sqrt_two_pi_le_one, Real.exp_pos (u / σ)]

/-! ### Convergent power-tail integrals above the logarithmic cutoff -/

/-- Logarithmic tail cutoff $K(k) = \exp(\max(1, 100 / (k - 2)^2))$ separating the bounded
interval $(0, K(k)]$ from the integrable power-tail ray $(K(k), \infty)$. -/
def tailCutoff (k : ℝ) : ℝ :=
  Real.exp (max 1 (100 / (k - 2) ^ 2))

/-- Defining formula for `tailCutoff`. -/
theorem tailCutoff_def (k : ℝ) :
    tailCutoff k = Real.exp (max 1 (100 / (k - 2) ^ 2)) := by
  rfl

/-- `tailCutoff k` is strictly positive for every $k \in \mathbb{R}$. -/
theorem tailCutoff_pos (k : ℝ) : 0 < tailCutoff k :=
  Real.exp_pos _

/-- `tailCutoff k` is at least $e$, and in particular exceeds $1$. -/
theorem exp_one_le_tailCutoff (k : ℝ) : Real.exp 1 ≤ tailCutoff k :=
  Real.exp_le_exp.mpr (le_max_left _ _)

/-- `tailCutoff k` is strictly greater than $1$ for every $k \in \mathbb{R}$. -/
theorem one_lt_tailCutoff (k : ℝ) : 1 < tailCutoff k :=
  (Real.one_lt_exp_iff.mpr one_pos).trans_le (exp_one_le_tailCutoff k)

/-- Above `tailCutoff k`, the natural logarithm exceeds $1$. -/
theorem one_lt_log_of_tailCutoff_lt {k s : ℝ} (hs : tailCutoff k < s) : 1 < Real.log s := by
  have hs_pos : 0 < s := (tailCutoff_pos k).trans hs
  have hmax : max 1 (100 / (k - 2) ^ 2) < Real.log s :=
    (Real.lt_log_iff_exp_lt hs_pos).mpr hs
  exact (le_max_left 1 _).trans_lt hmax

/-- Above `tailCutoff k`, $2 < 5\sqrt{\log s}$ (so $u = 5\sigma\sqrt{\log s}$ satisfies
$2\sigma < u$ for every $\sigma > 0$). -/
theorem two_lt_five_mul_sqrt_log_of_tailCutoff_lt {k s : ℝ} (hs : tailCutoff k < s) :
    2 < 5 * Real.sqrt (Real.log s) := by
  have hlog : 1 < Real.log s := one_lt_log_of_tailCutoff_lt hs
  have hsqrt : 1 < Real.sqrt (Real.log s) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  linarith

/-- For $k > 2$ and $s > \mathrm{tailCutoff}(k)$, the sub-polynomial factor satisfies
$\exp(5\sqrt{\log s}) \le s^{(k - 2) / 2}$. -/
theorem exp_five_mul_sqrt_log_le_rpow_of_tailCutoff_lt {k s : ℝ}
    (hk : 2 < k) (hs : tailCutoff k < s) :
    Real.exp (5 * Real.sqrt (Real.log s)) ≤ s ^ ((k - 2) / 2) := by
  have hs_pos : 0 < s := (tailCutoff_pos k).trans hs
  have hk2 : 0 < k - 2 := sub_pos.mpr hk
  have hlog_gt : max 1 (100 / (k - 2) ^ 2) < Real.log s :=
    (Real.lt_log_iff_exp_lt hs_pos).mpr hs
  have hlog_pos : 0 < Real.log s := zero_lt_one.trans (one_lt_log_of_tailCutoff_lt hs)
  have hsq : (10 / (k - 2)) ^ 2 ≤ Real.log s := by
    rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact ((le_max_right 1 _).trans_lt hlog_gt).le
  have h10 : 10 / (k - 2) ≤ Real.sqrt (Real.log s) :=
    Real.le_sqrt_of_sq_le hsq
  have h5 : 5 ≤ (k - 2) / 2 * Real.sqrt (Real.log s) := by
    have hmul := mul_le_mul_of_nonneg_left h10 hk2.le
    rw [mul_div_cancel₀ _ hk2.ne'] at hmul
    linarith
  have hexp_arg : 5 * Real.sqrt (Real.log s) ≤ Real.log s * ((k - 2) / 2) := by
    have hsqrt_pos : 0 ≤ Real.sqrt (Real.log s) := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_right h5 hsqrt_pos
    calc
      5 * Real.sqrt (Real.log s)
          ≤ (k - 2) / 2 * (Real.sqrt (Real.log s) * Real.sqrt (Real.log s)) := by linarith
      _ = Real.log s * ((k - 2) / 2) := by
            rw [Real.mul_self_sqrt hlog_pos.le]
            ring
  rw [Real.rpow_def_of_pos hs_pos]
  exact Real.exp_le_exp.mpr hexp_arg

/-- For every $s \ge 1$, $\exp(-((5 / 2)\sqrt{\log s})^2 / 2) = s^{-25 / 8}$. -/
theorem exp_neg_five_div_two_sqrt_log_sq_eq_rpow {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2) = s ^ (-25 / 8 : ℝ) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs
  rw [Real.rpow_def_of_pos hs_pos, mul_pow, Real.sq_sqrt hlog_nn]
  congr 1
  ring

/-- For every $s \ge 1$, $s \exp(-((5 / 2)\sqrt{\log s})^2 / 2) = s^{-17 / 8}$. -/
theorem mul_exp_neg_five_div_two_sqrt_log_sq_eq_rpow {s : ℝ} (hs : 1 ≤ s) :
    s * Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2) = s ^ (-17 / 8 : ℝ) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  rw [exp_neg_five_div_two_sqrt_log_sq_eq_rpow hs]
  nth_rw 1 [← Real.rpow_one s]
  rw [← Real.rpow_add hs_pos]
  norm_num

/-- Power-product simplification: for $s > 0$ and any $k \in \mathbb{R}$,
$s \cdot s^{-k} \cdot s^{(k - 2) / 2} = s^{-k / 2}$. -/
theorem mul_rpow_neg_mul_rpow_sub_div_two_eq {s : ℝ} (hs : 0 < s) (k : ℝ) :
    s * s ^ (-k) * s ^ ((k - 2) / 2) = s ^ (-k / 2) := by
  nth_rw 1 [← Real.rpow_one s]
  rw [← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 1
  ring

/-- `s ↦ s ^ (-17 / 8)` is integrable on `(K, ∞)` for every $K > 0$. -/
theorem integrableOn_Ioi_rpow_neg_seventeen_div_eight {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-17 / 8 : ℝ)) (Set.Ioi K) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) hK

/-- Exact value $\int_K^\infty s^{-17 / 8}\,\mathrm{d}s = \frac{8}{9} K^{-9 / 8}$ for $K > 0$. -/
theorem integral_Ioi_rpow_neg_seventeen_div_eight {K : ℝ} (hK : 0 < K) :
    ∫ s in Set.Ioi K, s ^ (-17 / 8 : ℝ) = (8 / 9) * K ^ (-9 / 8 : ℝ) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hK]
  ring_nf

/-- Integrability on `(tailCutoff k, ∞)` of the Gaussian tail term
$s \mapsto s \exp(-((5 / 2)\sqrt{\log s})^2 / 2)$. -/
theorem integrableOn_Ioi_tailCutoff_mul_exp_neg_sq (k : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ s * Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2))
      (Set.Ioi (tailCutoff k)) := by
  refine (integrableOn_Ioi_rpow_neg_seventeen_div_eight (tailCutoff_pos k)).congr_fun
    (fun s (hs : tailCutoff k < s) ↦ ?_) measurableSet_Ioi
  exact (mul_exp_neg_five_div_two_sqrt_log_sq_eq_rpow
    ((one_lt_tailCutoff k).le.trans hs.le)).symm

/-- Exact value of the Gaussian tail integral above `tailCutoff k`. -/
theorem integral_Ioi_tailCutoff_mul_exp_neg_sq_eq (k : ℝ) :
    ∫ s in Set.Ioi (tailCutoff k),
        s * Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2) =
      (8 / 9) * (tailCutoff k) ^ (-9 / 8 : ℝ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s (hs : tailCutoff k < s) ↦
    mul_exp_neg_five_div_two_sqrt_log_sq_eq_rpow ((one_lt_tailCutoff k).le.trans hs.le)]
  exact integral_Ioi_rpow_neg_seventeen_div_eight (tailCutoff_pos k)

/-- Uniform upper bound $\int_{K(k)}^\infty s \exp(-((5 / 2)\sqrt{\log s})^2 / 2)\,\mathrm{d}s \le
8 / 9$. -/
theorem integral_Ioi_tailCutoff_mul_exp_neg_sq_le (k : ℝ) :
    ∫ s in Set.Ioi (tailCutoff k),
        s * Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2) ≤
      8 / 9 := by
  rw [integral_Ioi_tailCutoff_mul_exp_neg_sq_eq k]
  have hrpow : (tailCutoff k) ^ (-9 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_tailCutoff k).le (by norm_num)
  linarith

/-- For $k > 2$ and $K > 0$, `s ↦ s ^ (-k / 2)` is integrable on `(K, ∞)`. -/
theorem integrableOn_Ioi_rpow_neg_half {k K : ℝ} (hk : 2 < k) (hK : 0 < K) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-k / 2)) (Set.Ioi K) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hK

/-- Exact value $\int_K^\infty s^{-k / 2}\,\mathrm{d}s = \frac{2}{k - 2} K^{1 - k / 2}$ for
$k > 2$ and $K > 0$. -/
theorem integral_Ioi_rpow_neg_half {k K : ℝ} (hk : 2 < k) (hK : 0 < K) :
    ∫ s in Set.Ioi K, s ^ (-k / 2) = (2 / (k - 2)) * K ^ (1 - k / 2) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hK, show -k / 2 + 1 = 1 - k / 2 by ring]
  have hk2 : k - 2 ≠ 0 := (sub_pos.mpr hk).ne'
  have hden : 1 - k / 2 ≠ 0 := by linarith
  rw [div_eq_iff hden]
  field_simp [hk2]
  ring

/-- For $k > 2$, the product tail integrand $s \mapsto s \cdot s^{-k} \exp(5\sqrt{\log s})$ is
integrable on `(tailCutoff k, ∞)`. -/
theorem integrableOn_Ioi_tailCutoff_mul_rpow_neg_mul_exp {k : ℝ} (hk : 2 < k) :
    IntegrableOn
      (fun s : ℝ ↦ s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)))
      (Set.Ioi (tailCutoff k)) := by
  have hlog_c : ContinuousOn (fun s : ℝ ↦ Real.log s) (Set.Ioi (tailCutoff k)) :=
    Real.continuousOn_log.mono fun s (hs : tailCutoff k < s) ↦ ((tailCutoff_pos k).trans hs).ne'
  have hrpow_c : ContinuousOn (fun s : ℝ ↦ s ^ (-k)) (Set.Ioi (tailCutoff k)) :=
    continuousOn_id.rpow_const fun s (hs : tailCutoff k < s) ↦
      Or.inl ((tailCutoff_pos k).trans hs).ne'
  have hm : ContinuousOn
      (fun s : ℝ ↦ s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)))
      (Set.Ioi (tailCutoff k)) :=
    (continuousOn_id.mul hrpow_c).mul (continuousOn_const.mul hlog_c.sqrt).rexp
  refine (integrableOn_Ioi_rpow_neg_half hk (tailCutoff_pos k)).mono'
    (hm.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : tailCutoff k < s)
  have hs_pos : 0 < s := (tailCutoff_pos k).trans hs
  have hnn : 0 ≤ s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)) :=
    mul_nonneg (mul_nonneg hs_pos.le (Real.rpow_nonneg hs_pos.le _)) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnn, ← mul_rpow_neg_mul_rpow_sub_div_two_eq hs_pos k]
  exact mul_le_mul_of_nonneg_left (exp_five_mul_sqrt_log_le_rpow_of_tailCutoff_lt hk hs)
    (mul_nonneg hs_pos.le (Real.rpow_nonneg hs_pos.le _))

/-- Tail integral bound above `tailCutoff k` for $k > 2$:
$\int_{K(k)}^\infty s \cdot s^{-k} \exp(5\sqrt{\log s})\,\mathrm{d}s \le
\frac{2}{k - 2}\,K(k)^{1 - k / 2}$. -/
theorem integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le {k : ℝ} (hk : 2 < k) :
    ∫ s in Set.Ioi (tailCutoff k), s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)) ≤
      (2 / (k - 2)) * (tailCutoff k) ^ (1 - k / 2) := by
  rw [← integral_Ioi_rpow_neg_half hk (tailCutoff_pos k)]
  refine setIntegral_mono_on (integrableOn_Ioi_tailCutoff_mul_rpow_neg_mul_exp hk)
    (integrableOn_Ioi_rpow_neg_half hk (tailCutoff_pos k)) measurableSet_Ioi
    fun s (hs : tailCutoff k < s) ↦ ?_
  have hs_pos : 0 < s := (tailCutoff_pos k).trans hs
  rw [← mul_rpow_neg_mul_rpow_sub_div_two_eq hs_pos k]
  exact mul_le_mul_of_nonneg_left (exp_five_mul_sqrt_log_le_rpow_of_tailCutoff_lt hk hs)
    (mul_nonneg hs_pos.le (Real.rpow_nonneg hs_pos.le _))

/-- Simplified tail integral bound above `tailCutoff k` for $k > 2$:
$\int_{K(k)}^\infty s \cdot s^{-k} \exp(5\sqrt{\log s})\,\mathrm{d}s \le \frac{2}{k - 2}$. -/
theorem integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le_div {k : ℝ} (hk : 2 < k) :
    ∫ s in Set.Ioi (tailCutoff k), s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)) ≤
      2 / (k - 2) := by
  refine (integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le hk).trans ?_
  have hrpow : (tailCutoff k) ^ (1 - k / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_tailCutoff k).le (by linarith)
  have hpos : 0 ≤ 2 / (k - 2) := div_nonneg zero_le_two (sub_pos.mpr hk).le
  nlinarith

/-! ### Heavy-tailed Student-$t$ verification -/

private lemma studentTPDFReal_four_eq (x : ℝ) :
    TauCeti.Probability.studentTPDFReal 4 x =
      (3 / 8) * (1 + x ^ 2 / 4) ^ (-(5 / 2 : ℝ)) := by
  rw [TauCeti.Probability.studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 4) x,
    show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num,
    show (4 : ℝ) / 2 = 2 by norm_num]
  congr 1
  have hg52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hg2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hsq : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hg52, hg2, hsq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

private lemma studentTPDFReal_four_le_of_pos {z : ℝ} (hz : 0 < z) :
    TauCeti.Probability.studentTPDFReal 4 z ≤ 12 * z ^ (-5 : ℝ) := by
  rw [studentTPDFReal_four_eq]
  have h1 : (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ)) ≤ (z ^ 2 / 4) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (z ^ 2 / 4) ^ (-(5 / 2 : ℝ)) = 32 * z ^ (-5 : ℝ) := by
    have hbase : z ^ 2 / 4 = (z / 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      ring
    rw [hbase, ← Real.rpow_mul (by positivity : 0 ≤ z / 2),
      show (2 : ℝ) * -(5 / 2 : ℝ) = -5 by norm_num,
      show z / 2 = z * (1 / 2) by ring, Real.mul_rpow hz.le (by norm_num)]
    have hhalf : (1 / 2 : ℝ) ^ (-5 : ℝ) = 32 := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hhalf]
    ring
  linarith

/-- Student's $t$ distribution with $\nu = 4$ degrees of freedom satisfies
`HasTwoSidedPowerTail (studentTMeasure 4) 3 4` with explicit rational constant $C = 3$ and sharp
exponent $k = 4 > 2$. -/
theorem hasTwoSidedPowerTail_studentTMeasure_four :
    HasTwoSidedPowerTail (TauCeti.Probability.studentTMeasure 4) 3 4 := by
  let G : Measure ℝ := TauCeti.Probability.studentTMeasure 4
  have : IsProbabilityMeasure G :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have : NullSingletonClass G :=
    ⟨fun x ↦ TauCeti.Probability.studentTMeasure_absolutelyContinuous 4 (measure_singleton x)⟩
  have htail : ∀ {s : ℝ}, 0 < s → 1 - cdf G s ≤ 3 * s ^ (-4 : ℝ) := by
    intro s hs
    rw [← G.measureReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.measureReal_studentTMeasure]
    have hmono : ∫ z in Set.Ioi s, TauCeti.Probability.studentTPDFReal 4 z ≤
        ∫ z in Set.Ioi s, 12 * z ^ (-5 : ℝ) :=
      setIntegral_mono_on (TauCeti.Probability.integrable_studentTPDFReal 4).integrableOn
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hs).const_mul 12) measurableSet_Ioi
        fun z (hz : s < z) ↦ studentTPDFReal_four_le_of_pos (hs.trans hz)
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs]
    ring_nf
  intro s hs
  refine max_le (htail hs) ?_
  have hsym : cdf G (-s) = 1 - cdf G s := by
    rw [cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic, G.measureReal_Iio_neg s]
  rw [hsym]
  exact htail hs

/-- The third absolute moment $\theta \mapsto |\theta|^3$ is integrable under
`TauCeti.Probability.studentTMeasure 4`. -/
theorem integrable_abs_rpow_three_studentTMeasure_four :
    Integrable (fun θ : ℝ ↦ |θ| ^ (3 : ℝ)) (TauCeti.Probability.studentTMeasure 4) := by
  have h3 : Integrable (fun θ : ℝ ↦ θ ^ 3) (TauCeti.Probability.studentTMeasure 4) :=
    (TauCeti.Probability.integrable_pow_studentTMeasure_iff (by norm_num) 3).mpr (by norm_num)
  refine h3.norm.congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast |θ| 3]
  norm_num

/-- The third absolute moment of `TauCeti.Probability.studentTMeasure 4` is strictly positive. -/
theorem integral_abs_rpow_three_studentTMeasure_four_pos :
    0 < ∫ θ, |θ| ^ (3 : ℝ) ∂TauCeti.Probability.studentTMeasure 4 := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 4) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hsub : Set.Ioi (1 : ℝ) ⊆ {θ : ℝ | 1 ≤ |θ| ^ (3 : ℝ)} := by
    intro θ (hθ : 1 < θ)
    have h1 : (1 : ℝ) ≤ |θ| := hθ.le.trans (le_abs_self θ)
    rw [Set.mem_ofPred]
    simpa using Real.rpow_le_rpow zero_le_one h1 (by norm_num : (0 : ℝ) ≤ 3)
  have hmass_pos : 0 < (TauCeti.Probability.studentTMeasure 4).real (Set.Ioi 1) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, sub_pos]
    have hlt := TauCeti.Probability.strictMono_cdf_studentTMeasure (by norm_num : (0 : ℝ) < 4)
      (show (1 : ℝ) < 2 by norm_num)
    exact hlt.trans_le (cdf_le_one _ 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun θ ↦ Real.rpow_nonneg (abs_nonneg θ) 3)
    integrable_abs_rpow_three_studentTMeasure_four 1
  rw [one_mul] at hmarkov
  exact (hmass_pos.trans_le (measureReal_mono hsub)).trans_le hmarkov

/-- Markov moment-bridge specialization on `TauCeti.Probability.studentTMeasure 4` at exponent
$k = 3 > 2$. -/
theorem hasTwoSidedPowerTail_studentTMeasure_four_three :
    HasTwoSidedPowerTail (TauCeti.Probability.studentTMeasure 4)
      (∫ θ, |θ| ^ (3 : ℝ) ∂TauCeti.Probability.studentTMeasure 4) 3 := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 4) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  exact hasTwoSidedPowerTail_of_integral_abs_rpow_le (by norm_num)
    integrable_abs_rpow_three_studentTMeasure_four le_rfl

/-- Under `TauCeti.Probability.studentTMeasure 4`, the fourth moment $\int \theta^4$ diverges,
showing that `HasTwoSidedPowerTail G C 4` holds on genuine distributions whose fourth moment is
infinite. -/
theorem not_integrable_pow_four_studentTMeasure_four :
    ¬ Integrable (fun θ : ℝ ↦ θ ^ 4) (TauCeti.Probability.studentTMeasure 4) := by
  rw [TauCeti.Probability.integrable_pow_studentTMeasure_iff (by norm_num) 4]
  norm_num

end Papers.arxiv_2303_08653

end
