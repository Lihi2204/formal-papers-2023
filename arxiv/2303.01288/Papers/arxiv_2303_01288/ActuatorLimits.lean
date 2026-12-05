module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2303_01288.PoweredDescent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Actuator Limits: Smooth Saturation, Problem 5, Gaussian Chance Constraints, and Problem 6

This module formalizes under standard Lean axioms the actuator-limit models from Section 4.3.2
(`\label{sse:satmod}`, `Application.tex`, lines 197–305) and Figure 1 (`\label{fi:plotAprox}`,
`plots/plotAprox.tex`) of `arXiv:2303.01288v1`:

1. **Exact & smooth saturation (`\label{eq:sat2}`, Remark 5, Figure 1)**: `IsSaturationFunction`,
   `exactSaturation` (piecewise clamp identity and corner non-differentiability at `a, b`), and
   `smoothSaturation` ($C^\infty$ regularity, strict monotonicity, `(a, b)` containment, uniform
   $|\varepsilon|/2$ error bound, uniform convergence, and error monotonicity in $|\varepsilon|$).
2. **Saturated feedback & Problem 5 (`\label{eq:dynsat}`, `\label{eq:syslinsat}`,
   `\label{pb:VLscoc}`, Remark 6)**: `polarSaturatedDrift`, `saturatedFeedbackLaw` (contained in
   `thrustAnnulus`), smooth closed-loop drift `poweredDescentSaturatedFeedbackDrift`,
   `IsSaturatedFeedbackFeasible`, `IsSaturatedFeedbackOptimal`, and
   `IsRegularizedSaturatedFeedbackOptimal`.
3. **Gaussian quantiles, chance constraints, & Problem 6 (`\label{eq:probaCte}`–(258),
   `\label{pb:mpProba}`)**: `gaussian_halfspace_chance_constraint_iff` (via canonical
   `ProbabilityTheory.stdNormalQuantile` and `ProbabilityTheory.cdf (gaussianReal 0 1)`),
   `feedbackVariance`, `SatisfiesFeedbackChanceStateConstraints`,
   `IsChanceConstrainedFeedbackFeasible`, `IsChanceConstrainedFeedbackOptimal`, and
   `IsRegularizedChanceConstrainedFeedbackOptimal`.
4. **Probability guarantees & `\label{eq:ctenormPb}` discrepancy counterexamples**: conservative
   signed-to-norm domination, Bonferroni $2p - 1$ and $(1 + p)/2$ bounds, genuine Gaussian
   counterexamples `not_eq_prob_norm_feedbackLaw_signed` and
   `not_joint_interval_prob_ge_p_from_two_marginal_constraints`, and the Table 1 initial witness.

## Main declarations

* `Papers.«arxiv-2303.01288».IsSaturationFunction`, `Papers.«arxiv-2303.01288».exactSaturation`,
  `Papers.«arxiv-2303.01288».smoothSaturation`,
  `Papers.«arxiv-2303.01288».abs_smoothSaturation_sub_exactSaturation_le`,
  `Papers.«arxiv-2303.01288».tendstoUniformly_smoothSaturation`
* `Papers.«arxiv-2303.01288».polarSaturatedDrift`,
  `Papers.«arxiv-2303.01288».saturatedFeedbackLaw`,
  `Papers.«arxiv-2303.01288».poweredDescentSaturatedFeedbackDrift`,
  `Papers.«arxiv-2303.01288».contDiffAt_poweredDescentSaturatedFeedbackDrift`,
  `Papers.«arxiv-2303.01288».IsSaturatedFeedbackFeasible`,
  `Papers.«arxiv-2303.01288».IsSaturatedFeedbackOptimal`
* `Papers.«arxiv-2303.01288».gaussian_halfspace_chance_constraint_iff`,
  `Papers.«arxiv-2303.01288».feedbackVariance`,
  `Papers.«arxiv-2303.01288».SatisfiesFeedbackChanceStateConstraints`,
  `Papers.«arxiv-2303.01288».IsChanceConstrainedFeedbackFeasible`,
  `Papers.«arxiv-2303.01288».IsChanceConstrainedFeedbackOptimal`
* `Papers.«arxiv-2303.01288».not_eq_prob_norm_feedbackLaw_signed`,
  `Papers.«arxiv-2303.01288».not_joint_interval_prob_ge_p_from_two_marginal_constraints`

## Source correspondence

`arXiv:2303.01288v1`, Section 4.3.2 (`Application.tex` and
`plots/plotAprox.tex`): Equations `\label{eq:dynsat}`,
`\label{eq:syslinsat}`, `\label{eq:sat2}`, `\label{eq:probaCte}`–(258), `\label{eq:ctenormPb}`,
Problem 5 (`\label{pb:VLscoc}`), Problem 6 (`\label{pb:mpProba}`), Remarks 5–6, and Figure 1
(`\label{fi:plotAprox}`).

## Formalization notes

In `arXiv:2303.01288v1`, Eq. `\label{eq:ctenormPb}` (`Application.tex`, line 263) equates
$\Pr(\|u_{FB}(x_t, \nu)\| \in [u_{\min}, u_{\max}])$ with $\Pr(\rho + K_n \overline{x}_t \in
[u_{\min}, u_{\max}])$, and Problem 6 (`\label{pb:mpProba}`, lines 291–293) imposes two marginal
half-space quantiles at level $p$. Because $\|u_{FB}\| = |\rho + K_n \overline{x}|$, the signed
interval omits $[-u_{\max}, -u_{\min}]$ (`not_eq_prob_norm_feedbackLaw_signed`), while two
marginal bounds at level $p \in (1/2, 1)$ yield joint interval probability $2p - 1 < p$
(`not_joint_interval_prob_ge_p_from_two_marginal_constraints`, repaired at quantile $(1 + p)/2$ in
`prob_norm_feedbackLaw_ge_of_bonferroni_quantile`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix
open scoped NNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. Exact Saturation (`\label{eq:sat2}`) and Corner Non-Differentiability -/

/-- A scalar map `sat : ℝ → ℝ` is a saturation function onto `[a, b]` if every output lies in
`Set.Icc a b` (`Application.tex`, line 202). -/
def IsSaturationFunction (a b : ℝ) (sat : ℝ → ℝ) : Prop := ∀ s : ℝ, sat s ∈ Set.Icc a b

/-- Definitional unfolding of `IsSaturationFunction`. -/
theorem isSaturationFunction_def (a b : ℝ) (sat : ℝ → ℝ) :
    IsSaturationFunction a b sat = ∀ s : ℝ, sat s ∈ Set.Icc a b := by rfl

/-- Characterization of `IsSaturationFunction`. -/
@[simp, grind =]
theorem isSaturationFunction_iff {a b : ℝ} {sat : ℝ → ℝ} :
    IsSaturationFunction a b sat ↔ ∀ s : ℝ, sat s ∈ Set.Icc a b := by rfl

/-- **Equation (`\label{eq:sat2}`)**: exact saturation
$\overline{\mathrm{sat}}_a^b(s) = \frac{b + a}{2} + \frac{|s - a| - |s - b|}{2}$. -/
def exactSaturation (a b s : ℝ) : ℝ := (b + a) / 2 + (|s - a| - |s - b|) / 2

/-- Definitional unfolding of `exactSaturation`. -/
theorem exactSaturation_def (a b s : ℝ) :
    exactSaturation a b s = (b + a) / 2 + (|s - a| - |s - b|) / 2 := by rfl

/-- Evaluation of `exactSaturation`. -/
@[simp, grind =]
theorem exactSaturation_apply (a b s : ℝ) :
    exactSaturation a b s = (b + a) / 2 + (|s - a| - |s - b|) / 2 := by rfl

/-- Below `a` (with `a ≤ b`), `exactSaturation a b s = a`. -/
theorem exactSaturation_of_le_left {a b s : ℝ} (hab : a ≤ b) (h : s ≤ a) :
    exactSaturation a b s = a := by
  rw [exactSaturation_def, abs_of_nonpos (sub_nonpos.mpr h),
    abs_of_nonpos (sub_nonpos.mpr (h.trans hab))]; linarith

/-- On `[a, b]`, `exactSaturation a b s = s`. -/
theorem exactSaturation_of_mem_Icc {a b s : ℝ} (h : s ∈ Set.Icc a b) :
    exactSaturation a b s = s := by
  rw [exactSaturation_def, abs_of_nonneg (sub_nonneg.mpr h.1),
    abs_of_nonpos (sub_nonpos.mpr h.2)]; linarith

/-- Above `b` (with `a ≤ b`), `exactSaturation a b s = b`. -/
theorem exactSaturation_of_right_le {a b s : ℝ} (hab : a ≤ b) (h : b ≤ s) :
    exactSaturation a b s = b := by
  rw [exactSaturation_def, abs_of_nonneg (sub_nonneg.mpr (hab.trans h)),
    abs_of_nonneg (sub_nonneg.mpr h)]; linarith

/-- Piecewise clamp equivalence for `exactSaturation` when `a ≤ b` (`Application.tex`,
line 240). -/
theorem exactSaturation_eq_clamp {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    exactSaturation a b s = max a (min b s) := by
  rcases le_total s a with hsa | has
  · rw [exactSaturation_of_le_left hab hsa, min_eq_right (hsa.trans hab), max_eq_left hsa]
  · rcases le_total b s with hbs | hsb
    · rw [exactSaturation_of_right_le hab hbs, min_eq_left hbs, max_eq_right hab]
    · rw [exactSaturation_of_mem_Icc ⟨has, hsb⟩, min_eq_right hsb, max_eq_right has]

/-- When `a ≤ b`, `exactSaturation a b` maps `ℝ` into `[a, b]`. -/
theorem isSaturationFunction_exactSaturation {a b : ℝ} (hab : a ≤ b) :
    IsSaturationFunction a b (exactSaturation a b) := by
  rw [isSaturationFunction_iff]; intro s; rw [exactSaturation_eq_clamp hab]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ abs (0 : ℝ) := by
  intro hd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hpos : Tendsto (slope abs (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    rw [slope_def_field, sub_zero, abs_zero, sub_zero, abs_of_pos ht, div_self ht.ne']
  have hneg : Tendsto (slope abs (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < (0 : ℝ))
    rw [slope_def_field, sub_zero, abs_zero, sub_zero, abs_of_neg ht, neg_div_self ht.ne]
  have hsub1 : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ hx ↦ ne_of_gt hx
  have hsub2 : Set.Iio (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ hx ↦ ne_of_lt hx
  have h1 : deriv abs (0 : ℝ) = 1 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub1)) hpos
  have h2 : deriv abs (0 : ℝ) = -1 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub2)) hneg
  linarith

/-- **Remark 5 (`Application.tex`, line 240)**: for `a < b`, `exactSaturation a b` is not
differentiable at `a`. -/
theorem not_differentiableAt_exactSaturation_left {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (exactSaturation a b) a := by
  intro hd
  have hd0 : DifferentiableAt ℝ (exactSaturation a b) (id (0 : ℝ) + a) := by rwa [id, zero_add]
  have hshift : DifferentiableAt ℝ (fun t : ℝ ↦ exactSaturation a b (t + a)) 0 :=
    DifferentiableAt.comp (g := exactSaturation a b) (f := fun t : ℝ ↦ id t + a)
      (0 : ℝ) hd0 (differentiableAt_id.add_const a)
  have heq : (fun t : ℝ ↦ 2 * exactSaturation a b (t + a) - (t + a) - a) =ᶠ[𝓝 0] abs := by
    filter_upwards [isOpen_Iio.mem_nhds (sub_pos.mpr hab)] with t (ht : t < b - a)
    have htb : t + a - b ≤ 0 := by linarith
    rw [exactSaturation_def, show t + a - a = t by ring, abs_of_nonpos htb]; ring
  have hlin := ((hshift.const_mul 2).sub (differentiableAt_id.add_const a)).sub_const a
  exact not_differentiableAt_abs_zero (hlin.congr_of_eventuallyEq heq.symm)

/-- **Remark 5 (`Application.tex`, line 240)**: for `a < b`, `exactSaturation a b` is not
differentiable at `b`. -/
theorem not_differentiableAt_exactSaturation_right {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (exactSaturation a b) b := by
  intro hd
  have hd0 : DifferentiableAt ℝ (exactSaturation a b) (id (0 : ℝ) + b) := by rwa [id, zero_add]
  have hshift : DifferentiableAt ℝ (fun t : ℝ ↦ exactSaturation a b (t + b)) 0 :=
    DifferentiableAt.comp (g := exactSaturation a b) (f := fun t : ℝ ↦ id t + b)
      (0 : ℝ) hd0 (differentiableAt_id.add_const b)
  have heq : (fun t : ℝ ↦ (t + b) + b - 2 * exactSaturation a b (t + b)) =ᶠ[𝓝 0] abs := by
    filter_upwards [isOpen_Ioi.mem_nhds (sub_neg.mpr hab)] with t (ht : a - b < t)
    have hta : 0 ≤ t + b - a := by linarith
    rw [exactSaturation_def, show t + b - b = t by ring, abs_of_nonneg hta]; ring
  have hlin := ((differentiableAt_id.add_const b).add_const b).sub (hshift.const_mul 2)
  exact not_differentiableAt_abs_zero (hlin.congr_of_eventuallyEq heq.symm)

/-! ### 2. Smooth Square-Root Saturation (`Application.tex`, Line 244 & Figure 1) -/

/-- Smooth square-root saturation (`Application.tex`, line 244; `plots/plotAprox.tex`):
$\mathrm{sat}_{a,\varepsilon}^b(s) = \frac{b + a}{2} +
\frac{\sqrt{(s - a)^2 + \varepsilon^2} - \sqrt{(s - b)^2 + \varepsilon^2}}{2}$. -/
def smoothSaturation (a b ε s : ℝ) : ℝ :=
  (b + a) / 2 + (Real.sqrt ((s - a) ^ 2 + ε ^ 2) - Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2

/-- Definitional unfolding of `smoothSaturation`. -/
theorem smoothSaturation_def (a b ε s : ℝ) :
    smoothSaturation a b ε s =
      (b + a) / 2 + (Real.sqrt ((s - a) ^ 2 + ε ^ 2) - Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2 := by
  rfl

/-- Evaluation of `smoothSaturation`. -/
@[simp, grind =]
theorem smoothSaturation_apply (a b ε s : ℝ) :
    smoothSaturation a b ε s =
      (b + a) / 2 + (Real.sqrt ((s - a) ^ 2 + ε ^ 2) - Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2 := by
  rfl

/-- At `ε = 0`, `smoothSaturation` equals `exactSaturation` (`plots/plotAprox.tex`,
lines 46–48). -/
theorem smoothSaturation_zero_eps (a b s : ℝ) :
    smoothSaturation a b 0 s = exactSaturation a b s := by
  simp [Real.sqrt_sq_eq_abs]

/-- For every `ε ≠ 0`, `smoothSaturation a b ε` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothSaturation (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothSaturation a b ε) := by
  have hrad : ∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.sqrt ((s - c) ^ 2 + ε ^ 2)) :=
    fun c ↦ (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      fun _ ↦ by positivity
  change ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (b + a) / 2 +
    (Real.sqrt ((s - a) ^ 2 + ε ^ 2) - Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2)
  exact contDiff_const.add (((hrad a).sub (hrad b)).div_const 2)

private lemma div_sqrt_sq_add_sq_lt {u v ε : ℝ} (huv : u < v) (hε : ε ≠ 0) :
    u / Real.sqrt (u ^ 2 + ε ^ 2) < v / Real.sqrt (v ^ 2 + ε ^ 2) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hdu : 0 < Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdv : 0 < Real.sqrt (v ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hdu hdv]
  rcases le_or_gt v 0 with hv0 | hv0
  · have hu_neg : u < 0 := huv.trans_le hv0
    have hv2u2 : v ^ 2 < u ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonpos hv0, abs_of_neg hu_neg]; linarith)
    have hsq : (-v) ^ 2 * (u ^ 2 + ε ^ 2) < (-u) ^ 2 * (v ^ 2 + ε ^ 2) := by
      have : (-u) ^ 2 * (v ^ 2 + ε ^ 2) - (-v) ^ 2 * (u ^ 2 + ε ^ 2) =
          (u ^ 2 - v ^ 2) * ε ^ 2 := by ring
      nlinarith
    have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (neg_nonneg.mpr hv0), Real.sqrt_sq (neg_nonneg.mpr hu_neg.le)] at hrt
    linarith
  · rcases le_or_gt u 0 with hu0 | hu0
    · exact (mul_nonpos_of_nonpos_of_nonneg hu0 hdv.le).trans_lt (mul_pos hv0 hdu)
    · have hu2v2 : u ^ 2 < v ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hu0, abs_of_pos hv0]; exact huv)
      have hsq : u ^ 2 * (v ^ 2 + ε ^ 2) < v ^ 2 * (u ^ 2 + ε ^ 2) := by
        have : v ^ 2 * (u ^ 2 + ε ^ 2) - u ^ 2 * (v ^ 2 + ε ^ 2) =
            (v ^ 2 - u ^ 2) * ε ^ 2 := by ring
        nlinarith
      have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hu0.le, Real.sqrt_sq hv0.le] at hrt
      exact hrt

/-- For `a < b` and `ε ≠ 0`, `smoothSaturation a b ε` is strictly increasing on `ℝ`. -/
theorem strictMono_smoothSaturation {a b ε : ℝ} (hab : a < b) (hε : ε ≠ 0) :
    StrictMono (smoothSaturation a b ε) := by
  have hder_rad : ∀ c s : ℝ,
      HasDerivAt (fun x ↦ Real.sqrt ((x - c) ^ 2 + ε ^ 2))
        ((s - c) / Real.sqrt ((s - c) ^ 2 + ε ^ 2)) s := by
    intro c s
    have hq : HasDerivAt (fun x ↦ (x - c) ^ 2 + ε ^ 2) (2 * (s - c)) s := by
      simpa using (((hasDerivAt_id s).sub_const c).pow 2).add_const (ε ^ 2)
    have hs := hq.sqrt (by positivity : (s - c) ^ 2 + ε ^ 2 ≠ 0)
    have hne : Real.sqrt ((s - c) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    convert hs using 1; field_simp
  refine strictMono_of_hasDerivAt_pos
    (f' := fun s ↦ ((s - a) / Real.sqrt ((s - a) ^ 2 + ε ^ 2) -
      (s - b) / Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2)
    (fun s ↦ ?_) (fun s ↦ ?_)
  · have hd : HasDerivAt (fun x : ℝ ↦ (b + a) / 2 +
        (Real.sqrt ((x - a) ^ 2 + ε ^ 2) - Real.sqrt ((x - b) ^ 2 + ε ^ 2)) / 2)
        (0 + ((s - a) / Real.sqrt ((s - a) ^ 2 + ε ^ 2) -
          (s - b) / Real.sqrt ((s - b) ^ 2 + ε ^ 2)) / 2) s :=
      (hasDerivAt_const s ((b + a) / 2)).add (((hder_rad a s).sub (hder_rad b s)).div_const 2)
    rw [zero_add] at hd
    exact hd
  · linarith [div_sqrt_sq_add_sq_lt (by linarith : s - b < s - a) hε]

/-- For `a < b` and `ε ≠ 0`, `smoothSaturation a b ε s ∈ Set.Ioo a b`. -/
theorem smoothSaturation_mem_Ioo {a b ε : ℝ} (hab : a < b) (hε : ε ≠ 0) (s : ℝ) :
    smoothSaturation a b ε s ∈ Set.Ioo a b := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  let ra := Real.sqrt ((s - a) ^ 2 + ε ^ 2)
  let rb := Real.sqrt ((s - b) ^ 2 + ε ^ 2)
  have hra_pos : 0 < ra := Real.sqrt_pos.mpr (by positivity)
  have hrb_pos : 0 < rb := Real.sqrt_pos.mpr (by positivity)
  have hra_sq : ra ^ 2 = (s - a) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hrb_sq : rb ^ 2 = (s - b) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : s - b < rb := (le_abs_self _).trans_lt
    (Real.sqrt_sq_eq_abs (s - b) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  have h2 : -(s - a) < ra := (neg_le_abs _).trans_lt
    (Real.sqrt_sq_eq_abs (s - a) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  have hup_sq : ra ^ 2 < (rb + (b - a)) ^ 2 := by
    have : (rb + (b - a)) ^ 2 - ra ^ 2 = 2 * (b - a) * (rb - (s - b)) := by
      calc (rb + (b - a)) ^ 2 - ra ^ 2
          = rb ^ 2 + 2 * (b - a) * rb + (b - a) ^ 2 - ra ^ 2 := by ring
        _ = 2 * (b - a) * (rb - (s - b)) := by rw [hra_sq, hrb_sq]; ring
    nlinarith
  have hlo_sq : rb ^ 2 < (ra + (b - a)) ^ 2 := by
    have : (ra + (b - a)) ^ 2 - rb ^ 2 = 2 * (b - a) * (ra + (s - a)) := by
      calc (ra + (b - a)) ^ 2 - rb ^ 2
          = ra ^ 2 + 2 * (b - a) * ra + (b - a) ^ 2 - rb ^ 2 := by ring
        _ = 2 * (b - a) * (ra + (s - a)) := by rw [hra_sq, hrb_sq]; ring
    nlinarith
  have hup : ra < rb + (b - a) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hup_sq
    rwa [Real.sqrt_sq hra_pos.le, Real.sqrt_sq (by linarith)] at h
  have hlo : rb < ra + (b - a) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hlo_sq
    rwa [Real.sqrt_sq hrb_pos.le, Real.sqrt_sq (by linarith)] at h
  rw [Set.mem_Ioo, smoothSaturation_def]
  exact ⟨by linarith, by linarith⟩

/-- For `a ≤ b` and any `ε : ℝ`, `smoothSaturation a b ε` maps `ℝ` into `[a, b]`. -/
theorem isSaturationFunction_smoothSaturation {a b : ℝ} (hab : a ≤ b) (ε : ℝ) :
    IsSaturationFunction a b (smoothSaturation a b ε) := by
  rw [isSaturationFunction_iff]; intro s
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [smoothSaturation_zero_eps]; exact isSaturationFunction_exactSaturation hab s
  · rcases hab.eq_or_lt with rfl | hlt
    · simp
    · exact Set.Ioo_subset_Icc_self (smoothSaturation_mem_Ioo hlt hε s)

private lemma sqrt_sq_add_sq_sub_abs_bounds (r ε : ℝ) :
    0 ≤ Real.sqrt (r ^ 2 + ε ^ 2) - |r| ∧ Real.sqrt (r ^ 2 + ε ^ 2) - |r| ≤ |ε| := by
  have hlo : |r| ≤ Real.sqrt (r ^ 2 + ε ^ 2) :=
    Real.sqrt_sq_eq_abs r ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hhi : Real.sqrt (r ^ 2 + ε ^ 2) ≤ |r| + |ε| := by
    have hsq : r ^ 2 + ε ^ 2 ≤ (|r| + |ε|) ^ 2 := by
      have : (|r| + |ε|) ^ 2 = r ^ 2 + 2 * (|r| * |ε|) + ε ^ 2 := by
        ring_nf; rw [sq_abs, sq_abs]
      linarith [mul_nonneg (abs_nonneg r) (abs_nonneg ε)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg (abs_nonneg r) (abs_nonneg ε)))
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩

/-- **Uniform approximation bound (`Application.tex`, line 244)**:
$|\mathrm{sat}_{a,\varepsilon}^b(s) - \overline{\mathrm{sat}}_a^b(s)| \le |\varepsilon| / 2$. -/
theorem abs_smoothSaturation_sub_exactSaturation_le (a b ε s : ℝ) :
    |smoothSaturation a b ε s - exactSaturation a b s| ≤ |ε| / 2 := by
  obtain ⟨ha0, ha1⟩ := sqrt_sq_add_sq_sub_abs_bounds (s - a) ε
  obtain ⟨hb0, hb1⟩ := sqrt_sq_add_sq_sub_abs_bounds (s - b) ε
  have hrew : smoothSaturation a b ε s - exactSaturation a b s =
      ((Real.sqrt ((s - a) ^ 2 + ε ^ 2) - |s - a|) -
        (Real.sqrt ((s - b) ^ 2 + ε ^ 2) - |s - b|)) / 2 := by
    rw [smoothSaturation_def, exactSaturation_def]; ring
  rw [hrew, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Uniform convergence of `smoothSaturation a b ε` to `exactSaturation a b` on `ℝ` as `ε → 0`. -/
theorem tendstoUniformly_smoothSaturation (a b : ℝ) :
    TendstoUniformly (fun ε s ↦ smoothSaturation a b ε s) (exactSaturation a b) (𝓝 0) := by
  rw [Metric.tendstoUniformly_iff]; intro δ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε s
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_smoothSaturation_sub_exactSaturation_le a b ε s).trans_lt
    (by linarith [abs_nonneg ε])

private lemma sqrt_diff_mono_eps {u v e₁ e₂ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (he₁ : 0 ≤ e₁) (he : e₁ ≤ e₂) :
    Real.sqrt (u ^ 2 + e₁ ^ 2) - Real.sqrt (v ^ 2 + e₁ ^ 2) ≤
      Real.sqrt (u ^ 2 + e₂ ^ 2) - Real.sqrt (v ^ 2 + e₂ ^ 2) := by
  suffices h : Real.sqrt (u ^ 2 + e₁ ^ 2) + Real.sqrt (v ^ 2 + e₂ ^ 2) ≤
      Real.sqrt (u ^ 2 + e₂ ^ 2) + Real.sqrt (v ^ 2 + e₁ ^ 2) by linarith
  have hprod : (u ^ 2 + e₁ ^ 2) * (v ^ 2 + e₂ ^ 2) ≤ (u ^ 2 + e₂ ^ 2) * (v ^ 2 + e₁ ^ 2) := by
    have huv2 : 0 ≤ v ^ 2 - u ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) huv)
    have he2 : 0 ≤ e₂ ^ 2 - e₁ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) he)
    nlinarith
  have hrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hrt
  have hsq : (Real.sqrt (u ^ 2 + e₁ ^ 2) + Real.sqrt (v ^ 2 + e₂ ^ 2)) ^ 2 ≤
      (Real.sqrt (u ^ 2 + e₂ ^ 2) + Real.sqrt (v ^ 2 + e₁ ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + e₁ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + e₂ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + e₂ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + e₁ ^ 2)]
  exact (Real.sqrt_sq (by positivity)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Pointwise error monotonicity in `|ε|` (`Application.tex`, line 244)**: when `|ε₁| ≤ |ε₂|`,
`|smoothSaturation a b ε₁ s - exactSaturation a b s| ≤
|smoothSaturation a b ε₂ s - exactSaturation a b s|`. -/
theorem abs_smoothSaturation_sub_exactSaturation_mono_eps (a b : ℝ) {ε₁ ε₂ : ℝ}
    (hε : |ε₁| ≤ |ε₂|) (s : ℝ) :
    |smoothSaturation a b ε₁ s - exactSaturation a b s| ≤
      |smoothSaturation a b ε₂ s - exactSaturation a b s| := by
  have hrew : ∀ ε : ℝ, smoothSaturation a b ε s - exactSaturation a b s =
      ((Real.sqrt (|s - a| ^ 2 + ε ^ 2) - Real.sqrt (|s - b| ^ 2 + ε ^ 2)) -
        (|s - a| - |s - b|)) / 2 := by
    intro ε; rw [smoothSaturation_def, exactSaturation_def, sq_abs (s - a), sq_abs (s - b)]; ring
  rw [hrew ε₁, hrew ε₂]
  generalize hu : |s - a| = u, hv : |s - b| = v
  have hu0 : 0 ≤ u := hu ▸ abs_nonneg (s - a)
  have hv0 : 0 ≤ v := hv ▸ abs_nonneg (s - b)
  rcases le_total u v with huv | hvu
  · have h0 := sqrt_diff_mono_eps hu0 huv le_rfl (abs_nonneg ε₁)
    rw [sq_abs ε₁, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero,
      Real.sqrt_sq hu0, Real.sqrt_sq hv0] at h0
    have h12 := sqrt_diff_mono_eps hu0 huv (abs_nonneg ε₁) hε
    rw [sq_abs ε₁, sq_abs ε₂] at h12
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have h0 := sqrt_diff_mono_eps hv0 hvu le_rfl (abs_nonneg ε₁)
    rw [sq_abs ε₁, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero,
      Real.sqrt_sq hv0, Real.sqrt_sq hu0] at h0
    have h12 := sqrt_diff_mono_eps hv0 hvu (abs_nonneg ε₁) hε
    rw [sq_abs ε₁, sq_abs ε₂] at h12
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Figure 1 (`\label{fi:plotAprox}`, `plots/plotAprox.tex`, lines 41–61)**: pointwise ordered
approximation errors at $u_{\min} = 0.2$, $u_{\max} = 0.8$ across $\varepsilon \in
\{0.01, 0.1, 0.2\}$. -/
theorem plotAprox_error_chain (s : ℝ) :
    |smoothSaturation (1 / 5) (4 / 5) (1 / 100) s - exactSaturation (1 / 5) (4 / 5) s| ≤
      |smoothSaturation (1 / 5) (4 / 5) (1 / 10) s - exactSaturation (1 / 5) (4 / 5) s| ∧
    |smoothSaturation (1 / 5) (4 / 5) (1 / 10) s - exactSaturation (1 / 5) (4 / 5) s| ≤
      |smoothSaturation (1 / 5) (4 / 5) (1 / 5) s - exactSaturation (1 / 5) (4 / 5) s| ∧
    |smoothSaturation (1 / 5) (4 / 5) (1 / 5) s - exactSaturation (1 / 5) (4 / 5) s| ≤ 1 / 10 :=
  ⟨abs_smoothSaturation_sub_exactSaturation_mono_eps _ _ (by norm_num) s,
    abs_smoothSaturation_sub_exactSaturation_mono_eps _ _ (by norm_num) s,
    (abs_smoothSaturation_sub_exactSaturation_le (1 / 5) (4 / 5) (1 / 5) s).trans (by norm_num)⟩

/-! ### 3. Saturated Dynamics (`\label{eq:dynsat}`) and Problem 5 (`\label{pb:VLscoc}`) -/

/-- **Equation (`\label{eq:dynsat}`)**: saturated polar powered-descent vector field
$f^{\mathrm{sat}}(x, (u_\rho, u_\theta)) =
f\bigl(x, \mathrm{sat}(u_\rho)(\cos u_\theta, \sin u_\theta)^\top\bigr)$. -/
def polarSaturatedDrift (T q g₀ : ℝ) (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (uRho uTheta : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  poweredDescentDrift T q g₀ x (sat uRho • polarUnitVec uTheta)

/-- Definitional unfolding of `polarSaturatedDrift`. -/
theorem polarSaturatedDrift_def (T q g₀ : ℝ) (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (uRho uTheta : ℝ) :
    polarSaturatedDrift T q g₀ sat x uRho uTheta =
      poweredDescentDrift T q g₀ x (sat uRho • polarUnitVec uTheta) := by rfl

/-- Evaluation of `polarSaturatedDrift`. -/
@[simp, grind =]
theorem polarSaturatedDrift_apply (T q g₀ : ℝ) (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (uRho uTheta : ℝ) :
    polarSaturatedDrift T q g₀ sat x uRho uTheta =
      poweredDescentDrift T q g₀ x (sat uRho • polarUnitVec uTheta) := by rfl

/-- Saturated partial-feedback thrust command
$\mathrm{sat}(\rho + K_n \overline{x}) (\cos(\theta + K_d \overline{x}),
\sin(\theta + K_d \overline{x}))^\top \in \mathbb{R}^2$. -/
def saturatedFeedbackLaw (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 2) :=
  sat (feedbackRadialAmp x ν) • polarUnitVec (feedbackAngleCmd x ν)

/-- Definitional unfolding of `saturatedFeedbackLaw`. -/
theorem saturatedFeedbackLaw_def (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) :
    saturatedFeedbackLaw sat x ν =
      sat (feedbackRadialAmp x ν) • polarUnitVec (feedbackAngleCmd x ν) := by rfl

/-- Euclidean norm of `saturatedFeedbackLaw`. -/
@[simp, grind =]
theorem norm_saturatedFeedbackLaw (sat : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) :
    ‖saturatedFeedbackLaw sat x ν‖ = |sat (feedbackRadialAmp x ν)| := by
  rw [saturatedFeedbackLaw_def, norm_smul, Real.norm_eq_abs, norm_polarUnitVec, mul_one]

/-- **Remark 6 (`Application.tex`, lines 302–304)**: when `0 ≤ uMin` and
`IsSaturationFunction uMin uMax sat`, `saturatedFeedbackLaw sat x ν ∈ thrustAnnulus uMin uMax`
for all `(x, ν)`. -/
theorem saturatedFeedbackLaw_mem_thrustAnnulus {uMin uMax : ℝ} {sat : ℝ → ℝ}
    (huMin : 0 ≤ uMin) (hsat : IsSaturationFunction uMin uMax sat)
    (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    saturatedFeedbackLaw sat x ν ∈ thrustAnnulus uMin uMax := by
  have hs := isSaturationFunction_iff.mp hsat (feedbackRadialAmp x ν)
  rw [mem_thrustAnnulus_iff, norm_saturatedFeedbackLaw, abs_of_nonneg (huMin.trans hs.1)]
  exact hs

/-- **Equation (209)**: saturated partial-feedback drift
$f^{\mathrm{sat}}_{FB}(x, \nu) = f(x, \mathrm{saturatedFeedbackLaw}(\mathrm{sat}, x, \nu))$. -/
def poweredDescentSaturatedFeedbackDrift (T q g₀ : ℝ) (sat : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 5) :=
  poweredDescentDrift T q g₀ x (saturatedFeedbackLaw sat x ν)

/-- Definitional unfolding of `poweredDescentSaturatedFeedbackDrift`. -/
theorem poweredDescentSaturatedFeedbackDrift_def (T q g₀ : ℝ) (sat : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentSaturatedFeedbackDrift T q g₀ sat x ν =
      poweredDescentDrift T q g₀ x (saturatedFeedbackLaw sat x ν) := by rfl

/-- Evaluation of `poweredDescentSaturatedFeedbackDrift`. -/
@[simp, grind =]
theorem poweredDescentSaturatedFeedbackDrift_apply (T q g₀ : ℝ) (sat : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentSaturatedFeedbackDrift T q g₀ sat x ν =
      poweredDescentDrift T q g₀ x (saturatedFeedbackLaw sat x ν) := by rfl

/-- Identification of `poweredDescentSaturatedFeedbackDrift` with `polarSaturatedDrift`. -/
theorem poweredDescentSaturatedFeedbackDrift_eq_polarSaturatedDrift (T q g₀ : ℝ) (sat : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentSaturatedFeedbackDrift T q g₀ sat x ν =
      polarSaturatedDrift T q g₀ sat x (feedbackRadialAmp x ν) (feedbackAngleCmd x ν) := by
  rw [poweredDescentSaturatedFeedbackDrift_def, polarSaturatedDrift_def, saturatedFeedbackLaw_def]

/-- Smoothness justifying `\eqref{eq:syslinsat}` (`Application.tex`, lines 212–218): when
`0 ≤ uMin`, `IsSaturationFunction uMin uMax sat`, `ContDiff ℝ (⊤ : ℕ∞) sat`, and `x.ofLp 4 ≠ 0`,
`y ↦ poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν` is $C^\infty$ at `x`. -/
theorem contDiffAt_poweredDescentSaturatedFeedbackDrift (T q g₀ : ℝ) {uMin uMax : ℝ}
    {sat : ℝ → ℝ} (huMin : 0 ≤ uMin) (hsat_mem : IsSaturationFunction uMin uMax sat)
    (hsat_smooth : ContDiff ℝ (⊤ : ℕ∞) sat) (ν : EuclideanSpace ℝ (Fin 10))
    {x : EuclideanSpace ℝ (Fin 5)} (hμ : x.ofLp 4 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν) x := by
  have hcoord : ∀ j : Fin 5,
      ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 5) ↦ y.ofLp j) :=
    fun j ↦ contDiff_euclidean.mp contDiff_id j
  have hpv : ContDiff ℝ (⊤ : ℕ∞) posVelVec :=
    contDiff_euclidean.mpr fun i ↦ by simpa only [ofLp_posVelVec] using hcoord i.castSucc
  have hamp : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ feedbackRadialAmp y ν) := by
    have h : (fun y ↦ feedbackRadialAmp y ν) =
        fun y ↦ feedbackRho ν + inner ℝ (feedbackGainNorm ν) (posVelVec y) :=
      funext fun y ↦ feedbackRadialAmp_apply y ν
    rw [h]; exact contDiff_const.add (contDiff_const.inner ℝ hpv)
  have hang : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ feedbackAngleCmd y ν) := by
    have h : (fun y ↦ feedbackAngleCmd y ν) =
        fun y ↦ feedbackTheta ν + inner ℝ (feedbackGainDir ν) (posVelVec y) :=
      funext fun y ↦ feedbackAngleCmd_apply y ν
    rw [h]; exact contDiff_const.add (contDiff_const.inner ℝ hpv)
  have hsat_y : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ sat (feedbackRadialAmp y ν)) :=
    hsat_smooth.comp hamp
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.cos (feedbackAngleCmd y ν)) :=
    Real.contDiff_cos.comp hang
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (feedbackAngleCmd y ν)) :=
    Real.contDiff_sin.comp hang
  have hTμ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 5) ↦ T / y.ofLp 4) x :=
    contDiffAt_const.div (hcoord 4).contDiffAt hμ
  rw [contDiffAt_euclidean]; intro i; fin_cases i
  · have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 0) = fun y ↦ y.ofLp 2 :=
      funext fun y ↦ by simp [poweredDescentSaturatedFeedbackDrift_apply]
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 0) x
    rw [heq]; exact (hcoord 2).contDiffAt
  · have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 1) = fun y ↦ y.ofLp 3 :=
      funext fun y ↦ by simp [poweredDescentSaturatedFeedbackDrift_apply]
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 1) x
    rw [heq]; exact (hcoord 3).contDiffAt
  · have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 2) =
        fun y ↦
          (T / y.ofLp 4) * (sat (feedbackRadialAmp y ν) * Real.cos (feedbackAngleCmd y ν)) :=
      funext fun y ↦ by
        simp [poweredDescentSaturatedFeedbackDrift_apply, saturatedFeedbackLaw_def]
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 2) x
    rw [heq]; exact hTμ.mul (hsat_y.mul hcos).contDiffAt
  · have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 3) =
        fun y ↦
          (T / y.ofLp 4) * (sat (feedbackRadialAmp y ν) * Real.sin (feedbackAngleCmd y ν)) - g₀ :=
      funext fun y ↦ by
        simp [poweredDescentSaturatedFeedbackDrift_apply, saturatedFeedbackLaw_def]
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 3) x
    rw [heq]; exact (hTμ.mul (hsat_y.mul hsin).contDiffAt).sub contDiffAt_const
  · have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 4) =
        fun y ↦ -q * sat (feedbackRadialAmp y ν) := funext fun y ↦ by
      have hs := isSaturationFunction_iff.mp hsat_mem (feedbackRadialAmp y ν)
      rw [poweredDescentSaturatedFeedbackDrift_apply, ofLp_poweredDescentDrift_four,
        norm_saturatedFeedbackLaw, abs_of_nonneg (huMin.trans hs.1)]
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ (poweredDescentSaturatedFeedbackDrift T q g₀ sat y ν).ofLp 4) x
    rw [heq]; exact (contDiff_const.mul hsat_y).contDiffAt

private lemma continuous_feedbackGainNorm :
    Continuous (feedbackGainNorm : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 4)) := by
  have h : (feedbackGainNorm : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 4)) =
      fun a ↦ WithLp.toLp 2 fun i : Fin 4 ↦ a.ofLp ⟨i.1 + 2, by omega⟩ := by
    ext a i; exact ofLp_feedbackGainNorm a i
  rw [h]
  exact (PiLp.continuous_toLp 2 fun _ : Fin 4 ↦ ℝ).comp <|
    continuous_pi fun i ↦
      (continuous_apply (⟨i.1 + 2, by omega⟩ : Fin 10)).comp
        (EuclideanSpace.equiv (Fin 10) ℝ).continuous

private lemma continuous_feedbackGainDir :
    Continuous (feedbackGainDir : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 4)) := by
  have h : (feedbackGainDir : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 4)) =
      fun a ↦ WithLp.toLp 2 fun i : Fin 4 ↦ a.ofLp ⟨i.1 + 6, by omega⟩ := by
    ext a i; exact ofLp_feedbackGainDir a i
  rw [h]
  exact (PiLp.continuous_toLp 2 fun _ : Fin 4 ↦ ℝ).comp <|
    continuous_pi fun i ↦
      (continuous_apply (⟨i.1 + 6, by omega⟩ : Fin 10)).comp
        (EuclideanSpace.equiv (Fin 10) ℝ).continuous

private lemma norm_sq_feedbackGainNorm_le (v : EuclideanSpace ℝ (Fin 10)) :
    ‖feedbackGainNorm v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ofLp_feedbackGainNorm]
  let f : Fin 4 → Fin 10 := fun i ↦ ⟨i.1 + 2, by omega⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h := congrArg Fin.val hij
    dsimp [f] at h
    exact Fin.ext (by omega)
  calc ∑ i : Fin 4, (v.ofLp (f i)) ^ 2
      = ∑ j ∈ Finset.univ.image f, (v.ofLp j) ^ 2 :=
        (Finset.sum_image (f := fun j : Fin 10 ↦ (v.ofLp j) ^ 2) (s := Finset.univ)
          fun i _ j _ hij ↦ hinj hij).symm
    _ ≤ ∑ j : Fin 10, (v.ofLp j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma norm_sq_feedbackGainDir_le (v : EuclideanSpace ℝ (Fin 10)) :
    ‖feedbackGainDir v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ofLp_feedbackGainDir]
  let f : Fin 4 → Fin 10 := fun i ↦ ⟨i.1 + 6, by omega⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h := congrArg Fin.val hij
    dsimp [f] at h
    exact Fin.ext (by omega)
  calc ∑ i : Fin 4, (v.ofLp (f i)) ^ 2
      = ∑ j ∈ Finset.univ.image f, (v.ofLp j) ^ 2 :=
        (Finset.sum_image (f := fun j : Fin 10 ↦ (v.ofLp j) ^ 2) (s := Finset.univ)
          fun i _ j _ hij ↦ hinj hij).symm
    _ ≤ ∑ j : Fin 10, (v.ofLp j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Problem 5 (`\label{pb:VLscoc}`) feasibility**: positive parameters `(T, q, g₀)`, thrust bounds
`0 ≤ uMin < uMax`, nonnegative dispersion `(σy, σz)`, smooth saturation
`IsSaturationFunction uMin uMax sat ∧ ContDiff ℝ (⊤ : ℕ∞) sat`, `IsStatLinFeasible` for
`poweredDescentSaturatedFeedbackDrift T q g₀ sat` and `poweredDescentDispersion σy σz`, and
strictly positive vehicle mass `(m t).ofLp 4 > 0` on `[0, tf]`. -/
def IsSaturatedFeedbackFeasible (T q g₀ uMin uMax σy σz : ℝ) (sat : ℝ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (m : ℝ → EuclideanSpace ℝ (Fin 5))
    (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ uMin ∧ uMin < uMax ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
    IsSaturationFunction uMin uMax sat ∧ ContDiff ℝ (⊤ : ℕ∞) sat ∧
    IsStatLinFeasible (poweredDescentSaturatedFeedbackDrift T q g₀ sat)
      (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ 0)
      Set.univ landingTargetSet tf m₀ P₀ ν m P ∧
    ∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4

/-- Definitional unfolding of `IsSaturatedFeedbackFeasible`. -/
theorem isSaturatedFeedbackFeasible_def (T q g₀ uMin uMax σy σz : ℝ) (sat : ℝ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (m : ℝ → EuclideanSpace ℝ (Fin 5))
    (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) :
    IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P =
      (0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ uMin ∧ uMin < uMax ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
        IsSaturationFunction uMin uMax sat ∧ ContDiff ℝ (⊤ : ℕ∞) sat ∧
        IsStatLinFeasible (poweredDescentSaturatedFeedbackDrift T q g₀ sat)
          (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ 0)
          Set.univ landingTargetSet tf m₀ P₀ ν m P ∧
        ∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4) := by rfl

/-- Characterization of `IsSaturatedFeedbackFeasible`. -/
@[simp, grind =]
theorem isSaturatedFeedbackFeasible_iff {T q g₀ uMin uMax σy σz : ℝ} {sat : ℝ → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} {m : ℝ → EuclideanSpace ℝ (Fin 5)}
    {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P ↔
      0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ uMin ∧ uMin < uMax ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
        IsSaturationFunction uMin uMax sat ∧ ContDiff ℝ (⊤ : ℕ∞) sat ∧
        IsStatLinFeasible (poweredDescentSaturatedFeedbackDrift T q g₀ sat)
          (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ 0)
          Set.univ landingTargetSet tf m₀ P₀ ν m P ∧
        ∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4 := by rfl

private lemma intervalIntegrable_trace_const_mul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hcP : ContinuousOn P (Set.Icc 0 tf)) :
    IntervalIntegrable (fun t ↦ (Q * P t).trace) volume 0 tf := by
  have htr : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ (Q * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  exact (htr.comp_continuousOn hcP).intervalIntegrable_of_Icc htf

private lemma intervalIntegrable_gainReg {tf : ℝ} (htf : 0 ≤ tf)
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} (hν : MemLp ν 2 (volume.restrict (Set.Icc 0 tf))) :
    IntervalIntegrable
      (fun t ↦ 2 * ‖feedbackGainNorm (ν t)‖ ^ 2 + ‖feedbackGainDir (ν t)‖ ^ 2) volume 0 tf := by
  have hmeas_ν := hν.aestronglyMeasurable
  have hmeas_n := continuous_feedbackGainNorm.comp_aestronglyMeasurable hmeas_ν
  have hmeas_d := continuous_feedbackGainDir.comp_aestronglyMeasurable hmeas_ν
  have hmeas : AEStronglyMeasurable
      (fun t ↦ 2 * ‖feedbackGainNorm (ν t)‖ ^ 2 + ‖feedbackGainDir (ν t)‖ ^ 2)
      (volume.restrict (Set.Icc 0 tf)) :=
    ((hmeas_n.norm.pow 2).const_mul 2).add (hmeas_d.norm.pow 2)
  have hint : IntegrableOn
      (fun t ↦ 2 * ‖feedbackGainNorm (ν t)‖ ^ 2 + ‖feedbackGainDir (ν t)‖ ^ 2)
      (Set.Icc 0 tf) volume := by
    refine (hν.norm.integrable_sq.const_mul 3).mono' hmeas (.of_forall fun t ↦ ?_)
    have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖feedbackGainNorm (ν t)‖)
    have h1 := norm_sq_feedbackGainNorm_le (ν t)
    have h2 := norm_sq_feedbackGainDir_le (ν t)
    rw [Real.norm_of_nonneg (add_nonneg hnn (sq_nonneg _))]
    linarith
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr hint

/-- Any `IsSaturatedFeedbackFeasible` trajectory is `IsStatLinFeasible` for every constant
running covariance penalty `Q`. -/
theorem IsSaturatedFeedbackFeasible.isStatLinFeasible {T q g₀ uMin uMax σy σz : ℝ}
    {sat : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} {m : ℝ → EuclideanSpace ℝ (Fin 5)}
    {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    IsStatLinFeasible (poweredDescentSaturatedFeedbackDrift T q g₀ sat)
      (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ Q)
      Set.univ landingTargetSet tf m₀ P₀ ν m P := by
  have hSL := h.2.2.2.2.2.2.2.2.2.1
  have htr := intervalIntegrable_trace_const_mul Q hSL.2.1.1 hSL.2.2.1.continuousOn_cov
  exact hSL.mono_cost (by simpa only [zero_add] using htr)

/-- Any `IsSaturatedFeedbackFeasible` trajectory is `IsStatLinFeasible` for the gain-regularized
running cost `\eqref{eq:costCL}`. -/
theorem IsSaturatedFeedbackFeasible.isStatLinFeasible_regularized {T q g₀ uMin uMax σy σz : ℝ}
    {sat : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} {m : ℝ → EuclideanSpace ℝ (Fin 5)}
    {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    IsStatLinFeasible (poweredDescentSaturatedFeedbackDrift T q g₀ sat)
      (poweredDescentDispersion σy σz)
      (fun _ v ↦ 2 * ‖feedbackGainNorm v‖ ^ 2 + ‖feedbackGainDir v‖ ^ 2)
      (fun _ ↦ Q) Set.univ landingTargetSet tf m₀ P₀ ν m P := by
  have hSL := h.2.2.2.2.2.2.2.2.2.1
  have hreg := intervalIntegrable_gainReg hSL.2.1.1 hSL.2.1.2.1
  have htr := intervalIntegrable_trace_const_mul Q hSL.2.1.1 hSL.2.2.1.continuousOn_cov
  exact hSL.mono_cost (hreg.add htr)

/-- **Problem 5 (`\label{pb:VLscoc}`) optimality**: positive-semidefinite `(Qf, Q)` and joint
minimization of `poweredDescentDirectCost` over `(ν, tf, m, P)` satisfying
`IsSaturatedFeedbackFeasible`. -/
def IsSaturatedFeedbackOptimal (T q g₀ uMin uMax σy σz : ℝ) (sat : ℝ → ℝ)
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (m₀ : EuclideanSpace ℝ (Fin 5))
    (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 10))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qf.PosSemidef ∧ Q.PosSemidef ∧
    IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P ∧
    ∀ tf' ν' m' P',
      IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf' ν' m' P' →
      poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P'

/-- Characterization of `IsSaturatedFeedbackOptimal`. -/
@[simp, grind =]
theorem isSaturatedFeedbackOptimal_iff {T q g₀ uMin uMax σy σz : ℝ} {sat : ℝ → ℝ}
    {Qf Q : Matrix (Fin 5) (Fin 5) ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsSaturatedFeedbackOptimal T q g₀ uMin uMax σy σz sat Qf Q m₀ P₀ tf ν m P ↔
      Qf.PosSemidef ∧ Q.PosSemidef ∧
        IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P ∧
        ∀ tf' ν' m' P',
          IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf' ν' m' P' →
          poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P' := by
  rfl

/-- Gain-regularized Problem 5 optimality under `\eqref{eq:costCL}`
(`regularizedFeedbackCost`). -/
def IsRegularizedSaturatedFeedbackOptimal (T q g₀ uMin uMax σy σz : ℝ) (sat : ℝ → ℝ)
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (m₀ : EuclideanSpace ℝ (Fin 5))
    (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 10))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qf.PosSemidef ∧ Q.PosSemidef ∧
    IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P ∧
    ∀ tf' ν' m' P',
      IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf' ν' m' P' →
      regularizedFeedbackCost Qf Q tf m P ν ≤ regularizedFeedbackCost Qf Q tf' m' P' ν'

/-- Characterization of `IsRegularizedSaturatedFeedbackOptimal`. -/
@[simp, grind =]
theorem isRegularizedSaturatedFeedbackOptimal_iff {T q g₀ uMin uMax σy σz : ℝ} {sat : ℝ → ℝ}
    {Qf Q : Matrix (Fin 5) (Fin 5) ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsRegularizedSaturatedFeedbackOptimal T q g₀ uMin uMax σy σz sat Qf Q m₀ P₀ tf ν m P ↔
      Qf.PosSemidef ∧ Q.PosSemidef ∧
        IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf ν m P ∧
        ∀ tf' ν' m' P',
          IsSaturatedFeedbackFeasible T q g₀ uMin uMax σy σz sat m₀ P₀ tf' ν' m' P' →
          regularizedFeedbackCost Qf Q tf m P ν ≤
            regularizedFeedbackCost Qf Q tf' m' P' ν' := by rfl

/-! ### 4. Canonical Normal Quantile Bridges and Half-Space Chance Constraints -/

private lemma stdNormalQuantile_le_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (z : ℝ) :
    stdNormalQuantile p ≤ z ↔ p ≤ cdf (gaussianReal 0 1) z := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal (0 : ℝ) (v := 1) one_ne_zero
  simpa only [cdf_gaussianReal_stdNormalQuantile hp.1 hp.2] using
    (hmono.le_iff_le (a := stdNormalQuantile p) (b := z)).symm

private lemma stdNormalQuantile_pos_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < stdNormalQuantile p ↔ 1 / 2 < p := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile.lt_iff_lt (by norm_num) hp

private lemma gaussianReal_measureReal_Iic {μ v : ℝ} (hv : 0 < v) (c : ℝ) :
    (gaussianReal μ v.toNNReal).real (Set.Iic c) =
      cdf (gaussianReal 0 1) ((c - μ) / Real.sqrt v) := by
  have hv_ne : v.toNNReal ≠ 0 := fun h0 ↦
    hv.ne' (by simpa [Real.coe_toNNReal v hv.le] using congrArg NNReal.toReal h0)
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv_ne c,
    Real.coe_toNNReal v hv.le]

/-- Scalar Gaussian upper half-space chance constraint equivalence (valid for both `v > 0` and
degenerate `v = 0`): $\mathbb{P}(Z \le c) \ge p \iff \mu + \Psi^{-1}(p)\sqrt{v} \le c$. -/
theorem gaussianReal_prob_le_ge_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ v : ℝ} (hv : 0 ≤ v)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal μ v.toNNReal) P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (c : ℝ) :
    p ≤ P.real {ω | Z ω ≤ c} ↔ μ + stdNormalQuantile p * Real.sqrt v ≤ c := by
  rw [hZ.measureReal_eq (p := fun z ↦ z ≤ c) measurableSet_Iic]
  change p ≤ (ProbabilityTheory.gaussianReal μ v.toNNReal).real (Set.Iic c) ↔ _
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp only [Real.toNNReal_zero, ProbabilityTheory.gaussianReal_zero_var, Real.sqrt_zero,
      mul_zero, add_zero, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hμc : μ ∈ Set.Iic c
    · have hle : μ ≤ c := hμc
      simp [hp.2.le, hle]
    · have hnle : ¬ μ ≤ c := hμc
      simp [hnle, not_le.mpr hp.1]
  · have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    rw [gaussianReal_measureReal_Iic hv_pos c, ← stdNormalQuantile_le_iff hp, le_div_iff₀ hσ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Scalar Gaussian lower half-space chance constraint equivalence:
$\mathbb{P}(c \le Z) \ge p \iff \Psi^{-1}(p)\sqrt{v} \le \mu - c$. -/
theorem gaussianReal_prob_ge_ge_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ v : ℝ} (hv : 0 ≤ v)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal μ v.toNNReal) P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (c : ℝ) :
    p ≤ P.real {ω | c ≤ Z ω} ↔ stdNormalQuantile p * Real.sqrt v ≤ μ - c := by
  have heq : {ω | c ≤ Z ω} = {ω | (-Z) ω ≤ -c} := by ext ω; simp
  rw [heq, gaussianReal_prob_le_ge_iff hv (ProbabilityTheory.gaussianReal_neg hZ) hp (-c)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Equations (`\label{eq:probaCte}`) and (258) (`Application.tex`, lines 253–258)**:
exact equivalence $\mathbb{P}(\langle a, X \rangle \le c) \ge p \iff \langle a, m \rangle +
\Psi^{-1}(p)\sqrt{a^\top P_{\mathrm{lin}} a} \le c$ for both positive and zero variance. -/
theorem gaussian_halfspace_chance_constraint_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {a m : EuclideanSpace ℝ (Fin n)} {Plin : Matrix (Fin n) (Fin n) ℝ}
    (hvar : 0 ≤ a.ofLp ⬝ᵥ (Plin *ᵥ a.ofLp))
    (hX : ProbabilityTheory.HasLaw (fun ω ↦ inner ℝ a (X ω))
      (ProbabilityTheory.gaussianReal (inner ℝ a m)
        (a.ofLp ⬝ᵥ (Plin *ᵥ a.ofLp)).toNNReal) P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (c : ℝ) :
    p ≤ P.real {ω | inner ℝ a (X ω) ≤ c} ↔
      inner ℝ a m + stdNormalQuantile p * Real.sqrt (a.ofLp ⬝ᵥ (Plin *ᵥ a.ofLp)) ≤ c :=
  gaussianReal_prob_le_ge_iff hvar hX hp c

/-- Specialization of `gaussian_halfspace_chance_constraint_iff` when `Plin` is PSD. -/
theorem gaussian_halfspace_chance_constraint_iff_of_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (a m : EuclideanSpace ℝ (Fin n)) {Plin : Matrix (Fin n) (Fin n) ℝ} (hPlin : Plin.PosSemidef)
    (hX : ProbabilityTheory.HasLaw (fun ω ↦ inner ℝ a (X ω))
      (ProbabilityTheory.gaussianReal (inner ℝ a m)
        (a.ofLp ⬝ᵥ (Plin *ᵥ a.ofLp)).toNNReal) P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (c : ℝ) :
    p ≤ P.real {ω | inner ℝ a (X ω) ≤ c} ↔
      inner ℝ a m + stdNormalQuantile p * Real.sqrt (a.ofLp ⬝ᵥ (Plin *ᵥ a.ofLp)) ≤ c :=
  gaussian_halfspace_chance_constraint_iff (hPlin.dotProduct_mulVec_nonneg a.ofLp) hX hp c

/-! ### 5. Problem 6: Chance-Constrained Feedback Motion Planning (`\label{pb:mpProba}`) -/

/-- Radial feedback command variance $K_n \overline{P} K_n^\top$ (`Application.tex`,
lines 291–295). -/
def feedbackVariance (Plin : Matrix (Fin 5) (Fin 5) ℝ) (ν : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  (feedbackGainNorm ν).ofLp ⬝ᵥ (posVelCov Plin *ᵥ (feedbackGainNorm ν).ofLp)

/-- Definitional unfolding of `feedbackVariance`. -/
theorem feedbackVariance_def (Plin : Matrix (Fin 5) (Fin 5) ℝ) (ν : EuclideanSpace ℝ (Fin 10)) :
    feedbackVariance Plin ν =
      (feedbackGainNorm ν).ofLp ⬝ᵥ (posVelCov Plin *ᵥ (feedbackGainNorm ν).ofLp) := by rfl

/-- Evaluation of `feedbackVariance`. -/
@[simp, grind =]
theorem feedbackVariance_apply (Plin : Matrix (Fin 5) (Fin 5) ℝ) (ν : EuclideanSpace ℝ (Fin 10)) :
    feedbackVariance Plin ν =
      (feedbackGainNorm ν).ofLp ⬝ᵥ (posVelCov Plin *ᵥ (feedbackGainNorm ν).ofLp) := by rfl

/-- Nonnegativity of `feedbackVariance Plin ν` when `Plin` is positive semidefinite. -/
theorem feedbackVariance_nonneg {Plin : Matrix (Fin 5) (Fin 5) ℝ} (hP : Plin.PosSemidef)
    (ν : EuclideanSpace ℝ (Fin 10)) : 0 ≤ feedbackVariance Plin ν := by
  rw [feedbackVariance_def]; exact (posSemidef_posVelCov hP).dotProduct_mulVec_nonneg _

/-- Deterministic state constraints of **Problem 6 (`\label{pb:mpProba}`)** on `[0, tf]`
(`Application.tex`, lines 255, 291–293), including probability threshold `p ∈ Set.Ioo 0 1`,
thrust bounds `0 ≤ uMin ≤ uMax`, and positive semidefiniteness `(P t).PosSemidef` on `[0, tf]`. -/
def SatisfiesFeedbackChanceStateConstraints (uMin uMax p tf : ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (m : ℝ → EuclideanSpace ℝ (Fin 5))
    (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  p ∈ Set.Ioo 0 1 ∧ 0 ≤ uMin ∧ uMin ≤ uMax ∧
    ∀ t ∈ Set.Icc 0 tf,
      (P t).PosSemidef ∧
      stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
        uMax - feedbackRadialAmp (m t) (ν t) ∧
      stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
        feedbackRadialAmp (m t) (ν t) - uMin

/-- Definitional unfolding of `SatisfiesFeedbackChanceStateConstraints`. -/
theorem satisfiesFeedbackChanceStateConstraints_def (uMin uMax p tf : ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (m : ℝ → EuclideanSpace ℝ (Fin 5))
    (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) :
    SatisfiesFeedbackChanceStateConstraints uMin uMax p tf ν m P =
      (p ∈ Set.Ioo 0 1 ∧ 0 ≤ uMin ∧ uMin ≤ uMax ∧
        ∀ t ∈ Set.Icc 0 tf,
          (P t).PosSemidef ∧
          stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
            uMax - feedbackRadialAmp (m t) (ν t) ∧
          stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
            feedbackRadialAmp (m t) (ν t) - uMin) := by rfl

/-- Characterization of `SatisfiesFeedbackChanceStateConstraints`. -/
@[simp, grind =]
theorem satisfiesFeedbackChanceStateConstraints_iff {uMin uMax p tf : ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} {m : ℝ → EuclideanSpace ℝ (Fin 5)}
    {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    SatisfiesFeedbackChanceStateConstraints uMin uMax p tf ν m P ↔
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ uMin ∧ uMin ≤ uMax ∧
        ∀ t ∈ Set.Icc 0 tf,
          (P t).PosSemidef ∧
          stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
            uMax - feedbackRadialAmp (m t) (ν t) ∧
          stdNormalQuantile p * Real.sqrt (feedbackVariance (P t) (ν t)) ≤
            feedbackRadialAmp (m t) (ν t) - uMin := by rfl

/-- **Problem 6 (`\label{pb:mpProba}`) feasibility**: positive `(T, q, g₀)`, nonnegative `(σy, σz)`,
`(ν, tf, m, P)` solves `\eqref{eq:syslinFB}` with `poweredDescentDispersion σy σz` from `(m₀, P₀)`
to `landingTargetSet`, `(m t).ofLp 4 > 0` on `[0, tf]`, and
`SatisfiesFeedbackChanceStateConstraints`. -/
def IsChanceConstrainedFeedbackFeasible (T q g₀ uMin uMax p σy σz : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) (m : ℝ → EuclideanSpace ℝ (Fin 5))
    (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
    IsStatLinFeasible (poweredDescentFeedbackDrift T q g₀)
      (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ 0)
      Set.univ landingTargetSet tf m₀ P₀ ν m P ∧
    (∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4) ∧
    SatisfiesFeedbackChanceStateConstraints uMin uMax p tf ν m P

/-- Characterization of `IsChanceConstrainedFeedbackFeasible`. -/
@[simp, grind =]
theorem isChanceConstrainedFeedbackFeasible_iff {T q g₀ uMin uMax p σy σz : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 10)} {m : ℝ → EuclideanSpace ℝ (Fin 5)}
    {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P ↔
      0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
        IsStatLinFeasible (poweredDescentFeedbackDrift T q g₀)
          (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ 0)
          Set.univ landingTargetSet tf m₀ P₀ ν m P ∧
        (∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4) ∧
        SatisfiesFeedbackChanceStateConstraints uMin uMax p tf ν m P := by rfl

/-- Any `IsChanceConstrainedFeedbackFeasible` trajectory is `IsStatLinFeasible` for every
constant running covariance penalty `Q`. -/
theorem IsChanceConstrainedFeedbackFeasible.isStatLinFeasible
    {T q g₀ uMin uMax p σy σz : ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    IsStatLinFeasible (poweredDescentFeedbackDrift T q g₀)
      (poweredDescentDispersion σy σz) (fun _ _ ↦ 0) (fun _ ↦ Q)
      Set.univ landingTargetSet tf m₀ P₀ ν m P := by
  have hSL := h.2.2.2.2.2.1
  have htr := intervalIntegrable_trace_const_mul Q hSL.2.1.1 hSL.2.2.1.continuousOn_cov
  exact hSL.mono_cost (by simpa only [zero_add] using htr)

/-- Any `IsChanceConstrainedFeedbackFeasible` trajectory is `IsStatLinFeasible` for the
gain-regularized running cost `\eqref{eq:costCL}`. -/
theorem IsChanceConstrainedFeedbackFeasible.isStatLinFeasible_regularized
    {T q g₀ uMin uMax p σy σz : ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    IsStatLinFeasible (poweredDescentFeedbackDrift T q g₀)
      (poweredDescentDispersion σy σz)
      (fun _ v ↦ 2 * ‖feedbackGainNorm v‖ ^ 2 + ‖feedbackGainDir v‖ ^ 2)
      (fun _ ↦ Q) Set.univ landingTargetSet tf m₀ P₀ ν m P := by
  have hSL := h.2.2.2.2.2.1
  have hreg := intervalIntegrable_gainReg hSL.2.1.1 hSL.2.1.2.1
  have htr := intervalIntegrable_trace_const_mul Q hSL.2.1.1 hSL.2.2.1.continuousOn_cov
  exact hSL.mono_cost (hreg.add htr)

/-- **Problem 6 (`\label{pb:mpProba}`) optimality**: positive-semidefinite `(Qf, Q)` and joint
minimization of `poweredDescentDirectCost` over `(ν, tf, m, P)` satisfying
`IsChanceConstrainedFeedbackFeasible`. -/
def IsChanceConstrainedFeedbackOptimal (T q g₀ uMin uMax p σy σz : ℝ)
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (m₀ : EuclideanSpace ℝ (Fin 5))
    (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 10))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qf.PosSemidef ∧ Q.PosSemidef ∧
    IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P ∧
    ∀ tf' ν' m' P',
      IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf' ν' m' P' →
      poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P'

/-- Characterization of `IsChanceConstrainedFeedbackOptimal`. -/
@[simp, grind =]
theorem isChanceConstrainedFeedbackOptimal_iff {T q g₀ uMin uMax p σy σz : ℝ}
    {Qf Q : Matrix (Fin 5) (Fin 5) ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsChanceConstrainedFeedbackOptimal T q g₀ uMin uMax p σy σz Qf Q m₀ P₀ tf ν m P ↔
      Qf.PosSemidef ∧ Q.PosSemidef ∧
        IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P ∧
        ∀ tf' ν' m' P',
          IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf' ν' m' P' →
          poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P' := by
  rfl

/-- Gain-regularized Problem 6 optimality under `\eqref{eq:costCL}` (`Application.tex`,
line 345). -/
def IsRegularizedChanceConstrainedFeedbackOptimal (T q g₀ uMin uMax p σy σz : ℝ)
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (m₀ : EuclideanSpace ℝ (Fin 5))
    (P₀ : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 10))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qf.PosSemidef ∧ Q.PosSemidef ∧
    IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P ∧
    ∀ tf' ν' m' P',
      IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf' ν' m' P' →
      regularizedFeedbackCost Qf Q tf m P ν ≤ regularizedFeedbackCost Qf Q tf' m' P' ν'

/-- Characterization of `IsRegularizedChanceConstrainedFeedbackOptimal`. -/
@[simp, grind =]
theorem isRegularizedChanceConstrainedFeedbackOptimal_iff {T q g₀ uMin uMax p σy σz : ℝ}
    {Qf Q : Matrix (Fin 5) (Fin 5) ℝ} {m₀ : EuclideanSpace ℝ (Fin 5)}
    {P₀ : Matrix (Fin 5) (Fin 5) ℝ} {tf : ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 10)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsRegularizedChanceConstrainedFeedbackOptimal T q g₀ uMin uMax p σy σz Qf Q m₀ P₀ tf ν m P ↔
      Qf.PosSemidef ∧ Q.PosSemidef ∧
        IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf ν m P ∧
        ∀ tf' ν' m' P',
          IsChanceConstrainedFeedbackFeasible T q g₀ uMin uMax p σy σz m₀ P₀ tf' ν' m' P' →
          regularizedFeedbackCost Qf Q tf m P ν ≤
            regularizedFeedbackCost Qf Q tf' m' P' ν' := by rfl

/-! ### 6. Probability Guarantees, Counterexamples, and Non-Vacuity Witnesses -/

/-- **Conservative probability domination (`\label{eq:ctenormPb}`)**: when `0 ≤ uMin`, the signed
event `{ρ + K_n x̄ ∈ [uMin, uMax]}` implies `{‖u_{FB}(x, ν)‖ ∈ [uMin, uMax]}`. -/
theorem prob_feedbackRadialAmp_mem_Icc_le_prob_norm_feedbackLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {uMin : ℝ} (huMin : 0 ≤ uMin) (uMax : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} ≤
      P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax} := by
  refine measureReal_mono fun ω hω ↦ ?_
  change ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax
  rw [norm_feedbackLaw, abs_of_nonneg (huMin.trans hω.1)]; exact hω

/-- Equivalence between Problem 6's two state constraints at a fixed time and the pair of marginal
Gaussian half-space bounds. -/
theorem chanceStateConstraints_at_iff_marginal_probs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {uMin uMax p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {X : Ω → EuclideanSpace ℝ (Fin 5)} {m : EuclideanSpace ℝ (Fin 5)}
    {Pcov : Matrix (Fin 5) (Fin 5) ℝ} (hPcov : Pcov.PosSemidef) {ν : EuclideanSpace ℝ (Fin 10)}
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
      (ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
        (feedbackVariance Pcov ν).toNNReal) P) :
    (stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) ≤
        uMax - feedbackRadialAmp m ν ∧
      stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) ≤
        feedbackRadialAmp m ν - uMin) ↔
      (p ≤ P.real {ω | feedbackRadialAmp (X ω) ν ≤ uMax} ∧
        p ≤ P.real {ω | uMin ≤ feedbackRadialAmp (X ω) ν}) := by
  have hv := feedbackVariance_nonneg hPcov ν
  rw [gaussianReal_prob_le_ge_iff hv hLaw hp uMax, gaussianReal_prob_ge_ge_iff hv hLaw hp uMin]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- **Sharp Bonferroni lower bound for Problem 6**: Problem 6's state constraints at level `p`
imply signed interval and norm-annulus probabilities `≥ 2 * p - 1`. -/
theorem prob_norm_feedbackLaw_ge_two_mul_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {uMin uMax p : ℝ} (huMin : 0 ≤ uMin) (hp : p ∈ Set.Ioo 0 1)
    {X : Ω → EuclideanSpace ℝ (Fin 5)} {m : EuclideanSpace ℝ (Fin 5)}
    {Pcov : Matrix (Fin 5) (Fin 5) ℝ} (hPcov : Pcov.PosSemidef) {ν : EuclideanSpace ℝ (Fin 10)}
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
      (ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
        (feedbackVariance Pcov ν).toNNReal) P)
    (hc : stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) ≤
        uMax - feedbackRadialAmp m ν ∧
      stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) ≤
        feedbackRadialAmp m ν - uMin) :
    2 * p - 1 ≤ P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} ∧
      P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} ≤
        P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax} := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hhi, hlo⟩ := (chanceStateConstraints_at_iff_marginal_probs hp hPcov hLaw).mp hc
  let μg := ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
    (feedbackVariance Pcov ν).toNNReal
  rw [hLaw.measureReal_eq (p := fun z ↦ z ≤ uMax) measurableSet_Iic] at hhi
  rw [hLaw.measureReal_eq (p := fun z ↦ uMin ≤ z) measurableSet_Ici] at hlo
  have hIcc : P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} =
      μg.real (Set.Icc uMin uMax) :=
    hLaw.measureReal_eq (p := fun z ↦ z ∈ Set.Icc uMin uMax) measurableSet_Icc
  have hsum : μg.real (Set.Ici uMin ∪ Set.Iic uMax) + μg.real (Set.Icc uMin uMax) =
      μg.real (Set.Ici uMin) + μg.real (Set.Iic uMax) :=
    measureReal_union_add_inter measurableSet_Iic
  have hunion_le : μg.real (Set.Ici uMin ∪ Set.Iic uMax) ≤ 1 := by
    have h := measureReal_mono (μ := μg) (Set.subset_univ (Set.Ici uMin ∪ Set.Iic uMax))
    rwa [probReal_univ] at h
  refine ⟨?_, prob_feedbackRadialAmp_mem_Icc_le_prob_norm_feedbackLaw P huMin uMax X ν⟩
  rw [hIcc]; change p ≤ μg.real (Set.Iic uMax) at hhi; change p ≤ μg.real (Set.Ici uMin) at hlo
  linarith

/-- **Repaired `(1 + p) / 2` quantile guarantee**: replacing `stdNormalQuantile p` by
`stdNormalQuantile ((1 + p) / 2)` guarantees both signed interval and norm probabilities `≥ p`. -/
theorem prob_norm_feedbackLaw_ge_of_bonferroni_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {uMin uMax p : ℝ} (huMin : 0 ≤ uMin) (hp : p ∈ Set.Ioo 0 1)
    {X : Ω → EuclideanSpace ℝ (Fin 5)} {m : EuclideanSpace ℝ (Fin 5)}
    {Pcov : Matrix (Fin 5) (Fin 5) ℝ} (hPcov : Pcov.PosSemidef) {ν : EuclideanSpace ℝ (Fin 10)}
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
      (ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
        (feedbackVariance Pcov ν).toNNReal) P)
    (hc : stdNormalQuantile ((1 + p) / 2) * Real.sqrt (feedbackVariance Pcov ν) ≤
        uMax - feedbackRadialAmp m ν ∧
      stdNormalQuantile ((1 + p) / 2) * Real.sqrt (feedbackVariance Pcov ν) ≤
        feedbackRadialAmp m ν - uMin) :
    p ≤ P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} ∧
      p ≤ P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax} := by
  have hp' : (1 + p) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨h1, h2⟩ := prob_norm_feedbackLaw_ge_two_mul_sub_one huMin hp' hPcov hLaw hc
  exact ⟨by linarith, by linarith⟩

private lemma abs_mem_Icc_eq_union {uMin uMax : ℝ} (huMin : 0 < uMin) :
    {z : ℝ | |z| ∈ Set.Icc uMin uMax} = Set.Icc uMin uMax ∪ Set.Icc (-uMax) (-uMin) := by
  ext z; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_Icc]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hneg ↦ absurd hneg.2 (by linarith)⟩
  · rw [abs_of_neg hz]
    exact ⟨fun h ↦ Or.inr ⟨by linarith, by linarith⟩,
      fun h ↦ h.elim (fun hp ↦ absurd hp.1 (by linarith)) fun hn ↦ ⟨by linarith, by linarith⟩⟩

/-- Strict signed-versus-norm gap for any non-degenerate Gaussian radial command when
`0 < uMin < uMax`. -/
theorem prob_feedbackRadialAmp_lt_prob_norm_feedbackLaw_of_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {uMin uMax : ℝ}
    (huMin : 0 < uMin) (hab : uMin < uMax) {X : Ω → EuclideanSpace ℝ (Fin 5)}
    {ν : EuclideanSpace ℝ (Fin 10)} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hLaw : ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
      (ProbabilityTheory.gaussianReal μ v) P) :
    P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc uMin uMax} <
      P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax} := by
  have hnorm_eq : {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc uMin uMax} =
      {ω | |feedbackRadialAmp (X ω) ν| ∈ Set.Icc uMin uMax} := by ext ω; simp [norm_feedbackLaw]
  rw [hnorm_eq, hLaw.measureReal_eq (p := fun z ↦ z ∈ Set.Icc uMin uMax) measurableSet_Icc,
    hLaw.measureReal_eq (p := fun z ↦ |z| ∈ Set.Icc uMin uMax)
      (continuous_abs.measurable measurableSet_Icc)]
  change (ProbabilityTheory.gaussianReal μ v).real (Set.Icc uMin uMax) <
    (ProbabilityTheory.gaussianReal μ v).real {z : ℝ | |z| ∈ Set.Icc uMin uMax}
  have hdisj : Disjoint (Set.Icc uMin uMax) (Set.Icc (-uMax) (-uMin)) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by linarith [hz1.1, hz2.2]
  rw [abs_mem_Icc_eq_union huMin, measureReal_union hdisj measurableSet_Icc]
  suffices hpos : 0 < (ProbabilityTheory.gaussianReal μ v).real (Set.Icc (-uMax) (-uMin)) by
    linarith
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, measure_lt_top _ _⟩
  have hvol : volume (Set.Ioc (-uMax) (-uMin)) = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' μ hv
      (measure_mono_null Set.Ioc_subset_Icc_self h0)
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol; linarith

/-- **Counterexample 1 (`not_eq_prob_norm_feedbackLaw_signed`, Eq. `\label{eq:ctenormPb}`)**:
at Table 1 bounds $u_{\min} = 1/5$, $u_{\max} = 4/5$, $p = 99/100$, the equality in
`\eqref{eq:ctenormPb}` fails strictly for non-degenerate Gaussian state `X` (`ρ = 1/2, Kn = e₀`)
and flips threshold feasibility at `ρ = -1/2, Kn = 0` (`1 ≥ 99/100` vs `0 < 99/100`). -/
theorem not_eq_prob_norm_feedbackLaw_signed :
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let X : ℝ → EuclideanSpace ℝ (Fin 5) := fun ω ↦ EuclideanSpace.single 0 ω
    let ν₁ : EuclideanSpace ℝ (Fin 10) := mkFeedbackParam (1 / 2) 0 (EuclideanSpace.single 0 1) 0
    let ν₂ : EuclideanSpace ℝ (Fin 10) := mkFeedbackParam (-1 / 2) 0 0 0
    P.real {ω | feedbackRadialAmp (X ω) ν₁ ∈ Set.Icc (1 / 5) (4 / 5)} <
        P.real {ω | ‖feedbackLaw (X ω) ν₁‖ ∈ Set.Icc (1 / 5) (4 / 5)} ∧
      (99 / 100 ≤ P.real {ω | ‖feedbackLaw (X ω) ν₂‖ ∈ Set.Icc (1 / 5) (4 / 5)} ∧
        P.real {ω | feedbackRadialAmp (X ω) ν₂ ∈ Set.Icc (1 / 5) (4 / 5)} < 99 / 100) := by
  intro P X ν₁ ν₂
  have hamp₁ : (fun ω : ℝ ↦ feedbackRadialAmp (X ω) ν₁) = fun ω ↦ (1 / 2 : ℝ) + ω := by
    ext ω
    simp [X, ν₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
      Pi.single_apply]
  have hlaw₁ : ProbabilityTheory.HasLaw (fun ω : ℝ ↦ feedbackRadialAmp (X ω) ν₁)
      (ProbabilityTheory.gaussianReal (1 / 2) 1) P := by
    rw [hamp₁]
    simpa using ProbabilityTheory.gaussianReal_const_add
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) (1 / 2)
  refine ⟨prob_feedbackRadialAmp_lt_prob_norm_feedbackLaw_of_gaussian (by norm_num) (by norm_num)
    one_ne_zero hlaw₁, ?_, ?_⟩
  · have hset : {ω : ℝ | ‖feedbackLaw (X ω) ν₂‖ ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_univ, iff_true, norm_feedbackLaw, ν₂,
        feedbackRadialAmp_apply, feedbackRho_mkFeedbackParam, feedbackGainNorm_mkFeedbackParam,
        inner_zero_left, add_zero]; norm_num
    rw [hset, probReal_univ]; norm_num
  · have hset : {ω : ℝ | feedbackRadialAmp (X ω) ν₂ ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, ν₂,
        feedbackRadialAmp_apply, feedbackRho_mkFeedbackParam, feedbackGainNorm_mkFeedbackParam,
        inner_zero_left, add_zero, Set.mem_Icc]; norm_num
    rw [hset, measureReal_empty]; norm_num

/-- **Counterexample 2 (`not_joint_interval_prob_ge_p_from_two_marginal_constraints`, Problem 6 vs
`\label{eq:ctenormPb}`)**: for every `p ∈ Set.Ioo (1 / 2) 1`, at `uMin = 1 / 5`, `uMax = 4 / 5`,
both Problem 6 state constraints hold with equality on a 5D Gaussian state `(X, m, Pcov, ν)`, yet
both the signed interval probability (`= 2 * p - 1`) and the thrust-norm probability are `< p`. -/
theorem not_joint_interval_prob_ge_p_from_two_marginal_constraints {p : ℝ}
    (hp : p ∈ Set.Ioo (1 / 2) 1) :
    let q := stdNormalQuantile p
    let σ := (3 / 10 : ℝ) / q
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
    let X : ℝ → EuclideanSpace ℝ (Fin 5) := fun ω ↦ EuclideanSpace.single 0 ω
    let m : EuclideanSpace ℝ (Fin 5) := 0
    let Pcov : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![σ ^ 2, 0, 0, 0, 0]
    let ν : EuclideanSpace ℝ (Fin 10) := mkFeedbackParam (1 / 2) 0 (EuclideanSpace.single 0 1) 0
    Pcov.PosSemidef ∧
      ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
        (ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
          (feedbackVariance Pcov ν).toNNReal) P ∧
      (stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) =
          (4 / 5 : ℝ) - feedbackRadialAmp m ν ∧
        stdNormalQuantile p * Real.sqrt (feedbackVariance Pcov ν) =
          feedbackRadialAmp m ν - (1 / 5 : ℝ)) ∧
      P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc (1 / 5) (4 / 5)} = 2 * p - 1 ∧
      P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc (1 / 5) (4 / 5)} < p ∧
      P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc (1 / 5) (4 / 5)} < p := by
  intro q σ v P X m Pcov ν
  have hp01 : p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.1], hp.2⟩
  have hq : 0 < q := (stdNormalQuantile_pos_iff hp01).mpr hp.1
  have hσ : 0 < σ := div_pos (by norm_num) hq
  have hv_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_pos.ne' (congrArg NNReal.toReal h0)
  have hPcov : Pcov.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [sq_nonneg]
  have hpv0 : posVelVec (0 : EuclideanSpace ℝ (Fin 5)) = 0 := by ext i; simp
  have hm_amp : feedbackRadialAmp m ν = 1 / 2 := by simp [m, ν, hpv0]
  have hvar_eq : feedbackVariance Pcov ν = σ ^ 2 := by
    rw [feedbackVariance_def]
    simp [Pcov, ν, dotProduct, Matrix.mulVec]
  have hv_toNNReal : (feedbackVariance Pcov ν).toNNReal = v :=
    Subtype.ext (by rw [hvar_eq]; exact Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ))
  have hamp_X : (fun ω : ℝ ↦ feedbackRadialAmp (X ω) ν) = fun ω ↦ (1 / 2 : ℝ) + ω := by
    ext ω
    simp [X, ν, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
      Pi.single_apply]
  have hLaw : ProbabilityTheory.HasLaw (fun ω ↦ feedbackRadialAmp (X ω) ν)
      (ProbabilityTheory.gaussianReal (feedbackRadialAmp m ν)
        (feedbackVariance Pcov ν).toNNReal) P := by
    rw [hamp_X, hm_amp, hv_toNNReal]
    simpa [P] using ProbabilityTheory.gaussianReal_const_add
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 v)) (1 / 2)
  have hqσ : q * Real.sqrt (feedbackVariance Pcov ν) = 3 / 10 := by
    rw [hvar_eq, Real.sqrt_sq hσ.le, mul_div_cancel₀ _ hq.ne']
  let μg := ProbabilityTheory.gaussianReal (1 / 2) (σ ^ 2).toNNReal
  have hμg_eq : ProbabilityTheory.gaussianReal (1 / 2) v = μg :=
    congrArg (ProbabilityTheory.gaussianReal (1 / 2))
      (Subtype.ext (Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ))).symm
  have hnoatom : NullSingletonClass μg := by
    rw [← hμg_eq]; exact ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  have hcdf_hi : μg.real (Set.Iic (4 / 5)) = p := by
    rw [gaussianReal_measureReal_Iic hv_pos, Real.sqrt_sq hσ.le,
      show ((4 / 5 : ℝ) - 1 / 2) / σ = q by dsimp only [σ]; field_simp [hq.ne']; ring,
      cdf_gaussianReal_stdNormalQuantile hp01.1 hp01.2]
  have hcdf_lo : μg.real (Set.Iic (1 / 5)) = 1 - p := by
    rw [gaussianReal_measureReal_Iic hv_pos, Real.sqrt_sq hσ.le,
      show ((1 / 5 : ℝ) - 1 / 2) / σ = -q by dsimp only [σ]; field_simp [hq.ne']; ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile hp01.1 hp01.2]
  have hIio_lo : μg.real (Set.Iio (1 / 5)) = 1 - p := by
    have hs := measureReal_union (μ := μg) (by simp : Disjoint (Set.Iio (1 / 5 : ℝ)) {1 / 5})
      (measurableSet_singleton _)
    rw [Set.Iio_union_right, measureReal_def (μ := μg) {1 / 5}, measure_singleton,
      ENNReal.toReal_zero, add_zero] at hs
    linarith
  have hIcc_val : μg.real (Set.Icc (1 / 5) (4 / 5)) = 2 * p - 1 := by
    have hs := measureReal_union (μ := μg)
      (Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_le_of_gt hz1 hz2.1 :
        Disjoint (Set.Iio (1 / 5 : ℝ)) (Set.Icc (1 / 5) (4 / 5))) measurableSet_Icc
    rw [Set.Iio_union_Icc_eq_Iic (by norm_num), hcdf_hi, hIio_lo] at hs; linarith
  have hsigned_prob :
      P.real {ω | feedbackRadialAmp (X ω) ν ∈ Set.Icc (1 / 5) (4 / 5)} = 2 * p - 1 := by
    rw [hLaw.measureReal_eq (p := fun z ↦ z ∈ Set.Icc (1 / 5) (4 / 5)) measurableSet_Icc,
      hm_amp, hv_toNNReal, hμg_eq]; exact hIcc_val
  have hnorm_lt : P.real {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc (1 / 5) (4 / 5)} < p := by
    have hnorm_eq : {ω | ‖feedbackLaw (X ω) ν‖ ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)} =
        {ω | |feedbackRadialAmp (X ω) ν| ∈ Set.Icc (1 / 5) (4 / 5)} := by
      ext ω; simp [norm_feedbackLaw]
    rw [hnorm_eq, hLaw.measureReal_eq (p := fun z ↦ |z| ∈ Set.Icc (1 / 5) (4 / 5))
      (continuous_abs.measurable measurableSet_Icc), hm_amp, hv_toNNReal, hμg_eq]
    change μg.real {z : ℝ | |z| ∈ Set.Icc (1 / 5) (4 / 5)} < p
    have hdisj : Disjoint (Set.Icc (1 / 5 : ℝ) (4 / 5)) (Set.Icc (-(4 / 5)) (-(1 / 5))) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by linarith [hz1.1, hz2.2]
    rw [abs_mem_Icc_eq_union (by norm_num), measureReal_union hdisj measurableSet_Icc, hIcc_val]
    have hneg_le : μg.real (Set.Icc (-(4 / 5 : ℝ)) (-(1 / 5))) ≤ μg.real (Set.Iic (-(1 / 5))) :=
      measureReal_mono fun _ hz ↦ hz.2
    have hcdf_neg : μg.real (Set.Iic (-(1 / 5 : ℝ))) < 1 - p := by
      rw [gaussianReal_measureReal_Iic hv_pos, Real.sqrt_sq hσ.le,
        show ((-(1 / 5 : ℝ)) - 1 / 2) / σ = -(7 / 3) * q by
          dsimp only [σ]; field_simp [hq.ne']; ring]
      have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal (0 : ℝ) (v := 1) one_ne_zero
      exact (hmono (by linarith : -(7 / 3) * q < -q)).trans_eq
        ((TauCeti.Probability.cdf_gaussianReal_zero_one_neg q).trans
          (by rw [cdf_gaussianReal_stdNormalQuantile hp01.1 hp01.2]))
    linarith
  exact ⟨hPcov, hLaw, ⟨by rw [hm_amp]; linarith, by rw [hm_amp]; linarith⟩,
    hsigned_prob, by linarith [hp.2], hnorm_lt⟩

/-- **Table 1 Non-Vacuity Check (`Application.tex`, line 342; `plots/params.tex`)**:
on `tableOneInitMean`, `tableOneInitCov`, `tableOneUMin`, `tableOneUMax`, and `p = 99 / 100`,
midpoint zero-gain feedback `νMid` strictly satisfies `SatisfiesFeedbackChanceStateConstraints`
along every PSD covariance profile `(P t).PosSemidef`. -/
theorem tableOne_initial_chanceStateConstraints_strict :
    let νMid := mkFeedbackParam ((tableOneUMin + tableOneUMax) / 2) (Real.pi / 2) 0 0
    let νHalf := mkFeedbackParam (1 / 2) (Real.pi / 2) 0 0
    feedbackVariance tableOneInitCov νMid = 0 ∧
      stdNormalQuantile (99 / 100) * Real.sqrt (feedbackVariance tableOneInitCov νMid) <
        tableOneUMax - feedbackRadialAmp tableOneInitMean νMid ∧
      stdNormalQuantile (99 / 100) * Real.sqrt (feedbackVariance tableOneInitCov νMid) <
        feedbackRadialAmp tableOneInitMean νMid - tableOneUMin ∧
      (∀ (tf : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ),
        (∀ t ∈ Set.Icc 0 tf, (P t).PosSemidef) →
        SatisfiesFeedbackChanceStateConstraints tableOneUMin tableOneUMax (99 / 100) tf
          (fun _ ↦ νMid) m P) ∧
      (stdNormalQuantile (99 / 100) * Real.sqrt (feedbackVariance tableOneInitCov νHalf) <
          (4 / 5 : ℝ) - feedbackRadialAmp tableOneInitMean νHalf ∧
        stdNormalQuantile (99 / 100) * Real.sqrt (feedbackVariance tableOneInitCov νHalf) <
          feedbackRadialAmp tableOneInitMean νHalf - (1 / 5 : ℝ)) := by
  intro νMid νHalf
  have huMin : 0 ≤ tableOneUMin := tableOne_params_valid.2.2.2.1
  have hlt : tableOneUMin < tableOneUMax := tableOne_params_valid.2.2.2.2.1
  have hvarMid : ∀ Pmat : Matrix (Fin 5) (Fin 5) ℝ, feedbackVariance Pmat νMid = 0 :=
    fun _ ↦ by simp [νMid]
  have hampMid : ∀ x : EuclideanSpace ℝ (Fin 5),
      feedbackRadialAmp x νMid = (tableOneUMin + tableOneUMax) / 2 := fun _ ↦ by simp [νMid]
  have hvarHalf : feedbackVariance tableOneInitCov νHalf = 0 := by simp [νHalf]
  have hampHalf : feedbackRadialAmp tableOneInitMean νHalf = 1 / 2 := by simp [νHalf]
  refine ⟨hvarMid tableOneInitCov, ?_, ?_, fun tf m P hP ↦ ?_, ?_⟩
  · rw [hvarMid, Real.sqrt_zero, mul_zero, hampMid]; linarith
  · rw [hvarMid, Real.sqrt_zero, mul_zero, hampMid]; linarith
  · refine ⟨⟨by norm_num, by norm_num⟩, huMin, hlt.le, fun t ht ↦ ?_⟩
    rw [hvarMid, Real.sqrt_zero, mul_zero, hampMid]
    exact ⟨hP t ht, by linarith, by linarith⟩
  · rw [hvarHalf, Real.sqrt_zero, mul_zero, hampHalf]; constructor <;> norm_num

end arxiv_2303_01288

end Papers
