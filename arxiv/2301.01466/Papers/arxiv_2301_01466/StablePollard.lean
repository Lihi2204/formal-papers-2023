module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v1,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stable Distributions, Pollard's Representation, Feller's Proof, and Mixtures

This module formalizes Sections 1 and 2 of Nomvelo Karabo Sibisi, *A Probabilistic Perspective on
Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function*
(`arXiv:2301.01466v1`). It develops the one-sided $\alpha$-stable density $f_\alpha(x \mid t)$ and
distribution function $F_\alpha(x \mid t)$, the one-parameter Pollard (Mittag-Leffler) density
$p_\alpha$ and distribution $P_\alpha$, the duality $P_\alpha(t) = 1 - F_\alpha(t^{-1/\alpha})$,
Feller's two-dimensional Laplace transform derivation of Pollard's representation, the general
probabilistic mixture $M_\alpha(x) = \int_0^\infty F_\alpha(x \mid t)\,dG(t)$ with its Gamma and
exponential specializations, and the resulting complete monotonicity of $x \mapsto E_\alpha(-x)$ on
$(0, \infty)$ (with continuity on $[0, \infty)$) for $\alpha \in (0, 1]$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `stableDensity`, `stableCDF`: one-sided $\alpha$-stable density $f_\alpha(x \mid t)$ and
  distribution function $F_\alpha(x \mid t)$, with scaling laws `stableDensity_scale` and
  `stableCDF_scale` and Laplace transforms `laplace_stableDensity` and `laplace_stableCDF`.
* `pollardDensity`, `pollardCDF`, `pollardMeasure`: one-parameter Pollard density, CDF, and
  probability measure, with `pollardDensity_eq_stableDensity_one`,
  `pollardCDF_eq_integral_stableDensity_one`, `integral_pollardDensity_Ioi`,
  `isProbabilityMeasure_pollardMeasure`, and duality `pollardCDF_eq_one_sub_stableCDF`.
* `laplace_density_eq_mul_laplace_cdf`, `laplace_density_eq_integral_exp_neg_cdf`: integration by
  parts for Laplace transforms of nonnegative integrable densities on $(0, \infty)$.
* `laplace_one_sub_stableCDF_scale`, `feller_double_laplace_rhs`,
  `mittagLefflerOne_eq_feller_integral`: Feller's two-dimensional Laplace transform proof of
  Pollard's representation.
* `mittagLefflerOne_neg_eq_laplace_pollardDensity`,
  `mittagLefflerOne_neg_eq_integral_exp_neg_pollardCDF`,
  `mittagLefflerOne_neg_rpow_eq_integral_exp_neg_pollardCDF`,
  `mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity`,
  `alpha_mul_mittagLefflerOne_eq_integral_stableDensity`,
  `alpha_mul_mittagLefflerOne_neg_rpow_eq_integral`,
  `alpha_mul_mittagLefflerOne_neg_rpow_eq_integral_inv_rpow`: equivalent integral forms of
  Pollard's representation.
* `stableMixtureCDF`, `laplace_stableMixtureCDF`, `stableGammaMixtureCDF`,
  `laplace_stableGammaMixtureCDF`, `laplace_stableExpMixtureCDF`,
  `stableExpMixtureCDF_eq_one_sub_mittagLefflerOne`: probabilistic scale mixtures of the stable
  distribution and Gamma/exponential priors.
* `isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg`: complete monotonicity of
  $x \mapsto E_\alpha(-x)$ for $\alpha \in (0, 1]$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`):
* Section 1.1:
  `laplace_density_eq_mul_laplace_cdf`, `laplace_density_eq_integral_exp_neg_cdf`.
* Section 1.2 (`\label{sec:Pollard}`, `\label{eq:Pollarddensity}`–
  `\label{eq:LaplacePollardvariant}`):
  `stableDensity`, `stableCDF`, `pollardDensity`, `pollardCDF`, `pollardMeasure`,
  `pollardCDF_eq_one_sub_stableCDF`, `mittagLefflerOne_neg_eq_laplace_pollardDensity`,
  `mittagLefflerOne_neg_eq_integral_exp_neg_pollardCDF`,
  `mittagLefflerOne_neg_rpow_eq_integral_exp_neg_pollardCDF`,
  `alpha_mul_mittagLefflerOne_neg_rpow_eq_integral`,
  `alpha_mul_mittagLefflerOne_neg_rpow_eq_integral_inv_rpow`.
* Section 1.3 (`\label{sec:Feller}`, `\label{eq:FellerLaplace1}`–`\label{eq:Fellerdiagram}`):
  `laplace_one_sub_stableCDF_scale`, `feller_double_laplace_rhs`,
  `mittagLefflerOne_eq_feller_integral`.
* Section 2 (`\label{sec:probabilistic}`, `\label{eq:stablescaled}`–`\label{eq:MLBayes2}`):
  `stableDensity_scale`, `stableCDF_scale`, `laplace_stableCDF`, `stableMixtureCDF`,
  `laplace_stableMixtureCDF`, `stableGammaMixtureCDF`, `laplace_stableGammaMixtureCDF`,
  `laplace_stableExpMixtureCDF`, `stableExpMixtureCDF_eq_one_sub_mittagLefflerOne`,
  `pollardDensity_eq_stableDensity_one`, `pollardCDF_eq_integral_stableDensity_one`,
  `alpha_mul_mittagLefflerOne_eq_integral_stableDensity`,
  `mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity`,
  `isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Private Exponential & Change-of-Variables Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha

private lemma integrableOn_comp_mul_right_Ioi {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun u : ℝ ↦ f (u * c)) (Ioi 0) volume := by
  have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator f (u * c)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_mul_right' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hind.congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos hu hc]
  · have huc : ¬ 0 < u * c := fun h ↦ hu ((mul_pos_iff_of_pos_right hc).mp h)
    simp [hu, huc]

/-! ### Section 1: One-Sided α-Stable Density and Distribution Function -/

/-- One-sided $\alpha$-stable density $f_\alpha(x \mid t)$ conditioned on the scale parameter $t$,
realized via `ProbabilityTheory.stableSubDensity (2 * α) t x`. -/
noncomputable def stableDensity (α t x : ℝ) : ℝ :=
  ProbabilityTheory.stableSubDensity (2 * α) t x

/-- Definitional unfolding of `stableDensity`. -/
lemma stableDensity_def (α t x : ℝ) :
    stableDensity α t x = ProbabilityTheory.stableSubDensity (2 * α) t x := rfl

lemma stableDensity_nonneg (α t x : ℝ) : 0 ≤ stableDensity α t x :=
  stableSubDensity_nonneg (2 * α) t x

lemma stableDensity_pos_iff {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < stableDensity α t x ↔ 0 < x :=
  stableSubDensity_pos_iff (by linarith) (by linarith) ht

lemma stableDensity_of_nonpos_left (α : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    stableDensity α t x = 0 :=
  stableSubDensity_of_nonpos_left (2 * α) ht x

lemma stableDensity_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {x : ℝ} (hx : x ≤ 0) : stableDensity α t x = 0 :=
  stableSubDensity_of_nonpos_right (by linarith) (by linarith) t hx

/-- Continuity of $x \mapsto f_\alpha(x \mid t)$ on $\mathbb{R}$. -/
theorem continuous_stableDensity (α t : ℝ) : Continuous (stableDensity α t) :=
  continuous_stableSubDensity (2 * α) t

@[fun_prop]
theorem measurable_stableDensity (α t : ℝ) : Measurable (stableDensity α t) :=
  measurable_stableSubDensity (2 * α) t

theorem measurable_uncurry_stableDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (Function.uncurry (stableDensity α)) :=
  measurable_uncurry_stableSubDensity (by linarith) (by linarith)

theorem integrable_stableDensity (α t : ℝ) : Integrable (stableDensity α t) :=
  integrable_stableSubDensity (2 * α) t

theorem integrableOn_stableDensity (α t : ℝ) :
    IntegrableOn (stableDensity α t) (Ioi 0) volume :=
  integrableOn_stableSubDensity (2 * α) t

/-- Normalization $\int_0^\infty f_\alpha(x \mid t)\,dx = 1$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem integral_stableDensity_Ioi {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), stableDensity α t x = 1 :=
  setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) ht

/-- Laplace transform of the one-sided $\alpha$-stable density:
$\int_0^\infty e^{-s x} f_\alpha(x \mid t)\,dx = e^{-t s^\alpha}$ for $0 < \alpha < 1$, $t > 0$,
and $s \ge 0$. -/
theorem laplace_stableDensity {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableDensity α t x =
      Real.exp (-(t * s ^ α)) := by
  simpa only [stableDensity_def, show 2 * α / 2 = α by ring] using
    laplace_stableSubDensity (α := 2 * α) (t := t) (u := s) (by linarith) (by linarith) ht hs

/-- Pointwise scaling law of the one-sided $\alpha$-stable density:
$f_\alpha(x \mid t) = f_\alpha(x t^{-1/\alpha} \mid 1)\,t^{-1/\alpha}$ for $0 < \alpha < 1$,
$t > 0$, and $x \in \mathbb{R}$. -/
theorem stableDensity_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : ℝ) :
    stableDensity α t x = stableDensity α 1 (x * t ^ (-1 / α)) * t ^ (-1 / α) := by
  set c : ℝ := t ^ (-1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  rcases le_or_gt x 0 with hx | hx
  · rw [stableDensity_of_nonpos_right hα0 hα1 t hx,
      stableDensity_of_nonpos_right hα0 hα1 1 (mul_nonpos_of_nonpos_of_nonneg hx hc.le), zero_mul]
  · have hg_cont : ContinuousOn (fun u : ℝ ↦ stableDensity α 1 (u * c) * c) (Ioi 0) :=
      (((continuous_stableDensity α 1).comp (continuous_id.mul continuous_const)).mul
        continuous_const).continuousOn
    have hf_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(0 * u)) * stableDensity α t u) (Ioi 0) := by
      simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using integrableOn_stableDensity α t
    have hg_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-(0 * u)) * (stableDensity α 1 (u * c) * c)) (Ioi 0) := by
      have h0 : IntegrableOn (fun u : ℝ ↦ stableDensity α 1 (u * c) * c) (Ioi 0) volume :=
        (integrableOn_comp_mul_right_Ioi hc (integrableOn_stableDensity α 1)).mul_const c
      simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using h0
    have hlap : ∀ s ≥ (0 : ℝ),
        ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * stableDensity α t u =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (stableDensity α 1 (u * c) * c) := by
      intro s hs
      rw [laplace_stableDensity hα0 hα1 ht hs]
      have hchg := MeasureTheory.integral_comp_mul_right_Ioi
        (fun y : ℝ ↦ Real.exp (-((s * t ^ (1 / α)) * y)) * stableDensity α 1 y) 0 hc
      simp only [zero_mul, smul_eq_mul] at hchg
      have hct : t ^ (1 / α) * c = 1 := by
        dsimp only [c]; rw [← Real.rpow_add ht, show 1 / α + -1 / α = 0 by ring, Real.rpow_zero]
      have hpull : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (stableDensity α 1 (u * c) * c) =
          c * ∫ u in Ioi (0 : ℝ),
            Real.exp (-((s * t ^ (1 / α)) * (u * c))) * stableDensity α 1 (u * c) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        have harg : (s * t ^ (1 / α)) * (u * c) = s * u := by
          calc (s * t ^ (1 / α)) * (u * c) = s * u * (t ^ (1 / α) * c) := by ring
            _ = s * u := by rw [hct, mul_one]
        rw [harg]; ring
      rw [hpull, hchg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        laplace_stableDensity hα0 hα1 one_pos (mul_nonneg hs (Real.rpow_nonneg ht.le _)),
        one_mul, Real.mul_rpow hs (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, mul_comm (s ^ α) t]
    exact eq_of_laplace_eq_of_continuousOn (continuous_stableDensity α t).continuousOn
      hg_cont hf_int hg_int hlap hx

/-- Cumulative distribution function $F_\alpha(x \mid t) = \int_{-\infty}^x f_\alpha(u \mid t)\,du$
of the one-sided $\alpha$-stable distribution at scale $t$. -/
noncomputable def stableCDF (α t x : ℝ) : ℝ :=
  ∫ u in Iic x, stableDensity α t u

/-- Definitional unfolding of `stableCDF`. -/
lemma stableCDF_def (α t x : ℝ) :
    stableCDF α t x = ∫ u in Iic x, stableDensity α t u := rfl

lemma stableCDF_nonneg (α t x : ℝ) : 0 ≤ stableCDF α t x :=
  setIntegral_nonneg measurableSet_Iic fun u _ ↦ stableDensity_nonneg α t u

lemma stableCDF_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) {x : ℝ} (hx : x ≤ 0) :
    stableCDF α t x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hu ↦
    stableDensity_of_nonpos_right hα0 hα1 t (le_trans (mem_Iic.mp hu) hx)

@[simp]
lemma stableCDF_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) : stableCDF α t 0 = 0 :=
  stableCDF_of_nonpos hα0 hα1 t le_rfl

/-- For $x \ge 0$, $F_\alpha(x \mid t) = \int_0^x f_\alpha(u \mid t)\,du$. -/
theorem stableCDF_eq_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    stableCDF α t x = ∫ u in Ioc (0 : ℝ) x, stableDensity α t u := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) h2.1
  rw [stableCDF_def, ← Iic_union_Ioc_eq_Iic hx,
    setIntegral_union hdisj measurableSet_Ioc
      (integrable_stableDensity α t).integrableOn (integrable_stableDensity α t).integrableOn,
    show ∫ u in Iic (0 : ℝ), stableDensity α t u = 0 from stableCDF_zero hα0 hα1 t, zero_add]

lemma stableCDF_le_one {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : ℝ) :
    stableCDF α t x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [stableCDF_of_nonpos hα0 hα1 t hx]; exact zero_le_one
  · rw [stableCDF_eq_Ioc hα0 hα1 t hx.le, ← integral_stableDensity_Ioi hα0 hα1 ht]
    exact setIntegral_mono_set (integrableOn_stableDensity α t)
      (ae_of_all _ fun u ↦ stableDensity_nonneg α t u) (Eventually.of_forall fun _ hu ↦ hu.1)

/-- Monotonicity of $x \mapsto F_\alpha(x \mid t)$ on $\mathbb{R}$. -/
theorem monotone_stableCDF (α t : ℝ) : Monotone (stableCDF α t) := fun _ _ hxy ↦
  setIntegral_mono_set (integrable_stableDensity α t).integrableOn
    (ae_of_all _ fun u ↦ stableDensity_nonneg α t u)
    (Eventually.of_forall fun _ hu ↦ le_trans hu hxy)

/-- Continuity of $x \mapsto F_\alpha(x \mid t)$ on $\mathbb{R}$. -/
theorem continuous_stableCDF (α t : ℝ) : Continuous (stableCDF α t) := by
  have heq : stableCDF α t = fun x : ℝ ↦
      (∫ u in Iic (0 : ℝ), stableDensity α t u) + ∫ u in (0 : ℝ)..x, stableDensity α t u := by
    ext x; rw [stableCDF_def]
    rcases le_or_gt 0 x with hx | hx
    · have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) x) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) h2.1
      rw [intervalIntegral.integral_of_le hx, ← setIntegral_union hdisj measurableSet_Ioc
        (integrable_stableDensity α t).integrableOn (integrable_stableDensity α t).integrableOn,
        Iic_union_Ioc_eq_Iic hx]
    · have hdisj : Disjoint (Iic x) (Ioc x (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) h2.1
      rw [intervalIntegral.integral_of_ge hx.le, ← Iic_union_Ioc_eq_Iic hx.le,
        setIntegral_union hdisj measurableSet_Ioc
          (integrable_stableDensity α t).integrableOn (integrable_stableDensity α t).integrableOn]
      ring
  rw [heq]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ ↦ (integrable_stableDensity α t).intervalIntegrable) (0 : ℝ))

/-- Normalization at infinity: $\lim_{x \to +\infty} F_\alpha(x \mid t) = 1$. -/
theorem tendsto_stableCDF_atTop {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Tendsto (stableCDF α t) atTop (𝓝 1) := by
  have h0 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (f := stableDensity α t) (integrableOn_stableDensity α t) tendsto_id
  rw [integral_stableDensity_Ioi hα0 hα1 ht] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change ∫ u in (0 : ℝ)..x, stableDensity α t u = stableCDF α t x
  rw [intervalIntegral.integral_of_le hx, stableCDF_eq_Ioc hα0 hα1 t hx]

/-- Scaling law of the stable CDF: $F_\alpha(x \mid t) = F_\alpha(x t^{-1/\alpha} \mid 1)$ for
$0 < \alpha < 1$, $t > 0$, and $x \ge 0$. -/
theorem stableCDF_scale {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 ≤ x) :
    stableCDF α t x = stableCDF α 1 (x * t ^ (-1 / α)) := by
  set c : ℝ := t ^ (-1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  rw [stableCDF_eq_Ioc hα0 hα1 t hx, stableCDF_eq_Ioc hα0 hα1 1 (mul_nonneg hx hc.le)]
  have hcongr : ∫ u in Ioc (0 : ℝ) x, stableDensity α t u =
      ∫ u in Ioc (0 : ℝ) x, c * stableDensity α 1 (u * c) :=
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      rw [stableDensity_scale hα0 hα1 ht u, mul_comm]
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_of_le (mul_nonneg hx hc.le),
    intervalIntegral.integral_comp_mul_right (fun y : ℝ ↦ stableDensity α 1 y) hc.ne',
    zero_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Integration by parts for Laplace transforms of nonnegative integrable densities on
$(0, \infty)$: if $f \ge 0$ is integrable on $(0, \infty)$ and $F(t) = \int_0^t f(u)\,du$, then for
every $x > 0$, $\int_0^\infty e^{-x t} f(t)\,dt = x \int_0^\infty e^{-x t} F(t)\,dt$. -/
theorem laplace_density_eq_mul_laplace_cdf {f : ℝ → ℝ} (hf_nn : ∀ t, 0 < t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioi 0) volume) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * f t =
      x * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * ∫ u in Ioc (0 : ℝ) t, f u := by
  let g : ℝ → ℝ := fun u ↦ if 0 < u then f u else 0
  have hg_all : Integrable g volume := by
    have hind : (Ioi (0 : ℝ)).indicator g = g := by
      ext u; by_cases hu : 0 < u <;> simp [g, hu]
    rw [← hind, integrable_indicator_iff measurableSet_Ioi]
    exact hf_int.congr_fun (fun u hu ↦ by simp [g, mem_Ioi.mp hu]) measurableSet_Ioi
  let F : ℝ → ℝ := fun t ↦ ∫ u in Ioc (0 : ℝ) t, f u
  have hF_nn : ∀ t, 0 < t → 0 ≤ F t := fun t _ ↦
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hf_nn u hu.1
  have hF_le : ∀ t, 0 < t → F t ≤ ∫ u in Ioi (0 : ℝ), f u := fun t _ ↦
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
      (Eventually.of_forall fun _ hu ↦ hu.1)
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.congr
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_all.intervalIntegrable) 0).continuousOn
      fun t ht ↦ ?_
    change F t = ∫ u in (0 : ℝ)..t, g u
    rw [intervalIntegral.integral_of_le (mem_Ioi.mp ht).le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (ite_eq_left hu.1).symm
  have hF_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * F t) (Ioi 0) volume := by
    refine ((integrableOn_exp_neg_mul_Ioi hx).mul_const (∫ u in Ioi (0 : ℝ), f u)).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF_nn t (mem_Ioi.mp ht)))]
    exact mul_le_mul_of_nonneg_left (hF_le t (mem_Ioi.mp ht)) (Real.exp_pos _).le
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * f t) (Ioi 0) volume := by
    refine hf_int.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn t (mem_Ioi.mp ht)))]
    exact mul_le_of_le_one_left (hf_nn t (mem_Ioi.mp ht))
      (Real.exp_le_one_iff.mpr (by nlinarith [hx.le, (mem_Ioi.mp ht).le]))
  let K : ℝ → ℝ → ℝ≥0∞ := fun t u ↦
    ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (x * Real.exp (-(x * p.1)) * f p.2))) (t, u)
  have hK_meas : AEMeasurable (Function.uncurry K)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ x * Real.exp (-(x * p.1)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (Continuous.measurable (by fun_prop)).aemeasurable
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ f p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hf_int.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact ((h1.mul h2).ennreal_ofReal).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := lintegral_lintegral_swap hK_meas
  have hlhs_enn : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K t u =
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * f u) := by
    have hinner : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K t u =
        ENNReal.ofReal (Real.exp (-(x * u)) * f u) := fun u hu ↦ by
      have hfu : 0 ≤ f u := hf_nn u (mem_Ioi.mp hu)
      have hsub : ∫⁻ t in Ioi (0 : ℝ), K t u =
          ∫⁻ t in Ioi u, ENNReal.ofReal (x * Real.exp (-(x * t)) * f u) := by
        rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := u)),
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        congr 1; ext t; by_cases ht : u ≤ t
        · simp [K, ht, lt_of_lt_of_le (mem_Ioi.mp hu) ht]
        · simp [K, ht]
      rw [hsub, ← ofReal_integral_eq_lintegral_ofReal
        ((((integrableOn_exp_neg_mul_Ioi hx).mono_set
          (Ioi_subset_Ioi (mem_Ioi.mp hu).le)).const_mul x).mul_const (f u))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity)]
      congr 1; rw [integral_mul_const, integral_const_mul]
      have hshift := MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦ Real.exp (-y)) u hx
      simp only [smul_eq_mul] at hshift
      rw [hshift, integral_exp_neg_Ioi, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal hlhs_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (hf_nn u (mem_Ioi.mp hu)))]
  have hrhs_enn : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K t u =
      ENNReal.ofReal (x * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * F t) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K t u =
        ENNReal.ofReal (x * (Real.exp (-(x * t)) * F t)) := fun t _ ↦ by
      have hsub : ∫⁻ u in Ioi (0 : ℝ), K t u =
          ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (x * Real.exp (-(x * t)) * f u) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext u; by_cases hu : 0 < u <;> by_cases hut : u ≤ t <;> simp [K, hu, hut]
      rw [hsub, ← ofReal_integral_eq_lintegral_ofReal
        ((hf_int.mono_set Ioc_subset_Ioi_self).const_mul (x * Real.exp (-(x * t))))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) (hf_nn u hu.1)),
        integral_const_mul, mul_assoc]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hF_int.const_mul x)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg hx.le (mul_nonneg (Real.exp_pos _).le (hF_nn t (mem_Ioi.mp ht)))),
      integral_const_mul]
  rw [hrhs_enn, hlhs_enn] at hswap
  have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (hf_nn t (mem_Ioi.mp ht))
  have hrhs_nn : 0 ≤ x * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * F t :=
    mul_nonneg hx.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (hF_nn t (mem_Ioi.mp ht)))
  exact ((ENNReal.ofReal_eq_ofReal_iff hrhs_nn hlhs_nn).mp hswap).symm

/-- Rescaled integration-by-parts identity for Laplace transforms:
$\int_0^\infty e^{-x t} f(t)\,dt = \int_0^\infty e^{-t} F(t / x)\,dt$ for $x > 0$. -/
theorem laplace_density_eq_integral_exp_neg_cdf {f : ℝ → ℝ} (hf_nn : ∀ t, 0 < t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioi 0) volume) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * f t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ∫ u in Ioc (0 : ℝ) (t / x), f u := by
  rw [laplace_density_eq_mul_laplace_cdf hf_nn hf_int hx]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-s) * ∫ u in Ioc (0 : ℝ) (s / x), f u) 0 hx
  simp only [mul_zero, smul_eq_mul] at hchg
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * ∫ u in Ioc (0 : ℝ) t, f u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * ∫ u in Ioc (0 : ℝ) (x * t / x), f u :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_div_cancel_left₀ t hx.ne']
  rw [hcongr, hchg, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

/-- Laplace transform of the one-sided $\alpha$-stable CDF:
$\int_0^\infty e^{-s x} F_\alpha(x \mid t)\,dx = e^{-t s^\alpha} / s$ for $0 < \alpha < 1$,
$t > 0$, and $s > 0$. -/
theorem laplace_stableCDF {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableCDF α t x =
      Real.exp (-(t * s ^ α)) / s := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableCDF α t x =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * ∫ u in Ioc (0 : ℝ) x, stableDensity α t u :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [stableCDF_eq_Ioc hα0 hα1 t (mem_Ioi.mp hx).le]
  have hibp := laplace_density_eq_mul_laplace_cdf
    (f := stableDensity α t) (fun u _ ↦ stableDensity_nonneg α t u)
    (integrableOn_stableDensity α t) hs
  rw [laplace_stableDensity hα0 hα1 ht hs.le] at hibp
  rw [hcongr, eq_div_iff hs.ne', mul_comm]
  exact hibp.symm

/-! ### Section 1.2: One-Parameter Pollard Density, Distribution, and Duality -/

/-- One-parameter Pollard (Mittag-Leffler) probability density on $(0, \infty)$:
$p_\alpha(t) = \alpha^{-1} f_\alpha(t^{-1/\alpha}) t^{-1/\alpha - 1}$ for $t > 0$, extended by $0$
for $t \le 0$. -/
noncomputable def pollardDensity (α t : ℝ) : ℝ :=
  if 0 < t then α⁻¹ * stableDensity α 1 (t ^ (-1 / α)) * t ^ (-1 / α - 1) else 0

/-- Definitional unfolding of `pollardDensity`. -/
lemma pollardDensity_def (α t : ℝ) :
    pollardDensity α t =
      if 0 < t then α⁻¹ * stableDensity α 1 (t ^ (-1 / α)) * t ^ (-1 / α - 1) else 0 := rfl

@[simp]
lemma pollardDensity_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    pollardDensity α t = α⁻¹ * stableDensity α 1 (t ^ (-1 / α)) * t ^ (-1 / α - 1) :=
  ite_eq_left ht

@[simp]
lemma pollardDensity_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) : pollardDensity α t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- Scaled-density form of the Pollard density:
$p_\alpha(t) = \alpha^{-1} f_\alpha(1 \mid t) t^{-1}$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem pollardDensity_eq_stableDensity_one {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    pollardDensity α t = α⁻¹ * stableDensity α t 1 * t⁻¹ := by
  rw [pollardDensity_of_pos α ht, stableDensity_scale hα0 hα1 ht 1, one_mul,
    sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]; ring

lemma pollardDensity_nonneg {α : ℝ} (hα0 : 0 < α) (t : ℝ) : 0 ≤ pollardDensity α t := by
  rw [pollardDensity_def]
  split_ifs with ht
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hα0.le) (stableDensity_nonneg α 1 _))
      (Real.rpow_nonneg ht.le _)
  · exact le_rfl

/-- Continuity of $t \mapsto p_\alpha(t)$ on $(0, \infty)$. -/
theorem continuousOn_pollardDensity (α : ℝ) : ContinuousOn (pollardDensity α) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun t ht ↦ pollardDensity_of_pos α (mem_Ioi.mp ht))
  exact (continuousOn_const.mul ((continuous_stableDensity α 1).comp_continuousOn
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))).mul
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')

@[fun_prop]
theorem measurable_pollardDensity (α : ℝ) : Measurable (pollardDensity α) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul ((measurable_stableDensity α 1).comp
      (measurable_id.pow_const (-1 / α)))).mul (measurable_id.pow_const (-1 / α - 1)))
    measurable_const

/-- Cumulative distribution function $P_\alpha(t) = \int_0^t p_\alpha(u)\,du$ of the Pollard
(Mittag-Leffler) distribution for $t > 0$, extended by $0$ for $t \le 0$. -/
noncomputable def pollardCDF (α t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardDensity α u else 0

/-- Definitional unfolding of `pollardCDF`. -/
lemma pollardCDF_def (α t : ℝ) :
    pollardCDF α t = if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardDensity α u else 0 := rfl

@[simp]
lemma pollardCDF_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    pollardCDF α t = ∫ u in Ioc (0 : ℝ) t, pollardDensity α u :=
  ite_eq_left ht

@[simp]
lemma pollardCDF_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) : pollardCDF α t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- Probability measure on $\mathbb{R}$ with Pollard density $p_\alpha$. -/
noncomputable def pollardMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (pollardDensity α t))

/-- Definitional unfolding of `pollardMeasure`. -/
lemma pollardMeasure_def (α : ℝ) :
    pollardMeasure α = volume.withDensity (fun t ↦ ENNReal.ofReal (pollardDensity α t)) := rfl

/-- Integrability of the Pollard density $p_\alpha$ on $(0, \infty)$ for $\alpha > 0$. -/
theorem integrableOn_pollardDensity {α : ℝ} (hα0 : 0 < α) :
    IntegrableOn (pollardDensity α) (Ioi 0) volume := by
  have hp : -1 / α ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have h1 : IntegrableOn
      (fun u : ℝ ↦ (|-1 / α| * u ^ (-1 / α - 1)) • stableDensity α 1 (u ^ (-1 / α)))
      (Ioi 0) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_rpow_iff (stableDensity α 1) hp).mpr
      (integrableOn_stableDensity α 1)
  refine IntegrableOn.congr_fun h1 (fun u hu ↦ ?_) measurableSet_Ioi
  rw [pollardDensity_of_pos α (mem_Ioi.mp hu), smul_eq_mul, abs_div, abs_neg, abs_one,
    abs_of_pos hα0, one_div]; ring

/-- Normalization $\int_0^\infty p_\alpha(u)\,du = 1$ for $0 < \alpha < 1$. -/
theorem integral_pollardDensity_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ u in Ioi (0 : ℝ), pollardDensity α u = 1 := by
  have hp : -1 / α ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have hchg := MeasureTheory.integral_comp_rpow_Ioi (stableDensity α 1) hp
  rw [integral_stableDensity_Ioi hα0 hα1 one_pos] at hchg
  rw [← hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [pollardDensity_of_pos α (mem_Ioi.mp hu), smul_eq_mul, abs_div, abs_neg, abs_one,
    abs_of_pos hα0, one_div]; ring

/-- For $0 < \alpha < 1$, `pollardMeasure α` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_pollardMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (pollardMeasure α) where
  measure_univ := by
    rw [pollardMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : ∫⁻ t : ℝ, ENNReal.ofReal (pollardDensity α t) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (pollardDensity α t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext t; by_cases ht : 0 < t
      · simp [ht]
      · rw [indicator_of_notMem ht, pollardDensity_of_nonpos α (not_lt.mp ht), ENNReal.ofReal_zero]
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_pollardDensity hα0)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ pollardDensity_nonneg hα0 t),
      integral_pollardDensity_Ioi hα0 hα1, ENNReal.ofReal_one]

/-- Duality between the Pollard and one-sided $\alpha$-stable distribution functions:
$P_\alpha(t) = 1 - F_\alpha(t^{-1/\alpha} \mid 1)$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem pollardCDF_eq_one_sub_stableCDF {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    pollardCDF α t = 1 - stableCDF α 1 (t ^ (-1 / α)) := by
  set a : ℝ := t ^ (-1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hp : -1 / α ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have himg : (fun u : ℝ ↦ u ^ (-1 / α)) '' Ioc (0 : ℝ) t = Ici a := by
    ext y; constructor
    · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
      change a ≤ u ^ (-1 / α)
      have h1 : u ^ (-1 / α) = (u ^ (1 / α))⁻¹ := by rw [neg_div, Real.rpow_neg hu0.le]
      have h2 : a = (t ^ (1 / α))⁻¹ := by dsimp only [a]; rw [neg_div, Real.rpow_neg ht.le]
      rw [h1, h2]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _)
        (Real.rpow_le_rpow hu0.le hut (div_pos one_pos hα0).le)
    · intro hy
      have hy0 : 0 < y := lt_of_lt_of_le ha (mem_Ici.mp hy)
      refine ⟨y ^ (-α), ⟨Real.rpow_pos_of_pos hy0 _, ?_⟩, ?_⟩
      · have h1 : y ^ (-α) = (y ^ α)⁻¹ := Real.rpow_neg hy0.le α
        have h2 : t = (a ^ α)⁻¹ := by
          dsimp only [a]; rw [← Real.rpow_mul ht.le]
          have : -1 / α * α = -1 := by field_simp [hα0.ne']
          rw [this, Real.rpow_neg_one, inv_inv]
        rw [h1, h2]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hy hα0.le)
      · dsimp only
        rw [← Real.rpow_mul hy0.le]
        have : -α * (-1 / α) = 1 := by field_simp [hα0.ne']
        rw [this, Real.rpow_one]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
    (f := fun u : ℝ ↦ u ^ (-1 / α)) (f' := fun u : ℝ ↦ (-1 / α) * u ^ (-1 / α - 1))
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hp).mono fun _ hu ↦ hu.1.le) (stableDensity α 1)
  rw [himg, integral_Ici_eq_integral_Ioi] at hchg
  have hp_eq : pollardCDF α t = ∫ y in Ioi a, stableDensity α 1 y := by
    rw [pollardCDF_of_pos α ht, hchg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [pollardDensity_of_pos α hu.1, smul_eq_mul, abs_mul, abs_div, abs_neg, abs_one,
      abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), one_div]; ring
  rw [hp_eq]
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1.2) (mem_Ioi.mp h2)
  have hsum := setIntegral_union hdisj measurableSet_Ioi
    ((integrableOn_stableDensity α 1).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_stableDensity α 1).mono_set (Ioi_subset_Ioi ha.le))
  rw [Ioc_union_Ioi_eq_Ioi ha.le, integral_stableDensity_Ioi hα0 hα1 one_pos,
    ← stableCDF_eq_Ioc hα0 hα1 1 ha.le] at hsum
  linarith

/-! ### Section 1.3: Feller's Two-Dimensional Laplace Transform Proof -/

/-- First inner Laplace transform in Feller's proof:
$\int_0^\infty e^{-s x} (1 - F_\alpha(x t^{-1/\alpha} \mid 1))\,dx = s^{-1} - e^{-t s^\alpha}/s$
for $0 < \alpha < 1$, $t > 0$, and $s > 0$. -/
theorem laplace_one_sub_stableCDF_scale {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (1 - stableCDF α 1 (x * t ^ (-1 / α))) =
      1 / s - Real.exp (-(t * s ^ α)) / s := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (1 - stableCDF α 1 (x * t ^ (-1 / α))) =
      ∫ x in Ioi (0 : ℝ), (Real.exp (-(s * x)) - Real.exp (-(s * x)) * stableCDF α t x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [← stableCDF_scale hα0 hα1 ht (mem_Ioi.mp hx).le]; ring
  have hint1 := integrableOn_exp_neg_mul_Ioi hs
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * stableCDF α t x) (Ioi 0) volume := by
    refine hint1.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (continuous_stableCDF α t).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableCDF_nonneg α t x))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (stableCDF_le_one hα0 hα1 ht x)
  rw [hcongr, integral_sub hint1 hint2, integral_exp_neg_mul_Ioi hs,
    laplace_stableCDF hα0 hα1 ht hs, one_div]

/-- Second outer Laplace transform in Feller's proof:
$s^{-1} \int_0^\infty e^{-\lambda t} (1 - e^{-t s^\alpha})\,dt = \lambda^{-1} s^{\alpha - 1} /
(\lambda + s^\alpha)$ for $\alpha \in \mathbb{R}$, $\lambda > 0$, and $s > 0$. -/
theorem feller_double_laplace_rhs {α lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    s⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - Real.exp (-(t * s ^ α))) =
      lam⁻¹ * (s ^ (α - 1) / (lam + s ^ α)) := by
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - Real.exp (-(t * s ^ α))) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(lam * t)) - Real.exp (-((lam + s ^ α) * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hcongr, integral_sub (integrableOn_exp_neg_mul_Ioi hlam) (integrableOn_exp_neg_mul_Ioi hrate),
    integral_exp_neg_mul_Ioi hlam, integral_exp_neg_mul_Ioi hrate]
  have hpow : s⁻¹ * s ^ α = s ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; ring
  calc s⁻¹ * (lam⁻¹ - (lam + s ^ α)⁻¹)
      = lam⁻¹ * ((s⁻¹ * s ^ α) / (lam + s ^ α)) := by field_simp [hs.ne', hlam.ne', hrate.ne']; ring
    _ = lam⁻¹ * (s ^ (α - 1) / (lam + s ^ α)) := by rw [hpow]

private lemma measurable_uncurry_stableCDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (Function.uncurry (stableCDF α)) := by
  have hker : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (if p.2 ≤ p.1.2 then stableDensity α p.1.1 p.2 else 0)) := by
    have hdens : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ stableDensity α p.1.1 p.2) :=
      (measurable_uncurry_stableDensity hα0 hα1).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hdens.ite (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
      measurable_const).ennreal_ofReal
  have heq : Function.uncurry (stableCDF α) = fun q : ℝ × ℝ ↦
      (∫⁻ u : ℝ, ENNReal.ofReal (if u ≤ q.2 then stableDensity α q.1 u else 0)).toReal := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, stableCDF_def]
    have hsub : ∫⁻ u : ℝ, ENNReal.ofReal (if u ≤ x then stableDensity α t u else 0) =
        ∫⁻ u in Iic x, ENNReal.ofReal (stableDensity α t u) := by
      rw [← lintegral_indicator measurableSet_Iic]
      congr 1; ext u; by_cases hu : u ≤ x <;> simp [hu]
    rw [hsub, ← ofReal_integral_eq_lintegral_ofReal (integrable_stableDensity α t).integrableOn
      (ae_of_all _ fun u ↦ stableDensity_nonneg α t u),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        fun u _ ↦ stableDensity_nonneg α t u)]
  rw [heq]; exact (hker.lintegral_prod_right').ennreal_toReal

/-- Feller's integral representation of $E_\alpha(-\lambda x^\alpha)$:
$E_\alpha(-\lambda x^\alpha) = \lambda \int_0^\infty e^{-\lambda t}(1 - F_\alpha(x \mid t))\,dt$
for $0 < \alpha < 1$, $\lambda > 0$, and $x \ge 0$, proved via Fubini's theorem and Lerch's
uniqueness theorem matching Feller's two-dimensional Laplace transform diagram. -/
theorem mittagLefflerOne_eq_feller_integral {α lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (-lam * x ^ α) =
      lam * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - stableCDF α t x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero]
    have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - stableCDF α t 0) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [stableCDF_zero hα0 hα1 t, sub_zero, mul_one]
    rw [hcongr, integral_exp_neg_mul_Ioi hlam, mul_inv_cancel₀ hlam.ne']
  · let f : ℝ → ℝ := fun u ↦ lam⁻¹ * Real.mittagLefflerOne α (-lam * u ^ α)
    let g : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - stableCDF α t u)
    have hf_cont : ContinuousOn f (Ioi 0) :=
      continuousOn_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦
          Or.inl (mem_Ioi.mp hu).ne')))
    have hg_cont : ContinuousOn g (Ioi 0) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun t : ℝ ↦ Real.exp (-(lam * t))) ?_ ?_ (integrableOn_exp_neg_mul_Ioi hlam) ?_
      · intro u _
        exact ((Continuous.measurable (by fun_prop)).mul
          (measurable_const.sub ((measurable_uncurry_stableCDF hα0 hα1).comp
            (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
      · intro u _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : 0 ≤ 1 - stableCDF α t u :=
          sub_nonneg.mpr (stableCDF_le_one hα0 hα1 (mem_Ioi.mp ht) u)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [stableCDF_nonneg α t u])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        exact continuousOn_const.mul
          (continuousOn_const.sub (continuous_stableCDF α t).continuousOn)
    set s₀ : ℝ := (lam + 1) ^ (1 / α) + 1
    have hs₀_pos : 0 < s₀ :=
      add_pos (Real.rpow_pos_of_pos (by linarith) _) one_pos
    have hbound : ∀ s ≥ s₀, |-lam| < s ^ α := fun s hs ↦ by
      rw [abs_neg, abs_of_pos hlam]
      have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by linarith) _).le
        (by linarith : (lam + 1) ^ (1 / α) < s) hα0
      have hinv : ((lam + 1) ^ (1 / α)) ^ α = lam + 1 := by
        rw [← Real.rpow_mul (by linarith : 0 ≤ lam + 1), one_div_mul_cancel hα0.ne', Real.rpow_one]
      linarith
    have hf_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * f u) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        ((Real.integrableOn_exp_neg_mul_mittagLefflerOne (w := -lam) hα0 hs₀_pos
          (hbound s₀ le_rfl)).const_mul lam⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only [f]; rw [← neg_mul s₀ u]; ring
    have hg_le : ∀ u > (0 : ℝ), 0 ≤ g u ∧ g u ≤ lam⁻¹ := fun u _ ↦ by
      refine ⟨setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.mpr (stableCDF_le_one hα0 hα1 (mem_Ioi.mp ht) u)),
        ?_⟩
      rw [← integral_exp_neg_mul_Ioi hlam]
      have hint_t : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(lam * t)) * (1 - stableCDF α t u)) (Ioi 0) volume := by
        refine (integrableOn_exp_neg_mul_Ioi hlam).mono'
          (((Continuous.measurable (by fun_prop)).mul
            (measurable_const.sub ((measurable_uncurry_stableCDF hα0 hα1).comp
              (measurable_id.prodMk measurable_const)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : 0 ≤ 1 - stableCDF α t u :=
          sub_nonneg.mpr (stableCDF_le_one hα0 hα1 (mem_Ioi.mp ht) u)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [stableCDF_nonneg α t u])
      exact setIntegral_mono_on hint_t (integrableOn_exp_neg_mul_Ioi hlam) measurableSet_Ioi
        fun t _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le
          (by linarith [stableCDF_nonneg α t u])
    have hg_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * g u) (Ioi 0) volume := by
      refine ((integrableOn_exp_neg_mul_Ioi hs₀_pos).mul_const lam⁻¹).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hg_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hgu := hg_le u (mem_Ioi.mp hu)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgu.1)]
      exact mul_le_mul_of_nonneg_left hgu.2 (Real.exp_pos _).le
    have hlap : ∀ s ≥ s₀,
        ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * f u =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * g u := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs
      have hlhs : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * f u =
          lam⁻¹ * (s ^ (α - 1) / (lam + s ^ α)) := by
        have hpull : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * f u =
            lam⁻¹ * ∫ u in Ioi (0 : ℝ),
              Real.exp (-s * u) * Real.mittagLefflerOne α (-lam * u ^ α) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          dsimp only [f]; rw [← neg_mul s u]; ring
        rw [hpull, Real.integral_exp_neg_mul_mittagLefflerOne hα0 hs_pos (hbound s hs),
          sub_neg_eq_add, add_comm (s ^ α) lam]
      let H : ℝ → ℝ → ℝ := fun u t ↦
        Real.exp (-(s * u)) * (Real.exp (-(lam * t)) * (1 - stableCDF α t u))
      have hjoint : Integrable (Function.uncurry H)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hdom := (integrableOn_exp_neg_mul_Ioi hs_pos).mul_prod
          (integrableOn_exp_neg_mul_Ioi hlam)
        have hm : Measurable (Function.uncurry H) :=
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
            ((Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg).mul
              (measurable_const.sub ((measurable_uncurry_stableCDF hα0 hα1).comp measurable_swap)))
        refine hdom.mono' hm.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        have hnn : 0 ≤ 1 - stableCDF α p.2 p.1 :=
          sub_nonneg.mpr (stableCDF_le_one hα0 hα1 (mem_Ioi.mp hp.2) p.1)
        change ‖Real.exp (-(s * p.1)) *
          (Real.exp (-(lam * p.2)) * (1 - stableCDF α p.2 p.1))‖ ≤ _
        rw [Real.norm_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hnn)), ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (by linarith [stableCDF_nonneg α p.2 p.1])
      have hrhs_pull : ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * g u =
          ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H u t :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (integral_const_mul _ _).symm
      rw [hlhs, hrhs_pull, MeasureTheory.integral_integral_swap hjoint]
      have hinner : ∀ t ∈ Ioi (0 : ℝ),
          ∫ u in Ioi (0 : ℝ), H u t =
            s⁻¹ * (Real.exp (-(lam * t)) * (1 - Real.exp (-(t * s ^ α)))) := fun t ht ↦ by
        have ht0 : 0 < t := mem_Ioi.mp ht
        have h1 : ∫ u in Ioi (0 : ℝ), H u t =
            Real.exp (-(lam * t)) *
              ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (1 - stableCDF α 1 (u * t ^ (-1 / α))) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          dsimp only [H]; rw [stableCDF_scale hα0 hα1 ht0 (mem_Ioi.mp hu).le]; ring
        rw [h1, laplace_one_sub_stableCDF_scale hα0 hα1 ht0 hs_pos]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
        feller_double_laplace_rhs hlam hs_pos]
    have heq := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap hx_pos
    dsimp only [f, g] at heq
    rw [← mul_inv_cancel_left₀ hlam.ne' (Real.mittagLefflerOne α (-lam * x ^ α)), heq]

/-! ### Equivalent Integral Forms of Pollard's Representation -/

/-- Pollard's Laplace-transform representation of the one-parameter Mittag-Leffler function:
$E_\alpha(-x) = \int_0^\infty e^{-x t} p_\alpha(t)\,dt$ for $0 < \alpha < 1$ and $x \ge 0$. -/
theorem mittagLefflerOne_neg_eq_laplace_pollardDensity {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (-x) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * pollardDensity α t := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [integral_pollardDensity_Ioi hα0 hα1]
  · set y : ℝ := x ^ (1 / α)
    have hy : 0 < y := Real.rpow_pos_of_pos hx_pos _
    have hyα : y ^ α = x := by
      dsimp only [y]; rw [← Real.rpow_mul hx_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hfeller := mittagLefflerOne_eq_feller_integral hα0 hα1 one_pos hy.le
    rw [neg_one_mul, hyα, one_mul] at hfeller
    rw [hfeller, laplace_density_eq_integral_exp_neg_cdf (fun t _ ↦ pollardDensity_nonneg hα0 t)
      (integrableOn_pollardDensity hα0) hx_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have htx : 0 < t / x := div_pos ht0 hx_pos
    rw [← pollardCDF_of_pos α htx, pollardCDF_eq_one_sub_stableCDF hα0 hα1 htx,
      stableCDF_scale hα0 hα1 ht0 hy.le, one_mul]
    congr 2
    rw [Real.div_rpow ht0.le hx_pos.le, neg_div, Real.rpow_neg hx_pos.le, div_inv_eq_mul, mul_comm]

/-- Scaled Pollard Laplace representation:
$E_\alpha(-\lambda x^\alpha) = \int_0^\infty e^{-\lambda x^\alpha u} p_\alpha(u)\,du$ for
$0 < \alpha < 1$, $\lambda > 0$, and $x \ge 0$. -/
theorem mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity {α lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (-lam * x ^ α) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * x ^ α * u)) * pollardDensity α u := by
  simpa only [neg_mul] using
    mittagLefflerOne_neg_eq_laplace_pollardDensity hα0 hα1
      (mul_nonneg hlam.le (Real.rpow_nonneg hx α))

/-- Bayesian/scaled-density integral representation of the Mittag-Leffler function:
$\alpha E_\alpha(-\lambda x^\alpha) = x \int_0^\infty f_\alpha(x \mid t)\,t^{-1} e^{-\lambda t}\,dt$
for $0 < \alpha < 1$, $\lambda > 0$, and $x > 0$. -/
theorem alpha_mul_mittagLefflerOne_eq_integral_stableDensity {α lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hx : 0 < x) :
    α * Real.mittagLefflerOne α (-lam * x ^ α) =
      x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)) := by
  rw [mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity hα0 hα1 hlam hx.le]
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ Real.exp (-(lam * t)) * stableDensity α t x * t⁻¹) 0 hxα
  simp only [mul_zero, smul_eq_mul] at hchg
  have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * x ^ α * u)) * pollardDensity α u =
      α⁻¹ * x * (x ^ α * ∫ u in Ioi (0 : ℝ),
        Real.exp (-(lam * (x ^ α * u))) * stableDensity α (x ^ α * u) x * (x ^ α * u)⁻¹) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hxu0 : 0 < x ^ α * u := mul_pos hxα hu0
    rw [pollardDensity_of_pos α hu0, stableDensity_scale hα0 hα1 hxu0 x]
    have hpow1 : (x ^ α * u) ^ (-1 / α) = x⁻¹ * u ^ (-1 / α) := by
      rw [Real.mul_rpow hxα.le hu0.le, ← Real.rpow_mul hx.le]
      have : α * (-1 / α) = -1 := by field_simp [hα0.ne']
      rw [this, Real.rpow_neg_one]
    have harg : x * (x ^ α * u) ^ (-1 / α) = u ^ (-1 / α) := by
      rw [hpow1, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    have hpow2 : u ^ (-1 / α - 1) = u ^ (-1 / α) * u⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_neg_one]
    rw [harg, hpow1, hpow2, mul_inv]
    field_simp [hα0.ne', hx.ne', hxα.ne', hu0.ne']
  rw [hcongr, hchg, ← mul_assoc (x ^ α), mul_inv_cancel₀ hxα.ne', one_mul, ← mul_assoc α,
    ← mul_assoc α, mul_inv_cancel₀ hα0.ne', one_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Pollard's rescaled integral identity:
$\alpha E_\alpha(-x^\alpha) = x \int_0^\infty e^{-t} f_\alpha(x t^{-1/\alpha} \mid 1)
t^{-1/\alpha - 1}\,dt$ for $0 < \alpha < 1$ and $x > 0$. -/
theorem alpha_mul_mittagLefflerOne_neg_rpow_eq_integral {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    α * Real.mittagLefflerOne α (-x ^ α) =
      x * ∫ t in Ioi (0 : ℝ),
        Real.exp (-t) * stableDensity α 1 (x * t ^ (-1 / α)) * t ^ (-1 / α - 1) := by
  have h := alpha_mul_mittagLefflerOne_eq_integral_stableDensity hα0 hα1 one_pos hx
  rw [neg_one_mul] at h
  rw [h]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [stableDensity_scale hα0 hα1 ht0 x, one_mul, sub_eq_add_neg, Real.rpow_add ht0,
    Real.rpow_neg_one]; ring

/-! ### Section 2: Probabilistic Mixture Method and Complete Monotonicity -/

/-- Marginal (mixture) distribution function $M_\alpha(x) = \int_0^\infty F_\alpha(x \mid t)\,dG(t)$
obtained by mixing the scale parameter $t$ of the one-sided $\alpha$-stable CDF against a prior
measure $G$ on $\mathbb{R}$. -/
noncomputable def stableMixtureCDF (α : ℝ) (G : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), stableCDF α t x ∂G

/-- Definitional unfolding of `stableMixtureCDF`. -/
lemma stableMixtureCDF_def (α : ℝ) (G : Measure ℝ) (x : ℝ) :
    stableMixtureCDF α G x = ∫ t in Ioi (0 : ℝ), stableCDF α t x ∂G := rfl

/-- Laplace transform of the stable scale mixture: for any finite measure $G$ on $\mathbb{R}$,
$0 < \alpha < 1$, and $s > 0$,
$\int_0^\infty e^{-s x} M_\alpha(x)\,dx = s^{-1} \int_0^\infty e^{-t s^\alpha}\,dG(t)$. -/
theorem laplace_stableMixtureCDF {α s : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableMixtureCDF α G x =
      s⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * s ^ α)) ∂G := by
  let H : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-(s * x)) * stableCDF α t x
  have hjoint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (G.restrict (Ioi (0 : ℝ)))) := by
    have hdom := (integrableOn_exp_neg_mul_Ioi hs).mul_prod
      (integrable_const (1 : ℝ) (μ := G.restrict (Ioi (0 : ℝ))))
    have hm : Measurable (Function.uncurry H) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
        ((measurable_uncurry_stableCDF hα0 hα1).comp measurable_swap)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    change ‖Real.exp (-(s * p.1)) * stableCDF α p.2 p.1‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableCDF_nonneg α p.2 p.1)), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (stableCDF_le_one hα0 hα1 (mem_Ioi.mp hp.2) p.1)
  have hlhs : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableMixtureCDF α G x =
      ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H x t ∂G :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [stableMixtureCDF_def, integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hjoint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [laplace_stableCDF hα0 hα1 (mem_Ioi.mp ht) hs, div_eq_inv_mul]

/-- Gamma-prior stable mixture distribution function
$M_\alpha(x \mid \mu, \lambda) = \int_0^\infty F_\alpha(x \mid t)\,dG(t \mid \mu, \lambda)$ using
Mathlib's `ProbabilityTheory.gammaMeasure μ lam`. -/
noncomputable def stableGammaMixtureCDF (α μ lam x : ℝ) : ℝ :=
  stableMixtureCDF α (gammaMeasure μ lam) x

/-- Definitional unfolding of `stableGammaMixtureCDF`. -/
lemma stableGammaMixtureCDF_def (α μ lam x : ℝ) :
    stableGammaMixtureCDF α μ lam x = stableMixtureCDF α (gammaMeasure μ lam) x := rfl

private lemma setIntegral_gammaMeasure_Ioi {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t ∂gammaMeasure μ lam =
      ∫ t in Ioi (0 : ℝ), f t * (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
  rw [gammaMeasure, restrict_withDensity measurableSet_Ioi,
    show gammaPDF μ lam = fun t ↦ ENNReal.ofReal (gammaPDFReal μ lam t) from rfl,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_gammaPDFReal μ lam).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hμ hlam t), smul_eq_mul, mul_comm,
    gammaPDFReal, ite_eq_left (mem_Ioi.mp ht).le]

/-- Laplace transform of the Gamma-prior stable mixture:
$\int_0^\infty e^{-s x} M_\alpha(x \mid \mu, \lambda)\,dx =
s^{-1} (\lambda / (\lambda + s^\alpha))^\mu$ for $0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$,
and $s > 0$. -/
theorem laplace_stableGammaMixtureCDF {α μ lam s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableGammaMixtureCDF α μ lam x =
      s⁻¹ * (lam / (lam + s ^ α)) ^ μ := by
  have _ : IsProbabilityMeasure (gammaMeasure μ lam) := isProbabilityMeasure_gammaMeasure hμ hlam
  rw [show (fun x ↦ Real.exp (-(s * x)) * stableGammaMixtureCDF α μ lam x) =
      fun x ↦ Real.exp (-(s * x)) * stableMixtureCDF α (gammaMeasure μ lam) x from rfl,
    laplace_stableMixtureCDF hα0 hα1 hs, setIntegral_gammaMeasure_Ioi hμ hlam]
  congr 1
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have hpull : ∫ t in Ioi (0 : ℝ),
      Real.exp (-(t * s ^ α)) *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) =
      (lam ^ μ / Real.Gamma μ) *
        ∫ t in Ioi (0 : ℝ), t ^ (μ - 1) * Real.exp (-((lam + s ^ α) * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp : Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)) =
        Real.exp (-((lam + s ^ α) * t)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(t * s ^ α)) * (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))
        = lam ^ μ / Real.Gamma μ * (t ^ (μ - 1) *
            (Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)))) := by ring
      _ = lam ^ μ / Real.Gamma μ * (t ^ (μ - 1) * Real.exp (-((lam + s ^ α) * t))) := by rw [hexp]
  rw [hpull, Real.integral_rpow_mul_exp_neg_mul_Ioi hμ hrate,
    Real.div_rpow zero_le_one hrate.le, Real.one_rpow, Real.div_rpow hlam.le hrate.le]
  field_simp [(Real.Gamma_pos_of_pos hμ).ne', (Real.rpow_pos_of_pos hrate μ).ne']

/-- Exponential-prior specialization ($\mu = 1$):
$M_\alpha(x \mid 1, \lambda) = 1 - E_\alpha(-\lambda x^\alpha)$ for $0 < \alpha < 1$,
$\lambda > 0$, and $x \ge 0$. -/
theorem stableExpMixtureCDF_eq_one_sub_mittagLefflerOne {α lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hx : 0 ≤ x) :
    stableGammaMixtureCDF α 1 lam x = 1 - Real.mittagLefflerOne α (-lam * x ^ α) := by
  rw [stableGammaMixtureCDF_def, stableMixtureCDF_def,
    setIntegral_gammaMeasure_Ioi one_pos hlam,
    mittagLefflerOne_eq_feller_integral hα0 hα1 hlam hx]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      stableCDF α t x *
        (lam ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) * Real.exp (-(lam * t))) =
      lam * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * stableCDF α t x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]; ring
  rw [hcongr]
  have hint1 := integrableOn_exp_neg_mul_Ioi hlam
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * stableCDF α t x) (Ioi 0) volume := by
    refine hint1.mono'
      (((Continuous.measurable (by fun_prop)).mul
        ((measurable_uncurry_stableCDF hα0 hα1).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableCDF_nonneg α t x))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (stableCDF_le_one hα0 hα1 (mem_Ioi.mp ht) x)
  have hsub : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - stableCDF α t x) =
      lam⁻¹ - ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * stableCDF α t x := by
    have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (1 - stableCDF α t x) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(lam * t)) - Real.exp (-(lam * t)) * stableCDF α t x) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsplit, integral_sub hint1 hint2, integral_exp_neg_mul_Ioi hlam]
  rw [hsub, mul_sub, mul_inv_cancel₀ hlam.ne']; ring

/-- Complete monotonicity of $x \mapsto E_\alpha(-x)$ on $(0, \infty)$ (with continuity on
$[0, \infty)$) for every $\alpha \in (0, 1]$, via Bernstein's theorem applied to Pollard's
representing probability measure on $\mathbb{R}_{\ge 0}$ (and direct exponential representation at
$\alpha = 1$). -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) := by
  rcases hα1.eq_or_lt with rfl | hα1'
  · have hrep : TauCeti.RepresentsLaplace (Measure.dirac (1 : ℝ≥0))
        (fun x : ℝ ↦ Real.mittagLefflerOne 1 (-x)) :=
      TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun x _ ↦ by
        rw [Real.mittagLefflerOne_one, TauCeti.laplaceTransform_dirac, NNReal.coe_one, mul_one]⟩
    exact hrep.isContinuousCompletelyMonotoneOnIoi
  · let μ : Measure ℝ≥0 := (pollardMeasure α).map Real.toNNReal
    have _ : IsProbabilityMeasure (pollardMeasure α) :=
      isProbabilityMeasure_pollardMeasure hα0 hα1'
    have _ : IsFiniteMeasure μ :=
      ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]
          exact measure_lt_top (pollardMeasure α) _⟩
    have hrep : TauCeti.RepresentsLaplace μ (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) := by
      refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩
      rw [mittagLefflerOne_neg_eq_laplace_pollardDensity hα0 hα1' hx,
        TauCeti.laplaceTransform_apply,
        integral_map measurable_real_toNNReal.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)),
        pollardMeasure_def,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_pollardDensity α).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht, Real.coe_toNNReal t ht.le,
          ENNReal.toReal_ofReal (pollardDensity_nonneg hα0 t), smul_eq_mul, mul_comm]
      · rw [indicator_of_notMem ht, pollardDensity_of_nonpos α (not_lt.mp ht),
          ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
    exact hrep.isContinuousCompletelyMonotoneOnIoi

/-! ### Additional Section 1.2 and 2.1 Pollard CDF and Laplace Forms -/

/-- Scaled-density integral formula for the one-parameter Pollard CDF (`eq:Pollard1a`):
for $0 < \alpha < 1$ and $t \in \mathbb{R}$,
$$P_\alpha(t) = \frac{1}{\alpha} \int_0^t f_\alpha(1 \mid u)\,u^{-1}\,du.$$ -/
theorem pollardCDF_eq_integral_stableDensity_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardCDF α t = α⁻¹ * ∫ u in Ioc (0 : ℝ) t, stableDensity α u 1 * u⁻¹ := by
  by_cases ht : 0 < t
  · rw [pollardCDF_of_pos α ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [pollardDensity_eq_stableDensity_one hα0 hα1 hu.1, mul_assoc]
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [pollardCDF_of_nonpos α hle, Ioc_eq_empty_of_le hle, setIntegral_empty, mul_zero]

/-- Pollard's CDF Laplace representation (`eq:LaplacePollardP`, first line): for $0 < \alpha < 1$
and $x > 0$,
$$E_\alpha(-x) = x \int_0^\infty e^{-x t} P_\alpha(t)\,dt
  = \int_0^\infty e^{-t} P_\alpha(t / x)\,dt.$$ -/
theorem mittagLefflerOne_neg_eq_integral_exp_neg_pollardCDF {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Real.mittagLefflerOne α (-x) =
        x * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * pollardCDF α t ∧
      Real.mittagLefflerOne α (-x) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * pollardCDF α (t / x) := by
  have h1 : Real.mittagLefflerOne α (-x) =
      x * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * pollardCDF α t := by
    rw [mittagLefflerOne_neg_eq_laplace_pollardDensity hα0 hα1 hx.le,
      laplace_density_eq_mul_laplace_cdf (fun t _ ↦ pollardDensity_nonneg hα0 t)
        (integrableOn_pollardDensity hα0) hx]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [pollardCDF_of_pos α (mem_Ioi.mp ht)]
  have h2 : Real.mittagLefflerOne α (-x) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * pollardCDF α (t / x) := by
    rw [mittagLefflerOne_neg_eq_laplace_pollardDensity hα0 hα1 hx.le,
      laplace_density_eq_integral_exp_neg_cdf (fun t _ ↦ pollardDensity_nonneg hα0 t)
        (integrableOn_pollardDensity hα0) hx]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [pollardCDF_of_pos α (div_pos (mem_Ioi.mp ht) hx)]
  exact ⟨h1, h2⟩

/-- Scaled Pollard CDF Laplace representation (`eq:LaplacePollardP`, second line): for
$0 < \alpha < 1$ and $x > 0$,
$$E_\alpha(-x^\alpha) = \int_0^\infty e^{-t} P_\alpha(x^{-\alpha} t)\,dt.$$ -/
theorem mittagLefflerOne_neg_rpow_eq_integral_exp_neg_pollardCDF {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Real.mittagLefflerOne α (-x ^ α) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * pollardCDF α (x ^ (-α) * t) := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have h := (mittagLefflerOne_neg_eq_integral_exp_neg_pollardCDF hα0 hα1 hxα).2
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Real.rpow_neg hx.le, div_eq_inv_mul]

/-- Pollard's inverse-power integral identity (`eq:LaplacePollardvariant`, first line): for
$0 < \alpha < 1$ and $x \ge 0$,
$$\alpha E_\alpha(-x^\alpha) =
  \int_0^\infty e^{-x^\alpha u} f_\alpha(u^{-1/\alpha} \mid 1)\,u^{-1/\alpha - 1}\,du.$$ -/
theorem alpha_mul_mittagLefflerOne_neg_rpow_eq_integral_inv_rpow {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    α * Real.mittagLefflerOne α (-x ^ α) =
      ∫ u in Ioi (0 : ℝ),
        Real.exp (-(x ^ α * u)) * stableDensity α 1 (u ^ (-1 / α)) * u ^ (-1 / α - 1) := by
  have h := mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity hα0 hα1 one_pos hx
  rw [neg_one_mul, one_mul] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [pollardDensity_of_pos α (mem_Ioi.mp hu)]
  have hcancel : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0.ne'
  calc α * (Real.exp (-(x ^ α * u)) *
        (α⁻¹ * stableDensity α 1 (u ^ (-1 / α)) * u ^ (-1 / α - 1)))
    _ = (α * α⁻¹) * (Real.exp (-(x ^ α * u)) *
          stableDensity α 1 (u ^ (-1 / α)) * u ^ (-1 / α - 1)) := by ring
    _ = Real.exp (-(x ^ α * u)) * stableDensity α 1 (u ^ (-1 / α)) * u ^ (-1 / α - 1) := by
        rw [hcancel, one_mul]

/-- Laplace transform of the exponential-prior mixture distribution
(`eq:LaplaceMarginaldistribution`): for $0 < \alpha < 1$, $\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x} M_\alpha(x \mid 1, \lambda)\,dx
  = \frac{1}{s} - \frac{s^{\alpha - 1}}{\lambda + s^\alpha}.$$ -/
theorem laplace_stableExpMixtureCDF {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableGammaMixtureCDF α 1 lam x =
      s⁻¹ - s ^ (α - 1) / (lam + s ^ α) := by
  rw [laplace_stableGammaMixtureCDF hα0 hα1 one_pos hlam hs, Real.rpow_one]
  have hrate : lam + s ^ α ≠ 0 := (add_pos hlam (Real.rpow_pos_of_pos hs α)).ne'
  have hpow : s ^ (α - 1) = s⁻¹ * s ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one, mul_comm]
  rw [hpow]
  field_simp [hs.ne', hrate]
  ring

end Papers.arxiv_2301_01466
