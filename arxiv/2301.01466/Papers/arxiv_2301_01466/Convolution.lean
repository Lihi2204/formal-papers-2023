module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v2,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_01466.StablePollard

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Causal Laplace Convolutions and Scaling Identities for Stable Densities

This module formalizes Section 4 and Proposition 3 of Section 5 of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v2`).

It develops the causal (half-line) Laplace convolution, the Laplace convolution theorem for
nonnegative measurable functions, the Riemann–Liouville fractional power kernels
$\rho_\alpha$, $\rho_{\alpha, \beta}$, $\rho_{\alpha, \beta}^\gamma$, their convolutions with
the one-sided $\alpha$-stable subordinator density $f_\alpha(x \mid t)$ (realized via
`ProbabilityTheory.stableSubDensity (2 * α) t x`), the conditional densities $w_\alpha$,
$w_{\alpha, \beta}$, $w_{\alpha, \beta}^\gamma$, the scaling and identification identities
(Propositions 1, 2, and 3), the unit-time kernel specialization (`eq:rhostarstablef`), and the
equivalent convolution representations of the one-parameter Pollard distribution (`pollardCDF`).

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `causalConv`: the causal Laplace convolution
  $\{\rho \star f\}(x) = \int_0^x \rho(x - u)\,f(u)\,du$.
* `laplace_causalConv`: the Laplace convolution theorem for nonnegative measurable functions on
  $(0, \infty)$.
* `riemannLiouvilleKernel`, `rhoOne`, `rhoTwo`, `rhoThree`: fractional power kernels and their
  Laplace transforms (`laplace_riemannLiouvilleKernel`, `laplace_rhoOne`, `laplace_rhoTwo`,
  `laplace_rhoThree`).
* `stableSubDensity_scale_eq`: exact self-similarity scaling
  $f_\alpha(x \mid t) = f_\alpha(x t^{-1/\alpha}) t^{-1/\alpha}$.
* `continuousOn_causalConv_riemannLiouvilleKernel_stableSubDensity`,
  `laplace_causalConv_riemannLiouvilleKernel_stableSubDensity`: continuity and Laplace transform
  of $\{\rho_r \star f_\alpha(\cdot \mid t)\}$.
* `wThree`, `wTwo`, `wOne`: weighted convolution densities $w_{\alpha, \beta}^\gamma(x \mid t)$,
  $w_{\alpha, \beta}(x \mid t)$, and $w_\alpha(x \mid t)$.
* `causalConv_rhoThree_stableSubDensity_eq`, `wThree_eq_scale_causalConv`,
  `causalConv_rhoThree_one_eq_integral`, `wThree_one_eq_causalConv`: three-parameter convolution
  scaling identity and unit-time specialization (`eq:rhostarstablef`).
* `wTwo_eq_scale_causalConv`: two-parameter convolution scaling identity.
* `mul_stableSubDensity_eq_causalConv`, `mul_stableSubDensity_eq_scale_causalConv`,
  `mul_wOne_eq_mul_stableSubDensity`: one-parameter convolution identification
  $x f_\alpha(x \mid t) = \alpha w_\alpha(x \mid t)$.
* `pollardCDF_eq_integral_wOne`, `pollardCDF_eq_integral_causalConv_rhoOne`,
  `pollardCDF_eq_integral_scale_causalConv_rhoOne`: equivalent convolution representations of
  $P_\alpha(t)$ (`eq:PollardP1par`).
* `erratum_eq_PollardP1par_not_integrableOn`, `erratum_eq_PollardP1par_lintegral_eq_top`:
  compiling counterexamples for the dummy-variable typo in `(eq:PollardP1par)`.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v2`):
- `\label{eq:convolution}`: `causalConv`, `causalConv_def`, `causalConv_of_nonpos`,
  `causalConv_nonneg`, `causalConv_comm`, `measurable_causalConv`,
  `aestronglyMeasurable_causalConv`, `integrableOn_exp_neg_mul_causalConv`, `laplace_causalConv`
- `\label{eq:stablescaled}`: `stableSubDensity_scale_eq`
- `\label{prop:convolution1}`, `\label{eq:convolution1}`: `rhoOne`, `laplace_rhoOne`, `wOne`,
  `mul_stableSubDensity_eq_causalConv`, `mul_stableSubDensity_eq_scale_causalConv`,
  `mul_wOne_eq_mul_stableSubDensity`
- `\label{eq:PollardP1par}`: `pollardCDF_eq_integral_wOne`,
  `pollardCDF_eq_integral_causalConv_rhoOne`, `pollardCDF_eq_integral_scale_causalConv_rhoOne`,
  `pollardOne_density_eq_causalConv`, `pollardOne_density_eq_scale_causalConv`,
  `setIntegral_pollardOne_eq_causalConv`, `setIntegral_pollardOne_eq_scale_causalConv`
- `\label{prop:convolution2}`, `\label{eq:convolution2}`: `rhoTwo`, `laplace_rhoTwo`, `wTwo`,
  `wTwo_eq_scale_causalConv`
- `\label{prop:convolution3}`, `\label{eq:convolution3}`: `rhoThree`, `laplace_rhoThree`,
  `wThree`, `causalConv_rhoThree_stableSubDensity_eq`, `wThree_eq_scale_causalConv`
- `\label{eq:rhostarstablef}` (and $t = 1$ reduction, lines 1224–1237):
  `causalConv_rhoThree_one_eq_integral`, `wThree_one_eq_causalConv`

## Formalization Notes

- Display `(eq:PollardP1par)` (line 902) contains the typo $\int_0^t w_\alpha(1 \mid t)\,u^{-1}\,du$
  (upper limit $t$ in place of dummy variable $u$ in $w_\alpha(1 \mid u)$);
  `erratum_eq_PollardP1par_not_integrableOn` and `erratum_eq_PollardP1par_lintegral_eq_top` show
  that the literal integrand is non-integrable (and has `lintegral = ⊤`) on `(0, 1]` at
  $\alpha = 1/2$, while `pollardCDF_eq_integral_wOne` proves the intended formula.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2301_01466

/-! ### Causal (Laplace) convolution -/

/-- The causal (half-line) Laplace convolution
$$\{\rho \star f\}(x) = \int_0^x \rho(x - u)\,f(u)\,du.$$
For $x \le 0$ the open interval $(0, x)$ is empty and the value is $0$. -/
noncomputable def causalConv (ρ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in Ioo 0 x, ρ (x - u) * f u

/-- Unfolding lemma for `causalConv`. -/
lemma causalConv_def (ρ f : ℝ → ℝ) (x : ℝ) :
    causalConv ρ f x = ∫ u in Ioo 0 x, ρ (x - u) * f u := rfl

/-- The causal convolution vanishes for $x \le 0$. -/
lemma causalConv_of_nonpos (ρ f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    causalConv ρ f x = 0 := by
  rw [causalConv_def, Ioo_eq_empty_of_le hx, setIntegral_empty]

/-- The causal convolution vanishes at $0$. -/
@[simp]
lemma causalConv_zero (ρ f : ℝ → ℝ) : causalConv ρ f 0 = 0 :=
  causalConv_of_nonpos ρ f le_rfl

/-- The causal convolution of two functions that are nonnegative on $(0, \infty)$ is
nonnegative everywhere. -/
lemma causalConv_nonneg {ρ f : ℝ → ℝ}
    (hρ : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ρ u) (hf : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u) (x : ℝ) :
    0 ≤ causalConv ρ f x := by
  rw [causalConv_def]
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  exact mul_nonneg (hρ (x - u) (sub_pos.mpr hu.2)) (hf u hu.1)

/-- Commutativity of causal convolution on $[0, \infty)$:
$\int_0^x \rho(x - u)\,f(u)\,du = \int_0^x \rho(u)\,f(x - u)\,du$. -/
theorem causalConv_comm (ρ f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    causalConv ρ f x = causalConv f ρ x := by
  rw [causalConv_def, causalConv_def, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_of_le hx]
  have h := intervalIntegral.integral_comp_sub_left (fun u ↦ ρ u * f (x - u)) (a := 0) (b := x) x
  simp only [sub_self, sub_zero] at h
  have hlhs : ∫ u in (0 : ℝ)..x, ρ (x - u) * f u =
      ∫ u in (0 : ℝ)..x, ρ (x - u) * f (x - (x - u)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
  rw [hlhs, h]
  exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _

private lemma causalConv_eq_integral_indicator (ρ f : ℝ → ℝ) (x : ℝ) :
    causalConv ρ f x =
      ∫ u in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator ρ (x - u) * f u := by
  rw [causalConv_def, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext u
  by_cases hu : 0 < u
  · by_cases hux : u < x
    · simp [hu, hux, sub_pos.mpr hux]
    · simp [hu, hux, not_lt.mpr (sub_nonpos.mpr (not_lt.mp hux))]
  · simp [hu]

/-- Measurability of the causal convolution of two measurable functions. -/
theorem measurable_causalConv {ρ f : ℝ → ℝ}
    (hρ : Measurable ρ) (hf : Measurable f) :
    Measurable (causalConv ρ f) := by
  have hjoint : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ (Ioi (0 : ℝ)).indicator ρ (p.1 - p.2) * f p.2) := by
    refine Measurable.stronglyMeasurable ?_
    exact ((hρ.indicator measurableSet_Ioi).comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)
  have hmeas : Measurable (fun x : ℝ ↦
      ∫ u in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) :=
    (hjoint.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have heq : causalConv ρ f =
      fun x : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator ρ (x - u) * f u :=
    funext (causalConv_eq_integral_indicator ρ f)
  rwa [heq]

/-- A.e. strong measurability of the causal convolution of two measurable functions. -/
theorem aestronglyMeasurable_causalConv {ρ f : ℝ → ℝ}
    (hρ : Measurable ρ) (hf : Measurable f) :
    AEStronglyMeasurable (causalConv ρ f) (volume.restrict (Ioi 0)) :=
  (measurable_causalConv hρ hf).aestronglyMeasurable

private lemma setLIntegral_exp_neg_mul_lt_top {g : ℝ → ℝ} {s : ℝ}
    (hg0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hgint : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * g u) (Ioi 0)) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * u)) * g u) < ∞ := by
  have h := hgint.hasFiniteIntegral
  rw [HasFiniteIntegral] at h
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (hg0 u hu))]

private lemma lintegral_exp_neg_mul_causalConv_eq {ρ f : ℝ → ℝ} {s : ℝ}
    (hρm : Measurable ρ) (hfm : Measurable f)
    (hρ0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ρ u) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) =
      (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * v)) * ρ v)) *
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * u)) * f u)) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-(s * p.1)) * (Ioi (0 : ℝ)).indicator ρ (p.1 - p.2) * f p.2)
  have hgm : Measurable g := by
    refine Measurable.ennreal_ofReal ?_
    exact ((Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg)).mul
      ((hρm.indicator measurableSet_Ioi).comp (measurable_fst.sub measurable_snd))).mul
      (hfm.comp measurable_snd)
  have hρ_meas : Measurable (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-(s * v)) * ρ v)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul hρm).ennreal_ofReal
  have hf_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(s * u)) * f u)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul hfm).ennreal_ofReal
  change ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), g (x, u) = _
  rw [lintegral_lintegral_swap hgm.aemeasurable]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi (0 : ℝ), g (x, u) =
        (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * v)) * ρ v)) *
          ENNReal.ofReal (Real.exp (-(s * u)) * f u) := by
    intro u hu
    have hshift : ∫⁻ x in Ioi (0 : ℝ), g (x, u) =
        ∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator (fun x ↦ g (x, u)) x := by
      rw [lintegral_indicator measurableSet_Ioi]
    rw [hshift, ← lintegral_add_right_eq_self
      (fun x ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ g (x, u)) x) u]
    have hcongr : ∀ v : ℝ,
        (Ioi (0 : ℝ)).indicator (fun x ↦ g (x, u)) (v + u) =
          (Ioi (0 : ℝ)).indicator
            (fun v ↦ ENNReal.ofReal (Real.exp (-(s * v)) * ρ v) *
              ENNReal.ofReal (Real.exp (-(s * u)) * f u)) v := by
      intro v
      by_cases hv : 0 < v
      · have hvu : 0 < v + u := add_pos hv hu
        simp only [indicator_of_mem (mem_Ioi.mpr hvu), indicator_of_mem (mem_Ioi.mpr hv), g,
          add_sub_cancel_right]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hρ0 v hv))]
        congr 1
        have hexp : Real.exp (-(s * (v + u))) = Real.exp (-(s * v)) * Real.exp (-(s * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      · have hv' : v ∉ Ioi (0 : ℝ) := hv
        by_cases hvu : 0 < v + u
        · simp only [indicator_of_mem (mem_Ioi.mpr hvu), indicator_of_notMem hv', g,
            add_sub_cancel_right, mul_zero, zero_mul, ENNReal.ofReal_zero]
        · have hvu' : v + u ∉ Ioi (0 : ℝ) := hvu
          simp only [indicator_of_notMem hvu', indicator_of_notMem hv']
    simp_rw [hcongr]
    rw [lintegral_indicator measurableSet_Ioi]
    exact lintegral_mul_const _ hρ_meas
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ hf_meas]

/-- Exponential-weighted integrability of the causal convolution on $(0, \infty)$: if $\rho$ and
$f$ are nonnegative measurable functions whose Laplace integrands at $s$ are integrable on
$(0, \infty)$, then $x \mapsto e^{-s x} \{\rho \star f\}(x)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_causalConv {ρ f : ℝ → ℝ} {s : ℝ}
    (hρm : Measurable ρ) (hfm : Measurable f)
    (hρ0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ρ u) (hf0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u)
    (hρint : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * ρ u) (Ioi 0))
    (hfint : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * f u) (Ioi 0)) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x)) * causalConv ρ f x) (Ioi 0) := by
  have hm : Measurable (fun x ↦ Real.exp (-(s * x)) * causalConv ρ f x) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_causalConv hρm hfm)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ x in Ioi (0 : ℝ), ‖Real.exp (-(s * x)) * causalConv ρ f x‖ₑ ≤
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [causalConv_eq_integral_indicator, ← integral_const_mul]
    have hcongr : (fun u ↦ Real.exp (-(s * x)) * ((Ioi (0 : ℝ)).indicator ρ (x - u) * f u)) =
        fun u ↦ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u := by
      ext u; ring
    rw [hcongr]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn : 0 ≤ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u := by
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (hf0 u hu)
      by_cases hxu : 0 < x - u
      · rw [indicator_of_mem (mem_Ioi.mpr hxu)]; exact hρ0 (x - u) hxu
      · rw [indicator_of_notMem hxu]
    rw [Real.eNorm_eq_ofReal hnn]
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_exp_neg_mul_causalConv_eq hρm hfm hρ0]
  exact ENNReal.mul_lt_top (setLIntegral_exp_neg_mul_lt_top hρ0 hρint)
    (setLIntegral_exp_neg_mul_lt_top hf0 hfint)

/-- **Laplace convolution theorem** for nonnegative measurable functions on $(0, \infty)$:
$$\int_0^\infty e^{-s x}\,\{\rho \star f\}(x)\,dx
  = \left(\int_0^\infty e^{-s u}\,\rho(u)\,du\right)
    \left(\int_0^\infty e^{-s v}\,f(v)\,dv\right).$$ -/
theorem laplace_causalConv {ρ f : ℝ → ℝ} {s : ℝ}
    (hρm : Measurable ρ) (hfm : Measurable f)
    (hρ0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ρ u) (hf0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u)
    (hρint : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * ρ u) (Ioi 0))
    (hfint : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * f u) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * causalConv ρ f x =
      (∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * ρ u) *
        (∫ v in Ioi (0 : ℝ), Real.exp (-(s * v)) * f v) := by
  have hconv_int := integrableOn_exp_neg_mul_causalConv hρm hfm hρ0 hf0 hρint hfint
  have hlhs_nn : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ Real.exp (-(s * x)) * causalConv ρ f x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (causalConv_nonneg hρ0 hf0 x)
  have hρ_nn : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Real.exp (-(s * u)) * ρ u :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (hρ0 u hu)
  have hf_nn : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Real.exp (-(s * v)) * f v :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      mul_nonneg (Real.exp_pos _).le (hf0 v hv)
  have hinner_fin : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) < ∞ := by
    have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-(s * p.1)) * (Ioi (0 : ℝ)).indicator ρ (p.1 - p.2) * f p.2)) :=
      Measurable.ennreal_ofReal <|
        ((Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg)).mul
          ((hρm.indicator measurableSet_Ioi).comp (measurable_fst.sub measurable_snd))).mul
          (hfm.comp measurable_snd)
    have htot : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) < ∞ := by
      rw [lintegral_exp_neg_mul_causalConv_eq hρm hfm hρ0]
      exact ENNReal.mul_lt_top (setLIntegral_exp_neg_mul_lt_top hρ0 hρint)
        (setLIntegral_exp_neg_mul_lt_top hf0 hfint)
    exact ae_lt_top (hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))) htot.ne
  have hofReal_eq :
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * causalConv ρ f x) =
      ENNReal.ofReal ((∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * ρ u) *
        (∫ v in Ioi (0 : ℝ), Real.exp (-(s * v)) * f v)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hconv_int hlhs_nn,
      ENNReal.ofReal_mul (integral_nonneg_of_ae hρ_nn),
      ofReal_integral_eq_lintegral_ofReal hρint hρ_nn,
      ofReal_integral_eq_lintegral_ofReal hfint hf_nn,
      ← lintegral_exp_neg_mul_causalConv_eq hρm hfm hρ0]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hinner_fin] with x _ hxfin
    rw [causalConv_eq_integral_indicator, ← integral_const_mul]
    have hcongr : (fun u ↦ Real.exp (-(s * x)) * ((Ioi (0 : ℝ)).indicator ρ (x - u) * f u)) =
        fun u ↦ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u := by
      ext u; ring
    rw [hcongr]
    have hmeas_u : Measurable
        (fun u ↦ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) :=
      (measurable_const.mul
        ((hρm.indicator measurableSet_Ioi).comp (measurable_const.sub measurable_id))).mul hfm
    have hnn_u : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (hf0 u hu)
      by_cases hxu : 0 < x - u
      · rw [indicator_of_mem (mem_Ioi.mpr hxu)]; exact hρ0 (x - u) hxu
      · rw [indicator_of_notMem hxu]
    have hint_u : IntegrableOn
        (fun u ↦ Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) (Ioi 0) := by
      refine ⟨hmeas_u.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hsame : ∫⁻ u in Ioi (0 : ℝ),
            ‖Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u‖ₑ =
          ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(s * x)) * (Ioi (0 : ℝ)).indicator ρ (x - u) * f u) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnn_u] with u hu
        exact Real.eNorm_eq_ofReal hu
      rw [hsame]
      exact hxfin
    exact ofReal_integral_eq_lintegral_ofReal hint_u hnn_u
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hlhs_nn)
    (mul_nonneg (integral_nonneg_of_ae hρ_nn) (integral_nonneg_of_ae hf_nn))).mp hofReal_eq

/-! ### Riemann–Liouville fractional power kernels -/

/-- The Riemann–Liouville fractional integration kernel of order $r$:
$$\rho_r(x) = \frac{x^{r - 1}}{\Gamma(r)} \quad (x > 0), \qquad \rho_r(x) = 0 \quad (x \le 0).$$ -/
noncomputable def riemannLiouvilleKernel (r x : ℝ) : ℝ :=
  if 0 < x then x ^ (r - 1) / Real.Gamma r else 0

/-- One-parameter fractional kernel $\rho_\alpha(x) = x^{-\alpha} / \Gamma(1 - \alpha)$ for
$x > 0$. -/
noncomputable def rhoOne (α x : ℝ) : ℝ :=
  riemannLiouvilleKernel (1 - α) x

/-- Two-parameter fractional kernel
$\rho_{\alpha, \beta}(x) = x^{\beta - \alpha - 1} / \Gamma(\beta - \alpha)$ for $x > 0$. -/
noncomputable def rhoTwo (α β x : ℝ) : ℝ :=
  riemannLiouvilleKernel (β - α) x

/-- Three-parameter fractional kernel
$\rho_{\alpha, \beta}^\gamma(x) = x^{\beta - \alpha \gamma - 1} / \Gamma(\beta - \alpha \gamma)$
for $x > 0$. -/
noncomputable def rhoThree (α β γ x : ℝ) : ℝ :=
  riemannLiouvilleKernel (β - α * γ) x

lemma riemannLiouvilleKernel_def (r x : ℝ) :
    riemannLiouvilleKernel r x = if 0 < x then x ^ (r - 1) / Real.Gamma r else 0 := rfl

lemma rhoOne_def (α x : ℝ) : rhoOne α x = riemannLiouvilleKernel (1 - α) x := rfl

lemma rhoTwo_def (α β x : ℝ) : rhoTwo α β x = riemannLiouvilleKernel (β - α) x := rfl

lemma rhoThree_def (α β γ x : ℝ) : rhoThree α β γ x = riemannLiouvilleKernel (β - α * γ) x := rfl

lemma rhoOne_eq (α : ℝ) : rhoOne α = riemannLiouvilleKernel (1 - α) := rfl

lemma rhoTwo_eq (α β : ℝ) : rhoTwo α β = riemannLiouvilleKernel (β - α) := rfl

lemma rhoThree_eq (α β γ : ℝ) : rhoThree α β γ = riemannLiouvilleKernel (β - α * γ) := rfl

@[simp]
lemma rhoThree_one (α β x : ℝ) : rhoThree α β 1 x = rhoTwo α β x := by
  simp [rhoThree, rhoTwo]

@[simp]
lemma rhoTwo_one (α x : ℝ) : rhoTwo α 1 x = rhoOne α x := rfl

lemma riemannLiouvilleKernel_of_pos (r : ℝ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleKernel r x = x ^ (r - 1) / Real.Gamma r := by
  simp [riemannLiouvilleKernel, hx]

lemma riemannLiouvilleKernel_of_nonpos (r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    riemannLiouvilleKernel r x = 0 := by
  simp [riemannLiouvilleKernel, not_lt.mpr hx]

@[simp]
lemma riemannLiouvilleKernel_zero (r : ℝ) : riemannLiouvilleKernel r 0 = 0 :=
  riemannLiouvilleKernel_of_nonpos r le_rfl

lemma riemannLiouvilleKernel_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ riemannLiouvilleKernel r x := by
  by_cases hx : 0 < x
  · rw [riemannLiouvilleKernel_of_pos r hx]
    exact div_nonneg (Real.rpow_nonneg hx.le _) (Real.Gamma_pos_of_pos hr).le
  · rw [riemannLiouvilleKernel_of_nonpos r (not_lt.mp hx)]

lemma riemannLiouvilleKernel_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < riemannLiouvilleKernel r x := by
  rw [riemannLiouvilleKernel_of_pos r hx]
  exact div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hr)

/-- Homogeneity of the Riemann–Liouville kernel under positive scaling:
$\rho_r(c x) = c^{r - 1} \rho_r(x)$ for $c > 0$. -/
lemma riemannLiouvilleKernel_scale (r : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    riemannLiouvilleKernel r (c * x) = c ^ (r - 1) * riemannLiouvilleKernel r x := by
  by_cases hx : 0 < x
  · rw [riemannLiouvilleKernel_of_pos r (mul_pos hc hx), riemannLiouvilleKernel_of_pos r hx,
      Real.mul_rpow hc.le hx.le, mul_div_assoc]
  · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hx)
    rw [riemannLiouvilleKernel_of_nonpos r hcx, riemannLiouvilleKernel_of_nonpos r (not_lt.mp hx),
      mul_zero]

lemma measurable_riemannLiouvilleKernel (r : ℝ) : Measurable (riemannLiouvilleKernel r) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_id.pow_const (r - 1)).div_const (Real.Gamma r)

lemma integrableOn_exp_neg_mul_riemannLiouvilleKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x)) * riemannLiouvilleKernel r x) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-(s * x))) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r - 1) (by linarith)
      one_pos hs).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [neg_mul]
  have hdiv : IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-(s * x)) / Real.Gamma r)
      (Ioi 0) := hbase.div_const (Real.Gamma r)
  refine hdiv.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [riemannLiouvilleKernel_of_pos r hx]
  ring

/-- Exact Laplace transform of the Riemann–Liouville kernel: for $r > 0$ and $s > 0$,
$$\int_0^\infty e^{-s x}\,\frac{x^{r - 1}}{\Gamma(r)}\,dx = s^{-r}.$$ -/
theorem laplace_riemannLiouvilleKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * riemannLiouvilleKernel r x = s ^ (-r) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * riemannLiouvilleKernel r x =
      (Real.Gamma r)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (r - 1) * Real.exp (-(s * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [riemannLiouvilleKernel_of_pos r hx]
    ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hr hs, one_div, Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le]
  have hΓ : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  field_simp [hΓ]

/-- Laplace transform of $\rho_\alpha$: $\int_0^\infty e^{-s x} \rho_\alpha(x)\,dx = s^{\alpha - 1}$
for $\alpha < 1$ and $s > 0$. -/
theorem laplace_rhoOne {α s : ℝ} (hα : α < 1) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rhoOne α x = s ^ (α - 1) := by
  simpa only [rhoOne, neg_sub] using laplace_riemannLiouvilleKernel (r := 1 - α) (by linarith) hs

/-- Laplace transform of $\rho_{\alpha, \beta}$:
$\int_0^\infty e^{-s x} \rho_{\alpha, \beta}(x)\,dx = s^{\alpha - \beta}$
for $\alpha < \beta$ and $s > 0$. -/
theorem laplace_rhoTwo {α β s : ℝ} (hαβ : α < β) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rhoTwo α β x = s ^ (α - β) := by
  simpa only [rhoTwo, neg_sub] using laplace_riemannLiouvilleKernel (r := β - α) (by linarith) hs

/-- Laplace transform of $\rho_{\alpha, \beta}^\gamma$:
$\int_0^\infty e^{-s x} \rho_{\alpha, \beta}^\gamma(x)\,dx = s^{\alpha \gamma - \beta}$
for $\alpha \gamma < \beta$ and $s > 0$. -/
theorem laplace_rhoThree {α β γ s : ℝ} (h : α * γ < β) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rhoThree α β γ x = s ^ (α * γ - β) := by
  simpa only [rhoThree, neg_sub] using
    laplace_riemannLiouvilleKernel (r := β - α * γ) (by linarith) hs

/-! ### Self-similarity scaling of the one-sided stable density -/

/-- Exact self-similarity scaling of the one-sided $\alpha$-stable subordinator density:
for $0 < \alpha < 1$, $t > 0$, and $x \in \mathbb{R}$,
$$f_\alpha(x \mid t) = f_\alpha(x t^{-1/\alpha} \mid 1)\,t^{-1/\alpha}.$$ -/
theorem stableSubDensity_scale_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : ℝ) :
    stableSubDensity (2 * α) t x =
      stableSubDensity (2 * α) 1 (x * t ^ (-1 / α)) * t ^ (-1 / α) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  set c : ℝ := t ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcinv : c⁻¹ = t ^ (-1 / α) := by
    dsimp [c]
    rw [← Real.rpow_neg ht.le, neg_div]
  have hmap : (stableSubMeasure (2 * α) 1).map (fun s ↦ c * s) = stableSubMeasure (2 * α) t := by
    have h := stableSubMeasure_map_scale h2α0 h2α2 ht
    have hexp : 2 / (2 * α) = 1 / α := by field_simp [hα0.ne']
    rwa [hexp] at h
  have hwd : volume.withDensity (fun y ↦ ENNReal.ofReal (stableSubDensity (2 * α) t y)) =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (stableSubDensity (2 * α) 1 (y * c⁻¹) * c⁻¹)) := by
    rw [← stableSubMeasure_eq_withDensity h2α0 h2α2 ht, ← hmap,
      stableSubMeasure_eq_withDensity h2α0 h2α2 one_pos]
    ext s hs
    rw [Measure.map_apply (measurable_const_mul c) hs,
      withDensity_apply _ ((measurable_const_mul c) hs), withDensity_apply _ hs]
    let φ : ℝ → ℝ≥0∞ := fun y ↦
      s.indicator (fun z ↦ ENNReal.ofReal (stableSubDensity (2 * α) 1 (z * c⁻¹))) y
    have hφm : Measurable φ :=
      (((measurable_stableSubDensity (2 * α) 1).comp
        (measurable_id.mul_const c⁻¹)).ennreal_ofReal).indicator hs
    have hcomp : ∫⁻ y in s, ENNReal.ofReal (stableSubDensity (2 * α) 1 (y * c⁻¹) * c⁻¹) =
        ∫⁻ y : ℝ, ENNReal.ofReal c⁻¹ * φ y := by
      rw [← lintegral_indicator hs]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s
      · simp only [φ, indicator_of_mem hy, mul_comm (stableSubDensity (2 * α) 1 (y * c⁻¹)) c⁻¹,
          ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      · simp [φ, indicator_of_notMem hy]
    rw [hcomp, lintegral_const_mul _ hφm]
    have hmap_vol : Measure.map (fun u : ℝ ↦ c * u) (volume : Measure ℝ) =
        ENNReal.ofReal |c⁻¹| • (volume : Measure ℝ) :=
      Real.map_volume_mul_left hc.ne'
    have hscale : ∫⁻ u : ℝ, φ (c * u) = ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, φ y := by
      rw [← lintegral_map hφm (measurable_const_mul c), hmap_vol, lintegral_smul_measure,
        smul_eq_mul, abs_of_pos (inv_pos.mpr hc)]
    rw [← hscale, ← lintegral_indicator ((measurable_const_mul c) hs)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : c * u ∈ s
    · dsimp only [φ]
      rw [indicator_of_mem hu, indicator_of_mem (mem_preimage.mpr hu),
        mul_comm c u, mul_inv_cancel_right₀ hc.ne']
    · dsimp only [φ]
      rw [indicator_of_notMem hu,
        indicator_of_notMem (show u ∉ (fun u ↦ c * u) ⁻¹' s from hu)]
  have hcont1 : Continuous (stableSubDensity (2 * α) t) := continuous_stableSubDensity (2 * α) t
  have hcont2 : Continuous (fun y ↦ stableSubDensity (2 * α) 1 (y * c⁻¹) * c⁻¹) :=
    ((continuous_stableSubDensity (2 * α) 1).comp (continuous_id.mul continuous_const)).mul
      continuous_const
  have hnn1 : 0 ≤ stableSubDensity (2 * α) t := fun y ↦ stableSubDensity_nonneg (2 * α) t y
  have hnn2 : 0 ≤ fun y ↦ stableSubDensity (2 * α) 1 (y * c⁻¹) * c⁻¹ :=
    fun y ↦ mul_nonneg (stableSubDensity_nonneg (2 * α) 1 _) (inv_nonneg.mpr hc.le)
  have heq := congr_fun (continuous_eq_of_withDensity_ofReal_eq hcont1 hcont2 hnn1 hnn2 hwd) x
  simpa only [hcinv] using heq

/-! ### Convolutions with the one-sided stable density -/

private lemma integrableOn_exp_neg_mul_stableSubDensity {α t s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x)) * stableSubDensity (2 * α) t x) (Ioi 0) := by
  refine (integrableOn_stableSubDensity (2 * α) t).mono'
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_stableSubDensity (2 * α) t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg (2 * α) t x))]
  exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * α) t x)
    (Real.exp_le_one_iff.mpr (by nlinarith [hs.le, (mem_Ioi.mp hx).le]))

/-- Nonnegativity of $\{\rho_r \star f_\alpha(\cdot \mid t)\}(x)$ for $r > 0$. -/
lemma causalConv_riemannLiouvilleKernel_stableSubDensity_nonneg {α r t : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x :=
  causalConv_nonneg (fun u _ ↦ riemannLiouvilleKernel_nonneg hr u)
    (fun u _ ↦ stableSubDensity_nonneg (2 * α) t u) x

/-- Strict positivity of $\{\rho_r \star f_\alpha(\cdot \mid t)\}(x)$ for $0 < \alpha < 1$,
$r > 0$, $t > 0$, and $x > 0$. -/
lemma causalConv_riemannLiouvilleKernel_stableSubDensity_pos {α r t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) :
    0 < causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  rw [causalConv_comm _ _ hx.le, causalConv_def]
  set M : ℝ := Real.Gamma (2 * α / 2)⁻¹ / (Real.pi * (2 * α / 2) * stableSubScale (2 * α) t)
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1)) (Ioo 0 x) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' (r := r - 1) (by linarith)).1
  have hint : IntegrableOn
      (fun u ↦ stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u) (Ioo 0 x) := by
    have hm : Measurable
        (fun u ↦ stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u) :=
      ((measurable_stableSubDensity (2 * α) t).comp (measurable_const.sub measurable_id)).mul
        (measurable_riemannLiouvilleKernel r)
    refine ((hint_rpow.const_mul (M / Real.Gamma r))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u :=
      mul_nonneg (stableSubDensity_nonneg (2 * α) t _) (riemannLiouvilleKernel_nonneg hr u)
    rw [Real.norm_of_nonneg hnn, riemannLiouvilleKernel_of_pos r hu.1]
    have hle := stableSubDensity_le h2α0 h2α2 ht (x - u)
    have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    have hu_nn : 0 ≤ u ^ (r - 1) / Real.Gamma r :=
      div_nonneg (Real.rpow_nonneg hu.1.le _) hΓpos.le
    calc stableSubDensity (2 * α) t (x - u) * (u ^ (r - 1) / Real.Gamma r)
      _ ≤ M * (u ^ (r - 1) / Real.Gamma r) := mul_le_mul_of_nonneg_right hle hu_nn
      _ = M / Real.Gamma r * u ^ (r - 1) := by ring
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioo 0 x ⊆ Function.support
        (fun u ↦ stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u) ∩ Ioo 0 x := by
      intro u hu
      refine ⟨?_, hu⟩
      rw [Function.mem_support]
      exact (mul_pos ((stableSubDensity_pos_iff h2α0 h2α2 ht).mpr (sub_pos.mpr hu.2))
        (riemannLiouvilleKernel_pos hr hu.1)).ne'
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
      (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (stableSubDensity_nonneg (2 * α) t _) (riemannLiouvilleKernel_nonneg hr u)

/-- Continuity of $x \mapsto \{\rho_r \star f_\alpha(\cdot \mid t)\}(x)$ on $(0, \infty)$ for
$0 < \alpha < 1$, $r > 0$, and $t > 0$. -/
theorem continuousOn_causalConv_riemannLiouvilleKernel_stableSubDensity {α r t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (ht : 0 < t) :
    ContinuousOn (causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t)) (Ioi 0) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  set M : ℝ := Real.Gamma (2 * α / 2)⁻¹ / (Real.pi * (2 * α / 2) * stableSubScale (2 * α) t)
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hx₀' : 0 < x₀ := mem_Ioi.mp hx₀
  set B : ℝ := x₀ + 1
  have heq_nhds : ∀ᶠ x in 𝓝 x₀,
      causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x =
        ∫ u in Ioo 0 B,
          stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u := by
    filter_upwards [Ioo_mem_nhds hx₀' (lt_add_one x₀)] with x hx
    rw [causalConv_comm _ _ hx.1.le, causalConv_def]
    have hsub : Ioo 0 x ⊆ Ioo 0 B := Ioo_subset_Ioo_right hx.2.le
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases huB : u ∈ Ioo 0 B
    · by_cases hux : u < x
      · have hux_mem : u ∈ Ioo 0 x := ⟨huB.1, hux⟩
        simp only [indicator_of_mem huB, indicator_of_mem hux_mem]
      · have hzero : stableSubDensity (2 * α) t (x - u) = 0 :=
          stableSubDensity_of_nonpos_right h2α0 h2α2 t (sub_nonpos.mpr (not_lt.mp hux))
        simp only [indicator_of_mem huB, indicator_of_notMem (fun h : u ∈ Ioo 0 x ↦ hux h.2),
          hzero, zero_mul]
    · simp only [indicator_of_notMem huB, indicator_of_notMem (fun h : u ∈ Ioo 0 x ↦ huB (hsub h))]
  refine ContinuousAt.congr_of_eventuallyEq ?_ heq_nhds
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1)) (Ioo 0 B) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' (r := r - 1) (by linarith)).1
  have hbound_int : IntegrableOn (fun u : ℝ ↦ M / Real.Gamma r * u ^ (r - 1)) (Ioo 0 B) :=
    hint_rpow.const_mul (M / Real.Gamma r)
  refine continuousAt_of_dominated (bound := fun u : ℝ ↦ M / Real.Gamma r * u ^ (r - 1))
    ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (((measurable_stableSubDensity (2 * α) t).comp
      (measurable_const.sub measurable_id)).mul
      (measurable_riemannLiouvilleKernel r)).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ stableSubDensity (2 * α) t (x - u) * riemannLiouvilleKernel r u :=
      mul_nonneg (stableSubDensity_nonneg (2 * α) t _) (riemannLiouvilleKernel_nonneg hr u)
    rw [Real.norm_of_nonneg hnn, riemannLiouvilleKernel_of_pos r hu.1]
    have hle := stableSubDensity_le h2α0 h2α2 ht (x - u)
    have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    have hu_nn : 0 ≤ u ^ (r - 1) / Real.Gamma r :=
      div_nonneg (Real.rpow_nonneg hu.1.le _) hΓpos.le
    calc stableSubDensity (2 * α) t (x - u) * (u ^ (r - 1) / Real.Gamma r)
      _ ≤ M * (u ^ (r - 1) / Real.Gamma r) := mul_le_mul_of_nonneg_right hle hu_nn
      _ = M / Real.Gamma r * u ^ (r - 1) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    exact (((continuous_stableSubDensity (2 * α) t).comp
      (continuous_id.sub continuous_const)).mul continuous_const).continuousAt

/-- Exponential-weighted integrability of $\{\rho_r \star f_\alpha(\cdot \mid t)\}$ on
$(0, \infty)$ for $r > 0$ and $s > 0$. -/
theorem integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
    {α r t s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn
      (fun x ↦ Real.exp (-(s * x)) *
        causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x) (Ioi 0) :=
  integrableOn_exp_neg_mul_causalConv (measurable_riemannLiouvilleKernel r)
    (measurable_stableSubDensity (2 * α) t)
    (fun u _ ↦ riemannLiouvilleKernel_nonneg hr u)
    (fun u _ ↦ stableSubDensity_nonneg (2 * α) t u)
    (integrableOn_exp_neg_mul_riemannLiouvilleKernel hr hs)
    (integrableOn_exp_neg_mul_stableSubDensity hs)

/-- Exact Laplace transform of $\{\rho_r \star f_\alpha(\cdot \mid t)\}$:
for $0 < \alpha < 1$, $r > 0$, $t > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x}\,\{\rho_r \star f_\alpha(\cdot \mid t)\}(x)\,dx
  = s^{-r} e^{-t s^\alpha}.$$ -/
theorem laplace_causalConv_riemannLiouvilleKernel_stableSubDensity
    {α r t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) *
          causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x =
      s ^ (-r) * Real.exp (-(t * s ^ α)) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  rw [laplace_causalConv (measurable_riemannLiouvilleKernel r)
      (measurable_stableSubDensity (2 * α) t)
      (fun u _ ↦ riemannLiouvilleKernel_nonneg hr u)
      (fun u _ ↦ stableSubDensity_nonneg (2 * α) t u)
      (integrableOn_exp_neg_mul_riemannLiouvilleKernel hr hs)
      (integrableOn_exp_neg_mul_stableSubDensity hs),
    laplace_riemannLiouvilleKernel hr hs,
    laplace_stableSubDensity h2α0 h2α2 ht hs.le]
  have hhalf : 2 * α / 2 = α := by ring
  rw [hhalf]

/-! ### Conditional convolution densities $w_\alpha$, $w_{\alpha, \beta}$,
$w_{\alpha, \beta}^\gamma$ and scaling identities -/

/-- The three-parameter weighted convolution density
$$w_{\alpha, \beta}^\gamma(x \mid t)
  = t^\gamma \{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x).$$ -/
noncomputable def wThree (α β γ t x : ℝ) : ℝ :=
  t ^ γ * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x

/-- The two-parameter weighted convolution density
$$w_{\alpha, \beta}(x \mid t) = w_{\alpha, \beta}^1(x \mid t)
  = t \{\rho_{\alpha, \beta} \star f_\alpha(\cdot \mid t)\}(x).$$ -/
noncomputable def wTwo (α β t x : ℝ) : ℝ :=
  wThree α β 1 t x

/-- The one-parameter weighted convolution density
$$w_\alpha(x \mid t) = w_{\alpha, 1}^1(x \mid t)
  = t \{\rho_\alpha \star f_\alpha(\cdot \mid t)\}(x).$$ -/
noncomputable def wOne (α t x : ℝ) : ℝ :=
  wThree α 1 1 t x

lemma wThree_def (α β γ t x : ℝ) :
    wThree α β γ t x = t ^ γ * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x := rfl

lemma wTwo_def (α β t x : ℝ) : wTwo α β t x = wThree α β 1 t x := rfl

lemma wOne_def (α t x : ℝ) : wOne α t x = wThree α 1 1 t x := rfl

lemma wTwo_eq_mul_causalConv (α β t x : ℝ) :
    wTwo α β t x = t * causalConv (rhoTwo α β) (stableSubDensity (2 * α) t) x := by
  simp only [wTwo_def, wThree_def, Real.rpow_one]
  congr 1; simp only [causalConv_def, rhoThree_one]

lemma wOne_eq_mul_causalConv (α t x : ℝ) :
    wOne α t x = t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) x := by
  have h := wTwo_eq_mul_causalConv α 1 t x
  simpa only [wOne_def, wTwo_def, causalConv_def, rhoTwo_one] using h

/-- General scaling identity for the causal convolution of a Riemann–Liouville kernel with the
one-sided $\alpha$-stable density: for $0 < \alpha < 1$, $r \in \mathbb{R}$, $t > 0$, $x > 0$,
$$\{\rho_r \star f_\alpha(\cdot \mid t)\}(x)
  = t^{(r - 1)/\alpha} \{\rho_r \star f_\alpha\}(x t^{-1/\alpha}).$$ -/
theorem causalConv_riemannLiouvilleKernel_stableSubDensity_scale {α r t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) t) x =
      t ^ ((r - 1) / α) *
        causalConv (riemannLiouvilleKernel r) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) := by
  set c : ℝ := t ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcinv : c⁻¹ = t ^ (-1 / α) := by
    dsimp [c]; rw [← Real.rpow_neg ht.le, neg_div]
  have hxc : 0 < x * t ^ (-1 / α) := mul_pos hx (Real.rpow_pos_of_pos ht _)
  rw [causalConv_def, causalConv_def, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
    ← intervalIntegral.integral_of_le hxc.le]
  have hsub : ∫ u in (0 : ℝ)..x,
      riemannLiouvilleKernel r (x - u) * stableSubDensity (2 * α) t u =
      ∫ u in (0 : ℝ)..x,
        (riemannLiouvilleKernel r (x - u) * stableSubDensity (2 * α) 1 (u * c⁻¹)) * c⁻¹ := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [stableSubDensity_scale_eq hα0 hα1 ht u, ← hcinv]
    ring
  rw [hsub, intervalIntegral.integral_mul_const]
  have hchg := intervalIntegral.integral_comp_mul_right
    (fun y ↦ riemannLiouvilleKernel r (x - c * y) * stableSubDensity (2 * α) 1 y)
    (a := 0) (b := x) (c := c⁻¹) (inv_ne_zero hc.ne')
  simp only [zero_mul, smul_eq_mul, inv_inv] at hchg
  have hcongr : ∫ u in (0 : ℝ)..x,
      riemannLiouvilleKernel r (x - u) * stableSubDensity (2 * α) 1 (u * c⁻¹) =
      ∫ u in (0 : ℝ)..x,
        riemannLiouvilleKernel r (x - c * (u * c⁻¹)) * stableSubDensity (2 * α) 1 (u * c⁻¹) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_comm u c⁻¹, mul_inv_cancel_left₀ hc.ne']
  rw [hcongr, hchg, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul, hcinv]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hfact : x - c * y = c * (x * t ^ (-1 / α) - y) := by
    rw [mul_sub, ← hcinv, mul_comm x c⁻¹, mul_inv_cancel_left₀ hc.ne']
  rw [hfact, riemannLiouvilleKernel_scale r hc]
  have hcpow : c ^ (r - 1) = t ^ ((r - 1) / α) := by
    dsimp [c]
    rw [← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [hcpow]
  ring

/-- Three-parameter convolution scaling identity (first equality):
for $0 < \alpha < 1$, $t > 0$, $x > 0$,
$$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)
  = t^{(\beta - 1)/\alpha - \gamma}
    \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x t^{-1/\alpha}).$$ -/
theorem causalConv_rhoThree_stableSubDensity_eq {α β γ t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x =
      t ^ ((β - 1) / α - γ) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) := by
  have h := causalConv_riemannLiouvilleKernel_stableSubDensity_scale
    (r := β - α * γ) hα0 hα1 ht hx
  have hexp : (β - α * γ - 1) / α = (β - 1) / α - γ := by field_simp [hα0.ne']; ring
  simpa only [rhoThree_eq, hexp] using h

/-- **Three-parameter convolution scaling identity**: for $0 < \alpha < 1$, $t > 0$, $x > 0$,
$$w_{\alpha, \beta}^\gamma(x \mid t)
  = t^{(\beta - 1)/\alpha} \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x t^{-1/\alpha}).$$ -/
theorem wThree_eq_scale_causalConv {α β γ t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    wThree α β γ t x =
      t ^ ((β - 1) / α) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) := by
  rw [wThree_def, causalConv_rhoThree_stableSubDensity_eq hα0 hα1 ht hx, ← mul_assoc,
    ← Real.rpow_add ht]
  congr 2
  ring

/-- Unit-time three-parameter convolution integral (`eq:rhostarstablef`, Section 5):
for $x > 0$,
$$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x)
  = \frac{1}{\Gamma(\beta - \alpha \gamma)}
    \int_0^x (x - u)^{\beta - \alpha \gamma - 1} f_\alpha(u)\,du.$$ -/
theorem causalConv_rhoThree_one_eq_integral (α β γ x : ℝ) :
    causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) x =
      (Real.Gamma (β - α * γ))⁻¹ *
        ∫ u in Ioo (0 : ℝ) x, (x - u) ^ (β - α * γ - 1) * stableSubDensity (2 * α) 1 u := by
  rw [causalConv_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hxu : 0 < x - u := sub_pos.mpr hu.2
  rw [rhoThree_eq, riemannLiouvilleKernel_of_pos _ hxu]
  ring

/-- Unit-time reduction of the three-parameter weighted density (Section 5, line 1237):
$$w_{\alpha, \beta}^\gamma(x \mid 1) = \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x).$$ -/
theorem wThree_one_eq_causalConv (α β γ x : ℝ) :
    wThree α β γ 1 x = causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) x := by
  rw [wThree_def, Real.one_rpow, one_mul]

/-- **Two-parameter convolution scaling identity**: for $0 < \alpha < 1$, $t > 0$, $x > 0$,
$$w_{\alpha, \beta}(x \mid t)
  = t^{(\beta - 1)/\alpha} \{\rho_{\alpha, \beta} \star f_\alpha\}(x t^{-1/\alpha}).$$ -/
theorem wTwo_eq_scale_causalConv {α β t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    wTwo α β t x =
      t ^ ((β - 1) / α) *
        causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) := by
  have h := wThree_eq_scale_causalConv (α := α) (β := β) (γ := 1) hα0 hα1 ht hx
  simpa only [wTwo_def, causalConv_def, rhoThree_one] using h

/-! ### One-parameter convolution identification and Pollard convolution forms -/

private lemma hasDerivAt_laplace_stableSubDensity {α t s₀ : ℝ}
    (hs₀ : 0 < s₀) :
    IntegrableOn (fun x ↦ -(x * Real.exp (-(s₀ * x)) * stableSubDensity (2 * α) t x)) (Ioi 0) ∧
      HasDerivAt
        (fun s ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)
        (∫ x in Ioi (0 : ℝ), -(x * Real.exp (-(s₀ * x)) * stableSubDensity (2 * α) t x)) s₀ := by
  set a : ℝ := s₀ / 2
  have ha : 0 < a := by positivity
  have has₀ : a < s₀ := by dsimp [a]; linarith
  have hmem : Ioi a ∈ 𝓝 s₀ := Ioi_mem_nhds has₀
  have hbound : ∀ x > (0 : ℝ), ∀ s ∈ Ioi a,
      ‖-(x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)‖ ≤
        a⁻¹ * stableSubDensity (2 * α) t x := by
    intro x hx s hs
    have hnn : 0 ≤ x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x :=
      mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) (stableSubDensity_nonneg (2 * α) t x)
    rw [norm_neg, Real.norm_of_nonneg hnn]
    have hax : a * x ≤ Real.exp (a * x) := by
      have h := Real.add_one_le_exp (a * x)
      linarith
    have hexp : x * Real.exp (-(s * x)) ≤ a⁻¹ := by
      have h1 : Real.exp (-(s * x)) ≤ Real.exp (-(a * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])
      have h2 : x * Real.exp (-(a * x)) ≤ a⁻¹ := by
        rw [Real.exp_neg]
        have h3 : a * x * (Real.exp (a * x))⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
          exact hax
        have h4 : a * (x * (Real.exp (a * x))⁻¹) ≤ a * a⁻¹ := by
          rw [mul_inv_cancel₀ ha.ne', ← mul_assoc]; exact h3
        exact le_of_mul_le_mul_left h4 ha
      exact (mul_le_mul_of_nonneg_left h1 hx.le).trans h2
    exact mul_le_mul_of_nonneg_right hexp (stableSubDensity_nonneg (2 * α) t x)
  have hF_meas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (fun x ↦ Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)
        (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun s ↦
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (measurable_stableSubDensity (2 * α) t)).aestronglyMeasurable
  have hF_int : IntegrableOn
      (fun x ↦ Real.exp (-(s₀ * x)) * stableSubDensity (2 * α) t x) (Ioi 0) :=
    integrableOn_exp_neg_mul_stableSubDensity hs₀
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ -(x * Real.exp (-(s₀ * x)) * stableSubDensity (2 * α) t x))
      (volume.restrict (Ioi 0)) :=
    (((measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)).mul
      (measurable_stableSubDensity (2 * α) t)).neg).aestronglyMeasurable
  have hbound_int : IntegrableOn (fun x ↦ a⁻¹ * stableSubDensity (2 * α) t x) (Ioi 0) :=
    (integrableOn_stableSubDensity (2 * α) t).const_mul a⁻¹
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Ioi a,
      HasDerivAt (fun s ↦ Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)
        (-(x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s * x)) (-x) s :=
      (((hasDerivAt_id' s).mul_const x).neg).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * x))) (Real.exp (-(s * x)) * -x) s :=
      hd1.exp
    have hd3 := hd2.mul_const (stableSubDensity (2 * α) t x)
    have hval : Real.exp (-(s * x)) * -x * stableSubDensity (2 * α) t x =
        -(x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x) := by ring
    rwa [hval] at hd3
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) hmem hF_meas hF_int hF'_meas ?_ hbound_int hdiff
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
  exact hbound x hx s hs

/-- Exact Laplace transform of $x f_\alpha(x \mid t)$:
$$\int_0^\infty e^{-s x}\,x f_\alpha(x \mid t)\,dx = \alpha t s^{\alpha - 1} e^{-t s^\alpha}$$
for $0 < \alpha < 1$, $t > 0$, and $s > 0$. -/
theorem laplace_mul_stableSubDensity {α t s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x) =
      α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  have hd_int := (hasDerivAt_laplace_stableSubDensity (α := α) (t := t) hs).2
  have hd_rhs : HasDerivAt (fun u : ℝ ↦ Real.exp (-(t * u ^ α)))
      (-(α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)))) s := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ α) (α * s ^ (α - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hd2 : HasDerivAt (fun u : ℝ ↦ -(t * u ^ α)) (-(t * (α * s ^ (α - 1)))) s :=
      (hd1.const_mul t).neg
    have hd3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(t * u ^ α)))
        (Real.exp (-(t * s ^ α)) * -(t * (α * s ^ (α - 1)))) s :=
      hd2.exp
    have hval : Real.exp (-(t * s ^ α)) * -(t * (α * s ^ (α - 1))) =
        -(α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α))) := by ring
    rwa [hval] at hd3
  have hfun_eq : (fun u : ℝ ↦ Real.exp (-(t * u ^ α))) =ᶠ[𝓝 s]
      fun u ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * stableSubDensity (2 * α) t x := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have hlap := laplace_stableSubDensity h2α0 h2α2 ht (mem_Ioi.mp hu).le
    have hhalf : 2 * α / 2 = α := by ring
    rw [hhalf] at hlap
    exact hlap.symm
  have hd_eq : ∫ x in Ioi (0 : ℝ), -(x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x) =
      -(α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α))) :=
    (hd_int.congr_of_eventuallyEq hfun_eq).unique hd_rhs
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x) =
      -(∫ x in Ioi (0 : ℝ), -(x * Real.exp (-(s * x)) * stableSubDensity (2 * α) t x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  rw [hcongr, hd_eq, neg_neg]

/-- **One-parameter convolution identity** (first equality):
for $0 < \alpha < 1$, $t > 0$, and $x > 0$,
$$x\,f_\alpha(x \mid t) = \alpha t \{\rho_\alpha \star f_\alpha(\cdot \mid t)\}(x).$$ -/
theorem mul_stableSubDensity_eq_causalConv {α t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    x * stableSubDensity (2 * α) t x =
      α * t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) x := by
  have hcont1 : ContinuousOn (fun y ↦ y * stableSubDensity (2 * α) t y) (Ioi 0) :=
    (continuous_id.mul (continuous_stableSubDensity (2 * α) t)).continuousOn
  have hcont2 : ContinuousOn
      (fun y ↦ α * t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) y) (Ioi 0) := by
    refine continuousOn_const.mul ?_
    rw [rhoOne_eq]
    exact continuousOn_causalConv_riemannLiouvilleKernel_stableSubDensity
      (r := 1 - α) hα0 hα1 (by linarith) ht
  have hint1 : IntegrableOn
      (fun y ↦ Real.exp (-(1 * y)) * (y * stableSubDensity (2 * α) t y)) (Ioi 0) := by
    have h : IntegrableOn
        (fun y ↦ -(-(y * Real.exp (-(1 * y)) * stableSubDensity (2 * α) t y))) (Ioi 0) :=
      (hasDerivAt_laplace_stableSubDensity (α := α) (t := t) one_pos).1.neg
    refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    ring
  have hint2 : IntegrableOn
      (fun y ↦ Real.exp (-(1 * y)) *
        (α * t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) y)) (Ioi 0) := by
    have h : IntegrableOn
        (fun y ↦ α * t * (Real.exp (-(1 * y)) *
          causalConv (riemannLiouvilleKernel (1 - α)) (stableSubDensity (2 * α) t) y)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
        (α := α) (r := 1 - α) (t := t) (s := 1) (by linarith) one_pos).const_mul (α * t)
    refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    rw [rhoOne_eq]
    ring
  have hlap : ∀ s ≥ (1 : ℝ),
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (y * stableSubDensity (2 * α) t y) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (α * t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) y) := by
    intro s hs
    have hspos : 0 < s := by linarith
    rw [laplace_mul_stableSubDensity hα0 hα1 ht hspos]
    have hpull : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (α * t * causalConv (rhoOne α) (stableSubDensity (2 * α) t) y) =
        α * t * ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          causalConv (riemannLiouvilleKernel (1 - α)) (stableSubDensity (2 * α) t) y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [rhoOne_eq]
      ring
    rw [hpull, laplace_causalConv_riemannLiouvilleKernel_stableSubDensity hα0 hα1
      (r := 1 - α) (by linarith) ht hspos, neg_sub]
    ring
  exact eq_of_laplace_eq_of_continuousOn hcont1 hcont2 hint1 hint2 hlap hx

/-- **One-parameter convolution identity** (shorthand $w_\alpha$ form):
for $0 < \alpha < 1$, $t > 0$, and $x > 0$,
$$\alpha w_\alpha(x \mid t) = x\,f_\alpha(x \mid t).$$ -/
theorem mul_wOne_eq_mul_stableSubDensity {α t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    α * wOne α t x = x * stableSubDensity (2 * α) t x := by
  rw [wOne_eq_mul_causalConv, ← mul_assoc, mul_stableSubDensity_eq_causalConv hα0 hα1 ht hx]

/-- **One-parameter convolution identity** (second equality, unit-scale form):
for $0 < \alpha < 1$, $t > 0$, and $x > 0$,
$$x\,f_\alpha(x \mid t) = \alpha \{\rho_\alpha \star f_\alpha\}(x t^{-1/\alpha}).$$ -/
theorem mul_stableSubDensity_eq_scale_causalConv {α t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hx : 0 < x) :
    x * stableSubDensity (2 * α) t x =
      α * causalConv (rhoOne α) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) := by
  have hw := wTwo_eq_scale_causalConv (α := α) (β := 1) hα0 hα1 ht hx
  simp only [sub_self, zero_div, Real.rpow_zero, one_mul, wTwo_def] at hw
  have hrho : rhoTwo α 1 = rhoOne α := rfl
  rw [hrho] at hw
  rw [← mul_wOne_eq_mul_stableSubDensity hα0 hα1 ht hx, wOne_def, hw]

/-- Pointwise equivalence between the one-parameter Pollard density and the unscaled causal
convolution at $x = 1$: for $0 < \alpha < 1$ and $u > 0$,
$$\alpha^{-1} f_\alpha(1 \mid u)\,u^{-1} = \{\rho_\alpha \star f_\alpha(\cdot \mid u)\}(1).$$ -/
theorem pollardOne_density_eq_causalConv {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    α⁻¹ * stableSubDensity (2 * α) u 1 * u⁻¹ =
      causalConv (rhoOne α) (stableSubDensity (2 * α) u) 1 := by
  have h := mul_stableSubDensity_eq_causalConv hα0 hα1 hu one_pos
  rw [one_mul] at h
  rw [h]
  field_simp [hα0.ne', hu.ne']

/-- Pointwise equivalence between the one-parameter Pollard density and the unit-scale causal
convolution: for $0 < \alpha < 1$ and $u > 0$,
$$\alpha^{-1} f_\alpha(1 \mid u)\,u^{-1}
  = \{\rho_\alpha \star f_\alpha\}(u^{-1/\alpha})\,u^{-1}.$$ -/
theorem pollardOne_density_eq_scale_causalConv {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    α⁻¹ * stableSubDensity (2 * α) u 1 * u⁻¹ =
      causalConv (rhoOne α) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) * u⁻¹ := by
  have h := mul_stableSubDensity_eq_scale_causalConv hα0 hα1 hu one_pos
  rw [one_mul, one_mul] at h
  rw [h]
  field_simp [hα0.ne', hu.ne']

/-- Integral equivalence for the one-parameter Pollard distribution (first convolution form):
$$\int_0^t \alpha^{-1} f_\alpha(1 \mid u)\,u^{-1}\,du
  = \int_0^t \{\rho_\alpha \star f_\alpha(\cdot \mid u)\}(1)\,du.$$ -/
theorem setIntegral_pollardOne_eq_causalConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    ∫ u in Ioc 0 t, α⁻¹ * stableSubDensity (2 * α) u 1 * u⁻¹ =
      ∫ u in Ioc 0 t, causalConv (rhoOne α) (stableSubDensity (2 * α) u) 1 := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  exact pollardOne_density_eq_causalConv hα0 hα1 hu.1

/-- Integral equivalence for the one-parameter Pollard distribution (unit-scale convolution form):
$$\int_0^t \alpha^{-1} f_\alpha(1 \mid u)\,u^{-1}\,du
  = \int_0^t \{\rho_\alpha \star f_\alpha\}(u^{-1/\alpha})\,u^{-1}\,du.$$ -/
theorem setIntegral_pollardOne_eq_scale_causalConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    ∫ u in Ioc 0 t, α⁻¹ * stableSubDensity (2 * α) u 1 * u⁻¹ =
      ∫ u in Ioc 0 t, causalConv (rhoOne α) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) * u⁻¹ := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  exact pollardOne_density_eq_scale_causalConv hα0 hα1 hu.1

/-- First convolution representation of the one-parameter Pollard distribution function
(`eq:PollardP1par`, Section 4.1): for $0 < \alpha < 1$ and $t \in \mathbb{R}$,
$$P_\alpha(t) = \int_0^t w_\alpha(1 \mid u)\,u^{-1}\,du.$$ -/
theorem pollardCDF_eq_integral_wOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardCDF α t = ∫ u in Ioc (0 : ℝ) t, wOne α u 1 * u⁻¹ := by
  by_cases ht : 0 < t
  · rw [pollardCDF_of_pos α ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [pollardDensity_eq_stableDensity_one hα0 hα1 hu0]
    have hw := mul_wOne_eq_mul_stableSubDensity hα0 hα1 hu0 one_pos
    rw [one_mul] at hw
    have hw' : wOne α u 1 = α⁻¹ * stableSubDensity (2 * α) u 1 := by
      rw [← hw]; field_simp [hα0.ne']
    rw [hw']
    rfl
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [pollardCDF_of_nonpos α hle, Ioc_eq_empty_of_le hle, setIntegral_empty]

/-- Second convolution representation of the one-parameter Pollard distribution function
(`eq:PollardP1par`, Section 4.1): for $0 < \alpha < 1$ and $t \in \mathbb{R}$,
$$P_\alpha(t) = \int_0^t \{\rho_\alpha \star f_\alpha(\cdot \mid u)\}(1)\,du.$$ -/
theorem pollardCDF_eq_integral_causalConv_rhoOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardCDF α t =
      ∫ u in Ioc (0 : ℝ) t, causalConv (rhoOne α) (stableSubDensity (2 * α) u) 1 := by
  rw [pollardCDF_eq_integral_wOne hα0 hα1 t]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [wOne_eq_mul_causalConv, mul_comm u, mul_assoc, mul_inv_cancel₀ hu.1.ne', mul_one]

/-- Third convolution representation of the one-parameter Pollard distribution function
(`eq:PollardP1par`, Section 4.1): for $0 < \alpha < 1$ and $t \in \mathbb{R}$,
$$P_\alpha(t) = \int_0^t \{\rho_\alpha \star f_\alpha\}(u^{-1/\alpha})\,u^{-1}\,du.$$ -/
theorem pollardCDF_eq_integral_scale_causalConv_rhoOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) :
    pollardCDF α t =
      ∫ u in Ioc (0 : ℝ) t,
        causalConv (rhoOne α) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) * u⁻¹ := by
  rw [pollardCDF_eq_integral_causalConv_rhoOne hα0 hα1 t,
    ← setIntegral_pollardOne_eq_causalConv hα0 hα1 t,
    setIntegral_pollardOne_eq_scale_causalConv hα0 hα1 t]

/-- **Erratum 3 counterexample (non-integrability)**: display `(eq:PollardP1par)` (line 902)
prints $\int_0^t w_\alpha(1 \mid t)\,u^{-1}\,du$ with upper limit $t$ in place of dummy variable
$u$. At $\alpha = 1/2$ and $t = 1$, $w_{1/2}(1 \mid 1) > 0$, so the literal integrand
$u \mapsto w_{1/2}(1 \mid 1)\,u^{-1}$ is not Lebesgue integrable on $(0, 1]$. -/
theorem erratum_eq_PollardP1par_not_integrableOn :
    ¬ IntegrableOn (fun u : ℝ ↦ wOne (1 / 2) 1 1 * u⁻¹) (Ioc (0 : ℝ) 1) volume := by
  intro hint
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hwpos : 0 < wOne (1 / 2) 1 1 := by
    rw [wOne_eq_mul_causalConv, one_mul, rhoOne_eq]
    exact causalConv_riemannLiouvilleKernel_stableSubDensity_pos hα0 hα1 (by norm_num)
      one_pos one_pos
  have hinv_Ioc : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (hint.const_mul (wOne (1 / 2) 1 1)⁻¹)
      (fun u _ ↦ ?_) measurableSet_Ioc
    field_simp [hwpos.ne']
  have hinv_Ioo : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (hinv_Ioc.mono_set Ioo_subset_Ioc_self)
      (fun u _ ↦ ?_) measurableSet_Ioo
    rw [Real.rpow_neg_one]
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) one_pos).mp hinv_Ioo
  linarith

/-- **Erratum 3 counterexample (infinite lower Lebesgue integral)**: at $\alpha = 1/2$ and
$t = 1$, the nonnegative literal integrand $u \mapsto w_{1/2}(1 \mid 1)\,u^{-1}$ has lower
Lebesgue integral `⊤` on $(0, 1]$ (independent of Bochner `0`-totalization). -/
theorem erratum_eq_PollardP1par_lintegral_eq_top :
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (wOne (1 / 2) 1 1 * u⁻¹)) = ⊤ := by
  by_contra hne_top
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hwpos : 0 < wOne (1 / 2) 1 1 := by
    rw [wOne_eq_mul_causalConv, one_mul, rhoOne_eq]
    exact causalConv_riemannLiouvilleKernel_stableSubDensity_pos hα0 hα1 (by norm_num)
      one_pos one_pos
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ wOne (1 / 2) 1 1 * u⁻¹)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (measurable_const.mul measurable_id.inv).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun u : ℝ ↦ wOne (1 / 2) 1 1 * u⁻¹)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [HasFiniteIntegral]
    have hsame : ∫⁻ u in Ioc (0 : ℝ) 1, ‖wOne (1 / 2) 1 1 * u⁻¹‖ₑ =
        ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (wOne (1 / 2) 1 1 * u⁻¹) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      exact Real.eNorm_eq_ofReal (mul_nonneg hwpos.le (inv_nonneg.mpr hu.1.le))
    rw [hsame]
    exact lt_top_iff_ne_top.mpr hne_top
  exact erratum_eq_PollardP1par_not_integrableOn ⟨hmeas, hfin⟩

end Papers.arxiv_2301_01466
