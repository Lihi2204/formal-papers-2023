module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.Fourier.PaleyWienerConvex
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Unique Continuation for `H²₀(Ω)` Eigenfunctions of the Laplacian

This file proves the unique-continuation lemma (Lemma 2.3, citing Behrndt–Rohleder 2012,
Proposition 2.5) of Vladimir Lotoreichik, *Improved inequalities between Dirichlet and Neumann
eigenvalues of the biharmonic operator* (`arXiv:2305.18075v1`, Proc. Amer. Math. Soc. 2024):

> Let $\Omega \subset \mathbb{R}^d$ be a bounded connected Lipschitz domain,
> $\lambda \in \mathbb{R}$, and $u \in H^2_0(\Omega)$ with $-\Delta u = \lambda u$ in $\Omega$.
> Then $u \equiv 0$.

The proof uses no boundary regularity or connectedness: extending $u \in H^2_0(\Omega)$ by zero to
$u_{\mathrm{ext}} \in H^2(\mathbb{R}^d)$ yields a compactly supported (hence integrable) function
satisfying $-\Delta u_{\mathrm{ext}} = \lambda u_{\mathrm{ext}}$ in the sense of distributions on
all of $\mathbb{R}^d$. Testing against cut-off real and imaginary plane waves
$\chi(x) \cos(-2\pi \langle x, \xi \rangle)$ and $\chi(x) \sin(-2\pi \langle x, \xi \rangle)$ with
$\chi \equiv 1$ on a ball containing $\Omega$ yields
$(4\pi^2 \|\xi\|^2 - \lambda) \, \mathcal{F} u_{\mathrm{ext}}(\xi) = 0$ for all $\xi$. Since the
sphere $\{ \xi : 4\pi^2 \|\xi\|^2 = \lambda \}$ has Lebesgue measure zero in any nontrivial
finite-dimensional space, $\mathcal{F} u_{\mathrm{ext}} = 0$ almost everywhere, and $L^1$ Fourier
uniqueness gives $u_{\mathrm{ext}} = 0$ almost everywhere, hence $u = 0$.

## Main declarations

* `Papers.arxiv_2305_18075.eq_zero_of_neg_trace_iteratedGradient_ae_eq_smul`: for a bounded open
  set `Ω` in a nontrivial finite-dimensional real inner product space `E`, any
  `u : Wkp0 volume Ω 2 2` satisfying `-tr (D²u) = lam * u` almost everywhere on `Ω` is zero.
* `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_trace_eq`: equivalent statement for
  `u : Wkp volume Ω 2 2` with `u ∈ wkp0Submodule volume Ω 2 2`.
* `Papers.arxiv_2305_18075.eq_zero_of_forall_integral_laplacian_eq_neg_mul`: distributional
  version stated via test-function integration against `-(Δ φ)`.
* `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean` and
  `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean_two_le`:
  specializations to `EuclideanSpace ℝ (Fin d)` for `1 ≤ d` and `2 ≤ d`.

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`, Subsection 2.2):
  * Lemma 2.3:
    `Papers.arxiv_2305_18075.eq_zero_of_neg_trace_iteratedGradient_ae_eq_smul`,
    `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_trace_eq`,
    `Papers.arxiv_2305_18075.eq_zero_of_forall_integral_laplacian_eq_neg_mul`,
    `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean`,
    `Papers.arxiv_2305_18075.eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean_two_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions FourierTransform Real RealInnerProductSpace Topology

section PlaneWaves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear functional `y ↦ c * ⟪y, ξ⟫_ℝ` equals `innerSL ℝ (c • ξ)`. -/
private lemma fun_mul_inner_eq_innerSL (c : ℝ) (ξ : E) :
    (fun y : E ↦ c * ⟪y, ξ⟫_ℝ) = (innerSL ℝ (c • ξ) : E → ℝ) := by
  ext y
  rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm]

/-- The gradient of the linear functional `x ↦ c * ⟪x, ξ⟫_ℝ` is `c • ξ`. -/
private lemma gradient_mul_inner [CompleteSpace E] (c : ℝ) (ξ x : E) :
    gradient (fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x = c • ξ := by
  rw [fun_mul_inner_eq_innerSL]
  have hf : HasFDerivAt (innerSL ℝ (c • ξ) : E → ℝ) (innerSL ℝ (c • ξ)) x :=
    (innerSL ℝ (c • ξ)).hasFDerivAt
  have hg : HasGradientAt (innerSL ℝ (c • ξ) : E → ℝ) (c • ξ) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  exact hg.gradient

/-- The Laplacian of the linear functional `x ↦ c * ⟪x, ξ⟫_ℝ` is `0`. -/
private lemma laplacian_mul_inner [FiniteDimensional ℝ E] (c : ℝ) (ξ x : E) :
    Δ (fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x = 0 := by
  rw [fun_mul_inner_eq_innerSL, laplacian_eq_traceL]
  have hf : fderiv ℝ (innerSL ℝ (c • ξ) : E → ℝ) = fun _ ↦ innerSL ℝ (c • ξ) := by
    ext y v
    rw [(innerSL ℝ (c • ξ)).fderiv]
  rw [hf, fderiv_const_apply]
  simp [traceL_apply]

/-- The Laplacian of the plane wave `x ↦ Real.cos (c * ⟪x, ξ⟫_ℝ)` is
`-(c ^ 2 * ‖ξ‖ ^ 2) * Real.cos (c * ⟪x, ξ⟫_ℝ)`. -/
private lemma laplacian_cos_mul_inner [FiniteDimensional ℝ E] (c : ℝ) (ξ x : E) :
    Δ (fun y : E ↦ Real.cos (c * ⟪y, ξ⟫_ℝ)) x =
      -(c ^ 2 * ‖ξ‖ ^ 2) * Real.cos (c * ⟪x, ξ⟫_ℝ) := by
  have hq : ContDiffAt ℝ 2 (fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x := by
    rw [fun_mul_inner_eq_innerSL]
    exact (innerSL ℝ (c • ξ)).contDiff.contDiffAt
  have hF : ContDiffAt ℝ 2 Real.cos ((fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x) := Real.contDiff_cos.contDiffAt
  have hcomp := ContDiffAt.laplacian_comp (q := fun y : E ↦ c * ⟪y, ξ⟫_ℝ) hF hq
  change Δ (fun y : E ↦ Real.cos (c * ⟪y, ξ⟫_ℝ)) x = _ at hcomp
  rw [hcomp, laplacian_mul_inner, gradient_mul_inner, mul_zero, add_zero]
  have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := funext fun _ ↦ Real.deriv_cos
  have hd2 : deriv (deriv Real.cos) (c * ⟪x, ξ⟫_ℝ) = -Real.cos (c * ⟪x, ξ⟫_ℝ) := by
    rw [hd1]
    exact (Real.hasDerivAt_sin _).neg.deriv
  rw [hd2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The Laplacian of the plane wave `x ↦ Real.sin (c * ⟪x, ξ⟫_ℝ)` is
`-(c ^ 2 * ‖ξ‖ ^ 2) * Real.sin (c * ⟪x, ξ⟫_ℝ)`. -/
private lemma laplacian_sin_mul_inner [FiniteDimensional ℝ E] (c : ℝ) (ξ x : E) :
    Δ (fun y : E ↦ Real.sin (c * ⟪y, ξ⟫_ℝ)) x =
      -(c ^ 2 * ‖ξ‖ ^ 2) * Real.sin (c * ⟪x, ξ⟫_ℝ) := by
  have hq : ContDiffAt ℝ 2 (fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x := by
    rw [fun_mul_inner_eq_innerSL]
    exact (innerSL ℝ (c • ξ)).contDiff.contDiffAt
  have hF : ContDiffAt ℝ 2 Real.sin ((fun y : E ↦ c * ⟪y, ξ⟫_ℝ) x) := Real.contDiff_sin.contDiffAt
  have hcomp := ContDiffAt.laplacian_comp (q := fun y : E ↦ c * ⟪y, ξ⟫_ℝ) hF hq
  change Δ (fun y : E ↦ Real.sin (c * ⟪y, ξ⟫_ℝ)) x = _ at hcomp
  rw [hcomp, laplacian_mul_inner, gradient_mul_inner, mul_zero, add_zero]
  have hd2 : deriv (deriv Real.sin) (c * ⟪x, ξ⟫_ℝ) = -Real.sin (c * ⟪x, ξ⟫_ℝ) := by
    rw [Real.deriv_sin]
    exact Real.deriv_cos
  rw [hd2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end PlaneWaves

section GeneralSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The complex exponential `exp ((-2π ⟪x, ξ⟫) * I)` splits into real and imaginary parts
`cos (-2π ⟪x, ξ⟫)` and `sin (-2π ⟪x, ξ⟫)`. -/
private lemma fourier_ofReal_eq (g : E → ℝ) (hg : Integrable g volume) (ξ : E) :
    𝓕 (fun x : E ↦ (g x : ℂ)) ξ =
      ((∫ x : E, Real.cos (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ) +
        ((∫ x : E, Real.sin (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ) * Complex.I := by
  rw [Real.fourier_eq']
  have hcos_int : Integrable (fun x : E ↦ Real.cos (-2 * π * ⟪x, ξ⟫_ℝ) * g x) volume := by
    have hcont : Continuous (fun x : E ↦ Real.cos (-2 * π * ⟪x, ξ⟫_ℝ)) := by
      fun_prop
    refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs]
    calc |Real.cos (-2 * π * ⟪x, ξ⟫_ℝ)| * ‖g x‖
        ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      _ = ‖g x‖ := one_mul _
  have hsin_int : Integrable (fun x : E ↦ Real.sin (-2 * π * ⟪x, ξ⟫_ℝ) * g x) volume := by
    have hcont : Continuous (fun x : E ↦ Real.sin (-2 * π * ⟪x, ξ⟫_ℝ)) := by
      fun_prop
    refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs]
    calc |Real.sin (-2 * π * ⟪x, ξ⟫_ℝ)| * ‖g x‖
        ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
      _ = ‖g x‖ := one_mul _
  have hpoint : ∀ x : E,
      Complex.exp ((↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I)) • (g x : ℂ) =
        ((Real.cos (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ) +
          ((Real.sin (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hpoint]
  have h1 : Integrable (fun x : E ↦ ((Real.cos (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hcos_int
  have h2 : Integrable
      (fun x : E ↦ ((Real.sin (-2 * π * ⟪x, ξ⟫_ℝ) * g x : ℝ) : ℂ) * Complex.I) volume :=
    (Complex.ofRealCLM.integrable_comp hsin_int).mul_const Complex.I
  rw [integral_add h1 h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]

/-- The set `{ξ : E | 4 * π ^ 2 * ‖ξ‖ ^ 2 = lam}` has Lebesgue measure zero whenever `E` is
nontrivial. -/
private lemma volume_freq_locus_eq_zero [Nontrivial E] (lam : ℝ) :
    (volume : Measure E) {ξ : E | 4 * π ^ 2 * ‖ξ‖ ^ 2 = lam} = 0 := by
  by_cases hlam : lam < 0
  · have hemp : {ξ : E | 4 * π ^ 2 * ‖ξ‖ ^ 2 = lam} = ∅ := by
      ext ξ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hnn : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
      linarith
    rw [hemp, measure_empty]
  · have hlam' : 0 ≤ lam := le_of_not_gt hlam
    set r : ℝ := Real.sqrt lam / (2 * π)
    have hsub : {ξ : E | 4 * π ^ 2 * ‖ξ‖ ^ 2 = lam} ⊆ Metric.sphere (0 : E) r := by
      intro ξ hξ
      simp only [mem_ofPred_eq] at hξ
      simp only [Metric.mem_sphere, dist_zero_right]
      have hpi : (0 : ℝ) < 2 * π := by positivity
      have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg lam) hpi.le
      have hsq : ‖ξ‖ ^ 2 = r ^ 2 := by
        dsimp only [r]
        rw [div_pow, Real.sq_sqrt hlam']
        have h4 : (2 * π) ^ 2 = 4 * π ^ 2 := by ring
        rw [h4, eq_div_iff (by positivity)]
        linarith
      nlinarith [norm_nonneg ξ]
    exact measure_mono_null hsub (Measure.addHaar_sphere volume (0 : E) r)

/-- Cutoff plane-wave test identity: if `uExt : Wkp volume ⊤ 2 2` vanishes outside `Ω ⊆ ball 0 R`
and satisfies `tr (D² uExt) = -lam * uExt` a.e., then
`(4 * π ^ 2 * ‖ξ‖ ^ 2 - lam) * 𝓕 uExt ξ = 0` for all `ξ : E`. -/
private lemma fourier_mul_sub_eq_zero_of_trace_ae {Ω : Opens E} {R : ℝ} (hR_pos : 0 < R)
    (hΩ_sub : (Ω : Set E) ⊆ Metric.ball (0 : E) R) (lam : ℝ)
    (uExt : Wkp volume (⊤ : Opens E) 2 2) {g : E → ℝ}
    (hval_ext : (Wkp.value 2 uExt : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator g)
    (hpde_ext : (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 uExt x)) =ᵐ[volume]
      fun x ↦ -lam * Wkp.value 2 uExt x)
    (hv_int : Integrable (Wkp.value 2 uExt : E → ℝ) volume) (ξ : E) :
    (((4 * π ^ 2 * ‖ξ‖ ^ 2 - lam : ℝ) : ℂ)) *
      𝓕 (fun x : E ↦ ((Wkp.value 2 uExt x : ℝ) : ℂ)) ξ = 0 := by
  let v : E → ℝ := Wkp.value 2 uExt
  let χ : ContDiffBump (0 : E) :=
    { rIn := R, rOut := R + 1, rIn_pos := hR_pos, rIn_lt_rOut := lt_add_one R }
  have hχ_one_nhds : ∀ x ∈ (Ω : Set E), (χ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := fun x hx ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hΩ_sub hx)] with y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x : E, Δ f x = -(4 * π ^ 2 * ‖ξ‖ ^ 2) * f x) →
      (4 * π ^ 2 * ‖ξ‖ ^ 2 - lam) * ∫ x : E, f x * v x = 0 := by
    intro f hf_smooth hf_lap
    let ψ : 𝓓((⊤ : Opens E), ℝ) :=
      { toFun := fun x ↦ χ x * f x
        contDiff' := χ.contDiff.mul hf_smooth
        hasCompactSupport' := χ.hasCompactSupport.mul_right
        tsupport_subset' := subset_univ _ }
    have hψ_lap_ae : (fun x ↦ Δ (ψ : E → ℝ) x * v x) =ᵐ[volume]
        fun x ↦ -(4 * π ^ 2 * ‖ξ‖ ^ 2) * (f x * v x) := by
      filter_upwards [hval_ext] with x hxv
      by_cases hmem : x ∈ (Ω : Set E)
      · have heq : (ψ : E → ℝ) =ᶠ[𝓝 x] f := by
          filter_upwards [hχ_one_nhds x hmem] with y hy
          change χ y * f y = f y; rw [hy, one_mul]
        rw [(laplacian_congr_nhds heq).eq_of_nhds, hf_lap x]; ring
      · have hv0 : v x = 0 := hxv.trans (indicator_of_notMem hmem _)
        simp [hv0]
    have hψ_rhs_ae :
        (fun x ↦ (ψ : E → ℝ) x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 uExt x))
        =ᵐ[volume] fun x ↦ -lam * (f x * v x) := by
      filter_upwards [hval_ext, hpde_ext] with x hxv hpde
      rw [hpde]
      by_cases hmem : x ∈ (Ω : Set E)
      · have hχ1 : χ x = 1 :=
          χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hΩ_sub hmem))
        change (χ x * f x) * (-lam * v x) = -lam * (f x * v x)
        rw [hχ1, one_mul]; ring
      · have hv0 : Wkp.value 2 uExt x = 0 := hxv.trans (indicator_of_notMem hmem _)
        simp [v, hv0]
    have hibp := Wkp.integral_laplacian_smul_value_eq uExt ψ
    simp only [smul_eq_mul] at hibp
    change ∫ x, Δ (ψ : E → ℝ) x * v x =
      ∫ x, (ψ : E → ℝ) x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 uExt x) at hibp
    rw [integral_congr_ae hψ_lap_ae, integral_congr_ae hψ_rhs_ae,
      integral_const_mul, integral_const_mul] at hibp
    linarith
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ -2 * π * ⟪x, ξ⟫_ℝ) := by
    rw [fun_mul_inner_eq_innerSL (-2 * π) ξ]
    exact (innerSL ℝ ((-2 * π) • ξ)).contDiff
  have hcos_eq : (4 * π ^ 2 * ‖ξ‖ ^ 2 - lam) *
      ∫ x : E, Real.cos (-2 * π * ⟪x, ξ⟫_ℝ) * v x = 0 :=
    htest (fun x ↦ Real.cos (-2 * π * ⟪x, ξ⟫_ℝ)) (Real.contDiff_cos.comp hlin)
      fun x ↦ by rw [laplacian_cos_mul_inner]; ring
  have hsin_eq : (4 * π ^ 2 * ‖ξ‖ ^ 2 - lam) *
      ∫ x : E, Real.sin (-2 * π * ⟪x, ξ⟫_ℝ) * v x = 0 :=
    htest (fun x ↦ Real.sin (-2 * π * ⟪x, ξ⟫_ℝ)) (Real.contDiff_sin.comp hlin)
      fun x ↦ by rw [laplacian_sin_mul_inner]; ring
  rw [fourier_ofReal_eq v hv_int ξ, mul_add, ← mul_assoc]
  rw [← Complex.ofReal_mul, hcos_eq, Complex.ofReal_zero, zero_add]
  rw [← Complex.ofReal_mul, hsin_eq, Complex.ofReal_zero, zero_mul]

/-- **Unique continuation for `H²₀(Ω)` Laplacian eigenfunctions.**
On any bounded open set `Ω` in a nontrivial finite-dimensional real inner product space `E`, if
`u ∈ H²₀(Ω)` satisfies `-tr (D²u) = lam * u` almost everywhere on `Ω`, then `u = 0`. -/
theorem eq_zero_of_neg_trace_iteratedGradient_ae_eq_smul [Nontrivial E] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (lam : ℝ) (u : Wkp0 volume Ω 2 2)
    (h : (fun x ↦ -LinearMap.trace ℝ E (Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2) x))
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ lam * Wkp.value 2 (u : Wkp volume Ω 2 2) x) :
    u = 0 := by
  let uExt : Wkp0 volume (⊤ : Opens E) 2 2 := Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 2 u
  let v : E → ℝ := Wkp.value 2 (uExt : Wkp volume (⊤ : Opens E) 2 2)
  have hval_ext :
      (v : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator (Wkp.value 2 (u : Wkp volume Ω 2 2)) := by
    have h1 : (v : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        (Ω : Set E).indicator (Wkp.value 2 (u : Wkp volume Ω 2 2)) := by
      change (Wkp.value 2 (Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 2 u :
        Wkp volume (⊤ : Opens E) 2 2) : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] _
      rw [Wkp0.value_extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 2 u]
      exact coeFn_extendByZeroLpₗᵢ ℝ (μ := (volume : Measure E))
        Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (Wkp.value 2 (u : Wkp volume Ω 2 2))
    rwa [Opens.coe_top, Measure.restrict_univ] at h1
  let gExt : E → (E →L[ℝ] E) := Wkp.iteratedGradient 1 (uExt : Wkp volume (⊤ : Opens E) 2 2)
  have hgrad_ext :
      gExt =ᵐ[volume]
        (Ω : Set E).indicator (Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2)) := by
    have h1 : gExt =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        (Ω : Set E).indicator (Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2)) := by
      change (Wkp.iteratedGradient 1 (Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 2 u :
        Wkp volume (⊤ : Opens E) 2 2) : E → (E →L[ℝ] E))
          =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] _
      rw [Wkp0.iteratedGradient_extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 1 u]
      exact coeFn_extendByZeroLpₗᵢ ℝ (μ := (volume : Measure E))
        Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
        (Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2))
    rwa [Opens.coe_top, Measure.restrict_univ] at h1
  have hpde_ext : (fun x ↦ LinearMap.trace ℝ E (gExt x)) =ᵐ[volume] fun x ↦ -lam * v x := by
    have hΩ_ae : ∀ᵐ x ∂volume, x ∈ (Ω : Set E) →
        -LinearMap.trace ℝ E (Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2) x) =
          lam * Wkp.value 2 (u : Wkp volume Ω 2 2) x :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 h
    filter_upwards [hval_ext, hgrad_ext, hΩ_ae] with x hxv hxg hxΩ
    rw [hxv, hxg]
    by_cases hmem : x ∈ (Ω : Set E)
    · simp only [indicator_of_mem hmem]; linarith [hxΩ hmem]
    · simp only [indicator_of_notMem hmem, ContinuousLinearMap.toLinearMap_zero, map_zero, mul_zero]
  obtain ⟨R₀, hΩ_sub₀⟩ := hΩ.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_sub : (Ω : Set E) ⊆ Metric.ball (0 : E) R :=
    hΩ_sub₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hΩ_fin : (volume : Measure E) (Ω : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono hΩ_sub) measure_ball_lt_top
  have : IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ_fin⟩
  have hv_int : Integrable v volume := by
    have hu_memLp : MemLp (Wkp.value 2 (u : Wkp volume Ω 2 2)) 2
        ((volume : Measure E).restrict (Ω : Set E)) := Lp.memLp _
    have hu_intOn : IntegrableOn (Wkp.value 2 (u : Wkp volume Ω 2 2)) (Ω : Set E) volume :=
      memLp_one_iff_integrable.mp (hu_memLp.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
    exact (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu_intOn |>.congr hval_ext.symm
  have hF_ae : 𝓕 (fun x : E ↦ (v x : ℂ)) =ᵐ[volume] 0 := by
    have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ∉ {ξ : E | 4 * π ^ 2 * ‖ξ‖ ^ 2 = lam} :=
      measure_eq_zero_iff_ae_notMem.mp (volume_freq_locus_eq_zero lam)
    filter_upwards [hnull] with ξ hξ
    have hne : ((4 * π ^ 2 * ‖ξ‖ ^ 2 - lam : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hξ
    have hmul := fourier_mul_sub_eq_zero_of_trace_ae hR_pos hΩ_sub lam
      (uExt : Wkp volume (⊤ : Opens E) 2 2) hval_ext hpde_ext hv_int ξ
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hv_zero_C : (fun x : E ↦ (v x : ℂ)) =ᵐ[volume] 0 :=
    (Complex.ofRealCLM.integrable_comp hv_int).ae_eq_zero_of_fourier_ae_eq_zero hF_ae
  have hv_zero : v =ᵐ[volume] 0 :=
    hv_zero_C.mono fun x hx ↦ Complex.ofReal_eq_zero.mp hx
  have hu_val_zero : (Wkp.value 2 (u : Wkp volume Ω 2 2) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set E))) := by
    have hv_restrict : (v : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        (Wkp.value 2 (u : Wkp volume Ω 2 2) : E → ℝ) := by
      have h1 := Wkp0.value_extendByZeroₗᵢ (le_top : Ω ≤ ⊤) 2 u
      have h2 := coeFn_extendByZeroLpₗᵢ_restrict ℝ (μ := (volume : Measure E))
        Ω.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
        (Wkp.value 2 (u : Wkp volume Ω 2 2))
      simpa only [v, uExt, h1] using h2
    have hv_zero_r : v =ᵐ[volume.restrict (Ω : Set E)] (0 : E → ℝ) :=
      ae_restrict_of_ae hv_zero
    exact hv_restrict.symm.trans (hv_zero_r.trans (Lp.coeFn_zero ℝ 2 _).symm)
  apply Subtype.ext
  apply Wkp.ext 2
  rw [Submodule.coe_zero, ← Wkp.valueL_apply 2 (0 : Wkp volume Ω 2 2), map_zero]
  exact Lp.ext hu_val_zero

/-- **Unique continuation for `u ∈ wkp0Submodule volume Ω 2 2`.**
On a bounded open set `Ω` in a nontrivial finite-dimensional real inner product space `E`, any
`u : Wkp volume Ω 2 2` lying in `wkp0Submodule volume Ω 2 2` with `-tr (D²u) = lam * u` almost
everywhere on `Ω` vanishes identically. -/
theorem eq_zero_of_mem_wkp0Submodule_neg_trace_eq [Nontrivial E] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (lam : ℝ) {u : Wkp volume Ω 2 2}
    (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (h : (fun x ↦ -LinearMap.trace ℝ E (Wkp.iteratedGradient 1 u x))
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ lam * Wkp.value 2 u x) :
    u = 0 := by
  have hsub : (⟨u, hu⟩ : Wkp0 volume Ω 2 2) = 0 :=
    eq_zero_of_neg_trace_iteratedGradient_ae_eq_smul hΩ lam ⟨u, hu⟩ h
  exact congrArg Subtype.val hsub

/-- **Distributional unique continuation for `H²₀(Ω)` Laplacian eigenfunctions.**
On a bounded open set `Ω` in a nontrivial finite-dimensional real inner product space `E`, if
`u ∈ H²₀(Ω)` satisfies `∫ -(Δ φ) * u = ∫ φ * (lam * u)` for all test functions `φ : 𝓓(Ω, ℝ)`,
then `u = 0`. -/
theorem eq_zero_of_forall_integral_laplacian_eq_neg_mul [Nontrivial E] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (lam : ℝ) {u : Wkp volume Ω 2 2}
    (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, -(Δ (φ : E → ℝ) x) * Wkp.value 2 u x =
        ∫ x, (φ : E → ℝ) x * (lam * Wkp.value 2 u x)) :
    u = 0 := by
  have hloc : LocallyIntegrableOn (fun x ↦ -lam * Wkp.value 2 u x) Ω volume := by
    have hval_memLp : MemLp (Wkp.value 2 u) 2 ((volume : Measure E).restrict (Ω : Set E)) :=
      Lp.memLp _
    have hΩ_fin : (volume : Measure E) (Ω : Set E) < ⊤ := by
      obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
      exact lt_of_le_of_lt (measure_mono hR) measure_ball_lt_top
    have : IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hΩ_fin⟩
    have hint : IntegrableOn (Wkp.value 2 u) Ω volume :=
      memLp_one_iff_integrable.mp (hval_memLp.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
    exact IntegrableOn.locallyIntegrableOn (hint.const_mul (-lam))
  have htr : (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 u x))
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ -lam * Wkp.value 2 u x := by
    refine (Wkp.forall_integral_laplacian_smul_value_eq_iff u hloc).1 fun φ ↦ ?_
    have hφ := h φ
    have h1 : ∫ x, Δ (φ : E → ℝ) x * Wkp.value 2 u x =
        -(∫ x, -(Δ (φ : E → ℝ) x) * Wkp.value 2 u x) := by
      simp_rw [neg_mul, integral_neg, neg_neg]
    have h2 : ∫ x, (φ : E → ℝ) x * (-lam * Wkp.value 2 u x) =
        -(∫ x, (φ : E → ℝ) x * (lam * Wkp.value 2 u x)) := by
      have : (fun x ↦ (φ : E → ℝ) x * (-lam * Wkp.value 2 u x)) =
          fun x ↦ -((φ : E → ℝ) x * (lam * Wkp.value 2 u x)) := by
        ext x; ring
      rw [this, integral_neg]
    simp only [smul_eq_mul]
    rw [h1, h2, hφ]
  refine eq_zero_of_mem_wkp0Submodule_neg_trace_eq hΩ lam hu ?_
  filter_upwards [htr] with x hx
  linarith

end GeneralSpace

section Euclidean

/-- **Euclidean unique continuation for `H²₀(Ω)` Laplacian eigenfunctions (`1 ≤ d`).**
Let `Ω ⊆ ℝ^d` (`1 ≤ d`) be a bounded open set, `lam : ℝ`, and `u ∈ H²₀(Ω)` satisfy
`-Δ u = lam * u` almost everywhere in `Ω`. Then `u = 0`. -/
theorem eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam : ℝ) {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (h : (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Wkp.iteratedGradient 1 u x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ lam * Wkp.value 2 u x) :
    u = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) heq
    simp at h0
  exact eq_zero_of_mem_wkp0Submodule_neg_trace_eq hΩ lam hu h

/-- **Euclidean unique continuation for `H²₀(Ω)` Laplacian eigenfunctions (`2 ≤ d`).**
Specialization of `eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean` to dimensions
`d ≥ 2`. -/
theorem eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean_two_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam : ℝ) {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (h : (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Wkp.iteratedGradient 1 u x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ lam * Wkp.value 2 u x) :
    u = 0 :=
  eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean (le_trans (by decide : 1 ≤ 2) hd)
    hΩ lam hu h

end Euclidean

end Papers.arxiv_2305_18075
