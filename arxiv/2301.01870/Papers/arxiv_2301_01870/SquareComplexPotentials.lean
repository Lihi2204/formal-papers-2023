module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complexified Free-Boundary Potentials, Square Symmetry, and Cauchy Moments

This module formalizes the first part of Appendix B (`\label{sec:MOMA}`, equations
`\eqref{complex}`–`\eqref{slopem}`) of Yury Grabovsky and Lev Truskinovsky, *A class of nonlinear
elasticity problems with no local but many global minimizers* (`arXiv:2301.01870v1`), under
standard Lean axioms:

1. **Complexified free-boundary potentials and Cauchy–Riemann holomorphicity (`\eqref{complex}`)**:
   - `tildeHPlus`, `tildeHMinus`, `complexPotentialPlus`, and `complexPotentialMinus`.
   - `differentiableAt_complexGrad_of_harmonic`, `differentiableAt_complexPotentialPlus`, and
     `differentiableAt_complexPotentialMinus`.
   - `complexPotentialPlus_eq_of_fderiv_eq_zero` ($H_+(z) = \omega \bar{z}$ on $\partial\Omega$) and
     `complexPotentialPlus_sub_complexPotentialMinus` ($H_+(z) - H_-(z) = \bar{z}$ across
     $\partial A$).
2. **Four-fold square symmetry, Cauchy moment reduction, and corner tangent slope
   (`\eqref{sqsym}`, `\eqref{theeq}`, `\eqref{Gamma}`, `\eqref{shapeq}`, `\eqref{slopem}`)**:
   - `complexPotentialMinus_mul_I_of_rot_invariant`: $H_-(iz) = -i H_-(z)$.
   - `four_symm_moment_sum`: four-fold rotational cancellation for $4 \nmid n$ and factor $4$ for
     $n = 4k$.
   - `gammaMoment_eq_iff`: $\int_\Gamma H_-(z) z^{4k}\, dz = 0 \iff
     \int_\Gamma \bar{z} z^{4k}\, dz = \frac{(-1)^k i \omega}{(4k+1)(2k+1)}$.
   - `cornerSlope` $m(\omega) = \sqrt{\frac{1-\omega}{1+\omega}}$, `inv_cornerSlope_sq_add_one`,
     and `cornerSlope_div_sq_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Real Topology

/-! ### 1. Complexified Potentials and Cauchy–Riemann Relations (`\eqref{complex}`) -/

section ComplexPotentials

/-- Auxiliary harmonic potential
$\tilde{h}_+(x,y) = h(x,y) + \frac{1}{4}(\theta_1 - \theta_2)\omega(x^2+y^2)$
in $\Omega \setminus A$. -/
noncomputable def tildeHPlus (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  h z + (1 / 4 : ℝ) * (θ₁ - θ₂) * ω * (z.re ^ 2 + z.im ^ 2)

/-- Definitional formula for `tildeHPlus`. -/
lemma tildeHPlus_def (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) :
    tildeHPlus θ₁ θ₂ ω h z = h z + (1 / 4 : ℝ) * (θ₁ - θ₂) * ω * (z.re ^ 2 + z.im ^ 2) := rfl

/-- Auxiliary harmonic potential
$\tilde{h}_-(x,y) = h(x,y) - \frac{1}{4}(\theta_1 - \theta_2)(1-\omega)(x^2+y^2)$
in $A$. -/
noncomputable def tildeHMinus (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  h z - (1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω) * (z.re ^ 2 + z.im ^ 2)

/-- Definitional formula for `tildeHMinus`. -/
lemma tildeHMinus_def (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) :
    tildeHMinus θ₁ θ₂ ω h z =
      h z - (1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω) * (z.re ^ 2 + z.im ^ 2) := rfl

/-- Complexified potential
$H_+(z) = \frac{2}{\theta_1 - \theta_2}(\partial_x h - i\partial_y h) + \omega \bar{z}$
(`\eqref{complex}`). -/
noncomputable def complexPotentialPlus (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
    ((fderiv ℝ h z 1 : ℂ) - Complex.I * (fderiv ℝ h z Complex.I : ℂ)) + (ω : ℂ) * star z

/-- Complexified potential
$H_-(z) = \frac{2}{\theta_1 - \theta_2}(\partial_x h - i\partial_y h) - (1-\omega) \bar{z}$
(`\eqref{complex}`). -/
noncomputable def complexPotentialMinus (θ₁ θ₂ ω : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
    ((fderiv ℝ h z 1 : ℂ) - Complex.I * (fderiv ℝ h z Complex.I : ℂ)) -
    ((1 - ω : ℝ) : ℂ) * star z

private lemma fderiv_apply_const_eq_fderiv2' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} {F₀ : E} (hW : DifferentiableAt ℝ (fderiv ℝ W) F₀) (U V : E) :
    fderiv ℝ (fun F ↦ fderiv ℝ W F V) F₀ U = fderiv ℝ (fderiv ℝ W) F₀ U V := by
  have hev : (fun F ↦ fderiv ℝ W F V) = (ContinuousLinearMap.apply ℝ ℝ V) ∘ (fderiv ℝ W) := rfl
  rw [hev, fderiv_comp F₀ (ContinuousLinearMap.apply ℝ ℝ V).differentiableAt hW,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma fderiv_normSq_complex (z v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) z v = 2 * (z.re * v.re + z.im * v.im) := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    convert ((hasDerivAt_pow 2 z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt) using 1
    · rfl
    · exact ContinuousLinearMap.ext fun u ↦ by simp; ring
  have h2 : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    convert ((hasDerivAt_pow 2 z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt) using 1
    · rfl
    · exact ContinuousLinearMap.ext fun u ↦ by simp; ring
  rw [show (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) = (fun w ↦ w.re ^ 2) + (fun w ↦ w.im ^ 2) from rfl,
    (h1.add h2).fderiv]
  simp [mul_add]; ring

private lemma complexGrad_add_const_mul_normSq {h : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z)
    (c : ℝ) :
    ((fderiv ℝ (fun w ↦ h w + c * (w.re ^ 2 + w.im ^ 2)) z 1 : ℂ) -
      Complex.I * (fderiv ℝ (fun w ↦ h w + c * (w.re ^ 2 + w.im ^ 2)) z Complex.I : ℂ)) =
      ((fderiv ℝ h z 1 : ℂ) - Complex.I * (fderiv ℝ h z Complex.I : ℂ)) +
        ((2 * c : ℝ) : ℂ) * star z := by
  have hfd : fderiv ℝ (fun w ↦ h w + c * (w.re ^ 2 + w.im ^ 2)) z =
      fderiv ℝ h z + c • fderiv ℝ (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) z := by
    rw [show (fun w ↦ h w + c * (w.re ^ 2 + w.im ^ 2)) =
      h + c • (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) from rfl]
    exact (hh.hasFDerivAt.add ((by fun_prop : DifferentiableAt ℝ
      (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) z).hasFDerivAt.const_smul c)).fderiv
  rw [hfd]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, fderiv_normSq_complex,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add]
  apply Complex.ext <;> simp <;> ring

/-- Representation of `complexPotentialPlus` in terms of
$\partial_x \tilde{h}_+ - i \partial_y \tilde{h}_+$. -/
theorem complexPotentialPlus_eq_tildeHPlus {θ₁ θ₂ : ℝ} (hθ : θ₁ ≠ θ₂) (ω : ℝ)
    {h : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    complexPotentialPlus θ₁ θ₂ ω h z =
      ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
        ((fderiv ℝ (tildeHPlus θ₁ θ₂ ω h) z 1 : ℂ) -
          Complex.I * (fderiv ℝ (tildeHPlus θ₁ θ₂ ω h) z Complex.I : ℂ)) := by
  change complexPotentialPlus θ₁ θ₂ ω h z = ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
    ((fderiv ℝ (fun w ↦ h w + ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω) * (w.re ^ 2 + w.im ^ 2)) z 1 : ℂ) -
      Complex.I * (fderiv ℝ (fun w ↦ h w + ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω) *
        (w.re ^ 2 + w.im ^ 2)) z Complex.I : ℂ))
  rw [complexGrad_add_const_mul_normSq hh _, complexPotentialPlus]
  have hα : ((2 / (θ₁ - θ₂) : ℝ) : ℂ) * ((2 * ((1 / 4 : ℝ) * (θ₁
    - θ₂) * ω) : ℝ) : ℂ) = (ω : ℂ) := by
    exact_mod_cast (by field_simp [sub_ne_zero.mpr hθ]; ring :
      (2 / (θ₁ - θ₂)) * (2 * ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω)) = ω)
  linear_combination -(star z) * hα

/-- Representation of `complexPotentialMinus` in terms of
$\partial_x \tilde{h}_- - i \partial_y \tilde{h}_-$. -/
theorem complexPotentialMinus_eq_tildeHMinus {θ₁ θ₂ : ℝ} (hθ : θ₁ ≠ θ₂) (ω : ℝ)
    {h : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    complexPotentialMinus θ₁ θ₂ ω h z =
      ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
        ((fderiv ℝ (tildeHMinus θ₁ θ₂ ω h) z 1 : ℂ) -
          Complex.I * (fderiv ℝ (tildeHMinus θ₁ θ₂ ω h) z Complex.I : ℂ)) := by
  have heq : tildeHMinus θ₁ θ₂ ω h =
      fun w ↦ h w + (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)) * (w.re ^ 2 + w.im ^ 2) := by
    ext w; dsimp only [tildeHMinus]; ring
  rw [heq, complexGrad_add_const_mul_normSq hh _, complexPotentialMinus]
  have hα : ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
      ((2 * (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)) : ℝ) : ℂ) = -((1 - ω : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [sub_ne_zero.mpr hθ]; ring :
      (2 / (θ₁ - θ₂)) * (2 * (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω))) = -(1 - ω))
  linear_combination -(star z) * hα

/-- Cauchy–Riemann holomorphicity: if $u : \mathbb{C} \to \mathbb{R}$ is $C^2$ at $z$ and
harmonic ($\partial_x^2 u(z) + \partial_y^2 u(z) = 0$), then $\partial_x u - i \partial_y u$ is
complex-differentiable at $z$. -/
theorem differentiableAt_complexGrad_of_harmonic {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z)
    (hharm : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I = 0) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ (fderiv ℝ u w 1 : ℂ) - Complex.I * (fderiv ℝ u w Complex.I : ℂ)) z := by
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let mulICLM : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  let L : ℂ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ u) z))
      -
      mulICLM.comp (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
        (fderiv ℝ (fderiv ℝ u) z)))
  have hL_fderiv : HasFDerivAt
      (fun w : ℂ ↦ (fderiv ℝ u w 1 : ℂ) - Complex.I * (fderiv ℝ u w Complex.I : ℂ)) L z := by
    convert (Complex.ofRealCLM.hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hD₁.hasFDerivAt)).sub
      (mulICLM.hasFDerivAt.comp z (Complex.ofRealCLM.hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hD₁.hasFDerivAt))) using 1
    ext w; simp [mulICLM]
  have hmix : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    (hu.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hharm' : fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I = 0 := by
    rwa [← fderiv_apply_const_eq_fderiv2' hD₁ 1 1,
      ← fderiv_apply_const_eq_fderiv2' hD₁ Complex.I Complex.I]
  have hCR : L Complex.I = Complex.I * L 1 := by
    simp only [L, mulICLM, sub_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hmix]
    apply Complex.ext <;> simp; linarith
  have hL_apply : ∀ w : ℂ, (ContinuousLinearMap.toSpanSingleton ℂ (L 1)) w = L w := by
    intro w
    calc (ContinuousLinearMap.toSpanSingleton ℂ (L 1)) w
        = (w.re • (1 : ℂ) + w.im • Complex.I) * L 1 := by
          rw [ContinuousLinearMap.toSpanSingleton_apply]; congr 1
          apply Complex.ext <;> simp
      _ = L (w.re • (1 : ℂ) + w.im • Complex.I) := by
          rw [map_add, map_smul, map_smul, hCR]
          apply Complex.ext <;> simp; ring
      _ = L w := by
          congr 1; apply Complex.ext <;> simp
  refine ⟨ContinuousLinearMap.toSpanSingleton ℂ (L 1), ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL_fderiv ⊢
  simpa only [hL_apply] using hL_fderiv

private lemma laplacian_add_const_mul_normSq {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z)
    (c : ℝ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) w Complex.I) z
        Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ h w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ h w Complex.I) z Complex.I + 4 * c := by
  have hev_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ h w := by
    filter_upwards [hh.eventually (by simp)] with w hw; exact hw.differentiableAt two_ne_zero
  have hev1 : (fun w ↦ fderiv ℝ (fun ζ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) w 1) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ h w 1 + (2 * c) * Complex.reCLM w := by
    filter_upwards [hev_diff] with w hw
    rw [show (fun ζ : ℂ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) =
      h + c • (fun ζ : ℂ ↦ ζ.re ^ 2 + ζ.im ^ 2) from rfl,
      (hw.hasFDerivAt.add ((by fun_prop : DifferentiableAt ℝ
        (fun ζ : ℂ ↦ ζ.re ^ 2 + ζ.im ^ 2) w).hasFDerivAt.const_smul c)).fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, fderiv_normSq_complex,
      Complex.one_re, Complex.one_im, Complex.reCLM_apply, smul_eq_mul]; ring
  have hevI : (fun w ↦ fderiv ℝ (fun ζ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ h w Complex.I + (2 * c) * Complex.imCLM w := by
    filter_upwards [hev_diff] with w hw
    rw [show (fun ζ : ℂ ↦ h ζ + c * (ζ.re ^ 2 + ζ.im ^ 2)) =
      h + c • (fun ζ : ℂ ↦ ζ.re ^ 2 + ζ.im ^ 2) from rfl,
      (hw.hasFDerivAt.add ((by fun_prop : DifferentiableAt ℝ
        (fun ζ : ℂ ↦ ζ.re ^ 2 + ζ.im ^ 2) w).hasFDerivAt.const_smul c)).fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, fderiv_normSq_complex,
      Complex.I_re, Complex.I_im, Complex.imCLM_apply, smul_eq_mul]; ring
  rw [Filter.EventuallyEq.fderiv_eq hev1, Filter.EventuallyEq.fderiv_eq hevI]
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hadd1 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hD₁.hasFDerivAt).add
    (Complex.reCLM.hasFDerivAt.const_smul (2 * c))
  have haddI := ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hD₁.hasFDerivAt).add
    (Complex.imCLM.hasFDerivAt.const_smul (2 * c))
  rw [show (fun w ↦ fderiv ℝ h w 1 + 2 * c * Complex.reCLM w) =
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) ∘ fderiv ℝ h + (2 * c) • Complex.reCLM) from rfl,
    show (fun w ↦ fderiv ℝ h w Complex.I + 2 * c * Complex.imCLM w) =
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I) ∘ fderiv ℝ h + (2 * c) • Complex.imCLM) from rfl,
    hadd1.fderiv, haddI.fderiv, fderiv_apply_const_eq_fderiv2' hD₁ 1 1,
    fderiv_apply_const_eq_fderiv2' hD₁ Complex.I Complex.I]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.I_im, smul_eq_mul, mul_one]
  ring

/-- Holomorphicity of $H_+$ in $\Omega \setminus A$
when $\Delta h = -(\theta_1 - \theta_2)\omega$. -/
theorem differentiableAt_complexPotentialPlus {θ₁ θ₂ : ℝ} (hθ : θ₁ ≠ θ₂) (ω : ℝ)
    {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z)
    (hlap : fderiv ℝ (fun w ↦ fderiv ℝ h w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ h w Complex.I) z Complex.I = -(θ₁ - θ₂) * ω) :
    DifferentiableAt ℂ (complexPotentialPlus θ₁ θ₂ ω h) z := by
  have hev : complexPotentialPlus θ₁ θ₂ ω h =ᶠ[𝓝 z] fun w ↦
      ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
        ((fderiv ℝ (tildeHPlus θ₁ θ₂ ω h) w 1 : ℂ) -
          Complex.I * (fderiv ℝ (tildeHPlus θ₁ θ₂ ω h) w Complex.I : ℂ)) := by
    filter_upwards [hh.eventually (by simp)] with w hw
    exact complexPotentialPlus_eq_tildeHPlus hθ ω (hw.differentiableAt two_ne_zero)
  rw [hev.differentiableAt_iff]
  refine (differentiableAt_complexGrad_of_harmonic
    (hh.add (contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
      (Complex.imCLM.contDiff.pow 2))).contDiffAt) ?_).const_mul _
  change fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦
      h ζ + ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω) * (ζ.re ^ 2 + ζ.im ^ 2)) w 1) z 1 +
    fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦
      h ζ + ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω) * (ζ.re ^ 2 + ζ.im ^ 2)) w Complex.I) z Complex.I = 0
  rw [laplacian_add_const_mul_normSq hh ((1 / 4 : ℝ) * (θ₁ - θ₂) * ω), hlap]; ring

/-- Holomorphicity of $H_-$ in $A$
when $\Delta h = (\theta_1 - \theta_2)(1 - \omega)$. -/
theorem differentiableAt_complexPotentialMinus {θ₁ θ₂ : ℝ} (hθ : θ₁ ≠ θ₂) (ω : ℝ)
    {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z)
    (hlap : fderiv ℝ (fun w ↦ fderiv ℝ h w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ h w Complex.I) z Complex.I = (θ₁ - θ₂) * (1 - ω)) :
    DifferentiableAt ℂ (complexPotentialMinus θ₁ θ₂ ω h) z := by
  have hev : complexPotentialMinus θ₁ θ₂ ω h =ᶠ[𝓝 z] fun w ↦
      ((2 / (θ₁ - θ₂) : ℝ) : ℂ) *
        ((fderiv ℝ (tildeHMinus θ₁ θ₂ ω h) w 1 : ℂ) -
          Complex.I * (fderiv ℝ (tildeHMinus θ₁ θ₂ ω h) w Complex.I : ℂ)) := by
    filter_upwards [hh.eventually (by simp)] with w hw
    exact complexPotentialMinus_eq_tildeHMinus hθ ω (hw.differentiableAt two_ne_zero)
  rw [hev.differentiableAt_iff]
  refine (differentiableAt_complexGrad_of_harmonic
    (hh.sub (contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
      (Complex.imCLM.contDiff.pow 2))).contDiffAt) ?_).const_mul _
  have heq_fn : (fun x ↦ h x - 1 / 4 * (θ₁ - θ₂) * (1 - ω) *
      (Complex.reCLM x ^ 2 + Complex.imCLM x ^ 2)) =
      fun ζ ↦ h ζ + (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)) * (ζ.re ^ 2 + ζ.im ^ 2) := by
    ext ζ; simp only [Complex.reCLM_apply, Complex.imCLM_apply]; ring
  rw [heq_fn]
  change fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦
      h ζ + (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)) * (ζ.re ^ 2 + ζ.im ^ 2)) w 1) z 1 +
    fderiv ℝ (fun w ↦ fderiv ℝ (fun ζ ↦
      h ζ + (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)) * (ζ.re ^ 2 + ζ.im ^ 2)) w Complex.I) z
      Complex.I = 0
  rw [laplacian_add_const_mul_normSq hh (-(1 / 4 : ℝ) * (θ₁ - θ₂) * (1 - ω)), hlap]; ring

/-- First boundary condition in `\eqref{complex}`: where $\nabla h(z) = 0$ (on $\partial\Omega$),
$H_+(z) = \omega \bar{z}$. -/
theorem complexPotentialPlus_eq_of_fderiv_eq_zero (θ₁ θ₂ ω : ℝ) {h : ℂ → ℝ} {z : ℂ}
    (hh : fderiv ℝ h z = 0) :
    complexPotentialPlus θ₁ θ₂ ω h z = (ω : ℂ) * star z := by
  simp [complexPotentialPlus, hh]

/-- Second boundary condition (interface jump) in `\eqref{complex}`: across $\partial A$ where
$\nabla h_+ = \nabla h_-$, $H_+(z) - H_-(z) = \bar{z}$. -/
theorem complexPotentialPlus_sub_complexPotentialMinus (θ₁ θ₂ ω : ℝ)
    {hPlus hMinus : ℂ → ℝ} {z : ℂ} (hgrad : fderiv ℝ hPlus z = fderiv ℝ hMinus z) :
    complexPotentialPlus θ₁ θ₂ ω hPlus z - complexPotentialMinus θ₁ θ₂ ω hMinus z = star z := by
  simp only [complexPotentialPlus, complexPotentialMinus, hgrad, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

end ComplexPotentials

/-! ### 2. Square Symmetry, Cauchy Moments, and Corner Slope (`\eqref{sqsym}`–`\eqref{slopem}`) -/

section SquareMoments

/-- Four-fold rotational symmetry `\eqref{sqsym}`: if $h(iz) = h(z)$ identically, then
$H_-(iz) = -i H_-(z)$. -/
theorem complexPotentialMinus_mul_I_of_rot_invariant (θ₁ θ₂ ω : ℝ) {h : ℂ → ℝ}
    (hrot : ∀ w : ℂ, h (Complex.I * w) = h w) {z : ℂ} (hh : DifferentiableAt ℝ h (Complex.I * z)) :
    complexPotentialMinus θ₁ θ₂ ω h (Complex.I * z) =
      -Complex.I * complexPotentialMinus θ₁ θ₂ ω h z := by
  let rotI : ℂ →L[ℝ] ℂ :=
    { toFun := fun w ↦ Complex.I * w, map_add' := fun w₁ w₂ ↦ mul_add _ _ _
      map_smul' := fun c w ↦ by simp [Complex.real_smul]; ring
      cont := by fun_prop }
  have hcomp : fderiv ℝ (fun w ↦ h (Complex.I * w)) z = (fderiv ℝ h (Complex.I * z)).comp rotI :=
    (hh.hasFDerivAt.comp z rotI.hasFDerivAt).fderiv
  rw [show (fun w ↦ h (Complex.I * w)) = h from funext hrot] at hcomp
  have h1 : fderiv ℝ h z 1 = fderiv ℝ h (Complex.I * z) Complex.I := by
    simpa [rotI] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hcomp
  have hI : fderiv ℝ h z Complex.I = -fderiv ℝ h (Complex.I * z) 1 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hcomp
    have hII : rotI Complex.I = (-1 : ℝ) • (1 : ℂ) := by simp [rotI]
    rw [this, ContinuousLinearMap.comp_apply, hII, map_smul, smul_eq_mul]; ring
  simp only [complexPotentialMinus, h1, hI,
    show star (Complex.I * z) = -Complex.I * star z by simp [mul_comm], Complex.ofReal_neg]
  linear_combination
    (((2 / (θ₁ - θ₂) : ℝ) : ℂ) * (fderiv ℝ h (Complex.I * z) 1 : ℂ)) * Complex.I_sq

/-- Four-fold rotational moment reduction (`\eqref{theeq}` $\to$ `\eqref{Gamma}`):
under $H(iz) = -i H(z)$, the sum over the four rotated arcs vanishes whenever $4 \nmid n$ and
equals $4 H(z) z^{4k}$ when $n = 4k$. -/
theorem four_symm_moment_sum {H : ℂ → ℂ} (hH : ∀ z, H (Complex.I * z) = -Complex.I * H z)
    (z : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range 4, H (Complex.I ^ k * z) * (Complex.I ^ k * z) ^ n * Complex.I ^ k) =
      if 4 ∣ n then 4 * (H z * z ^ n) else 0 := by
  have hstep : ∀ k : ℕ, H (Complex.I ^ k * z) * (Complex.I ^ k * z) ^ n * Complex.I ^ k =
      (Complex.I ^ n) ^ k * (H z * z ^ n) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Complex.I ^ (k + 1) * z = Complex.I * (Complex.I ^ k * z) by ring, hH, pow_succ]
      calc (-Complex.I * H (Complex.I ^ k * z)) * (Complex.I * (Complex.I ^ k * z)) ^ n *
              (Complex.I ^ k * Complex.I)
          = (-Complex.I * Complex.I) * Complex.I ^ n *
              (H (Complex.I ^ k * z) * (Complex.I ^ k * z) ^ n * Complex.I ^ k) := by
            rw [mul_pow]; ring
        _ = 1 * Complex.I ^ n * ((Complex.I ^ n) ^ k * (H z * z ^ n)) := by
            rw [ih, show -Complex.I * Complex.I = 1 by simp]
        _ = (Complex.I ^ n) ^ (k + 1) * (H z * z ^ n) := by rw [pow_succ]; ring
  simp_rw [hstep, ← Finset.sum_mul]
  have hI4 : (Complex.I ^ n) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm n 4, pow_mul, Complex.I_pow_four, one_pow]
  split_ifs with h4
  · congr 1; obtain ⟨k, rfl⟩ := h4
    simp [show Complex.I ^ (4 * k) = 1 by rw [pow_mul, Complex.I_pow_four, one_pow]]
  · have hIn_ne : Complex.I ^ n ≠ 1 := by
      intro h1
      have hrem : Complex.I ^ (n % 4) = 1 := by
        have : Complex.I ^ (n % 4 + 4 * (n / 4)) = 1 := by rwa [Nat.mod_add_div n 4]
        rwa [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one] at this
      have hlt4 : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases h : n % 4
      · exact h4 (Nat.dvd_of_mod_eq_zero h)
      · simp only [pow_one] at hrem; have := congrArg Complex.im hrem; simp at this
      · simp only [Complex.I_sq] at hrem; norm_num at hrem
      · rw [show Complex.I ^ (3 : ℕ) = -Complex.I by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq]; ring] at hrem
        have := congrArg Complex.im hrem; simp at this
    have hgeom := geom_sum_mul (Complex.I ^ n) 4
    rw [hI4, sub_self, mul_eq_zero] at hgeom
    exact mul_eq_zero_of_left (hgeom.resolve_right (sub_ne_zero.mpr hIn_ne)) _

private lemma corner_endpoint_powers (k : ℕ) :
    let zP : ℂ := (1 / Real.sqrt 2 : ℝ) + Complex.I * (1 / Real.sqrt 2 : ℝ)
    let zM : ℂ := (1 / Real.sqrt 2 : ℝ) - Complex.I * (1 / Real.sqrt 2 : ℝ)
    zP ^ (4 * k + 1) - zM ^ (4 * k + 1) = (-1 : ℂ) ^ k * Complex.I * Real.sqrt 2 ∧
      zP ^ (4 * k + 2) - zM ^ (4 * k + 2) = (-1 : ℂ) ^ k * 2 * Complex.I := by
  intro zP zM
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hzP2 : zP ^ 2 = Complex.I := by
    dsimp only [zP]
    rw [show ((1 / Real.sqrt 2 : ℝ) + Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ 2 =
      (1 + Complex.I) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2 by push_cast; ring, hs2,
      show (1 + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq]; ring
  have hzM2 : zM ^ 2 = -Complex.I := by
    dsimp only [zM]
    rw [show ((1 / Real.sqrt 2 : ℝ) - Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ 2 =
      (1 - Complex.I) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2 by push_cast; ring, hs2,
      show (1 - Complex.I) ^ 2 = -2 * Complex.I by linear_combination Complex.I_sq]; ring
  have hzP4k : zP ^ (4 * k) = (-1 : ℂ) ^ k := by
    rw [pow_mul, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hzP2, Complex.I_sq]
  have hzM4k : zM ^ (4 * k) = (-1 : ℂ) ^ k := by
    rw [pow_mul, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hzM2,
      show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq]
  constructor
  · rw [pow_add, pow_one, pow_add, pow_one, hzP4k, hzM4k]; dsimp only [zP, zM]; push_cast
    have hdiff : ((Real.sqrt 2 : ℂ)⁻¹ + Complex.I * (Real.sqrt 2 : ℂ)⁻¹) -
        ((Real.sqrt 2 : ℂ)⁻¹ - Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = Complex.I * Real.sqrt 2 := by
      field_simp [hs2_ne]; rw [hs2]; ring
    linear_combination (-1 : ℂ) ^ k * hdiff
  · rw [pow_add, pow_add, hzP4k, hzM4k, hzP2, hzM2]; ring

/-- Moment equation `\eqref{shapeq}` along the right interface arc $\Gamma$:
$\int_\Gamma H_-(z) z^{4k}\,dz = 0$ holds iff
$\int_\Gamma \bar{z} z^{4k}\,dz = \frac{(-1)^k i \omega}{(4k+1)(2k+1)}$. -/
theorem gammaMoment_eq_iff (ω : ℝ) (k : ℕ) {z : ℝ → ℂ}
    (hz_diff : ∀ t ∈ Set.uIcc (-1 / Real.sqrt 2) (1 / Real.sqrt 2), DifferentiableAt ℝ z t)
    (hz_cont : ContinuousOn (deriv z) (Set.uIcc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)))
    (hz_bot : z (-1 / Real.sqrt 2) = (1 / Real.sqrt 2 : ℝ) - Complex.I * (1 / Real.sqrt 2 : ℝ))
    (hz_top : z (1 / Real.sqrt 2) = (1 / Real.sqrt 2 : ℝ) + Complex.I * (1 / Real.sqrt 2 : ℝ)) :
    (∫ t in (-1 / Real.sqrt 2)..(1 / Real.sqrt 2),
      ((ω : ℂ) * (Real.sqrt 2 - z t) - star (z t)) * z t ^ (4 * k) * deriv z t) = 0 ↔
      (∫ t in (-1 / Real.sqrt 2)..(1 / Real.sqrt 2),
        star (z t) * z t ^ (4 * k) * deriv z t) =
        (-1 : ℂ) ^ k * Complex.I * ω / ((4 * (k : ℂ) + 1) * (2 * (k : ℂ) + 1)) := by
  let a : ℝ := -1 / Real.sqrt 2; let b : ℝ := 1 / Real.sqrt 2
  have hz_cont_fn : ContinuousOn z (Set.uIcc a b) :=
    fun t ht ↦ (hz_diff t ht).continuousAt.continuousWithinAt
  have hint_star : IntervalIntegrable (fun t ↦ star (z t) * z t ^ (4 * k) * deriv z t) volume a b :=
    (((continuous_star.comp_continuousOn hz_cont_fn).mul
      (hz_cont_fn.pow _)).mul hz_cont).intervalIntegrable
  let F : ℝ → ℂ := fun t ↦
    (ω : ℂ) * (Real.sqrt 2 * z t ^ (4 * k + 1) / (4 * (k : ℂ) + 1) -
      z t ^ (4 * k + 2) / (4 * (k : ℂ) + 2))
  have hF_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((ω : ℂ) * (Real.sqrt 2 - z t) * z t ^ (4 * k) * deriv z t) t := by
    intro t ht
    have hzt : HasDerivAt z (deriv z t) t := (hz_diff t ht).hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ z s ^ (4 * k + 1))
        (((4 * k + 1 : ℕ) : ℂ) * z t ^ (4 * k) * deriv z t) t := by
      convert hzt.pow (4 * k + 1) using 1; simp
    have hd2 : HasDerivAt (fun s ↦ z s ^ (4 * k + 2))
        (((4 * k + 2 : ℕ) : ℂ) * z t ^ (4 * k + 1) * deriv z t) t := by
      convert hzt.pow (4 * k + 2) using 1; simp
    convert (((hd1.const_mul (Real.sqrt 2 : ℂ)).div_const ((4 * k + 1 : ℕ) : ℂ)).sub
      (hd2.div_const ((4 * k + 2 : ℕ) : ℂ))).const_mul (ω : ℂ) using 1
    · ext s; simp only [Pi.sub_apply, F]; push_cast; ring
    · push_cast
      have h41 : (4 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (4 * k)
      have h42 : (4 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (4 * k + 1)
      field_simp [h41, h42]; rw [pow_succ]; ring
  have hint_poly : IntervalIntegrable
      (fun t ↦ (ω : ℂ) * (Real.sqrt 2 - z t) * z t ^ (4 * k) * deriv z t) volume a b :=
    (((continuousOn_const.mul (continuousOn_const.sub hz_cont_fn)).mul
      (hz_cont_fn.pow _)).mul hz_cont).intervalIntegrable
  obtain ⟨hp1, hp2⟩ := corner_endpoint_powers k
  have hFb_sub_Fa : F b - F a =
      (-1 : ℂ) ^ k * Complex.I * ω / ((4 * (k : ℂ) + 1) * (2 * (k : ℂ) + 1)) := by
    have hdiff_F : F b - F a =
        (ω : ℂ) * (Real.sqrt 2 *
          (((1 / Real.sqrt 2 : ℝ) + Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ (4 * k + 1) -
            ((1 / Real.sqrt 2 : ℝ) - Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ (4 * k + 1)) /
          (4 * (k : ℂ) + 1) -
        (((1 / Real.sqrt 2 : ℝ) + Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ (4 * k + 2) -
            ((1 / Real.sqrt 2 : ℝ) - Complex.I * (1 / Real.sqrt 2 : ℝ)) ^ (4 * k + 2)) /
          (4 * (k : ℂ) + 2)) := by dsimp only [F, a, b]; rw [hz_top, hz_bot]; ring
    rw [hdiff_F, hp1, hp2]
    have h41 : (4 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (4 * k)
    have h42 : (4 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (4 * k + 1)
    have h21 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    have hs2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc (ω : ℂ) * (Real.sqrt 2 * ((-1 : ℂ) ^ k * Complex.I * Real.sqrt 2) / (4 * (k : ℂ) + 1) -
          (-1 : ℂ) ^ k * 2 * Complex.I / (4 * (k : ℂ) + 2))
        = (ω : ℂ) * ((-1 : ℂ) ^ k * Complex.I * (Real.sqrt 2 * Real.sqrt 2) / (4 * (k : ℂ) + 1) -
            (-1 : ℂ) ^ k * 2 * Complex.I / (4 * (k : ℂ) + 2)) := by ring
      _ = (-1 : ℂ) ^ k * Complex.I * (ω : ℂ) / ((4 * (k : ℂ) + 1) * (2 * (k : ℂ) + 1)) := by
          rw [hs2]; field_simp [h41, h42, h21]; ring
  have hsub_eq : (∫ t in a..b,
      ((ω : ℂ) * (Real.sqrt 2 - z t) - star (z t)) * z t ^ (4 * k) * deriv z t) =
      (∫ t in a..b, (ω : ℂ) * (Real.sqrt 2 - z t) * z t ^ (4 * k) * deriv z t) -
        (∫ t in a..b, star (z t) * z t ^ (4 * k) * deriv z t) := by
    rw [← intervalIntegral.integral_sub hint_poly hint_star]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsub_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_poly, hFb_sub_Fa,
    sub_eq_zero, eq_comm]

/-- Corner tangent slope $m(\omega) = \sqrt{\frac{1-\omega}{1+\omega}}$ (`\eqref{slopem}`). -/
noncomputable def cornerSlope (ω : ℝ) : ℝ :=
  Real.sqrt ((1 - ω) / (1 + ω))

/-- Definitional formula for `cornerSlope`. -/
lemma cornerSlope_def (ω : ℝ) :
    cornerSlope ω = Real.sqrt ((1 - ω) / (1 + ω)) := rfl

/-- Fundamental algebraic relation $\frac{1}{m(\omega)^2 + 1} = \frac{\omega + 1}{2}$ for
`ω ∈ (-1, 1]`. -/
theorem inv_cornerSlope_sq_add_one {ω : ℝ} (hω1 : -1 < ω) (hω2 : ω ≤ 1) :
    1 / (cornerSlope ω ^ 2 + 1) = (ω + 1) / 2 := by
  have hpos : 0 < 1 + ω := by linarith
  rw [cornerSlope, Real.sq_sqrt (div_nonneg (by linarith) hpos.le)]
  field_simp [hpos.ne']; ring

/-- Corner slope ratio $\frac{m(\omega)}{m(\omega)^2 + 1} = \frac{\sqrt{1 - \omega^2}}{2}$ for
`ω ∈ (-1, 1]`. -/
theorem cornerSlope_div_sq_add_one {ω : ℝ} (hω1 : -1 < ω) (hω2 : ω ≤ 1) :
    cornerSlope ω / (cornerSlope ω ^ 2 + 1) = Real.sqrt (1 - ω ^ 2) / 2 := by
  have hpos : 0 < 1 + ω := by linarith
  calc cornerSlope ω / (cornerSlope ω ^ 2 + 1)
      = cornerSlope ω * (1 / (cornerSlope ω ^ 2 + 1)) := by ring
    _ = Real.sqrt ((1 - ω) / (1 + ω)) * ((ω + 1) / 2) := by
        rw [inv_cornerSlope_sq_add_one hω1 hω2, cornerSlope]
    _ = Real.sqrt (((1 - ω) / (1 + ω)) * (1 + ω) ^ 2) / 2 := by
        rw [Real.sqrt_mul (div_nonneg (by linarith) hpos.le), Real.sqrt_sq hpos.le]; ring
    _ = Real.sqrt (1 - ω ^ 2) / 2 := by congr 2; field_simp [hpos.ne']; ring

end SquareMoments

end Papers.arxiv_2301_01870
