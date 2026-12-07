module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.MetricAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral

/-!
# Holographic Generating Functional, Hubbard-Stratonovich, and Euler PDE

This module formalizes Section 2 of Ebert, Ferko, and Sun (`arXiv:2304.08723v3`):
- Section 2.1: general multi-trace generating-functional variational relation and double-trace
  shift (`multiTraceDeformed_first_variation`, `doubleTrace_generating_shift`).
- Section 2.2: finite-dimensional Gaussian Hubbard-Stratonovich completing-the-square identity
  and saddle-point analysis (`hubbardStratonovich_gaussian_identity`,
  `hubbardStratonovich_saddle_point`).
- Section 2.3: chain-rule stress-tensor derivative (`stressTensor_chainRule_deriv`), ray-wise
  weighted Euler homogeneity PDE along $(t x_1, t^2 x_2)$ for $t > 0$
  (`euler_weighted_homogeneous_pos_x2`, `euler_weighted_homogeneous_pos_x1`), CFT-axis limit
  uniqueness along $(0, y)$ for $y > 0$ (`vanishing_shift_cft_limit_unique`), and intended-domain
  verification for $\mathcal{R}(x_1, x_2) = \sqrt{\frac{1}{2} x_2 - \frac{1}{4} x_1^2}$ on the
  physical cone $x_1^2 < 2 x_2$ (`rootTT_invariants_satisfies_euler_and_cft_limit`).

## Source correspondence
- `arxiv_v3.tex`: equations (508), (525)--(532), (540), (546),
  (552), (558), (583)--(644), (669), and (729)--(747).
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

/-- Section 2.1 generating-functional relation (eqs. (508), (525)--(532)): if
$w^{(\mu)}(J) = w^{(0)}(\widetilde{J}(J)) + \mu \, g(\sigma(J))$ with
$D w^{(0)}(\widetilde{J}) = \sigma$, then along any $C^1$ path $J(t)$ its first variation
satisfies $\frac{d}{dt} w^{(\mu)}(J(t)) = \langle \sigma, \widetilde{J}'(t) \rangle +
\mu (g \circ \sigma)'(t)$. -/
theorem multiTraceDeformed_first_variation {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w0 : V → ℝ} {Jtilde sigma : ℝ → V} {g : V → ℝ} {mu t : ℝ}
    {Jtilde' : V} {g' : ℝ}
    (hw0 : HasFDerivAt w0 (innerSL ℝ (sigma t)) (Jtilde t))
    (hJt : HasDerivAt Jtilde Jtilde' t)
    (hgs : HasDerivAt (fun s ↦ g (sigma s)) g' t) :
    HasDerivAt (fun s ↦ w0 (Jtilde s) + mu * g (sigma s))
      (⟪sigma t, Jtilde'⟫ + mu * g') t := by
  have hw := hw0.comp_hasDerivAt t hJt
  exact hw.add (hgs.const_mul mu)

private theorem hasFDerivAt_symm_quadForm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (M : V →L[ℝ] V) (hM : M.toLinearMap.IsSymmetric) (v : V) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ⟪x, M x⟫) (innerSL ℝ (M v)) v := by
  have hinner : HasFDerivAt (fun x ↦ ⟪x, M x⟫)
      ((fderivInnerCLM ℝ (v, M v)).comp ((ContinuousLinearMap.id ℝ V).prod M)) v :=
    (hasFDerivAt_id v).inner ℝ M.hasFDerivAt
  have hmul := hinner.const_mul (1 / 2 : ℝ)
  refine hmul.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hsymm : ⟪v, M w⟫ = ⟪M v, w⟫ := (hM v w).symm
  rw [hsymm, real_inner_comm w (M v)]
  ring

/-- Section 2.1 double-trace specialization (eqs. (540), (546), (552), and (558)): for a
symmetric continuous linear operator $M$ on a real inner product space, the quadratic
deformation $f(\sigma) = \frac{1}{2} \langle \sigma, M \sigma \rangle$ has Fr\'echet
derivative $D f(\sigma) = \langle M \sigma, \cdot \rangle$, and substituting into eq. (508)
gives $w^{(0)}(\widetilde{J}) + (f(\sigma) - D f(\sigma)(\sigma)) =
w^{(0)}(\widetilde{J}) - \frac{1}{2} \langle \sigma, M \sigma \rangle$. -/
theorem doubleTrace_generating_shift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w0 : V → ℝ) (M : V →L[ℝ] V) (hM : M.toLinearMap.IsSymmetric) (Jtilde sigma : V) :
    let f : V → ℝ := fun v ↦ (1 / 2 : ℝ) * ⟪v, M v⟫
    HasFDerivAt f (innerSL ℝ (M sigma)) sigma ∧
      w0 Jtilde + (f sigma - fderiv ℝ f sigma sigma) =
        w0 Jtilde - (1 / 2 : ℝ) * ⟪sigma, M sigma⟫ := by
  intro f
  have hf : HasFDerivAt f (innerSL ℝ (M sigma)) sigma :=
    hasFDerivAt_symm_quadForm M hM sigma
  refine ⟨hf, ?_⟩
  rw [hf.fderiv]
  simp only [f, innerSL_apply_apply, real_inner_comm (M sigma) sigma]
  ring

/-- Section 2.2 finite-dimensional Gaussian Hubbard-Stratonovich decoupling identity
(eqs. (583)--(612)): integrating out an auxiliary field $h \in \mathbb{R}$ linearly coupled to
$\mathcal{O}$ with Gaussian weight $e^{-h^2/(2\mu)}$ yields $e^{-J \mathcal{O} + \frac{1}{2}\mu
\mathcal{O}^2}$. -/
theorem hubbardStratonovich_gaussian_identity {mu J O : ℝ} (hmu : 0 < mu) :
    let normFactor := Real.sqrt (1 / (2 * Real.pi * mu))
    (normFactor * ∫ h : ℝ, Real.exp (-(h ^ 2 / (2 * mu)) - (J + h) * O)) =
      Real.exp (-J * O + (1 / 2 : ℝ) * mu * O ^ 2) := by
  intro normFactor
  have hexp : (fun h : ℝ ↦ Real.exp (-(h ^ 2 / (2 * mu)) - (J + h) * O)) =
      (fun h : ℝ ↦ Real.exp (-J * O + (1 / 2 : ℝ) * mu * O ^ 2) *
        Real.exp (-(1 / (2 * mu)) * (h + mu * O) ^ 2)) := by
    ext h
    rw [← Real.exp_add]
    congr 1
    field_simp [hmu.ne']
    ring
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_add_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(1 / (2 * mu)) * u ^ 2)) (mu * O),
    integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : normFactor * Real.sqrt (Real.pi / (1 / (2 * mu))) = 1 := by
    dsimp [normFactor]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (1 / (2 * Real.pi * mu)) * (Real.pi / (1 / (2 * mu))) = 1 := by
      field_simp [hmu.ne', hpi.ne']
    rw [hprod, Real.sqrt_one]
  calc
    normFactor * (Real.exp (-J * O + (1 / 2 : ℝ) * mu * O ^ 2) *
        Real.sqrt (Real.pi / (1 / (2 * mu))))
        = (normFactor * Real.sqrt (Real.pi / (1 / (2 * mu)))) *
            Real.exp (-J * O + (1 / 2 : ℝ) * mu * O ^ 2) := by ring
    _ = Real.exp (-J * O + (1 / 2 : ℝ) * mu * O ^ 2) := by rw [hnorm, one_mul]

/-- Section 2.2 saddle-point analysis (eqs. (591), (620), (633), and (642)): if
$M_{\mathrm{inv}}$ is symmetric with left inverse $M$, $D w^{(0)}(\widetilde{h}) =
\langle \sigma, \cdot \rangle$, and $\widetilde{h}$ is a stationary point of the
Hubbard-Stratonovich functional $w_{\mathrm{HS}}(h) = w^{(0)}(h) -
\frac{1}{2}\langle h - J, M_{\mathrm{inv}}(h - J) \rangle$ (so
$D w^{(0)}(\widetilde{h}) - M_{\mathrm{inv}}(\widetilde{h} - J) = 0$), then
$\widetilde{h} = J + M \sigma$ and the saddle value reproduces
$w^{(0)}(J + M \sigma) - \frac{1}{2}\langle \sigma, M \sigma \rangle$. -/
theorem hubbardStratonovich_saddle_point {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w0 : V → ℝ} (M M_inv : V →L[ℝ] V)
    (hMinv_symm : M_inv.toLinearMap.IsSymmetric)
    (hM_left : ∀ v, M (M_inv v) = v)
    {J htilde sigma : V}
    (hw0 : HasFDerivAt w0 (innerSL ℝ sigma) htilde)
    (hsaddle : HasFDerivAt (fun h ↦ w0 h - (1 / 2 : ℝ) * ⟪h - J, M_inv (h - J)⟫)
      (0 : V →L[ℝ] ℝ) htilde) :
    htilde = J + M sigma ∧
      w0 htilde - (1 / 2 : ℝ) * ⟪htilde - J, M_inv (htilde - J)⟫ =
        w0 (J + M sigma) - (1 / 2 : ℝ) * ⟪sigma, M sigma⟫ := by
  have hshift : HasFDerivAt (fun h : V ↦ h - J) (ContinuousLinearMap.id ℝ V) htilde :=
    (hasFDerivAt_id htilde).sub_const J
  have hquad : HasFDerivAt (fun h ↦ (1 / 2 : ℝ) * ⟪h - J, M_inv (h - J)⟫)
      (innerSL ℝ (M_inv (htilde - J))) htilde := by
    have hcomp := (hasFDerivAt_symm_quadForm M_inv hMinv_symm (htilde - J)).comp htilde hshift
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
  have hdiff : HasFDerivAt (fun h ↦ w0 h - (1 / 2 : ℝ) * ⟪h - J, M_inv (h - J)⟫)
      (innerSL ℝ sigma - innerSL ℝ (M_inv (htilde - J))) htilde :=
    hw0.sub hquad
  have hzero : innerSL ℝ sigma - innerSL ℝ (M_inv (htilde - J)) = 0 :=
    hdiff.unique hsaddle
  have hinner0 : ⟪sigma - M_inv (htilde - J), sigma - M_inv (htilde - J)⟫ = 0 := by
    have happ := DFunLike.congr_fun hzero (sigma - M_inv (htilde - J))
    simp only [sub_apply, zero_apply, innerSL_apply_apply] at happ
    rw [inner_sub_left]
    exact happ
  have hMinv_eq : M_inv (htilde - J) = sigma :=
    (sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)).symm
  have htilde_eq : htilde = J + M sigma := by
    have hsub : htilde - J = M sigma := by
      calc
        htilde - J = M (M_inv (htilde - J)) := (hM_left (htilde - J)).symm
        _ = M sigma := congrArg M hMinv_eq
    rw [← hsub, add_sub_cancel]
  refine ⟨htilde_eq, ?_⟩
  rw [hMinv_eq, htilde_eq, add_sub_cancel_left, real_inner_comm]

private theorem const_on_Ioi {φ : ℝ → ℝ} (hφ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ 0 t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : φ a = φ b :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (hφ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hφ t ht).deriv) ha hb

private theorem hasDerivAt_weighted_ray (x₁ x₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s * x₁, s ^ 2 * x₂)) (x₁, 2 * t * x₂) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * x₁) x₁ t := by
    simpa using (hasDerivAt_id t).mul_const x₁
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * x₂) (2 * t * x₂) t := by
    have hp := (hasDerivAt_pow 2 t).mul_const x₂
    simpa [pow_one, mul_assoc] using hp
  exact h1.prodMk h2

private theorem euler_weighted_ray_const {f f1 f2 : ℝ × ℝ → ℝ} {x₁ x₂ : ℝ}
    (hf : ∀ t : ℝ, 0 < t →
      HasFDerivAt f
        (f1 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f2 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t * x₁, t ^ 2 * x₂))
    (hpde : ∀ t : ℝ, 0 < t →
      (t * x₁) * f1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * f2 (t * x₁, t ^ 2 * x₂) =
        f (t * x₁, t ^ 2 * x₂))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f (a * x₁, a ^ 2 * x₂) / a = f (b * x₁, b ^ 2 * x₂) / b := by
  let φ : ℝ → ℝ := fun t ↦ f (t * x₁, t ^ 2 * x₂) / t
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ 0 t := by
    intro t ht
    have ht_pos : 0 < t := ht
    let p : ℝ × ℝ := (t * x₁, t ^ 2 * x₂)
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (s * x₁, s ^ 2 * x₂))
        (x₁ * f1 p + 2 * t * x₂ * f2 p) t := by
      have hc := (hf t ht_pos).comp_hasDerivAt t (hasDerivAt_weighted_ray x₁ x₂ t)
      refine hc.congr_deriv ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, p]
      ring
    have hdiv := hcomp.div (hasDerivAt_id t) ht_pos.ne'
    refine hdiv.congr_deriv ?_
    have hpde_p := hpde t ht_pos
    rw [id_eq]
    have hnum : (x₁ * f1 p + 2 * t * x₂ * f2 p) * t - f (t * x₁, t ^ 2 * x₂) * 1 =
        ((t * x₁) * f1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * f2 (t * x₁, t ^ 2 * x₂)) -
          f (t * x₁, t ^ 2 * x₂) := by
      dsimp [p]; ring
    rw [hnum, hpde_p, sub_self, zero_div]
  exact const_on_Ioi hφ_deriv ha hb

/-- Section 2.3 weighted Euler homogeneity theorem (eq. (729)): if $x_2 > 0$ and
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is differentiable and satisfies
$x_1 \partial_1 f + 2 x_2 \partial_2 f = f$ along the weighted ray $(t x_1, t^2 x_2)$ for $t > 0$,
then $f(x_1, x_2) = \sqrt{x_2} \, f(x_1 / \sqrt{x_2}, 1)$. -/
theorem euler_weighted_homogeneous_pos_x2 {f : ℝ × ℝ → ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    {x₁ x₂ : ℝ} (hx2 : 0 < x₂)
    (hf : ∀ t : ℝ, 0 < t →
      HasFDerivAt f
        (f1 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f2 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t * x₁, t ^ 2 * x₂))
    (hpde : ∀ t : ℝ, 0 < t →
      (t * x₁) * f1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * f2 (t * x₁, t ^ 2 * x₂) =
        f (t * x₁, t ^ 2 * x₂)) :
    f (x₁, x₂) = Real.sqrt x₂ * f (x₁ / Real.sqrt x₂, 1) := by
  have hsq : 0 < Real.sqrt x₂ := Real.sqrt_pos.mpr hx2
  have heq := euler_weighted_ray_const hf hpde one_pos (one_div_pos.mpr hsq)
  have hsq2 : (1 / Real.sqrt x₂) ^ 2 * x₂ = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hx2.le]
    field_simp [hx2.ne']
  rw [one_mul, one_pow, one_mul, div_one, hsq2, one_div_mul_eq_div] at heq
  rw [heq, div_eq_mul_inv, inv_div, div_one, mul_comm]

/-- Section 2.3 weighted Euler homogeneity for $x_1 > 0$ (eq. (735)): if $x_1 > 0$ and
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is differentiable and satisfies
$x_1 \partial_1 f + 2 x_2 \partial_2 f = f$ along the weighted ray $(t x_1, t^2 x_2)$ for $t > 0$,
then $f(x_1, x_2) = x_1 \, f(1, x_2 / x_1^2)$. -/
theorem euler_weighted_homogeneous_pos_x1 {f : ℝ × ℝ → ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    {x₁ x₂ : ℝ} (hx1 : 0 < x₁)
    (hf : ∀ t : ℝ, 0 < t →
      HasFDerivAt f
        (f1 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f2 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t * x₁, t ^ 2 * x₂))
    (hpde : ∀ t : ℝ, 0 < t →
      (t * x₁) * f1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * f2 (t * x₁, t ^ 2 * x₂) =
        f (t * x₁, t ^ 2 * x₂)) :
    f (x₁, x₂) = x₁ * f (1, x₂ / x₁ ^ 2) := by
  have heq := euler_weighted_ray_const hf hpde one_pos (one_div_pos.mpr hx1)
  have h1 : (1 / x₁) * x₁ = 1 := one_div_mul_cancel hx1.ne'
  have h2 : (1 / x₁) ^ 2 * x₂ = x₂ / x₁ ^ 2 := by ring
  rw [one_mul, one_pow, one_mul, div_one, h1, h2] at heq
  rw [heq, div_eq_mul_inv, inv_div, div_one, mul_comm]

/-- Section 2.3 CFT specialization (eqs. (741)--(747)): if $f$ is differentiable along the
conformal axis $\{(0, y) : y > 0\}$, satisfies $2 y \, \partial_2 f(0, y) = f(0, y)$ there, and
$f(0, 1) = \sqrt{1/2}$, then $f(0, x_2) = \sqrt{\frac{1}{2} x_2}$ for all $x_2 > 0$. -/
theorem vanishing_shift_cft_limit_unique {f : ℝ × ℝ → ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    (hf : ∀ y : ℝ, 0 < y →
      HasFDerivAt f
        (f1 (0, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f2 (0, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, y))
    (hpde : ∀ y : ℝ, 0 < y → 2 * y * f2 (0, y) = f (0, y))
    (hc : f (0, 1) = Real.sqrt (1 / 2 : ℝ)) :
    ∀ x₂ : ℝ, 0 < x₂ → f (0, x₂) = Real.sqrt ((1 / 2 : ℝ) * x₂) := by
  intro x₂ hx2
  have hray_f : ∀ t : ℝ, 0 < t →
      HasFDerivAt f
        (f1 (t * 0, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f2 (t * 0, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t * 0, t ^ 2 * x₂) := by
    intro t ht
    simpa only [mul_zero] using hf (t ^ 2 * x₂) (mul_pos (sq_pos_of_pos ht) hx2)
  have hray_pde : ∀ t : ℝ, 0 < t →
      (t * 0) * f1 (t * 0, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * f2 (t * 0, t ^ 2 * x₂) =
        f (t * 0, t ^ 2 * x₂) := by
    intro t ht
    simpa only [mul_zero, zero_mul, zero_add] using
      hpde (t ^ 2 * x₂) (mul_pos (sq_pos_of_pos ht) hx2)
  rw [euler_weighted_homogeneous_pos_x2 hx2 hray_f hray_pde, zero_div, hc,
    ← Real.sqrt_mul hx2.le, mul_comm]

private theorem hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Filter.Tendsto (fun y : ℝ ↦ (Real.sqrt y + Real.sqrt x)⁻¹)
      (nhdsWithin x {x}ᶜ) (nhds (1 / (2 * Real.sqrt x))) := by
    have h1 : Filter.Tendsto (fun y : ℝ ↦ Real.sqrt y + Real.sqrt x)
        (nhdsWithin x {x}ᶜ) (nhds (Real.sqrt x + Real.sqrt x)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
        tendsto_const_nhds
    have hne : Real.sqrt x + Real.sqrt x ≠ 0 := by
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      linarith
    rw [one_div, two_mul]
    exact h1.inv₀ hne
  refine hcont.congr' ?_
  have hpos : ∀ᶠ y in nhdsWithin x {x}ᶜ, 0 < y :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hx)
  filter_upwards [hpos, self_mem_nhdsWithin] with y hy hne
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hne
  have hsq_pos : 0 < Real.sqrt y + Real.sqrt x :=
    add_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hx)
  have hdiff : y - x = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
    have h1 := Real.sq_sqrt hy.le
    have h2 := Real.sq_sqrt hx.le
    nlinarith
  rw [slope_def_field, inv_eq_one_div, div_eq_div_iff hsq_pos.ne' hyx, one_mul]
  exact hdiff

/-- Intended-domain witness: the root-$T\overline{T}$ scalar operator
$\mathcal{R}(x_1, x_2) = \sqrt{\frac{1}{2} x_2 - \frac{1}{4} x_1^2}$ satisfies both the ray-wise
hypotheses and conclusion of `euler_weighted_homogeneous_pos_x2` for every $(x_1, x_2)$ in the
physical cone $x_1^2 < 2 x_2$, and the CFT-axis hypotheses and conclusion of
`vanishing_shift_cft_limit_unique` for every $x_2 > 0$. -/
theorem rootTT_invariants_satisfies_euler_and_cft_limit :
    let R : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2)
    let R1 : ℝ × ℝ → ℝ := fun p ↦ -p.1 / (4 * R p)
    let R2 : ℝ × ℝ → ℝ := fun p ↦ 1 / (4 * R p)
    (∀ x₁ x₂ : ℝ, x₁ ^ 2 < 2 * x₂ →
      0 < x₂ ∧
      (∀ t : ℝ, 0 < t →
        HasFDerivAt R
          (R1 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            R2 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (t * x₁, t ^ 2 * x₂)) ∧
      (∀ t : ℝ, 0 < t →
        (t * x₁) * R1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * R2 (t * x₁, t ^ 2 * x₂) =
          R (t * x₁, t ^ 2 * x₂)) ∧
      R (x₁, x₂) = Real.sqrt x₂ * R (x₁ / Real.sqrt x₂, 1)) ∧
    ((∀ y : ℝ, 0 < y →
        HasFDerivAt R
          (R1 (0, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            R2 (0, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, y)) ∧
      (∀ y : ℝ, 0 < y → 2 * y * R2 (0, y) = R (0, y)) ∧
      R (0, 1) = Real.sqrt (1 / 2 : ℝ) ∧
      ∀ x₂ : ℝ, 0 < x₂ → R (0, x₂) = Real.sqrt ((1 / 2 : ℝ) * x₂)) := by
  intro R R1 R2
  have hR_deriv : ∀ p : ℝ × ℝ, p.1 ^ 2 < 2 * p.2 →
      HasFDerivAt R
        (R1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + R2 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hu_pos : 0 < (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := by linarith
    have hR_ne : R p ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.1)
          (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hfst.mul hfst
      simpa only [sq] using hmul
    have hu : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2 - (1 / 4 : ℝ) * q.1 ^ 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (1 / 4 : ℝ) •
            (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hsnd.const_mul (1 / 2 : ℝ)).sub (hsq.const_mul (1 / 4 : ℝ))
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * R p))
        ((1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2) :=
      hasDerivAt_sqrt_pos hu_pos
    have hcomp := hsqrt.comp_hasFDerivAt p hu
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, R1, R2]
    field_simp [hR_ne]
    ring
  have hR_pde : ∀ p : ℝ × ℝ, p.1 ^ 2 < 2 * p.2 → p.1 * R1 p + 2 * p.2 * R2 p = R p := by
    intro p hp
    have hu_pos : 0 < (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := by linarith
    have hR_ne : R p ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hR_sq : R p ^ 2 = (1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2 := Real.sq_sqrt hu_pos.le
    dsimp [R1, R2]
    have hnum : p.1 * (-p.1 / (4 * R p)) + 2 * p.2 * (1 / (4 * R p)) =
        ((1 / 2 : ℝ) * p.2 - (1 / 4 : ℝ) * p.1 ^ 2) / R p := by
      field_simp [hR_ne]
      ring
    rw [hnum, ← hR_sq, sq, mul_div_cancel_right₀ _ hR_ne]
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    have hx2 : 0 < x₂ := by nlinarith [sq_nonneg x₁]
    have hray_cone : ∀ t : ℝ, 0 < t → (t * x₁) ^ 2 < 2 * (t ^ 2 * x₂) := by
      intro t ht
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      calc
        (t * x₁) ^ 2 = t ^ 2 * x₁ ^ 2 := by ring
        _ < t ^ 2 * (2 * x₂) := mul_lt_mul_of_pos_left hx ht2
        _ = 2 * (t ^ 2 * x₂) := by ring
    have hf_ray : ∀ t : ℝ, 0 < t →
        HasFDerivAt R
          (R1 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            R2 (t * x₁, t ^ 2 * x₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (t * x₁, t ^ 2 * x₂) := fun t ht ↦ hR_deriv (t * x₁, t ^ 2 * x₂) (hray_cone t ht)
    have hpde_ray : ∀ t : ℝ, 0 < t →
        (t * x₁) * R1 (t * x₁, t ^ 2 * x₂) + 2 * (t ^ 2 * x₂) * R2 (t * x₁, t ^ 2 * x₂) =
          R (t * x₁, t ^ 2 * x₂) := fun t ht ↦ hR_pde (t * x₁, t ^ 2 * x₂) (hray_cone t ht)
    exact ⟨hx2, hf_ray, hpde_ray, euler_weighted_homogeneous_pos_x2 hx2 hf_ray hpde_ray⟩
  · have hf_cft : ∀ y : ℝ, 0 < y →
        HasFDerivAt R
          (R1 (0, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            R2 (0, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, y) := by
      intro y hy
      exact hR_deriv (0, y) (by nlinarith)
    have hpde_cft : ∀ y : ℝ, 0 < y → 2 * y * R2 (0, y) = R (0, y) := by
      intro y hy
      simpa only [zero_mul, zero_add] using hR_pde (0, y) (by nlinarith)
    have hc : R (0, 1) = Real.sqrt (1 / 2 : ℝ) := by
      dsimp [R]
      congr 1
      ring
    exact ⟨hf_cft, hpde_cft, hc, vanishing_shift_cft_limit_unique hf_cft hpde_cft hc⟩

/-- Section 2.3 chain-rule derivative of $x_1(T)$ and $x_2(T)$ along a variation $T + \epsilon dT$
(eq. (669)): $\frac{d}{d\epsilon}\big|_0 f(x_1(T+\epsilon dT), x_2(T+\epsilon dT)) =
\mathrm{tr}\bigl((\partial_1 f \cdot \gamma^{-1} + 2 \partial_2 f \cdot
\gamma^{-1} T \gamma^{-1}) dT\bigr)$. -/
theorem stressTensor_chainRule_deriv {γ T dT : Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℝ × ℝ → ℝ} {df1 df2 : ℝ}
    (hf : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (stressTrace γ T, stressSqTrace γ T)) :
    HasDerivAt (fun eps : ℝ ↦ f (stressTrace γ (T + eps • dT), stressSqTrace γ (T + eps • dT)))
      (((df1 • γ⁻¹ + (2 * df2) • (γ⁻¹ * T * γ⁻¹)) * dT).trace) 0 := by
  have hx1 : HasDerivAt (fun eps : ℝ ↦ stressTrace γ (T + eps • dT))
      (γ⁻¹ * dT).trace 0 := by
    have hlin : (fun eps : ℝ ↦ stressTrace γ (T + eps • dT)) =
        (fun eps : ℝ ↦ stressTrace γ T + eps * (γ⁻¹ * dT).trace) := by
      ext eps
      rw [stressTrace_def, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, ← stressTrace_def]
    rw [hlin]
    have h1 : HasDerivAt (fun _ : ℝ ↦ stressTrace γ T) 0 0 := hasDerivAt_const 0 (stressTrace γ T)
    have h2 : HasDerivAt (fun eps : ℝ ↦ eps * (γ⁻¹ * dT).trace) (γ⁻¹ * dT).trace 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (γ⁻¹ * dT).trace
    convert h1.add h2 using 1
    ring
  have hx2 : HasDerivAt (fun eps : ℝ ↦ stressSqTrace γ (T + eps • dT))
      (2 * (γ⁻¹ * T * γ⁻¹ * dT).trace) 0 := by
    have hquad : (fun eps : ℝ ↦ stressSqTrace γ (T + eps • dT)) =
        (fun eps : ℝ ↦ stressSqTrace γ T +
          eps * (2 * (γ⁻¹ * T * γ⁻¹ * dT).trace) +
          eps ^ 2 * ((γ⁻¹ * dT) * (γ⁻¹ * dT)).trace) := by
      ext eps
      rw [stressSqTrace_def]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ← stressSqTrace_def]
      have hcomm : ((γ⁻¹ * dT) * (γ⁻¹ * T)).trace = (γ⁻¹ * T * γ⁻¹ * dT).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have hassoc : ((γ⁻¹ * T) * (γ⁻¹ * dT)).trace = (γ⁻¹ * T * γ⁻¹ * dT).trace := by
        simp only [Matrix.mul_assoc]
      rw [hcomm, hassoc]
      ring
    rw [hquad]
    have h1 := hasDerivAt_const (0 : ℝ) (stressSqTrace γ T)
    have h2 : HasDerivAt (fun eps : ℝ ↦ eps * (2 * (γ⁻¹ * T * γ⁻¹ * dT).trace))
        (2 * (γ⁻¹ * T * γ⁻¹ * dT).trace) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * (γ⁻¹ * T * γ⁻¹ * dT).trace)
    have h3 : HasDerivAt (fun eps : ℝ ↦ eps ^ 2 * ((γ⁻¹ * dT) * (γ⁻¹ * dT)).trace) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((γ⁻¹ * dT) * (γ⁻¹ * dT)).trace
    convert (h1.add h2).add h3 using 1
    ring
  have hf0 : HasFDerivAt f
      (df1 • ContinuousLinearMap.fst ℝ ℝ ℝ + df2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (stressTrace γ (T + (0 : ℝ) • dT), stressSqTrace γ (T + (0 : ℝ) • dT)) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp := hf0.comp_hasDerivAt 0 (hx1.prodMk hx2)
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

end

end Papers.arxiv_2304_08723
