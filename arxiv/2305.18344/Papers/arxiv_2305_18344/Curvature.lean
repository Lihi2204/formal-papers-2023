/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2305_18344.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Curvature 2-Forms, Ricci Tensor, and Scalar Curvature for Metrics of Eguchi--Hanson Type

This module formalizes Cartan's second structure equations, the Riemann curvature tensor, the
Ricci tensor, and the scalar curvature for general metrics of Eguchi--Hanson type, together with
the explicit specializations to the Ricci-flat Eguchi--Hanson metric and the scalar-flat
LeBrun--Zhang metrics studied in Zhuohua Cai and Xiao Zhang, *The Dirac equation on metrics of
Eguchi-Hanson type* (`arXiv:2305.18344v1`).

## Main declarations

* `ehCurvatureForm`, `mextDerivₗ_ehConnectionForm_add_wedge`,
  `mextDeriv_ehConnectionForm_add_wedge`: skew-symmetric curvature 2-forms `Ωⁱⱼ` and Cartan's
  second structure equations.
* `inner_curvatureTensor_ehFrame`, `riemannCurvatureTensor_ehFrame`, `curvatureTensor_ehFrame`:
  identification of the Levi-Civita curvature and Riemann tensors in `ehFrame`.
* `ehRicciLong`, `ehRicciLat`, `ehScalarCurv`, `ricciTensor_ehFrame`, `ricciTensor_eq`,
  `scalarCurvature_ehMetric`: general `f` Ricci and scalar curvature formulas.
* `deriv_deriv_ehProfile`, `eguchiHanson_ricciTensor_eq_zero`,
  `eguchiHanson_scalarCurvature_eq_zero`, `eguchiHanson_curvatureForm_antiSelfDual`,
  `eguchiHanson_curvatureTensor_ne_zero`: Ricci-flatness, anti-self-duality, and non-flatness of
  the Eguchi--Hanson metric (`B > 0`).
* `deriv_deriv_lebrunZhangProfile`, `lebrunZhang_ricciLong_eq`, `lebrunZhang_ricciLat_eq`,
  `lebrunZhang_scalarCurvature_eq_zero`, `lebrunZhang_ricciTensor_ne_zero`: scalar-flatness and
  non-Ricci-flatness of the LeBrun--Zhang metrics (`d > 2`, `B > 0`).

## Source correspondence

* `main.tex` (`arXiv:2305.18344v1`):
  * Section 2, `\label{me2.1}`–`\label{connection}`, `\label{me2.5}`, `\label{me2.6}`, lines
    159–223.
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

open Bundle Set
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Radial Derivatives and Exterior Derivatives of Connection 1-Forms -/

section ConnectionExteriorDeriv

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

private theorem contDiffOn_deriv_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (deriv g) (Set.Ioi r₀) :=
  hg.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem hasDerivAt_of_contDiffOn_Ioi {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioi r₀)) {r : ℝ} (hr : r₀ < r) :
    HasDerivAt g (deriv g r) r :=
  ((hg r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt

private theorem hasDerivAt_fDivR {r : ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hr : r₀ < r) :
    HasDerivAt (fun t : ℝ ↦ f t / t) (deriv f r / r - f r / r ^ 2) r := by
  have hr_ne : r ≠ 0 := (hr₀.trans_lt hr).ne'
  refine ((hasDerivAt_of_contDiffOn_Ioi hf_smooth hr).fun_div (hasDerivAt_id r) hr_ne).congr_deriv
    ?_
  dsimp only [id_eq]; field_simp [hr_ne]

private theorem hasDerivAt_fDivRAddDeriv {r : ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hr : r₀ < r) :
    HasDerivAt (fun t : ℝ ↦ f t / t + deriv f t)
      (deriv f r / r - f r / r ^ 2 + deriv (deriv f) r) r :=
  (hasDerivAt_fDivR hr₀ hf_smooth hr).add
    (hasDerivAt_of_contDiffOn_Ioi (contDiffOn_deriv_Ioi hf_smooth) hr)

private theorem hasDerivAt_twoDivRFSubFDivR {r : ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (hr : r₀ < r) :
    HasDerivAt (fun t : ℝ ↦ 2 / (t * f t) - f t / t)
      (-(2 * (f r + r * deriv f r) / (r * f r) ^ 2) - (deriv f r / r - f r / r ^ 2)) r := by
  have hr_ne : r ≠ 0 := (hr₀.trans_lt hr).ne'
  have hmul : HasDerivAt (fun t : ℝ ↦ t * f t) (1 * f r + r * deriv f r) r :=
    (hasDerivAt_id r).mul (hasDerivAt_of_contDiffOn_Ioi hf_smooth hr)
  have hdiv : HasDerivAt (fun t : ℝ ↦ 2 / (t * f t))
      (-(2 * (1 * f r + r * deriv f r)) / (r * f r) ^ 2) r := by
    simpa using (hasDerivAt_const r (2 : ℝ)).fun_div hmul (mul_ne_zero hr_ne (hf_pos r hr).ne')
  refine (hdiv.sub (hasDerivAt_fDivR hr₀ hf_smooth hr)).congr_deriv ?_
  ring

private theorem radial_split_alg (g' f_r g_r s₁ s₂ k₁ k₂ w₁ w₂ : ℝ)
    (hk₁ : k₁ = g' * f_r + g_r * s₁) (hk₂ : k₂ = g_r * s₂) :
    (g' * f_r) * w₁ + g_r * (s₁ * w₁ + s₂ * w₂) = k₁ * w₁ + k₂ * w₂ := by
  rw [hk₁, hk₂]; ring

private abbrev EHC {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :=
  TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)

private abbrev ehCF_g {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) (a : Fin 4) :=
  ehCoframeForm hr₀ hf_smooth hf_pos a

private abbrev ehConn_g {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (i j : Fin 4) :=
  ehConnectionForm hr₀ hf_smooth hf_pos i j

private theorem mextDeriv_ehConnectionForm_radial_split (i j a c₁ c₂ : Fin 4) {g : ℝ → ℝ}
    {g' s₁ s₂ k₁ k₂ : ℝ} (x : EHC hr₀ hf_smooth hf_pos)
    (hcoe : ∀ y, (ehConn_g hr₀ hf_smooth hf_pos i j).1 y =
      g (ehCoord hr₀ hf_smooth hf_pos y 0) • (ehCF_g hr₀ hf_smooth hf_pos a).1 y)
    (hg' : HasDerivAt g g' (ehCoord hr₀ hf_smooth hf_pos x 0))
    (hde : TauCeti.mextDeriv (ehCF_g hr₀ hf_smooth hf_pos a).1 x =
      s₁ • ((ehCF_g hr₀ hf_smooth hf_pos 0).wedge (ehCF_g hr₀ hf_smooth hf_pos a)).1 x +
        s₂ • ((ehCF_g hr₀ hf_smooth hf_pos c₁).wedge (ehCF_g hr₀ hf_smooth hf_pos c₂)).1 x)
    (hk₁ : k₁ = g' * f (ehCoord hr₀ hf_smooth hf_pos x 0) +
      g (ehCoord hr₀ hf_smooth hf_pos x 0) * s₁)
    (hk₂ : k₂ = g (ehCoord hr₀ hf_smooth hf_pos x 0) * s₂) :
    TauCeti.mextDeriv (ehConn_g hr₀ hf_smooth hf_pos i j).1 x =
      k₁ • ((ehCF_g hr₀ hf_smooth hf_pos 0).wedge (ehCF_g hr₀ hf_smooth hf_pos a)).1 x +
        k₂ • ((ehCF_g hr₀ hf_smooth hf_pos c₁).wedge (ehCF_g hr₀ hf_smooth hf_pos c₂)).1 x := by
  have h1 := (TauCeti.mextDeriv_congr_of_eventuallyEq (Filter.Eventually.of_forall hcoe)
    (x := x)).trans (mextDeriv_radial_smul_ehCoframeForm hr₀ hf_smooth hf_pos (g := g) a x
      hg'.differentiableAt)
  apply ContinuousAlternatingMap.ext; intro v
  have h1v := (congrArg (fun η ↦ (η v : ℝ)) h1).trans (congrArg (fun d ↦ ((deriv g (ehCoord hr₀
    hf_smooth hf_pos x 0) * f (ehCoord hr₀ hf_smooth hf_pos x 0)) • ((ehCF_g hr₀ hf_smooth
    hf_pos 0).wedge (ehCF_g hr₀ hf_smooth hf_pos a)).1 x +
    g (ehCoord hr₀ hf_smooth hf_pos x 0) • d) v) hde)
  refine h1v.trans ?_
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hg'.deriv]
  exact radial_split_alg g' (f (ehCoord hr₀ hf_smooth hf_pos x 0))
    (g (ehCoord hr₀ hf_smooth hf_pos x 0)) s₁ s₂ k₁ k₂ _ _ hk₁ hk₂

/-- Exterior derivative of `ω¹₀`: `dω¹₀ = (f f' / r) e⁰ ∧ e¹ + (2 / r²) e² ∧ e³`. -/
theorem mextDeriv_ehConnectionForm_one_zero
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 1 0).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x +
        (2 / ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2) • ((ehCoframeForm hr₀ hf_smooth hf_pos 2).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hr_ne : ehCoord hr₀ hf_smooth hf_pos x 0 ≠ 0 := (coordDomain_r_pos hr₀ hx).ne'
  have hf_ne : f (ehCoord hr₀ hf_smooth hf_pos x 0) ≠ 0 :=
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne'
  refine mextDeriv_ehConnectionForm_radial_split hr₀ hf_smooth hf_pos 1 0 1 2 3 x
    (fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply]; rfl)
    (hasDerivAt_fDivR hr₀ hf_smooth ((mem_coordDomain_iff r₀ _).1 hx).1)
    (mextDeriv_ehCoframeForm_one hr₀ hf_smooth hf_pos x)
    (by field_simp [hr_ne]; ring) (by field_simp [hr_ne, hf_ne])

/-- Exterior derivative of `ω²₃`: `dω²₃ = (f f' / r) e⁰ ∧ e¹ + (2 / r²) e² ∧ e³`. -/
theorem mextDeriv_ehConnectionForm_two_three
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 2 3).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x +
        (2 / ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2) • ((ehCoframeForm hr₀ hf_smooth hf_pos 2).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x :=
  (TauCeti.mextDeriv_congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply])
    (x := x)).trans (mextDeriv_ehConnectionForm_one_zero hr₀ hf_smooth hf_pos x)

/-- Exterior derivative of `ω²₀`: `dω²₀ = (f f' / r) e⁰ ∧ e² + (2 / r²) e³ ∧ e¹`. -/
theorem mextDeriv_ehConnectionForm_two_zero
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 2 0).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x +
        (2 / ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2) • ((ehCoframeForm hr₀ hf_smooth hf_pos 3).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hr_ne : ehCoord hr₀ hf_smooth hf_pos x 0 ≠ 0 := (coordDomain_r_pos hr₀ hx).ne'
  have hf_ne : f (ehCoord hr₀ hf_smooth hf_pos x 0) ≠ 0 :=
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne'
  refine mextDeriv_ehConnectionForm_radial_split hr₀ hf_smooth hf_pos 2 0 2 3 1 x
    (fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply]; rfl)
    (hasDerivAt_fDivR hr₀ hf_smooth ((mem_coordDomain_iff r₀ _).1 hx).1)
    (mextDeriv_ehCoframeForm_two hr₀ hf_smooth hf_pos x)
    (by field_simp [hr_ne]; ring) (by field_simp [hr_ne, hf_ne])

/-- Exterior derivative of `ω³₁`: `dω³₁ = (f f' / r) e⁰ ∧ e² + (2 / r²) e³ ∧ e¹`. -/
theorem mextDeriv_ehConnectionForm_three_one
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 3 1).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x +
        (2 / ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2) • ((ehCoframeForm hr₀ hf_smooth hf_pos 3).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x :=
  (TauCeti.mextDeriv_congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply])
    (x := x)).trans (mextDeriv_ehConnectionForm_two_zero hr₀ hf_smooth hf_pos x)

/-- Exterior derivative of `ω³₀`:
`dω³₀ = (f f'' + (f')² + 3 f f' / r) e⁰ ∧ e³ + (2 f² / r² + 2 f f' / r) e¹ ∧ e²`. -/
theorem mextDeriv_ehConnectionForm_three_zero
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 3 0).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv (deriv f) (ehCoord hr₀ hf_smooth hf_pos x 0) +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) ^ 2 +
          3 * f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
            ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x +
        (2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) ^ 2 / ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2 +
          2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) * deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) /
            ehCoord hr₀ hf_smooth hf_pos x 0) • ((ehCoframeForm hr₀ hf_smooth hf_pos 1).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hr_ne : ehCoord hr₀ hf_smooth hf_pos x 0 ≠ 0 := (coordDomain_r_pos hr₀ hx).ne'
  refine mextDeriv_ehConnectionForm_radial_split hr₀ hf_smooth hf_pos 3 0 3 1 2 x
    (fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply]; rfl)
    (hasDerivAt_fDivRAddDeriv hr₀ hf_smooth ((mem_coordDomain_iff r₀ _).1 hx).1)
    (mextDeriv_ehCoframeForm_three hr₀ hf_smooth hf_pos x)
    (by field_simp [hr_ne]; ring) (by field_simp [hr_ne])

/-- Exterior derivative of `ω¹₂`:
`dω¹₂ = (-2 f f' / r) e⁰ ∧ e³ + ((4 - 2 f²) / r²) e¹ ∧ e²`. -/
theorem mextDeriv_ehConnectionForm_one_two
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos 1 2).1 x =
      (-(2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) *
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0)) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x +
        ((4 - 2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) ^ 2) /
          ehCoord hr₀ hf_smooth hf_pos x 0 ^ 2) • ((ehCoframeForm hr₀ hf_smooth hf_pos 1).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hr_ne : ehCoord hr₀ hf_smooth hf_pos x 0 ≠ 0 := (coordDomain_r_pos hr₀ hx).ne'
  have hf_ne : f (ehCoord hr₀ hf_smooth hf_pos x 0) ≠ 0 :=
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne'
  refine mextDeriv_ehConnectionForm_radial_split hr₀ hf_smooth hf_pos 1 2 3 1 2 x
    (fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by simp only [ehConnectionForm_apply]; rfl)
    (hasDerivAt_twoDivRFSubFDivR hr₀ hf_smooth hf_pos ((mem_coordDomain_iff r₀ _).1 hx).1)
    (mextDeriv_ehCoframeForm_three hr₀ hf_smooth hf_pos x)
    (by field_simp [hr_ne, hf_ne]; ring) (by field_simp [hr_ne, hf_ne]; ring)

/-- Skew-symmetry of exterior derivatives of the connection 1-forms: `dωⁱʲ = -dωʲⁱ`. -/
theorem mextDeriv_ehConnectionForm_skew (i j : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos i j).1 x =
      -TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x := by
  rw [ehConnectionForm_skew hr₀ hf_smooth hf_pos i j, TauCeti.SmoothForm.neg_toRoughForm,
    TauCeti.mextDeriv_neg, Pi.neg_apply]

/-- Diagonal connection 1-forms have vanishing exterior derivative: `dωⁱⁱ = 0`. -/
theorem mextDeriv_ehConnectionForm_self (i : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos i i).1 x = 0 := by
  rw [ehConnectionForm_self, Submodule.coe_zero, TauCeti.mextDeriv_zero, Pi.zero_apply]

end ConnectionExteriorDeriv

/-! ### 2. Curvature 2-Forms and Cartan's Second Structure Equations -/

section CurvatureForms

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Smoothness of `r ↦ f(r) f'(r) / r` on `(r₀, ∞)`. -/
theorem contDiffOn_fMulDerivDivR (hr₀ : 0 ≤ r₀) (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ f r * deriv f r / r) (Set.Ioi r₀) :=
  (hf_smooth.mul (contDiffOn_deriv_Ioi hf_smooth)).div contDiffOn_id
    fun _ hr ↦ (hr₀.trans_lt hr).ne'

/-- Smoothness of `r ↦ f(r) f''(r) + (f'(r))² + 3 f(r) f'(r) / r` on `(r₀, ∞)`. -/
theorem contDiffOn_ehCurvThreeZeroA (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞
      (fun r : ℝ ↦ f r * deriv (deriv f) r + deriv f r ^ 2 + 3 * f r * deriv f r / r)
      (Set.Ioi r₀) :=
  let hf1 := contDiffOn_deriv_Ioi hf_smooth
  ((hf_smooth.mul (contDiffOn_deriv_Ioi hf1)).add (hf1.pow 2)).add
    (((contDiffOn_const.mul hf_smooth).mul hf1).div contDiffOn_id
      fun _ hr ↦ (hr₀.trans_lt hr).ne')

/-- Smoothness of `r ↦ 2 f(r) f'(r) / r` on `(r₀, ∞)`. -/
theorem contDiffOn_twoFMulDerivDivR (hr₀ : 0 ≤ r₀) (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ 2 * f r * deriv f r / r) (Set.Ioi r₀) :=
  ((contDiffOn_const.mul hf_smooth).mul (contDiffOn_deriv_Ioi hf_smooth)).div contDiffOn_id
    fun _ hr ↦ (hr₀.trans_lt hr).ne'

/-- Smoothness of `r ↦ -(2 f(r) f'(r) / r)` on `(r₀, ∞)`. -/
theorem contDiffOn_negTwoFMulDerivDivR (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ -(2 * f r * deriv f r / r)) (Set.Ioi r₀) :=
  (contDiffOn_twoFMulDerivDivR hr₀ hf_smooth).neg

/-- Smoothness of `r ↦ 4 (1 - f(r)²) / r²` on `(r₀, ∞)`. -/
theorem contDiffOn_fourOneSubFSqDivRSq (hr₀ : 0 ≤ r₀) (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ 4 * (1 - f r ^ 2) / r ^ 2) (Set.Ioi r₀) :=
  (contDiffOn_const.mul (contDiffOn_const.sub (hf_smooth.pow 2))).div (contDiffOn_id.pow 2)
    fun _ hr ↦ pow_ne_zero 2 (hr₀.trans_lt hr).ne'

/-- The skew-symmetric Cartan curvature 2-forms `Ωⁱⱼ` (`ehCurvatureForm ... i j`, with upper
index `i` and lower index `j`) satisfying `dωⁱⱼ + ∑ₘ ωⁱₘ ∧ ωᵐⱼ = Ωⁱⱼ` and `Ωⁱⱼ = -Ωʲᵢ`. -/
def ehCurvatureForm (i j : Fin 4) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 2 :=
  let e0 := ehCoframeForm hr₀ hf_smooth hf_pos 0; let e1 := ehCoframeForm hr₀ hf_smooth hf_pos 1
  let e2 := ehCoframeForm hr₀ hf_smooth hf_pos 2; let e3 := ehCoframeForm hr₀ hf_smooth hf_pos 3
  let cOff := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fMulDerivDivR hr₀ hf_smooth)
  let c30a := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_ehCurvThreeZeroA hr₀ hf_smooth)
  let c30b := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_twoFMulDerivDivR hr₀ hf_smooth)
  let c12a := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_negTwoFMulDerivDivR hr₀ hf_smooth)
  let c12b := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fourOneSubFSqDivRSq hr₀ hf_smooth)
  let w10 := TauCeti.SmoothForm.funSMulₗ cOff (e0.wedge e1 - e2.wedge e3)
  let w20 := TauCeti.SmoothForm.funSMulₗ cOff (e0.wedge e2 - e3.wedge e1)
  let w30 := TauCeti.SmoothForm.funSMulₗ c30a (e0.wedge e3) +
    TauCeti.SmoothForm.funSMulₗ c30b (e1.wedge e2)
  let w12 := TauCeti.SmoothForm.funSMulₗ c12a (e0.wedge e3) +
    TauCeti.SmoothForm.funSMulₗ c12b (e1.wedge e2)
  match i, j with
  | 1, 0 | 2, 3 => w10 | 0, 1 | 3, 2 => -w10 | 2, 0 | 3, 1 => w20 | 0, 2 | 1, 3 => -w20
  | 3, 0 => w30 | 0, 3 => -w30 | 1, 2 => w12 | 2, 1 => -w12 | _, _ => 0

/-- Definitional unfolding of `ehCurvatureForm`. -/
theorem ehCurvatureForm_def (i j : Fin 4) :
    ehCurvatureForm hr₀ hf_smooth hf_pos i j =
      let e0 := ehCoframeForm hr₀ hf_smooth hf_pos 0; let e1 := ehCoframeForm hr₀ hf_smooth hf_pos 1
      let e2 := ehCoframeForm hr₀ hf_smooth hf_pos 2; let e3 := ehCoframeForm hr₀ hf_smooth hf_pos 3
      let cOff := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fMulDerivDivR hr₀ hf_smooth)
      let c30a := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_ehCurvThreeZeroA hr₀ hf_smooth)
      let c30b := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_twoFMulDerivDivR hr₀ hf_smooth)
      let c12a := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_negTwoFMulDerivDivR hr₀ hf_smooth)
      let c12b := ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fourOneSubFSqDivRSq hr₀ hf_smooth)
      let w10 := TauCeti.SmoothForm.funSMulₗ cOff (e0.wedge e1 - e2.wedge e3)
      let w20 := TauCeti.SmoothForm.funSMulₗ cOff (e0.wedge e2 - e3.wedge e1)
      let w30 := TauCeti.SmoothForm.funSMulₗ c30a (e0.wedge e3) +
        TauCeti.SmoothForm.funSMulₗ c30b (e1.wedge e2)
      let w12 := TauCeti.SmoothForm.funSMulₗ c12a (e0.wedge e3) +
        TauCeti.SmoothForm.funSMulₗ c12b (e1.wedge e2)
      match i, j with
      | 1, 0 | 2, 3 => w10 | 0, 1 | 3, 2 => -w10 | 2, 0 | 3, 1 => w20 | 0, 2 | 1, 3 => -w20
      | 3, 0 => w30 | 0, 3 => -w30 | 1, 2 => w12 | 2, 1 => -w12 | _, _ => 0 := rfl

/-- Skew-symmetry of the curvature 2-forms: `Ωⁱʲ = -Ωʲⁱ`. -/
theorem ehCurvatureForm_skew (i j : Fin 4) :
    ehCurvatureForm hr₀ hf_smooth hf_pos i j = -ehCurvatureForm hr₀ hf_smooth hf_pos j i := by
  fin_cases i <;> fin_cases j <;> simp [ehCurvatureForm]

/-- Diagonal curvature 2-forms vanish: `Ωⁱᵢ = 0`. -/
@[simp, grind =]
theorem ehCurvatureForm_self (i : Fin 4) :
    ehCurvatureForm hr₀ hf_smooth hf_pos i i = 0 := by
  fin_cases i <;> rfl

/-- Symmetry pairing `Ω¹₀ = Ω²₃`. -/
theorem ehCurvatureForm_one_zero_eq_two_three :
    ehCurvatureForm hr₀ hf_smooth hf_pos 1 0 = ehCurvatureForm hr₀ hf_smooth hf_pos 2 3 := rfl

/-- Symmetry pairing `Ω²₀ = Ω³₁`. -/
theorem ehCurvatureForm_two_zero_eq_three_one :
    ehCurvatureForm hr₀ hf_smooth hf_pos 2 0 = ehCurvatureForm hr₀ hf_smooth hf_pos 3 1 := rfl

/-- Pointwise evaluation of all 16 Cartan curvature 2-forms `Ωⁱⱼ` of Eguchi--Hanson type. -/
@[simp, grind =]
theorem ehCurvatureForm_apply (i j : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehCurvatureForm hr₀ hf_smooth hf_pos i j).1 x v =
      let r := ehCoord hr₀ hf_smooth hf_pos x 0
      let e0 := ehCoframeForm hr₀ hf_smooth hf_pos 0; let e1 := ehCoframeForm hr₀ hf_smooth hf_pos 1
      let e2 := ehCoframeForm hr₀ hf_smooth hf_pos 2; let e3 := ehCoframeForm hr₀ hf_smooth hf_pos 3
      let w10 := (f r * deriv f r / r) * ((e0.wedge e1 - e2.wedge e3).1 x v)
      let w20 := (f r * deriv f r / r) * ((e0.wedge e2 - e3.wedge e1).1 x v)
      let w30 := (f r * deriv (deriv f) r + deriv f r ^ 2 + 3 * f r * deriv f r / r) *
          (e0.wedge e3).1 x v + (2 * f r * deriv f r / r) * (e1.wedge e2).1 x v
      let w12 := (-(2 * f r * deriv f r / r)) * (e0.wedge e3).1 x v +
        (4 * (1 - f r ^ 2) / r ^ 2) * (e1.wedge e2).1 x v
      match i, j with
      | 1, 0 | 2, 3 => w10 | 0, 1 | 3, 2 => -w10
      | 2, 0 | 3, 1 => w20 | 0, 2 | 1, 3 => -w20
      | 3, 0 => w30 | 0, 3 => -w30 | 1, 2 => w12 | 2, 1 => -w12 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [ehCurvatureForm, TauCeti.SmoothForm.coe_funSMulₗ] <;> ring

private theorem ehCoframeForm_wedge_ehFrame (c d a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ((ehCoframeForm hr₀ hf_smooth hf_pos c).wedge
        (ehCoframeForm hr₀ hf_smooth hf_pos d)).1 x
        ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] =
      (if c = a ∧ d = b then 1 else 0) - (if c = b ∧ d = a then 1 else 0) := by
  rw [TauCeti.SmoothForm.wedge_apply_one_one, ehCoframeForm_ehFrame, ehCoframeForm_ehFrame,
    ehCoframeForm_ehFrame, ehCoframeForm_ehFrame]
  by_cases hca : c = a <;> by_cases hdb : d = b <;>
    by_cases hcb : c = b <;> by_cases hda : d = a <;>
    simp [hca, hdb, hcb, hda, eq_comm]

/-- Evaluating `ehCurvatureForm ... i j` on a pair of orthonormal frame vectors `![E_a, E_b]`. -/
@[grind =]
theorem ehCurvatureForm_ehFrame (i j a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (ehCurvatureForm hr₀ hf_smooth hf_pos i j).1 x
        ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] =
      let r := ehCoord hr₀ hf_smooth hf_pos x 0
      let cOff := f r * deriv f r / r
      let c30a := f r * deriv (deriv f) r + deriv f r ^ 2 + 3 * f r * deriv f r / r
      let c30b := 2 * f r * deriv f r / r
      let c12a := -(2 * f r * deriv f r / r); let c12b := 4 * (1 - f r ^ 2) / r ^ 2
      let evalBasis (p q : Fin 4) : ℝ :=
        (if p = a ∧ q = b then 1 else 0) - (if p = b ∧ q = a then 1 else 0)
      match i, j with
      | 1, 0 | 2, 3 => cOff * (evalBasis 0 1 - evalBasis 2 3)
      | 0, 1 | 3, 2 => -(cOff * (evalBasis 0 1 - evalBasis 2 3))
      | 2, 0 | 3, 1 => cOff * (evalBasis 0 2 - evalBasis 3 1)
      | 0, 2 | 1, 3 => -(cOff * (evalBasis 0 2 - evalBasis 3 1))
      | 3, 0 => c30a * evalBasis 0 3 + c30b * evalBasis 1 2
      | 0, 3 => -(c30a * evalBasis 0 3 + c30b * evalBasis 1 2)
      | 1, 2 => c12a * evalBasis 0 3 + c12b * evalBasis 1 2
      | 2, 1 => -(c12a * evalBasis 0 3 + c12b * evalBasis 1 2) | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [ehCurvatureForm_apply, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, ehCoframeForm_wedge_ehFrame]

private theorem wedge_sum_eval (l j : Fin 4) (x : EHC hr₀ hf_smooth hf_pos)
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ((∑ m : Fin 4, TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
        (ehConn_g hr₀ hf_smooth hf_pos m j)).1 x ![v₀, v₁] : ℝ) =
      (((((ehConn_g hr₀ hf_smooth hf_pos l 0).1 x ![v₀] * (ehConn_g hr₀ hf_smooth hf_pos 0 j).1 x
            ![v₁] - (ehConn_g hr₀ hf_smooth hf_pos l 0).1 x ![v₁] * (ehConn_g hr₀ hf_smooth hf_pos
            0 j).1 x ![v₀]) + ((ehConn_g hr₀ hf_smooth hf_pos l 1).1 x ![v₀] * (ehConn_g hr₀
            hf_smooth hf_pos 1 j).1 x ![v₁] - (ehConn_g hr₀ hf_smooth hf_pos l 1).1 x ![v₁] *
            (ehConn_g hr₀ hf_smooth hf_pos 1 j).1 x ![v₀])) +
        ((ehConn_g hr₀ hf_smooth hf_pos l 2).1 x ![v₀] * (ehConn_g hr₀ hf_smooth hf_pos 2 j).1 x
            ![v₁] - (ehConn_g hr₀ hf_smooth hf_pos l 2).1 x ![v₁] * (ehConn_g hr₀ hf_smooth hf_pos
            2 j).1 x ![v₀])) +
        ((ehConn_g hr₀ hf_smooth hf_pos l 3).1 x ![v₀] * (ehConn_g hr₀ hf_smooth hf_pos 3 j).1 x
            ![v₁] - (ehConn_g hr₀ hf_smooth hf_pos l 3).1 x ![v₁] * (ehConn_g hr₀ hf_smooth hf_pos
            3 j).1 x ![v₀])) := by
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine (Finset.sum_congr rfl fun m _ ↦ TauCeti.SmoothForm.wedge_apply_one_one
    (ehConn_g hr₀ hf_smooth hf_pos l m) (ehConn_g hr₀ hf_smooth hf_pos m j) x v₀ v₁).trans
    (Fin.sum_univ_four _)

private theorem ehConnectionForm_skew_apply (a b : Fin 4) (x : EHC hr₀ hf_smooth hf_pos)
    (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ((ehConn_g hr₀ hf_smooth hf_pos a b).1 x ![u] : ℝ) =
      -((ehConn_g hr₀ hf_smooth hf_pos b a).1 x ![u] : ℝ) := by
  have h1 := congrArg (fun η ↦ (η ![u] : ℝ))
    (congrFun (congrArg Subtype.val (ehConnectionForm_skew hr₀ hf_smooth hf_pos a b)) x)
  simpa only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply] using h1

private theorem skew_wedge_alg {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ}
    (ha0 : a0 = -c0) (ha1 : a1 = -c1) (hb0 : b0 = -d0) (hb1 : b1 = -d1) :
    a0 * b1 - a1 * b0 = -(d0 * c1 - d1 * c0) := by rw [ha0, ha1, hb0, hb1]; ring

private theorem neg_add_two_alg {a b c d : ℝ} (h1 : a = -c) (h2 : b = -d) :
    a + b = -(c + d) := by rw [h1, h2]; ring

private theorem mextDeriv_ehConnectionForm_add_wedge_skew (l j : Fin 4) :
    (TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehConn_g hr₀ hf_smooth hf_pos l j) + ∑ m : Fin 4,
      TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
        (ehConn_g hr₀ hf_smooth hf_pos m j)) =
      -(TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehConn_g hr₀ hf_smooth hf_pos j l) + ∑ m : Fin 4,
        TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos j m)
          (ehConn_g hr₀ hf_smooth hf_pos m l)) := by
  apply TauCeti.SmoothBundleForm.ext; intro x v
  rw [(FinVec.etaExpand_eq v).symm]
  have hd : (TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1
      (ehConn_g hr₀ hf_smooth hf_pos l j)).1 x ![v 0, v 1] =
      -(TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1
        (ehConn_g hr₀ hf_smooth hf_pos j l)).1 x ![v 0, v 1] := by
    simp only [TauCeti.mextDerivₗ_apply]
    exact congrArg (fun η ↦ (η ![v 0, v 1] : ℝ))
      (mextDeriv_ehConnectionForm_skew hr₀ hf_smooth hf_pos l j x)
  have hw (m : Fin 4) : (TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
      (ehConn_g hr₀ hf_smooth hf_pos m j)).1 x ![v 0, v 1] =
      -(TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos j m)
        (ehConn_g hr₀ hf_smooth hf_pos m l)).1 x ![v 0, v 1] :=
    (TauCeti.SmoothForm.wedge_apply_one_one _ _ x (v 0) (v 1)).trans <|
      (skew_wedge_alg (ehConnectionForm_skew_apply hr₀ hf_smooth hf_pos l m x (v 0))
        (ehConnectionForm_skew_apply hr₀ hf_smooth hf_pos l m x (v 1))
        (ehConnectionForm_skew_apply hr₀ hf_smooth hf_pos m j x (v 0))
        (ehConnectionForm_skew_apply hr₀ hf_smooth hf_pos m j x (v 1))).trans
      (congrArg (-·) (TauCeti.SmoothForm.wedge_apply_one_one _ _ x (v 0) (v 1)).symm)
  have hsum : (∑ m : Fin 4, ((TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
      (ehConn_g hr₀ hf_smooth hf_pos m j)).1 x ![v 0, v 1] : ℝ)) =
      -(∑ m : Fin 4, ((TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos j m)
        (ehConn_g hr₀ hf_smooth hf_pos m l)).1 x ![v 0, v 1] : ℝ)) :=
    (Finset.sum_congr rfl fun m _ ↦ hw m).trans (Finset.sum_neg_distrib fun m ↦
      ((TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos j m)
        (ehConn_g hr₀ hf_smooth hf_pos m l)).1 x ![v 0, v 1] : ℝ))
  simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sum, Pi.add_apply, Pi.neg_apply,
    Finset.sum_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply]
  exact neg_add_two_alg hd hsum

private abbrev cartan2_stmt {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (l j : Fin 4) : Prop :=
  TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehConn_g hr₀ hf_smooth hf_pos l j) + ∑ m : Fin 4,
    (ehConn_g hr₀ hf_smooth hf_pos l m).wedge (ehConn_g hr₀ hf_smooth hf_pos m j) =
    ehCurvatureForm hr₀ hf_smooth hf_pos l j

private theorem mextDeriv_ehConnectionForm_add_wedge_diag (l : Fin 4) :
    (TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehConn_g hr₀ hf_smooth hf_pos l l) + ∑ m : Fin 4,
      TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
        (ehConn_g hr₀ hf_smooth hf_pos m l)) = 0 := by
  have h := mextDeriv_ehConnectionForm_add_wedge_skew hr₀ hf_smooth hf_pos l l
  apply TauCeti.SmoothBundleForm.ext; intro x v
  have hxv := congrArg (fun η ↦ (η.1 x v : ℝ)) h
  simp only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.coe_zero, Submodule.coe_zero, Pi.zero_apply] at hxv ⊢; linarith

private theorem mextDeriv_ehConnectionForm_add_wedge_eval_helper (l j : Fin 4)
    (h : ∀ (x : EHC hr₀ hf_smooth hf_pos) (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      ehCoord hr₀ hf_smooth hf_pos x 0 ≠ 0 → f (ehCoord hr₀ hf_smooth hf_pos x 0) ≠ 0 →
      (TauCeti.mextDeriv (ehConn_g hr₀ hf_smooth hf_pos l j).1 x ![v₀, v₁] : ℝ) +
        ((∑ m : Fin 4, TauCeti.SmoothForm.wedge (ehConn_g hr₀ hf_smooth hf_pos l m)
          (ehConn_g hr₀ hf_smooth hf_pos m j)).1 x ![v₀, v₁] : ℝ) =
        ((ehCurvatureForm hr₀ hf_smooth hf_pos l j).1 x ![v₀, v₁] : ℝ)) :
    cartan2_stmt hr₀ hf_smooth hf_pos l j := by
  apply TauCeti.SmoothBundleForm.ext; intro x v
  rw [(FinVec.etaExpand_eq v).symm]
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    TauCeti.mextDerivₗ_apply]
  exact h x (v 0) (v 1) (coordDomain_r_pos hr₀ hx).ne'
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne'

private theorem ehCF_smul_wedge_eval (s₁ s₂ : ℝ) (a b c d : Fin 4)
    (x : EHC hr₀ hf_smooth hf_pos) (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (s₁ • ((ehCF_g hr₀ hf_smooth hf_pos a).wedge (ehCF_g hr₀ hf_smooth hf_pos b)).1 x +
        s₂ • ((ehCF_g hr₀ hf_smooth hf_pos c).wedge
          (ehCF_g hr₀ hf_smooth hf_pos d)).1 x) ![v₀, v₁] =
      s₁ * (((ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₀] : ℝ) * ((ehCF_g hr₀ hf_smooth hf_pos b).1
          x ![v₁] : ℝ) - ((ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₁] : ℝ) * ((ehCF_g hr₀
          hf_smooth hf_pos b).1 x ![v₀] : ℝ)) +
      s₂ * (((ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₀] : ℝ) * ((ehCF_g hr₀ hf_smooth hf_pos d).1
          x ![v₁] : ℝ) - ((ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₁] : ℝ) * ((ehCF_g hr₀
          hf_smooth hf_pos d).1 x ![v₀] : ℝ)) :=
  congrArg₂ (· + ·) (congrArg (s₁ * ·) (TauCeti.SmoothForm.wedge_apply_one_one _ _ x v₀ v₁))
    (congrArg (s₂ * ·) (TauCeti.SmoothForm.wedge_apply_one_one _ _ x v₀ v₁))

private theorem smul_wedge_sub_eval (k : ℝ) (a b c d : Fin 4) (x : EHC hr₀ hf_smooth hf_pos)
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    k * ((ehCF_g hr₀ hf_smooth hf_pos a).wedge (ehCF_g hr₀ hf_smooth hf_pos b) -
      (ehCF_g hr₀ hf_smooth hf_pos c).wedge (ehCF_g hr₀ hf_smooth hf_pos d)).1 x ![v₀, v₁] =
      k * (((ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₀] * (ehCF_g hr₀ hf_smooth hf_pos b).1 x ![v₁] -
          (ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₁] * (ehCF_g hr₀ hf_smooth hf_pos b).1 x ![v₀]) -
        ((ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₀] * (ehCF_g hr₀ hf_smooth hf_pos d).1 x ![v₁] -
          (ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₁] * (ehCF_g hr₀ hf_smooth hf_pos d).1 x
            ![v₀])) :=
  congrArg (k * ·) (by
    simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      TauCeti.SmoothForm.wedge_apply_one_one])

private theorem smul_wedge_add_eval (k₁ k₂ : ℝ) (a b c d : Fin 4) (x : EHC hr₀ hf_smooth hf_pos)
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    k₁ * ((ehCF_g hr₀ hf_smooth hf_pos a).wedge (ehCF_g hr₀ hf_smooth hf_pos b)).1 x ![v₀, v₁] +
      k₂ * ((ehCF_g hr₀ hf_smooth hf_pos c).wedge (ehCF_g hr₀ hf_smooth hf_pos d)).1 x ![v₀, v₁] =
      k₁ * ((ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₀] * (ehCF_g hr₀ hf_smooth hf_pos b).1 x ![v₁] -
        (ehCF_g hr₀ hf_smooth hf_pos a).1 x ![v₁] * (ehCF_g hr₀ hf_smooth hf_pos b).1 x ![v₀]) +
      k₂ * ((ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₀] * (ehCF_g hr₀ hf_smooth hf_pos d).1 x ![v₁] -
        (ehCF_g hr₀ hf_smooth hf_pos c).1 x ![v₁] * (ehCF_g hr₀ hf_smooth hf_pos d).1 x ![v₀]) :=
  congrArg₂ (· + ·) (congrArg (k₁ * ·) (TauCeti.SmoothForm.wedge_apply_one_one _ _ x v₀ v₁))
    (congrArg (k₂ * ·) (TauCeti.SmoothForm.wedge_apply_one_one _ _ x v₀ v₁))

private theorem cartan2_alg_10 (r f f' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) (hf : f ≠ 0) :
    (f * f' / r) * (u0 * w1 - w0 * u1) + (2 / r ^ 2) * (u2 * w3 - w2 * u3) +
      (((2 / (r * f) - f / r) * u3 * (f / r * w2) - (2 / (r * f) - f / r) * w3 * (f / r * u2)) +
        (-(f / r * u2) * ((f / r + f') * w3) - -(f / r * w2) * ((f / r + f') * u3))) =
      (f * f' / r) * ((u0 * w1 - w0 * u1) - (u2 * w3 - w2 * u3)) := by field_simp [hr, hf]; ring

private theorem cartan2_alg_23 (r f f' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) (hf : f ≠ 0) :
    (f * f' / r) * (u0 * w1 - w0 * u1) + (2 / r ^ 2) * (u2 * w3 - w2 * u3) +
      ((f / r * u2 * -((f / r + f') * w3) - f / r * w2 * -((f / r + f') * u3)) +
        (-((2 / (r * f) - f / r) * u3) * -(f / r * w2) -
          -((2 / (r * f) - f / r) * w3) * -(f / r * u2))) =
      (f * f' / r) * ((u0 * w1 - w0 * u1) - (u2 * w3 - w2 * u3)) := by field_simp [hr, hf]; ring

private theorem cartan2_alg_20 (r f f' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) (hf : f ≠ 0) :
    (f * f' / r) * (u0 * w2 - w0 * u2) + (2 / r ^ 2) * (u3 * w1 - w3 * u1) +
      ((-((2 / (r * f) - f / r) * u3) * (f / r * w1) -
          -((2 / (r * f) - f / r) * w3) * (f / r * u1)) +
        (f / r * u1 * ((f / r + f') * w3) - f / r * w1 * ((f / r + f') * u3))) =
      (f * f' / r) * ((u0 * w2 - w0 * u2) - (u3 * w1 - w3 * u1)) := by field_simp [hr, hf]; ring

private theorem cartan2_alg_31 (r f f' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) (hf : f ≠ 0) :
    (f * f' / r) * (u0 * w2 - w0 * u2) + (2 / r ^ 2) * (u3 * w1 - w3 * u1) +
      (((f / r + f') * u3 * -(f / r * w1) - (f / r + f') * w3 * -(f / r * u1)) +
        (-(f / r * u1) * -((2 / (r * f) - f / r) * w3) -
          -(f / r * w1) * -((2 / (r * f) - f / r) * u3))) =
      (f * f' / r) * ((u0 * w2 - w0 * u2) - (u3 * w1 - w3 * u1)) := by field_simp [hr, hf]; ring

private theorem cartan2_alg_30 (r f f' f'' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) :
    (f * f'' + f' ^ 2 + 3 * f * f' / r) * (u0 * w3 - w0 * u3) +
      (2 * f ^ 2 / r ^ 2 + 2 * f * f' / r) * (u1 * w2 - w1 * u2) +
      ((f / r * u2 * (f / r * w1) - f / r * w2 * (f / r * u1)) +
        (-(f / r * u1) * (f / r * w2) - -(f / r * w1) * (f / r * u2))) =
      (f * f'' + f' ^ 2 + 3 * f * f' / r) * (u0 * w3 - w0 * u3) +
        (2 * f * f' / r) * (u1 * w2 - w1 * u2) := by field_simp [hr]; ring

private theorem cartan2_alg_12 (r f f' u0 u1 u2 u3 w0 w1 w2 w3 : ℝ) (hr : r ≠ 0) :
    (-(2 * f * f' / r)) * (u0 * w3 - w0 * u3) +
      ((4 - 2 * f ^ 2) / r ^ 2) * (u1 * w2 - w1 * u2) +
      ((f / r * u1 * -(f / r * w2) - f / r * w1 * -(f / r * u2)) +
        (-(f / r * u2) * -(f / r * w1) - -(f / r * w2) * -(f / r * u1))) =
      (-(2 * f * f' / r)) * (u0 * w3 - w0 * u3) +
        (4 * (1 - f ^ 2) / r ^ 2) * (u1 * w2 - w1 * u2) := by field_simp [hr]; ring

private theorem cartan2_10 : cartan2_stmt hr₀ hf_smooth hf_pos 1 0 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 1 0
    fun x v₀ v₁ hr_ne hf_ne ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_one_zero hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 1 2 3 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 1 0 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 1 0 x ![v₀, v₁]).trans
      (smul_wedge_sub_eval hr₀ hf_smooth hf_pos _ 0 1 2 3 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    exact cartan2_alg_10 _ _ _ _ _ _ _ _ _ _ _ hr_ne hf_ne

private theorem cartan2_23 : cartan2_stmt hr₀ hf_smooth hf_pos 2 3 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 2 3
    fun x v₀ v₁ hr_ne hf_ne ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_two_three hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 1 2 3 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 2 3 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 2 3 x ![v₀, v₁]).trans
      (smul_wedge_sub_eval hr₀ hf_smooth hf_pos _ 0 1 2 3 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero]
    exact cartan2_alg_23 _ _ _ _ _ _ _ _ _ _ _ hr_ne hf_ne

private theorem cartan2_20 : cartan2_stmt hr₀ hf_smooth hf_pos 2 0 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 2 0
    fun x v₀ v₁ hr_ne hf_ne ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_two_zero hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 2 3 1 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 2 0 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 2 0 x ![v₀, v₁]).trans
      (smul_wedge_sub_eval hr₀ hf_smooth hf_pos _ 0 2 3 1 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    exact cartan2_alg_20 _ _ _ _ _ _ _ _ _ _ _ hr_ne hf_ne

private theorem cartan2_31 : cartan2_stmt hr₀ hf_smooth hf_pos 3 1 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 3 1
    fun x v₀ v₁ hr_ne hf_ne ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_three_one hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 2 3 1 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 3 1 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 3 1 x ![v₀, v₁]).trans
      (smul_wedge_sub_eval hr₀ hf_smooth hf_pos _ 0 2 3 1 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero]
    exact cartan2_alg_31 _ _ _ _ _ _ _ _ _ _ _ hr_ne hf_ne

private theorem cartan2_30 : cartan2_stmt hr₀ hf_smooth hf_pos 3 0 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 3 0
    fun x v₀ v₁ hr_ne _ ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_three_zero hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 3 1 2 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 3 0 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 3 0 x ![v₀, v₁]).trans
      (smul_wedge_add_eval hr₀ hf_smooth hf_pos _ _ 0 3 1 2 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    exact cartan2_alg_30 _ _ _ _ _ _ _ _ _ _ _ _ hr_ne

private theorem cartan2_12 : cartan2_stmt hr₀ hf_smooth hf_pos 1 2 :=
  mextDeriv_ehConnectionForm_add_wedge_eval_helper hr₀ hf_smooth hf_pos 1 2
    fun x v₀ v₁ hr_ne _ ↦ (congrArg₂ (· + ·) ((congrArg (fun η ↦ (η ![v₀, v₁] : ℝ))
      (mextDeriv_ehConnectionForm_one_two hr₀ hf_smooth hf_pos x)).trans
      (ehCF_smul_wedge_eval hr₀ hf_smooth hf_pos _ _ 0 3 1 2 x v₀ v₁))
      (wedge_sum_eval hr₀ hf_smooth hf_pos 1 2 x v₀ v₁)).trans <| by
    refine Eq.trans ?_ ((ehCurvatureForm_apply hr₀ hf_smooth hf_pos 1 2 x ![v₀, v₁]).trans
      (smul_wedge_add_eval hr₀ hf_smooth hf_pos _ _ 0 3 1 2 x v₀ v₁)).symm
    simp only [ehConnectionForm_apply, zero_mul, mul_zero, sub_zero, add_zero]
    exact cartan2_alg_12 _ _ _ _ _ _ _ _ _ _ _ hr_ne

private theorem cartan2_skew_helper (l j : Fin 4) (h : cartan2_stmt hr₀ hf_smooth hf_pos j l) :
    cartan2_stmt hr₀ hf_smooth hf_pos l j :=
  (mextDeriv_ehConnectionForm_add_wedge_skew hr₀ hf_smooth hf_pos l j).trans
    ((congrArg (-·) h).trans (ehCurvatureForm_skew hr₀ hf_smooth hf_pos l j).symm)

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption

/-- Cartan's second structure equation for `SmoothForm`s:
`d(ehConnectionForm l j) + ∑ m, (ehConnectionForm l m).wedge (ehConnectionForm m j) =`
`ehCurvatureForm l j`. -/
theorem mextDerivₗ_ehConnectionForm_add_wedge (l j : Fin 4) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehConnectionForm hr₀ hf_smooth hf_pos l j) +
      ∑ m : Fin 4, (ehConnectionForm hr₀ hf_smooth hf_pos l m).wedge
        (ehConnectionForm hr₀ hf_smooth hf_pos m j) =
      ehCurvatureForm hr₀ hf_smooth hf_pos l j :=
  fin4_cases (P := fun a ↦ cartan2_stmt hr₀ hf_smooth hf_pos a j)
    (fin4_cases (P := cartan2_stmt hr₀ hf_smooth hf_pos 0)
      (mextDeriv_ehConnectionForm_add_wedge_diag hr₀ hf_smooth hf_pos 0)
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 0 1 (cartan2_10 hr₀ hf_smooth hf_pos))
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 0 2 (cartan2_20 hr₀ hf_smooth hf_pos))
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 0 3 (cartan2_30 hr₀ hf_smooth hf_pos)) j)
    (fin4_cases (P := cartan2_stmt hr₀ hf_smooth hf_pos 1)
      (cartan2_10 hr₀ hf_smooth hf_pos)
      (mextDeriv_ehConnectionForm_add_wedge_diag hr₀ hf_smooth hf_pos 1)
      (cartan2_12 hr₀ hf_smooth hf_pos)
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 1 3 (cartan2_31 hr₀ hf_smooth hf_pos)) j)
    (fin4_cases (P := cartan2_stmt hr₀ hf_smooth hf_pos 2)
      (cartan2_20 hr₀ hf_smooth hf_pos)
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 2 1 (cartan2_12 hr₀ hf_smooth hf_pos))
      (mextDeriv_ehConnectionForm_add_wedge_diag hr₀ hf_smooth hf_pos 2)
      (cartan2_23 hr₀ hf_smooth hf_pos) j)
    (fin4_cases (P := cartan2_stmt hr₀ hf_smooth hf_pos 3)
      (cartan2_30 hr₀ hf_smooth hf_pos) (cartan2_31 hr₀ hf_smooth hf_pos)
      (cartan2_skew_helper hr₀ hf_smooth hf_pos 3 2 (cartan2_23 hr₀ hf_smooth hf_pos))
      (mextDeriv_ehConnectionForm_add_wedge_diag hr₀ hf_smooth hf_pos 3) j) l

/-- Pointwise Cartan's second structure equation at the `RoughForm` level:
`dωˡⱼ + ∑ₘ ωˡₘ ∧ ωᵐⱼ = Ωˡⱼ`. -/
theorem mextDeriv_ehConnectionForm_add_wedge (l j : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehConnectionForm hr₀ hf_smooth hf_pos l j).1 x +
      ∑ m : Fin 4, ((ehConnectionForm hr₀ hf_smooth hf_pos l m).wedge
        (ehConnectionForm hr₀ hf_smooth hf_pos m j)).1 x =
      (ehCurvatureForm hr₀ hf_smooth hf_pos l j).1 x := by
  have h := congrFun
    (congrArg Subtype.val (mextDerivₗ_ehConnectionForm_add_wedge hr₀ hf_smooth hf_pos l j)) x
  simpa only [Submodule.coe_add, Submodule.coe_sum, TauCeti.mextDerivₗ_apply,
    Pi.add_apply, Finset.sum_apply] using h

end CurvatureForms

/-! ### 3. Riemann Curvature Tensor, Ricci Tensor, and Scalar Curvature -/

section GeneralCurvature

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Orthonormal frame pairing of the Levi-Civita curvature tensor with `ehCurvatureForm`:
`⟪R(E_a, E_b) E_j, E_l⟫ = Ωˡⱼ(E_a, E_b)`. -/
theorem inner_curvatureTensor_ehFrame (a b j l : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
          (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).curvatureTensor x
        (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x)
        (ehFrame hr₀ hf_smooth hf_pos j x))
      (ehFrame hr₀ hf_smooth hf_pos l x) =
      (ehCurvatureForm hr₀ hf_smooth hf_pos l j).1 x
        ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] := by
  let _ : ContMDiffCovariantDerivativeOn (Fin 4 → ℝ) 1
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).toFun Set.univ :=
    contMDiffCovariantDerivativeOn_ehLeviCivita hr₀ hf_smooth hf_pos
  have hop := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).curvatureTensor_apply x
    (contMDiff_ehFrame hr₀ hf_smooth hf_pos a) (contMDiff_ehFrame hr₀ hf_smooth hf_pos b)
    (contMDiff_ehFrame hr₀ hf_smooth hf_pos j)
  have hcoeff : inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).curvatureTensor x
        (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x)
        (ehFrame hr₀ hf_smooth hf_pos j x)) (ehFrame hr₀ hf_smooth hf_pos l x) =
      (isLocalFrameOn_ehFrame_two hr₀ hf_smooth hf_pos).coeff l x
        ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (TauCeti.WithMetric
          (ehMetric hr₀ hf_smooth hf_pos))).curvatureOperator (ehFrame hr₀ hf_smooth hf_pos a)
          (ehFrame hr₀ hf_smooth hf_pos b) (ehFrame hr₀ hf_smooth hf_pos j) x) := by
    rw [hop, real_inner_comm, (isLocalFrameOn_ehFrame_two hr₀ hf_smooth hf_pos).coeff_eq_inner
      (Set.mem_univ x) (orthonormal_ehFrame hr₀ hf_smooth hf_pos x)]
  rw [hcoeff]
  rw [(isLocalFrameOn_ehFrame_two hr₀ hf_smooth
      hf_pos).coeff_curvatureOperator_eq_mextDeriv_add_wedge
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)))]
  focus
    simp only [connectionForm_isLocalFrameOn_ehFrame_two, ← TauCeti.SmoothForm.coe_wedge]
    have hsum := congrArg (fun η ↦ (η ![ehFrame hr₀ hf_smooth hf_pos a x,
        ehFrame hr₀ hf_smooth hf_pos b x] : ℝ))
      (mextDeriv_ehConnectionForm_add_wedge hr₀ hf_smooth hf_pos l j x)
    simpa only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply] using hsum
  all_goals
    first
    | exact le_rfl
    | exact isOpen_univ
    | exact Set.mem_univ x
    | exact (contMDiff_ehFrame hr₀ hf_smooth hf_pos _).contMDiffOn.of_le (by simp)

/-- Evaluation of the metric-lowered Riemann curvature tensor on `ehFrame`:
`Rm(E_a, E_b, E_j, E_l) = Ωˡⱼ(E_a, E_b)`. -/
theorem riemannCurvatureTensor_ehFrame (a b j l : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).riemannCurvatureTensor x
        (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x)
        (ehFrame hr₀ hf_smooth hf_pos j x) (ehFrame hr₀ hf_smooth hf_pos l x) =
      (ehCurvatureForm hr₀ hf_smooth hf_pos l j).1 x
        ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] := by
  rw [CovariantDerivative.riemannCurvatureTensor_apply]
  exact inner_curvatureTensor_ehFrame hr₀ hf_smooth hf_pos a b j l x

/-- Expansion of the Levi-Civita `(1, 3)` curvature tensor on `ehFrame`:
`R(E_a, E_b) E_j = ∑ l, Ωˡⱼ(E_a, E_b) • E_l`. -/
theorem curvatureTensor_ehFrame (a b j : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).curvatureTensor x
        (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x)
        (ehFrame hr₀ hf_smooth hf_pos j x) =
      ∑ l : Fin 4, (ehCurvatureForm hr₀ hf_smooth hf_pos l j).1 x
          ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] •
        ehFrame hr₀ hf_smooth hf_pos l x := by
  conv_lhs =>
    rw [eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (TauCeti.WithMetric
        (ehMetric hr₀ hf_smooth hf_pos))).curvatureTensor x (ehFrame hr₀ hf_smooth hf_pos a x)
        (ehFrame hr₀ hf_smooth hf_pos b x) (ehFrame hr₀ hf_smooth hf_pos j x))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ehCoframeForm_apply, Matrix.cons_val_zero, ← inner_ehFrame_right,
    inner_curvatureTensor_ehFrame hr₀ hf_smooth hf_pos a b j l x]

/-- The orthonormal basis of `TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x` formed by `ehFrame`. -/
def ehOrthonormalBasis (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  OrthonormalBasis.mk (orthonormal_ehFrame hr₀ hf_smooth hf_pos x)
    ((isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).generating (Set.mem_univ x))

/-- Definitional unfolding of `ehOrthonormalBasis`. -/
theorem ehOrthonormalBasis_def (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ehOrthonormalBasis hr₀ hf_smooth hf_pos x =
      OrthonormalBasis.mk (orthonormal_ehFrame hr₀ hf_smooth hf_pos x)
        ((isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).generating (Set.mem_univ x)) := rfl

/-- Applying `ehOrthonormalBasis` recovers `ehFrame`. -/
@[simp]
theorem ehOrthonormalBasis_apply (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (a : Fin 4) :
    ehOrthonormalBasis hr₀ hf_smooth hf_pos x a = ehFrame hr₀ hf_smooth hf_pos a x :=
  congrFun (OrthonormalBasis.coe_mk (orthonormal_ehFrame hr₀ hf_smooth hf_pos x)
    ((isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).generating (Set.mem_univ x))) a

/-- The longitudinal (`E₀, E₃`) radial Ricci coefficient:
`-(f(r) f''(r) + (f'(r))² + 5 f(r) f'(r) / r)`. -/
def ehRicciLong (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(f r * deriv (deriv f) r + deriv f r ^ 2 + 5 * f r * deriv f r / r)

/-- Definitional unfolding of `ehRicciLong`. -/
theorem ehRicciLong_def (f : ℝ → ℝ) (r : ℝ) :
    ehRicciLong f r = -(f r * deriv (deriv f) r + deriv f r ^ 2 + 5 * f r * deriv f r / r) := rfl

/-- The lateral (`E₁, E₂`) radial Ricci coefficient:
`-(2 f(r) f'(r) / r) + 4 (1 - f(r)²) / r²`. -/
def ehRicciLat (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(2 * f r * deriv f r / r) + 4 * (1 - f r ^ 2) / r ^ 2

/-- Definitional unfolding of `ehRicciLat`. -/
theorem ehRicciLat_def (f : ℝ → ℝ) (r : ℝ) :
    ehRicciLat f r = -(2 * f r * deriv f r / r) + 4 * (1 - f r ^ 2) / r ^ 2 := rfl

/-- The radial scalar curvature coefficient `2 ehRicciLong f r + 2 ehRicciLat f r`. -/
def ehScalarCurv (f : ℝ → ℝ) (r : ℝ) : ℝ := 2 * ehRicciLong f r + 2 * ehRicciLat f r

/-- Definitional unfolding of `ehScalarCurv`. -/
theorem ehScalarCurv_def (f : ℝ → ℝ) (r : ℝ) :
    ehScalarCurv f r = 2 * ehRicciLong f r + 2 * ehRicciLat f r := rfl

/-- Evaluation of the Ricci tensor of `ehMetric` on `ehFrame`: off-diagonal entries vanish,
diagonal `0, 3` entries equal `ehRicciLong f r`, and diagonal `1, 2` entries equal
`ehRicciLat f r`. -/
theorem ricciTensor_ehFrame (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).ricciTensor x
        (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x) =
      let r := ehCoord hr₀ hf_smooth hf_pos x 0
      match a, b with
      | 0, 0 | 3, 3 => ehRicciLong f r | 1, 1 | 2, 2 => ehRicciLat f r | _, _ => 0 := by
  rw [CovariantDerivative.ricciTensor_eq_sum_riemannCurvatureTensor
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)))
      x (ehOrthonormalBasis hr₀ hf_smooth hf_pos x),
    Fin.sum_univ_four]
  simp only [ehOrthonormalBasis_apply, riemannCurvatureTensor_ehFrame, ehCurvatureForm_ehFrame]
  fin_cases a <;> fin_cases b <;> simp [ehRicciLong_def, ehRicciLat_def] <;> ring

/-- Full bilinear expansion of the Ricci tensor of `ehMetric` in the orthonormal coframe
`ehCoframeForm`:
`Ric = ehRicciLong f r • (e⁰ ⊗ e⁰ + e³ ⊗ e³) + ehRicciLat f r • (e¹ ⊗ e¹ + e² ⊗ e²)`. -/
theorem ricciTensor_eq (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).ricciTensor x u v =
      ehRicciLong f (ehCoord hr₀ hf_smooth hf_pos x 0) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![u] * (ehCoframeForm hr₀ hf_smooth
              hf_pos 0).1 x ![v] + (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x ![u] *
              (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x ![v]) +
        ehRicciLat f (ehCoord hr₀ hf_smooth hf_pos x 0) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x ![u] * (ehCoframeForm hr₀ hf_smooth
              hf_pos 1).1 x ![v] + (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x ![u] *
              (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x ![v]) := by
  conv_lhs =>
    rw [eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x u,
      eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x v]
  simp only [Fin.sum_univ_four, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, ricciTensor_ehFrame]; ring

/-- The scalar curvature of the Levi-Civita connection on `TauCeti.WithMetric (ehMetric ...)`
equals `ehScalarCurv f (ehCoord ... x 0)`. -/
theorem scalarCurvature_leviCivitaConnection_ehMetric
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).scalarCurvature x =
      ehScalarCurv f (ehCoord hr₀ hf_smooth hf_pos x 0) := by
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x (ehOrthonormalBasis hr₀ hf_smooth hf_pos x),
    Fin.sum_univ_four]
  simp only [ehOrthonormalBasis_apply, ricciTensor_ehFrame, ehScalarCurv_def]; ring

/-- The scalar curvature of `ehMetric`, evaluated at `x.ofWithMetric`, equals
`ehScalarCurv f (ehCoord ... x 0)`. -/
theorem scalarCurvature_ehMetric_ofWithMetric
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (ehMetric hr₀ hf_smooth hf_pos).scalarCurvature x.ofWithMetric =
      ehScalarCurv f (ehCoord hr₀ hf_smooth hf_pos x 0) := by
  let _ : RiemannianBundle (fun y : coordDomain r₀ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :=
    ⟨(ehMetric hr₀ hf_smooth hf_pos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun y : coordDomain r₀ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :=
    Bundle.instIsContMDiffRiemannianBundle (ehMetric hr₀ hf_smooth hf_pos)
  have hiso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → coordDomain r₀) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun y v w ↦ (TauCeti.WithMetric.inner_def y v w).symm }
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def, hiso.scalarCurvature_map x]
  exact scalarCurvature_leviCivitaConnection_ehMetric hr₀ hf_smooth hf_pos x

/-- The scalar curvature of `ehMetric` at `x : coordDomain r₀` equals
`ehScalarCurv f ((x : Fin 4 → ℝ) 0)`. -/
theorem scalarCurvature_ehMetric (x : coordDomain r₀) :
    (ehMetric hr₀ hf_smooth hf_pos).scalarCurvature x = ehScalarCurv f ((x : Fin 4 → ℝ) 0) := by
  let y := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) x
  simpa only [y, TauCeti.WithMetric.ofWithMetric_toWithMetric, ehCoord_toWithMetric] using
    scalarCurvature_ehMetric_ofWithMetric hr₀ hf_smooth hf_pos y

end GeneralCurvature

/-! ### 4. Eguchi--Hanson Metric: Ricci-Flatness, Anti-Self-Duality, and Non-Flatness -/

section EguchiHansonCurvature

/-- `TauCeti.WithMetric (eguchiHansonMetric hB)` is Hausdorff. -/
instance instT2SpaceWithMetricEguchiHanson {B : ℝ} (hB : 0 < B) :
    T2Space (TauCeti.WithMetric (eguchiHansonMetric hB)) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

private abbrev EHM (B : ℝ) (hB : 0 < B) := TauCeti.WithMetric (ehMetric (ehThreshold_nonneg B)
  (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h))

/-- Radial product identity `f(r) f'(r) = 2 B / r⁵` for `ehProfile B`. -/
theorem ehProfile_mul_deriv {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehProfile B r * deriv (ehProfile B) r = 2 * B / r ^ 5 := by
  have hf_ne : ehProfile B r ≠ 0 := (ehProfile_pos hB hr).ne'
  rw [deriv_ehProfile hB hr]; field_simp [hf_ne]

/-- Exact second derivative `HasDerivAt` of `deriv (ehProfile B)` on `(ehThreshold B, ∞)`. -/
theorem hasDerivAt_deriv_ehProfile {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    HasDerivAt (deriv (ehProfile B))
      (2 * B * (3 * B - 5 * r ^ 4) / (r ^ 10 * ehProfile B r ^ 3)) r := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  have hf_pos : 0 < ehProfile B r := ehProfile_pos hB hr
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 5 * ehProfile B t)
      (5 * r ^ 4 * ehProfile B r + r ^ 5 * (2 * B / (r ^ 5 * ehProfile B r))) r :=
    (by simpa using hasDerivAt_pow 5 r :
      HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * r ^ 4) r).mul (hasDerivAt_ehProfile hB hr)
  have hdiv : HasDerivAt (fun t : ℝ ↦ 2 * B / (t ^ 5 * ehProfile B t))
      (-(2 * B * (5 * r ^ 4 * ehProfile B r +
        r ^ 5 * (2 * B / (r ^ 5 * ehProfile B r)))) / (r ^ 5 * ehProfile B r) ^ 2) r := by
    simpa using (hasDerivAt_const r (2 * B)).fun_div hden
      (mul_ne_zero (pow_ne_zero 5 hr_pos.ne') hf_pos.ne')
  have heq : deriv (ehProfile B) =ᶠ[𝓝 r] fun t : ℝ ↦ 2 * B / (t ^ 5 * ehProfile B t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht; exact deriv_ehProfile hB ht
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hr_pos.ne', hf_pos.ne']; rw [ehProfile_sq hB hr]; field_simp [hr_pos.ne']; ring

/-- Second derivative of `ehProfile B` on `(ehThreshold B, ∞)`. -/
theorem deriv_deriv_ehProfile {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    deriv (deriv (ehProfile B)) r =
      2 * B * (3 * B - 5 * r ^ 4) / (r ^ 10 * ehProfile B r ^ 3) :=
  (hasDerivAt_deriv_ehProfile hB hr).deriv

/-- Radial curvature identity `f f'' + (f')² = -10 B / r⁶` for `ehProfile B`. -/
theorem ehProfile_second_deriv_identity {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehProfile B r * deriv (deriv (ehProfile B)) r + deriv (ehProfile B) r ^ 2 =
      -10 * B / r ^ 6 := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  have hf_pos : 0 < ehProfile B r := ehProfile_pos hB hr
  rw [deriv_deriv_ehProfile hB hr, deriv_ehProfile hB hr]
  field_simp [hr_pos.ne', hf_pos.ne']; rw [ehProfile_sq hB hr]; field_simp [hr_pos.ne']; ring

/-- The longitudinal Ricci coefficient `ehRicciLong (ehProfile B) r` vanishes for `r > B^(1/4)`. -/
theorem eguchiHanson_ricciLong_eq_zero {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehRicciLong (ehProfile B) r = 0 := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  rw [ehRicciLong_def, ehProfile_second_deriv_identity hB hr,
    show 5 * ehProfile B r * deriv (ehProfile B) r / r =
      5 * (ehProfile B r * deriv (ehProfile B) r) / r by ring, ehProfile_mul_deriv hB hr]
  field_simp [hr_pos.ne']; ring

/-- The lateral Ricci coefficient `ehRicciLat (ehProfile B) r` vanishes for `r > B^(1/4)`. -/
theorem eguchiHanson_ricciLat_eq_zero {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehRicciLat (ehProfile B) r = 0 := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  rw [ehRicciLat_def, show 2 * ehProfile B r * deriv (ehProfile B) r / r =
    2 * (ehProfile B r * deriv (ehProfile B) r) / r by ring,
    ehProfile_mul_deriv hB hr, ehProfile_sq hB hr]
  field_simp [hr_pos.ne']; ring

/-- The scalar curvature function `ehScalarCurv (ehProfile B) r` vanishes for `r > B^(1/4)`. -/
theorem eguchiHanson_scalarCurv_eq_zero {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehScalarCurv (ehProfile B) r = 0 := by
  rw [ehScalarCurv_def, eguchiHanson_ricciLong_eq_zero hB hr, eguchiHanson_ricciLat_eq_zero hB hr]
  ring

private abbrev ehCF (B : ℝ) (hB : 0 < B) (a : Fin 4) :=
  ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
    (fun _ h ↦ ehProfile_pos hB h) a

private abbrev ehF (B : ℝ) (hB : 0 < B) (a : Fin 4) (x : EHM B hB) :=
  ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) a x

private abbrev ehR (B : ℝ) (hB : 0 < B) (x : EHM B hB) :=
  ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) x 0

private theorem eh_rad_lt {B : ℝ} (hB : 0 < B) (x : EHM B hB) : ehThreshold B < ehR B hB x :=
  ((mem_coordDomain_iff _ _).1 (ehCoord_mem_coordDomain (ehThreshold_nonneg B)
    (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) x)).1

private theorem eh_rad_ne {B : ℝ} (hB : 0 < B) (x : EHM B hB) : ehR B hB x ≠ 0 :=
  (coordDomain_r_pos (ehThreshold_nonneg B) (ehCoord_mem_coordDomain (ehThreshold_nonneg B)
    (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) x)).ne'

private theorem eh_curv_coeff_off_alg {B r f_r f'_r : ℝ} (hr_ne : r ≠ 0)
    (hmul : f_r * f'_r = 2 * B / r ^ 5) : f_r * f'_r / r = 2 * B / r ^ 6 := by
  rw [hmul]; field_simp [hr_ne]

private theorem eh_curv_coeff_30a_alg {B r f_r f'_r f''_r : ℝ} (hr_ne : r ≠ 0)
    (h2 : f_r * f''_r + f'_r ^ 2 = -10 * B / r ^ 6) (hmul : f_r * f'_r = 2 * B / r ^ 5) :
    f_r * f''_r + f'_r ^ 2 + 3 * f_r * f'_r / r = -4 * B / r ^ 6 := by
  rw [show 3 * f_r * f'_r / r = 3 * (f_r * f'_r) / r by ring, h2, hmul]; field_simp [hr_ne]; ring

private theorem eh_curv_coeff_30b_alg {B r f_r f'_r : ℝ} (hr_ne : r ≠ 0)
    (hmul : f_r * f'_r = 2 * B / r ^ 5) : 2 * f_r * f'_r / r = 4 * B / r ^ 6 := by
  rw [show 2 * f_r * f'_r / r = 2 * (f_r * f'_r) / r by ring, hmul]; field_simp [hr_ne]; ring

private theorem eh_curv_coeff_12b_alg {B r f_r : ℝ} (hr_ne : r ≠ 0)
    (hsq : f_r ^ 2 = 1 - B / r ^ 4) : 4 * (1 - f_r ^ 2) / r ^ 2 = 4 * B / r ^ 6 := by
  rw [hsq]; field_simp [hr_ne]; ring

private theorem zero_mul_add_zero_mul {a b c d : ℝ} (ha : a = 0) (hc : c = 0) : a * b + c * d = 0 :=
  by rw [ha, hc]; ring

private theorem eh_30_alg (B r a b u w : ℝ) (ha : a = -4 * B / r ^ 6) (hb : b = 4 * B / r ^ 6) :
    a * u + b * w = (-4 * B / r ^ 6) * (u - w) := by rw [ha, hb]; ring

private theorem eh_asd_alg (B r a b c d u w : ℝ) (ha : a = -4 * B / r ^ 6)
    (hb : b = 4 * B / r ^ 6) (hc : c = 4 * B / r ^ 6) (hd : d = 4 * B / r ^ 6) :
    a * u + b * w = (-c) * u + d * w := by rw [ha, hb, hc, hd]; ring

private theorem eh_ricciTensor_eq_zero_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (EHM B hB)).ricciTensor x = 0 := by
  ext u v
  exact (ricciTensor_eq (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ h ↦ ehProfile_pos hB h) x u v).trans
    (zero_mul_add_zero_mul (eguchiHanson_ricciLong_eq_zero hB (eh_rad_lt hB x))
      (eguchiHanson_ricciLat_eq_zero hB (eh_rad_lt hB x)))

/-- **Ricci-flatness of the Eguchi--Hanson metric.** At every point of
`TauCeti.WithMetric (eguchiHansonMetric hB)`, the Levi-Civita Ricci tensor vanishes identically. -/
theorem eguchiHanson_ricciTensor_eq_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (eguchiHansonMetric hB))).ricciTensor x = 0 :=
  eh_ricciTensor_eq_zero_aux hB x

/-- The scalar curvature of the Levi-Civita connection of `eguchiHansonMetric hB` vanishes
identically. -/
theorem eguchiHanson_leviCivitaConnection_scalarCurvature_eq_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (eguchiHansonMetric hB))).scalarCurvature x = 0 :=
  CovariantDerivative.scalarCurvature_eq_zero_of_ricciTensor_eq_zero _ x
    (eguchiHanson_ricciTensor_eq_zero hB x)

/-- **Scalar-flatness of the Eguchi--Hanson metric.** At every point `x`,
`(eguchiHansonMetric hB).scalarCurvature x = 0`. -/
theorem eguchiHanson_scalarCurvature_eq_zero {B : ℝ} (hB : 0 < B)
    (x : coordDomain (ehThreshold B)) :
    (eguchiHansonMetric hB).scalarCurvature x = 0 := by
  rw [eguchiHansonMetric_def, scalarCurvature_ehMetric]
  exact eguchiHanson_scalarCurv_eq_zero hB ((mem_coordDomain_iff _ _).1 x.2).1

private theorem eh_curv_10_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 1 0).1 x = (2 * B / ehR B hB x ^ 6) •
      ((ehCF B hB 0).wedge (ehCF B hB 1) - (ehCF B hB 2).wedge (ehCF B hB 3)).1 x := by
  apply ContinuousAlternatingMap.ext; intro v
  simp only [ehCurvatureForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (· * _) (eh_curv_coeff_off_alg (eh_rad_ne hB x)
    (ehProfile_mul_deriv hB (eh_rad_lt hB x)))

/-- Explicit curvature 2-form `Ω¹₀ = (2 B / r⁶) • (e⁰ ∧ e¹ - e² ∧ e³)` for Eguchi--Hanson. -/
theorem eguchiHanson_curvatureForm_one_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 1 0).1 x =
      (2 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6) •
        ((ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 0).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1) -
          (ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 2).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 3)).1 x := eh_curv_10_aux hB x

private theorem eh_curv_20_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 2 0).1 x = (2 * B / ehR B hB x ^ 6) •
      ((ehCF B hB 0).wedge (ehCF B hB 2) - (ehCF B hB 3).wedge (ehCF B hB 1)).1 x := by
  apply ContinuousAlternatingMap.ext; intro v
  simp only [ehCurvatureForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (· * _) (eh_curv_coeff_off_alg (eh_rad_ne hB x)
    (ehProfile_mul_deriv hB (eh_rad_lt hB x)))

/-- Explicit curvature 2-form `Ω²₀ = (2 B / r⁶) • (e⁰ ∧ e² - e³ ∧ e¹)` for Eguchi--Hanson. -/
theorem eguchiHanson_curvatureForm_two_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 2 0).1 x =
      (2 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6) •
        ((ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 0).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 2) -
          (ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 3).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1)).1 x := eh_curv_20_aux hB x

private theorem eh_curv_30_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 3 0).1 x = (-4 * B / ehR B hB x ^ 6) •
      ((ehCF B hB 0).wedge (ehCF B hB 3) - (ehCF B hB 1).wedge (ehCF B hB 2)).1 x := by
  apply ContinuousAlternatingMap.ext; intro v
  simp only [ehCurvatureForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  exact eh_30_alg B _ _ _ _ _ (eh_curv_coeff_30a_alg (eh_rad_ne hB x)
    (ehProfile_second_deriv_identity hB (eh_rad_lt hB x))
    (ehProfile_mul_deriv hB (eh_rad_lt hB x)))
    (eh_curv_coeff_30b_alg (eh_rad_ne hB x) (ehProfile_mul_deriv hB (eh_rad_lt hB x)))

/-- Explicit curvature 2-form `Ω³₀ = (-4 B / r⁶) • (e⁰ ∧ e³ - e¹ ∧ e²)` for Eguchi--Hanson. -/
theorem eguchiHanson_curvatureForm_three_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 3 0).1 x =
      (-4 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6) •
        ((ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 0).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 3) -
          (ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) 1).wedge (ehCoframeForm (ehThreshold_nonneg B)
            (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 2)).1 x := eh_curv_30_aux hB x

/-- **Anti-self-duality of the Eguchi--Hanson curvature 2-forms:** `Ω¹₀ = Ω²₃`, `Ω²₀ = Ω³₁`,
and `Ω³₀ = Ω¹₂`, with `Ω³₀ = (-4 B / r⁶) • (e⁰ ∧ e³ - e¹ ∧ e²)`. -/
theorem eguchiHanson_curvatureForm_antiSelfDual {B : ℝ} (hB : 0 < B) :
    ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 1 0 = ehCurvatureForm (ehThreshold_nonneg B)
        (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 2 3 ∧
    ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 2 0 = ehCurvatureForm (ehThreshold_nonneg B)
        (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 3 1 ∧
    ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 3 0 = ehCurvatureForm (ehThreshold_nonneg B)
        (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1 2 ∧
    ∀ x : TauCeti.WithMetric (eguchiHansonMetric hB),
      (ehCurvatureForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ h ↦ ehProfile_pos hB h) 3 0).1 x =
        (-4 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6) •
          ((ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
              (fun _ h ↦ ehProfile_pos hB h) 0).wedge (ehCoframeForm (ehThreshold_nonneg B)
              (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 3) -
            (ehCoframeForm (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
              (fun _ h ↦ ehProfile_pos hB h) 1).wedge (ehCoframeForm (ehThreshold_nonneg B)
              (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 2)).1 x := by
  refine ⟨rfl, rfl, ?_, eguchiHanson_curvatureForm_three_zero hB⟩
  apply TauCeti.SmoothBundleForm.ext; intro x v
  simp only [ehCurvatureForm_apply]
  exact eh_asd_alg B _ _ _ _ _ _ _
    (eh_curv_coeff_30a_alg (eh_rad_ne hB x) (ehProfile_second_deriv_identity hB (eh_rad_lt hB x))
      (ehProfile_mul_deriv hB (eh_rad_lt hB x)))
    (eh_curv_coeff_30b_alg (eh_rad_ne hB x) (ehProfile_mul_deriv hB (eh_rad_lt hB x)))
    (eh_curv_coeff_30b_alg (eh_rad_ne hB x) (ehProfile_mul_deriv hB (eh_rad_lt hB x)))
    (eh_curv_coeff_12b_alg (eh_rad_ne hB x) (ehProfile_sq hB (eh_rad_lt hB x)))

private theorem riemann_eh_0101_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (EHM B hB)).riemannCurvatureTensor
        x (ehF B hB 0 x) (ehF B hB 1 x) (ehF B hB 0 x) (ehF B hB 1 x) = 2 * B / ehR B hB x ^ 6 := by
  rw [riemannCurvatureTensor_ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ h ↦ ehProfile_pos hB h) 0 1 0 1 x, ehCurvatureForm_ehFrame]
  simp only [ehProfile_mul_deriv hB (eh_rad_lt hB x)]; norm_num; field_simp [eh_rad_ne hB x]

/-- Explicit nonzero Riemann curvature component `Rm(E₀, E₁, E₀, E₁) = 2 B / r⁶` for
Eguchi--Hanson. -/
theorem riemannCurvatureTensor_eguchiHanson_zero_one_zero_one {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (eguchiHansonMetric hB))).riemannCurvatureTensor x
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 0 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 0 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 1 x) =
      2 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6 := riemann_eh_0101_aux hB x

private theorem riemann_eh_0110_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (EHM B hB)).riemannCurvatureTensor
        x (ehF B hB 0 x) (ehF B hB 1 x) (ehF B hB 1 x) (ehF B hB 0 x) =
      -(2 * B / ehR B hB x ^ 6) := by
  rw [riemannCurvatureTensor_ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ h ↦ ehProfile_pos hB h) 0 1 1 0 x, ehCurvatureForm_ehFrame]
  simp only [ehProfile_mul_deriv hB (eh_rad_lt hB x)]; norm_num; field_simp [eh_rad_ne hB x]

/-- Explicit sectional curvature numerator `Rm(E₀, E₁, E₁, E₀) = -2 B / r⁶` for
Eguchi--Hanson. -/
theorem riemannCurvatureTensor_eguchiHanson_zero_one_one_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (eguchiHansonMetric hB))).riemannCurvatureTensor x
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 0 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ h ↦ ehProfile_pos hB h) 1 x)
      (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) 0 x) =
      -(2 * B / (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ h ↦ ehProfile_pos hB h) x 0) ^ 6) := riemann_eh_0110_aux hB x

private theorem eh_curv_ne_zero_aux {B : ℝ} (hB : 0 < B) (x : EHM B hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (EHM B hB)).curvatureTensor x ≠
      0 := by
  intro hzero
  have hval := riemann_eh_0101_aux hB x
  rw [CovariantDerivative.riemannCurvatureTensor_apply, hzero,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_left] at hval
  have hr_pos := coordDomain_r_pos (ehThreshold_nonneg B)
    (ehCoord_mem_coordDomain (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ h ↦ ehProfile_pos hB h) x)
  have hpos : 0 < 2 * B / ehR B hB x ^ 6 := by positivity
  linarith

/-- **Non-flatness of the Eguchi--Hanson metric:** at every point, the curvature tensor is
nonzero. -/
theorem eguchiHanson_curvatureTensor_ne_zero {B : ℝ} (hB : 0 < B)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (eguchiHansonMetric hB))).curvatureTensor x ≠ 0 :=
  eh_curv_ne_zero_aux hB x

end EguchiHansonCurvature

/-! ### 5. LeBrun--Zhang Metric: Scalar-Flatness and Non-Ricci-Flatness -/

section LeBrunZhangCurvature

/-- `TauCeti.WithMetric (lebrunZhangMetric hd hB)` is Hausdorff. -/
instance instT2SpaceWithMetricLeBrunZhang {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    T2Space (TauCeti.WithMetric (lebrunZhangMetric hd hB)) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

private abbrev LZM (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) := TauCeti.WithMetric (ehMetric
  (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile (one_lt_two.trans hd) hB)
  (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h))

private abbrev lzF (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (a : Fin 4) (x : LZM d B hd hB) :=
  ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
    (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) a x

private abbrev lzR (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (x : LZM d B hd hB) :=
  ehCoord (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
    (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) x 0

/-- Radial product identity `f(r) f'(r) = (2 A r² + 2 B) / r⁵` for `lebrunZhangProfile d B`. -/
theorem lebrunZhangProfile_mul_deriv {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r =
      (2 * lebrunZhangParamA d B * r ^ 2 + 2 * B) / r ^ 5 := by
  have hf_ne : lebrunZhangProfile d B r ≠ 0 := (lebrunZhangProfile_pos hd hB hr).ne'
  rw [deriv_lebrunZhangProfile hd hB hr]; field_simp [hf_ne]

/-- Exact second derivative `HasDerivAt` of `deriv (lebrunZhangProfile d B)` on
`(lebrunZhangThreshold d B, ∞)`. -/
theorem hasDerivAt_deriv_lebrunZhangProfile {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    HasDerivAt (deriv (lebrunZhangProfile d B))
      ((-6 * lebrunZhangParamA d B * r ^ 6 +
          (8 * lebrunZhangParamA d B ^ 2 - 10 * B) * r ^ 4 +
          18 * lebrunZhangParamA d B * B * r ^ 2 + 6 * B ^ 2) /
        (r ^ 10 * lebrunZhangProfile d B r ^ 3)) r := by
  set A := lebrunZhangParamA d B
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd hB).trans hr
  have hf_pos : 0 < lebrunZhangProfile d B r := lebrunZhangProfile_pos hd hB hr
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * A * t ^ 2 + 2 * B) (2 * A * (2 * r)) r :=
    (((hasDerivAt_const r (2 * A)).mul (by simpa using hasDerivAt_pow 2 r)).add_const
      (2 * B)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 5 * lebrunZhangProfile d B t)
      (5 * r ^ 4 * lebrunZhangProfile d B r +
        r ^ 5 * ((2 * A * r ^ 2 + 2 * B) / (r ^ 5 * lebrunZhangProfile d B r))) r :=
    (by simpa using hasDerivAt_pow 5 r :
      HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * r ^ 4) r).mul (hasDerivAt_lebrunZhangProfile hd hB hr)
  have hdiv := hnum.fun_div hden (mul_ne_zero (pow_ne_zero 5 hr_pos.ne') hf_pos.ne')
  have heq : deriv (lebrunZhangProfile d B) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (2 * A * t ^ 2 + 2 * B) / (t ^ 5 * lebrunZhangProfile d B t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht; exact deriv_lebrunZhangProfile hd hB ht
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hr_pos.ne', hf_pos.ne']; rw [lebrunZhangProfile_sq hd hB hr]
  field_simp [hr_pos.ne']; ring

/-- Second derivative of `lebrunZhangProfile d B` on `(lebrunZhangThreshold d B, ∞)`. -/
theorem deriv_deriv_lebrunZhangProfile {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    deriv (deriv (lebrunZhangProfile d B)) r =
      (-6 * lebrunZhangParamA d B * r ^ 6 +
          (8 * lebrunZhangParamA d B ^ 2 - 10 * B) * r ^ 4 +
          18 * lebrunZhangParamA d B * B * r ^ 2 + 6 * B ^ 2) /
        (r ^ 10 * lebrunZhangProfile d B r ^ 3) :=
  (hasDerivAt_deriv_lebrunZhangProfile hd hB hr).deriv

/-- Radial curvature identity `f f'' + (f')² = -6 A / r⁴ - 10 B / r⁶` for
`lebrunZhangProfile d B`. -/
theorem lebrunZhangProfile_second_deriv_identity {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    lebrunZhangProfile d B r * deriv (deriv (lebrunZhangProfile d B)) r +
        deriv (lebrunZhangProfile d B) r ^ 2 =
      -6 * lebrunZhangParamA d B / r ^ 4 - 10 * B / r ^ 6 := by
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd hB).trans hr
  have hf_pos : 0 < lebrunZhangProfile d B r := lebrunZhangProfile_pos hd hB hr
  rw [deriv_deriv_lebrunZhangProfile hd hB hr, deriv_lebrunZhangProfile hd hB hr]
  field_simp [hr_pos.ne', hf_pos.ne']; rw [lebrunZhangProfile_sq hd hB hr]
  field_simp [hr_pos.ne']; ring

/-- Exact longitudinal Ricci coefficient for LeBrun--Zhang:
`ehRicciLong (lebrunZhangProfile d B) r = -4 A / r⁴`. -/
theorem lebrunZhang_ricciLong_eq {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    ehRicciLong (lebrunZhangProfile d B) r = -4 * lebrunZhangParamA d B / r ^ 4 := by
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd hB).trans hr
  rw [ehRicciLong_def, lebrunZhangProfile_second_deriv_identity hd hB hr,
    show 5 * lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r / r =
      5 * (lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r) / r by ring,
    lebrunZhangProfile_mul_deriv hd hB hr]
  field_simp [hr_pos.ne']; ring

/-- Exact lateral Ricci coefficient for LeBrun--Zhang:
`ehRicciLat (lebrunZhangProfile d B) r = 4 A / r⁴`. -/
theorem lebrunZhang_ricciLat_eq {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    ehRicciLat (lebrunZhangProfile d B) r = 4 * lebrunZhangParamA d B / r ^ 4 := by
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd hB).trans hr
  rw [ehRicciLat_def, show 2 * lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r / r =
    2 * (lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r) / r by ring,
    lebrunZhangProfile_mul_deriv hd hB hr, lebrunZhangProfile_sq hd hB hr]
  field_simp [hr_pos.ne']; ring

/-- The scalar curvature function `ehScalarCurv (lebrunZhangProfile d B) r` vanishes for
`r > lebrunZhangThreshold d B`. -/
theorem lebrunZhang_scalarCurv_eq_zero {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) : ehScalarCurv (lebrunZhangProfile d B) r = 0 := by
  rw [ehScalarCurv_def, lebrunZhang_ricciLong_eq hd hB hr, lebrunZhang_ricciLat_eq hd hB hr]; ring

private theorem lz_rad_lt {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (x : LZM d B hd hB) :
    lebrunZhangThreshold d B < lzR d B hd hB x :=
  ((mem_coordDomain_iff _ _).1 (ehCoord_mem_coordDomain (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (one_lt_two.trans hd) hB)
    (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) x)).1

private theorem lz_scal_aux {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (x : LZM d B hd hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
      (LZM d B hd hB)).scalarCurvature x = 0 := by
  rw [scalarCurvature_leviCivitaConnection_ehMetric (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (one_lt_two.trans hd) hB)
    (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) x]
  exact lebrunZhang_scalarCurv_eq_zero (one_lt_two.trans hd) hB (lz_rad_lt hd hB x)

/-- The scalar curvature of the Levi-Civita connection of `lebrunZhangMetric hd hB` vanishes
identically. -/
theorem lebrunZhang_leviCivitaConnection_scalarCurvature_eq_zero {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (lebrunZhangMetric hd hB))).scalarCurvature x = 0 :=
  lz_scal_aux hd hB x

/-- **Scalar-flatness of the LeBrun--Zhang metrics:** for `d > 2` and `B > 0`,
`(lebrunZhangMetric hd hB).scalarCurvature x = 0` at every point `x`. -/
theorem lebrunZhang_scalarCurvature_eq_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : coordDomain (lebrunZhangThreshold d B)) :
    (lebrunZhangMetric hd hB).scalarCurvature x = 0 := by
  rw [lebrunZhangMetric_def, scalarCurvature_ehMetric]
  exact lebrunZhang_scalarCurv_eq_zero (one_lt_two.trans hd) hB ((mem_coordDomain_iff _ _).1 x.2).1

private theorem lz_ricci_00_aux {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (x : LZM d B hd hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (LZM d B hd hB)).ricciTensor x
        (lzF d B hd hB 0 x) (lzF d B hd hB 0 x) =
      -4 * lebrunZhangParamA d B / lzR d B hd hB x ^ 4 := by
  rw [ricciTensor_ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
      (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h)
      0 0 x]
  exact lebrunZhang_ricciLong_eq (one_lt_two.trans hd) hB (lz_rad_lt hd hB x)

/-- Explicit longitudinal Ricci curvature `Ric(E₀, E₀) = -4 A / r⁴` for LeBrun--Zhang. -/
theorem lebrunZhang_ricciTensor_zero_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (lebrunZhangMetric hd hB))).ricciTensor x
      (ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
        (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h)
        0 x)
      (ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
        (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h)
        0 x) =
      -4 * lebrunZhangParamA d B / (ehCoord (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (one_lt_two.trans hd) hB)
        (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) x 0) ^ 4 :=
  lz_ricci_00_aux hd hB x

private theorem lz_ricci_pos_aux {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (x : LZM d B hd hB) :
    0 < (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (LZM d B hd hB)).ricciTensor x
        (lzF d B hd hB 0 x) (lzF d B hd hB 0 x) := by
  rw [lz_ricci_00_aux hd hB x]
  have hr_pos := coordDomain_r_pos (lebrunZhangThreshold_nonneg d B)
    (ehCoord_mem_coordDomain (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (one_lt_two.trans hd) hB)
      (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h) x)
  have hA : 0 < -4 * lebrunZhangParamA d B := by linarith [lebrunZhangParamA_neg hd hB]
  exact div_pos hA (pow_pos hr_pos 4)

/-- Strict positivity of `Ric(E₀, E₀)` for the LeBrun--Zhang metrics (`d > 2`, `B > 0`). -/
theorem lebrunZhang_ricciTensor_zero_zero_pos {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    0 < (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (lebrunZhangMetric hd hB))).ricciTensor x
      (ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
        (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h)
        0 x)
      (ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile
        (one_lt_two.trans hd) hB) (fun _ h ↦ lebrunZhangProfile_pos (one_lt_two.trans hd) hB h)
        0 x) := lz_ricci_pos_aux hd hB x

private theorem lz_ricci_ne_zero_aux {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : LZM d B hd hB) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ) (LZM d B hd hB)).ricciTensor x ≠
      0 := by
  intro hzero
  have hpos := lz_ricci_pos_aux hd hB x
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- **Non-Ricci-flatness of the LeBrun--Zhang metrics:** for `d > 2` and `B > 0`, the Ricci
tensor is nonzero at every point. -/
theorem lebrunZhang_ricciTensor_ne_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (lebrunZhangMetric hd hB))).ricciTensor x ≠ 0 :=
  lz_ricci_ne_zero_aux hd hB x

end LeBrunZhangCurvature

end

end Papers.arxiv_2305_18344
