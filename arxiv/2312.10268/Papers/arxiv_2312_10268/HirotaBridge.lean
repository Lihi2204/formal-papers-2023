/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.HilbertTransform

/-!
# Benjamin–Ono PDE and Hirota Bilinear Transformation Bridge

This module formalizes the Benjamin–Ono partial differential equation (Eq. (1)) and the Hirota
bilinear transformation (Eqs. (9)–(10)) from Jinbing Chen and Dmitry E. Pelinovsky,
*Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic background*
(`arXiv:2312.10268v1`), together with the analytic bridge theorem turning zero-free half-plane
Hirota bilinear pairs `(f, f')` into classical solutions of the Benjamin–Ono equation.

## Main declarations

- `Papers.arxiv_2312_10268.IsBOSolution` and `Papers.arxiv_2312_10268.IsComplexBOSolution`:
  classical solutions of $u_t + 2 u u_x + H(u_{xx}) = 0$ on $\mathbb{R} \times \mathbb{R}$ with
  proved convergence of $H(u_{xx}(\cdot, t))$.
- `Papers.arxiv_2312_10268.hirotaWaveC` and `Papers.arxiv_2312_10268.hirotaWave`: the Hirota
  logarithmic-derivative ansatz $u(x, t) = i \partial_x \log(f'(x, t) / f(x, t)) =
  i(f'_x / f' - f_x / f)$ (Eq. (9)).
- `Papers.arxiv_2312_10268.hirotaWaveC_eq_of_conj_factor`: general conjugation-symmetry reality
  theorem covering Eq. (11), Eq. (13a), Eq. (25), and Eq. (27).
- `Papers.arxiv_2312_10268.IsHirotaBilinear`: the Hirota bilinear equation
  $i(f'_t f - f' f_t) = f'_{xx} f - 2 f'_x f_x + f' f_{xx}$ (Eq. (10)).
- `Papers.arxiv_2312_10268.isBOSolution_of_hirotaBilinear`: analytic bridge theorem producing
  classical real Benjamin–Ono solutions from zero-free half-plane Hirota bilinear pairs.

## Source correspondence

- `BObreathersRev.tex`, lines 107–111 (Eq. (1)), lines 239–249
  (Eqs. (9)–(10)).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology MeasureTheory Complex
open scoped ComplexConjugate

/-- A function `u : ℝ → ℝ → ℝ` (written `u x t`) is a classical solution of the Benjamin–Ono
equation `u_t + 2 u u_x + H(u_{xx}) = 0` (Eq. (1)) on `ℝ × ℝ` if `u` is differentiable in time and
twice differentiable in space everywhere on `ℝ × ℝ`, the symmetric Cauchy principal-value Hilbert
transform `H(u_{xx}(\cdot, t))` converges at every `(x, t) ∈ ℝ × ℝ` to `Huxx t x`, and
`u_t(x, t) + 2 u(x, t) u_x(x, t) + Huxx t x = 0`. -/
def IsBOSolution (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ u x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
  ∃ Huxx : ℝ → ℝ → ℝ,
    (∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) (Huxx t)) ∧
    ∀ x t : ℝ,
      deriv (fun τ ↦ u x τ) t + 2 * u x t * deriv (fun y ↦ u y t) x + Huxx t x = 0

theorem isBOSolution_def (u : ℝ → ℝ → ℝ) :
    IsBOSolution u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ u x τ) t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
      ∃ Huxx : ℝ → ℝ → ℝ,
        (∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) (Huxx t)) ∧
        ∀ x t : ℝ,
          deriv (fun τ ↦ u x τ) t + 2 * u x t * deriv (fun y ↦ u y t) x + Huxx t x = 0 :=
  Iff.rfl

/-- Every `IsBOSolution u` satisfies `u_t + 2 u u_x + hilbertPV (u_{xx}) = 0` pointwise on
`ℝ × ℝ`. -/
theorem IsBOSolution.pde_eq {u : ℝ → ℝ → ℝ} (hu : IsBOSolution u) (x t : ℝ) :
    deriv (fun τ ↦ u x τ) t + 2 * u x t * deriv (fun y ↦ u y t) x +
      hilbertPV (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x = 0 := by
  rcases hu with ⟨_, _, _, Huxx, hPV, hEq⟩
  rw [(hPV t).hilbertPV_eq x]
  exact hEq x t

/-- Complex-valued formulation of the Benjamin–Ono equation `u_t + 2 u u_x + H(u_{xx}) = 0`
(Eq. (1)) on `ℝ × ℝ`. -/
def IsComplexBOSolution (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ u x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
  ∃ Huxx : ℝ → ℝ → ℂ,
    (∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) (Huxx t)) ∧
    ∀ x t : ℝ,
      deriv (fun τ ↦ u x τ) t + 2 * u x t * deriv (fun y ↦ u y t) x + Huxx t x = 0

/-- Taking the real part of a real-valued `IsComplexBOSolution` yields a real `IsBOSolution`. -/
theorem IsComplexBOSolution.re_isBOSolution {u : ℝ → ℝ → ℂ}
    (hu : IsComplexBOSolution u) (hReal : ∀ x t : ℝ, (u x t).im = 0) :
    IsBOSolution (fun x t ↦ (u x t).re) := by
  rcases hu with ⟨hdt, hdx, hdxx, Huxx, hPV, hEq⟩
  have hu_eq : ∀ x t : ℝ, ((u x t).re : ℂ) = u x t := fun x t ↦
    Complex.ext rfl (hReal x t).symm
  have hderiv_re : ∀ (g : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ g x →
      HasDerivAt (fun y ↦ (g y).re) (deriv g x).re x := by
    intro g x hg
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt
  have hderiv_ux : ∀ x t : ℝ,
      deriv (fun y ↦ (u y t).re) x = (deriv (fun y ↦ u y t) x).re :=
    fun x t ↦ (hderiv_re (fun y ↦ u y t) x (hdx x t)).deriv
  have hderiv_ut : ∀ x t : ℝ,
      deriv (fun τ ↦ (u x τ).re) t = (deriv (fun τ ↦ u x τ) t).re :=
    fun x t ↦ (hderiv_re (fun τ ↦ u x τ) t (hdt x t)).deriv
  have hderiv_uxx : ∀ x t : ℝ,
      deriv (deriv (fun y ↦ (u y t).re)) x = (deriv (deriv (fun y ↦ u y t)) x).re := by
    intro x t
    have hfun : deriv (fun y ↦ (u y t).re) = fun y ↦ (deriv (fun z ↦ u z t) y).re :=
      funext fun y ↦ hderiv_ux y t
    rw [hfun]
    exact (hderiv_re (deriv (fun z ↦ u z t)) x (hdxx x t)).deriv
  have hux_im : ∀ x t : ℝ, (deriv (fun y ↦ u y t) x).im = 0 := by
    intro x t
    have hfun : (fun y ↦ u y t) = fun y ↦ ((u y t).re : ℂ) :=
      funext fun y ↦ (hu_eq y t).symm
    have hd : HasDerivAt (fun y ↦ ((u y t).re : ℂ))
        ((deriv (fun y ↦ u y t) x).re : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hderiv_re (fun y ↦ u y t) x (hdx x t))
    have hd_eq := hd.deriv
    rw [← hfun] at hd_eq
    rw [hd_eq, ofReal_im]
  have huxx_im : ∀ x t : ℝ, (deriv (deriv (fun y ↦ u y t)) x).im = 0 := by
    intro x t
    have hfun : deriv (fun y ↦ u y t) =
        fun y ↦ ((deriv (fun z ↦ u z t) y).re : ℂ) :=
      funext fun y ↦ Complex.ext rfl (by simp [hux_im y t])
    have hd : HasDerivAt (fun y ↦ ((deriv (fun z ↦ u z t) y).re : ℂ))
        ((deriv (deriv (fun z ↦ u z t)) x).re : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hderiv_re (deriv (fun z ↦ u z t)) x (hdxx x t))
    have hd_eq := hd.deriv
    rw [← hfun] at hd_eq
    rw [hd_eq, ofReal_im]
  refine ⟨?_, ?_, ?_, fun t x ↦ (Huxx t x).re, ?_, ?_⟩
  · exact fun x t ↦ (hderiv_re (fun τ ↦ u x τ) t (hdt x t)).differentiableAt
  · exact fun x t ↦ (hderiv_re (fun y ↦ u y t) x (hdx x t)).differentiableAt
  · intro x t
    have hfun : deriv (fun y ↦ (u y t).re) = fun y ↦ (deriv (fun z ↦ u z t) y).re :=
      funext fun y ↦ hderiv_ux y t
    rw [hfun]
    exact (hderiv_re (deriv (fun z ↦ u z t)) x (hdxx x t)).differentiableAt
  · intro t
    have hfun : (fun y ↦ deriv (deriv (fun z ↦ (u z t).re)) y) =
        fun y ↦ (deriv (deriv (fun z ↦ u z t)) y).re :=
      funext fun y ↦ hderiv_uxx y t
    rw [hfun]
    exact (hPV t).re_of_im_eq_zero (fun y ↦ huxx_im y t)
  · intro x t
    rw [hderiv_ut x t, hderiv_ux x t]
    have hEq_re := congrArg Complex.re (hEq x t)
    simp only [add_re, mul_re, hReal x t, hux_im x t, mul_zero, sub_zero, zero_re] at hEq_re
    have h2 : ((2 : ℂ).re) = (2 : ℝ) := rfl
    rw [h2] at hEq_re
    exact hEq_re

/-- The complex Hirota logarithmic-derivative transformation
`u(x, t) = i ∂_x log(f'(x, t) / f(x, t)) = i (f'_x(x, t) / f'(x, t) - f_x(x, t) / f(x, t))`. -/
@[expose] noncomputable def hirotaWaveC (f f' : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * (deriv (fun y ↦ f' y t) x / f' x t - deriv (fun y ↦ f y t) x / f x t)

theorem hirotaWaveC_def (f f' : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaWaveC f f' x t =
      I * (deriv (fun y ↦ f' y t) x / f' x t - deriv (fun y ↦ f y t) x / f x t) :=
  rfl

/-- The real Hirota logarithmic-derivative wave profile `u(x, t) = Re(hirotaWaveC f f' x t)`. -/
@[expose] noncomputable def hirotaWave (f f' : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  (hirotaWaveC f f' x t).re

theorem hirotaWave_def (f f' : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaWave f f' x t = (hirotaWaveC f f' x t).re :=
  rfl

/-- At any `(x, t)` where `f'(x, t) / f(x, t) ∈ Complex.slitPlane`, the literal logarithmic
derivative `i ∂_x (Complex.log (f'(x, t) / f(x, t)))` coincides with `hirotaWaveC f f' x t`. -/
theorem hirotaWaveC_eq_deriv_clog {f f' : ℝ → ℝ → ℂ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hf' : DifferentiableAt ℝ (fun y ↦ f' y t) x)
    (hf0 : f x t ≠ 0) (hf'0 : f' x t ≠ 0)
    (hslit : f' x t / f x t ∈ Complex.slitPlane) :
    I * deriv (fun y ↦ Complex.log (f' y t / f y t)) x = hirotaWaveC f f' x t := by
  rw [hirotaWaveC_def]
  congr 1
  have hdiv : HasDerivAt (fun y ↦ f' y t / f y t)
      ((deriv (fun y ↦ f' y t) x * f x t - f' x t * deriv (fun y ↦ f y t) x) /
        (f x t) ^ 2) x :=
    hf'.hasDerivAt.div hf.hasDerivAt hf0
  have hquot := hdiv.clog_real hslit
  rw [hquot.deriv]
  field_simp

/-- General conjugation-symmetry lemma:
if `f'(x, t) = c(t) * exp(i k x) * conj(f(x, t))` with `c(t) ≠ 0`, `f(x, t) ≠ 0`, and `k : ℝ`,
then `hirotaWaveC f f' x t` is purely real and equals
`-k + 2 * Im(f_x(x, t) / f(x, t))`. -/
theorem hirotaWaveC_eq_of_conj_factor {f f' : ℝ → ℝ → ℂ} {c : ℝ → ℂ} {k : ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hf0 : f x t ≠ 0) (hc0 : c t ≠ 0)
    (hrel : ∀ y : ℝ, f' y t = c t * Complex.exp (I * (k : ℂ) * (y : ℂ)) * conj (f y t)) :
    hirotaWaveC f f' x t = (-(k : ℝ) + 2 * (deriv (fun y ↦ f y t) x / f x t).im : ℝ) := by
  rw [hirotaWaveC_def]
  have hexp_ne : Complex.exp (I * (k : ℂ) * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hconj_ne : conj (f x t) ≠ 0 := star_ne_zero.mpr hf0
  have h_exp_deriv : HasDerivAt (fun y : ℝ ↦ Complex.exp (I * (k : ℂ) * (y : ℂ)))
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ I * (k : ℂ) * (y : ℂ)) (I * (k : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_id x)).const_mul (I * (k : ℂ))
    simpa [mul_comm] using h1.cexp
  have h_conj_deriv : HasDerivAt (fun y : ℝ ↦ conj (f y t))
      (conj (deriv (fun y ↦ f y t) x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  have hf'_deriv : HasDerivAt (fun y ↦ f' y t)
      (c t * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (f x t) +
        Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (deriv (fun y ↦ f y t) x))) x := by
    rw [funext hrel]
    have hprod := h_exp_deriv.mul h_conj_deriv
    simpa [mul_assoc, mul_add] using hprod.const_mul (c t)
  rw [hf'_deriv.deriv, hrel x]
  have hquot : c t * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (f x t) +
        Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (deriv (fun y ↦ f y t) x)) /
      (c t * Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (f x t)) =
      I * (k : ℂ) + conj (deriv (fun y ↦ f y t) x / f x t) := by
    rw [map_div₀]
    field_simp [hc0, hexp_ne, hconj_ne]
  rw [hquot]
  let w : ℂ := deriv (fun y ↦ f y t) x / f x t
  change I * (I * (k : ℂ) + conj w - w) = (-(k : ℝ) + 2 * w.im : ℝ)
  apply Complex.ext
  · simp [mul_re, mul_im]
    ring
  · simp [mul_re, mul_im]

theorem hirotaWaveC_im_eq_zero_of_conj_factor {f f' : ℝ → ℝ → ℂ} {c : ℝ → ℂ} {k : ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hf0 : f x t ≠ 0) (hc0 : c t ≠ 0)
    (hrel : ∀ y : ℝ, f' y t = c t * Complex.exp (I * (k : ℂ) * (y : ℂ)) * conj (f y t)) :
    (hirotaWaveC f f' x t).im = 0 := by
  rw [hirotaWaveC_eq_of_conj_factor hf hf0 hc0 hrel, ofReal_im]

theorem hirotaWave_eq_of_conj_factor {f f' : ℝ → ℝ → ℂ} {c : ℝ → ℂ} {k : ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hf0 : f x t ≠ 0) (hc0 : c t ≠ 0)
    (hrel : ∀ y : ℝ, f' y t = c t * Complex.exp (I * (k : ℂ) * (y : ℂ)) * conj (f y t)) :
    hirotaWave f f' x t = -k + 2 * (deriv (fun y ↦ f y t) x / f x t).im := by
  rw [hirotaWave_def, hirotaWaveC_eq_of_conj_factor hf hf0 hc0 hrel, ofReal_re]

/-- The Hirota bilinear equation for the Benjamin–Ono equation:
`i (f'_t f - f' f_t) = f'_{xx} f - 2 f'_x f_x + f' f_{xx}` on `ℝ × ℝ`. -/
def IsHirotaBilinear (f f' : ℝ → ℝ → ℂ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f' x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f' y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f y t)) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f' y t)) x) ∧
  ∀ x t : ℝ,
    I * (deriv (fun τ ↦ f' x τ) t * f x t - f' x t * deriv (fun τ ↦ f x τ) t) =
      deriv (deriv (fun y ↦ f' y t)) x * f x t -
        2 * deriv (fun y ↦ f' y t) x * deriv (fun y ↦ f y t) x +
        f' x t * deriv (deriv (fun y ↦ f y t)) x

theorem isHirotaBilinear_def (f f' : ℝ → ℝ → ℂ) :
    IsHirotaBilinear f f' ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f x τ) t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f' x τ) t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f' y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f y t)) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f' y t)) x) ∧
      ∀ x t : ℝ,
        I * (deriv (fun τ ↦ f' x τ) t * f x t - f' x t * deriv (fun τ ↦ f x τ) t) =
          deriv (deriv (fun y ↦ f' y t)) x * f x t -
            2 * deriv (fun y ↦ f' y t) x * deriv (fun y ↦ f y t) x +
            f' x t * deriv (deriv (fun y ↦ f y t)) x :=
  Iff.rfl

/-- Logarithmic-derivative quotient form of the Hirota bilinear equation:
dividing `i (f'_t f - f' f_t) = f'_{xx} f - 2 f'_x f_x + f' f_{xx}` by `f' f` yields
`i (f'_t / f' - f_t / f) = ∂_x(f'_x / f') + ∂_x(f_x / f) - (hirotaWaveC f f')^2`. -/
theorem IsHirotaBilinear.log_quotient_eq {f f' : ℝ → ℝ → ℂ}
    (hB : IsHirotaBilinear f f')
    (hf0 : ∀ x t : ℝ, f x t ≠ 0) (hf'0 : ∀ x t : ℝ, f' x t ≠ 0) (x t : ℝ) :
    I * (deriv (fun τ ↦ f' x τ) t / f' x t - deriv (fun τ ↦ f x τ) t / f x t) =
      deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x +
        deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x -
        (hirotaWaveC f f' x t) ^ 2 := by
  rcases hB with ⟨_, _, hfx, hf'x, hfxx, hf'xx, hBil⟩
  have h1 : deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x =
      (deriv (deriv (fun z ↦ f' z t)) x * f' x t -
        deriv (fun z ↦ f' z t) x * deriv (fun z ↦ f' z t) x) / (f' x t) ^ 2 :=
    ((hf'xx x t).hasDerivAt.div (hf'x x t).hasDerivAt (hf'0 x t)).deriv
  have h2 : deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x =
      (deriv (deriv (fun z ↦ f z t)) x * f x t -
        deriv (fun z ↦ f z t) x * deriv (fun z ↦ f z t) x) / (f x t) ^ 2 :=
    ((hfxx x t).hasDerivAt.div (hfx x t).hasDerivAt (hf0 x t)).deriv
  rw [h1, h2, hirotaWaveC_def]
  have hfx0 := hf0 x t
  have hf'x0 := hf'0 x t
  have hBil_xt := hBil x t
  rw [mul_pow, I_sq]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hf'x0) (pow_ne_zero 2 hfx0))
  calc I * (deriv (fun τ ↦ f' x τ) t / f' x t - deriv (fun τ ↦ f x τ) t / f x t) *
        ((f' x t) ^ 2 * (f x t) ^ 2)
      = I * (deriv (fun τ ↦ f' x τ) t * f x t - f' x t * deriv (fun τ ↦ f x τ) t) *
          (f' x t * f x t) := by
        field_simp [hf'x0, hfx0]
    _ = (deriv (deriv (fun y ↦ f' y t)) x * f x t -
          2 * deriv (fun y ↦ f' y t) x * deriv (fun y ↦ f y t) x +
          f' x t * deriv (deriv (fun y ↦ f y t)) x) * (f' x t * f x t) := by
        rw [hBil_xt]
    _ = ((deriv (deriv (fun z ↦ f' z t)) x * f' x t -
            deriv (fun z ↦ f' z t) x * deriv (fun z ↦ f' z t) x) / (f' x t) ^ 2 +
          (deriv (deriv (fun z ↦ f z t)) x * f x t -
            deriv (fun z ↦ f z t) x * deriv (fun z ↦ f z t) x) / (f x t) ^ 2 -
          (-1) * (deriv (fun y ↦ f' y t) x / f' x t -
            deriv (fun y ↦ f y t) x / f x t) ^ 2) *
          ((f' x t) ^ 2 * (f x t) ^ 2) := by
        field_simp [hf'x0, hfx0]
        ring

/-- Converse to `IsHirotaBilinear.log_quotient_eq`: if `(f, f')` is zero-free and has the required
first and second derivatives, and satisfies the logarithmic quotient identity on `ℝ × ℝ`, then
`IsHirotaBilinear f f'` holds. -/
theorem isHirotaBilinear_of_log_quotient_eq {f f' : ℝ → ℝ → ℂ}
    (hf_dt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f x τ) t)
    (hf'_dt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ f' x τ) t)
    (hf_dx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hf'_dx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ f' y t) x)
    (hf_dxx : ∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f y t)) x)
    (hf'_dxx : ∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ f' y t)) x)
    (hf0 : ∀ x t : ℝ, f x t ≠ 0) (hf'0 : ∀ x t : ℝ, f' x t ≠ 0)
    (hLog : ∀ x t : ℝ,
      I * (deriv (fun τ ↦ f' x τ) t / f' x t - deriv (fun τ ↦ f x τ) t / f x t) =
        deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x +
          deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x -
          (hirotaWaveC f f' x t) ^ 2) :
    IsHirotaBilinear f f' := by
  refine ⟨hf_dt, hf'_dt, hf_dx, hf'_dx, hf_dxx, hf'_dxx, fun x t ↦ ?_⟩
  have h1 : deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x =
      (deriv (deriv (fun z ↦ f' z t)) x * f' x t -
        deriv (fun z ↦ f' z t) x * deriv (fun z ↦ f' z t) x) / (f' x t) ^ 2 :=
    ((hf'_dxx x t).hasDerivAt.div (hf'_dx x t).hasDerivAt (hf'0 x t)).deriv
  have h2 : deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x =
      (deriv (deriv (fun z ↦ f z t)) x * f x t -
        deriv (fun z ↦ f z t) x * deriv (fun z ↦ f z t) x) / (f x t) ^ 2 :=
    ((hf_dxx x t).hasDerivAt.div (hf_dx x t).hasDerivAt (hf0 x t)).deriv
  have hq := hLog x t
  rw [h1, h2, hirotaWaveC_def, mul_pow, I_sq] at hq
  have hfx0 := hf0 x t
  have hf'x0 := hf'0 x t
  have hq' := congrArg (· * ((f' x t) ^ 2 * (f x t) ^ 2)) hq
  have hLHS : I * (deriv (fun τ ↦ f' x τ) t / f' x t - deriv (fun τ ↦ f x τ) t / f x t) *
      ((f' x t) ^ 2 * (f x t) ^ 2) =
      I * (deriv (fun τ ↦ f' x τ) t * f x t - f' x t * deriv (fun τ ↦ f x τ) t) *
        (f' x t * f x t) := by
    field_simp [hf'x0, hfx0]
  have hRHS : ((deriv (deriv (fun z ↦ f' z t)) x * f' x t -
        deriv (fun z ↦ f' z t) x * deriv (fun z ↦ f' z t) x) / (f' x t) ^ 2 +
      (deriv (deriv (fun z ↦ f z t)) x * f x t -
        deriv (fun z ↦ f z t) x * deriv (fun z ↦ f z t) x) / (f x t) ^ 2 -
      (-1) * (deriv (fun y ↦ f' y t) x / f' x t -
        deriv (fun y ↦ f y t) x / f x t) ^ 2) *
      ((f' x t) ^ 2 * (f x t) ^ 2) =
      (deriv (deriv (fun y ↦ f' y t)) x * f x t -
        2 * deriv (fun y ↦ f' y t) x * deriv (fun y ↦ f y t) x +
        f' x t * deriv (deriv (fun y ↦ f y t)) x) * (f' x t * f x t) := by
    field_simp [hf'x0, hfx0]
    ring
  rw [hLHS, hRHS] at hq'
  exact mul_right_cancel₀ (mul_ne_zero hf'x0 hfx0) hq'

/-- **Hirota-to-Benjamin–Ono Bridge Theorem (Complex)**:
Let `(f, f')` be a zero-free solution of `IsHirotaBilinear f f'` on `ℝ × ℝ`, and let
`g(x, t) = f'_x(x, t) / f'(x, t)` and `h(x, t) = f_x(x, t) / f(x, t)` be their spatial
logarithmic derivatives, with `u = hirotaWaveC f f' = i(g - h)`. If `∂_t(g - h) = ∂_x(f'_t/f' -
f_t/f)` and `g_{xx}(\cdot, t)`, `h_{xx}(\cdot, t)` extend holomorphically to the closed upper
and lower half-planes with uniform `O(1/(1 + y))` decay, then `hirotaWaveC f f'` is a classical
complex solution of the Benjamin–Ono equation. -/
theorem isComplexBOSolution_of_hirotaBilinear {f f' : ℝ → ℝ → ℂ}
    (hB : IsHirotaBilinear f f')
    (hf0 : ∀ x t : ℝ, f x t ≠ 0) (hf'0 : ∀ x t : ℝ, f' x t ≠ 0)
    (hg_diff1 : ∀ x t : ℝ, DifferentiableAt ℝ
      (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x)
    (hh_diff1 : ∀ x t : ℝ, DifferentiableAt ℝ
      (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x)
    (hg_diff2 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t)) x)
    (hh_diff2 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t)) x)
    (hg_diff3 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t))) x)
    (hh_diff3 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t))) x)
    (hu_dt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ hirotaWaveC f f' x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ f' y τ) t / f' y t -
        deriv (fun τ ↦ f y τ) t / f y t) x) t)
    (G₂ H₂ : ℝ → ℂ → ℂ) (C : ℝ → ℝ)
    (hG₂_restr : ∀ x t : ℝ,
      G₂ t x = deriv (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t)) x)
    (hH₂_restr : ∀ x t : ℝ,
      H₂ t x = deriv (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t)) x)
    (hG₂_holo : ∀ t : ℝ, ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z)
    (hH₂_holo : ∀ t : ℝ, ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z)
    (hC_nonneg : ∀ t : ℝ, 0 ≤ C t)
    (hG₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C t / (1 + y))
    (hH₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C t / (1 + y)) :
    IsComplexBOSolution (hirotaWaveC f f') := by
  let g : ℝ → ℝ → ℂ := fun x t ↦ deriv (fun z ↦ f' z t) x / f' x t
  let h : ℝ → ℝ → ℂ := fun x t ↦ deriv (fun z ↦ f z t) x / f x t
  have hu_def : ∀ x t : ℝ, hirotaWaveC f f' x t = I * (g x t - h x t) :=
    fun x t ↦ hirotaWaveC_def f f' x t
  have hux : ∀ x t : ℝ, HasDerivAt (fun y ↦ hirotaWaveC f f' y t)
      (I * (deriv (fun y ↦ g y t) x - deriv (fun y ↦ h y t) x)) x := by
    intro x t
    have hfun : (fun y ↦ hirotaWaveC f f' y t) = fun y ↦ I * (g y t - h y t) :=
      funext fun y ↦ hu_def y t
    rw [hfun]
    exact ((hg_diff1 x t).hasDerivAt.sub (hh_diff1 x t).hasDerivAt).const_mul I
  have hux_eq : ∀ t : ℝ, deriv (fun y ↦ hirotaWaveC f f' y t) =
      fun x ↦ I * (deriv (fun y ↦ g y t) x - deriv (fun y ↦ h y t) x) :=
    fun t ↦ funext fun x ↦ (hux x t).deriv
  have huxx : ∀ x t : ℝ, HasDerivAt (deriv (fun y ↦ hirotaWaveC f f' y t))
      (I * (deriv (deriv (fun y ↦ g y t)) x - deriv (deriv (fun y ↦ h y t)) x)) x := by
    intro x t
    rw [hux_eq t]
    exact ((hg_diff2 x t).hasDerivAt.sub (hh_diff2 x t).hasDerivAt).const_mul I
  have huxx_eq : ∀ x t : ℝ, deriv (deriv (fun y ↦ hirotaWaveC f f' y t)) x =
      I * G₂ t x - I * H₂ t x := by
    intro x t
    rw [(huxx x t).deriv, hG₂_restr x t, hH₂_restr x t]
    ring
  refine ⟨fun x t ↦ (hu_dt x t).differentiableAt,
    fun x t ↦ (hux x t).differentiableAt,
    fun x t ↦ (huxx x t).differentiableAt,
    fun t x ↦ -(G₂ t x + H₂ t x), ?_, ?_⟩
  · intro t
    have hPV_G : HasHilbertPV (fun x : ℝ ↦ I * G₂ t x) (fun x : ℝ ↦ -G₂ t x) := by
      have h1 := (hasHilbertPV_of_upperHalfPlane (c_inf := 0) (hG₂_holo t) (hC_nonneg t)
        (fun u y hy ↦ by simpa only [sub_zero] using hG₂_decay t u y hy)).const_mul I
      convert h1 using 1
      ext x
      simp [← mul_assoc]
    have hPV_H : HasHilbertPV (fun x : ℝ ↦ I * H₂ t x) (fun x : ℝ ↦ H₂ t x) := by
      have h1 := (hasHilbertPV_of_lowerHalfPlane (c_minf := 0) (hH₂_holo t) (hC_nonneg t)
        (fun u y hy ↦ by simpa only [sub_zero] using hH₂_decay t u y hy)).const_mul I
      convert h1 using 1
      ext x
      have hI : I * (-I * H₂ t x) = H₂ t x := by
        calc I * (-I * H₂ t x) = -(I * I) * H₂ t x := by ring
          _ = H₂ t x := by rw [I_mul_I, neg_neg, one_mul]
      simpa using hI.symm
    have hG_diff : Differentiable ℝ (fun x : ℝ ↦ I * G₂ t x) := by
      intro x
      have hfun : (fun x : ℝ ↦ I * G₂ t x) =
          fun x : ℝ ↦ I * deriv (deriv (fun y ↦ g y t)) x :=
        funext fun y ↦ by rw [hG₂_restr y t]
      rw [hfun]
      exact (hg_diff3 x t).const_mul I
    have hH_diff : Differentiable ℝ (fun x : ℝ ↦ I * H₂ t x) := by
      intro x
      have hfun : (fun x : ℝ ↦ I * H₂ t x) =
          fun x : ℝ ↦ I * deriv (deriv (fun y ↦ h y t)) x :=
        funext fun y ↦ by rw [hH₂_restr y t]
      rw [hfun]
      exact (hh_diff3 x t).const_mul I
    have hSub := hPV_G.sub hG_diff.continuous hG_diff hH_diff.continuous hH_diff hPV_H
    convert hSub using 1
    · ext x; exact huxx_eq x t
    · ext x; ring
  · intro x t
    dsimp only
    rw [(hu_dt x t).deriv, (hux x t).deriv, hG₂_restr x t, hH₂_restr x t]
    have hQuot_fun : (fun y ↦ deriv (fun τ ↦ f' y τ) t / f' y t -
        deriv (fun τ ↦ f y τ) t / f y t) =
        fun y ↦ -I * (deriv (fun z ↦ g z t) y + deriv (fun z ↦ h z t) y -
          (hirotaWaveC f f' y t) ^ 2) := by
      ext y
      have hq := hB.log_quotient_eq hf0 hf'0 y t
      calc deriv (fun τ ↦ f' y τ) t / f' y t - deriv (fun τ ↦ f y τ) t / f y t
          = -I * (I * (deriv (fun τ ↦ f' y τ) t / f' y t -
              deriv (fun τ ↦ f y τ) t / f y t)) := by
            rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
        _ = -I * (deriv (fun z ↦ g z t) y + deriv (fun z ↦ h z t) y -
              (hirotaWaveC f f' y t) ^ 2) := by
            rw [hq]
    have h_inner_deriv : HasDerivAt (fun y ↦ deriv (fun τ ↦ f' y τ) t / f' y t -
        deriv (fun τ ↦ f y τ) t / f y t)
        (-I * (deriv (deriv (fun z ↦ g z t)) x + deriv (deriv (fun z ↦ h z t)) x -
          (((2 : ℕ) : ℂ) * (hirotaWaveC f f' x t) ^ (2 - 1) *
            (I * (deriv (fun y ↦ g y t) x - deriv (fun y ↦ h y t) x))))) x := by
      rw [hQuot_fun]
      exact (((hg_diff2 x t).hasDerivAt.add (hh_diff2 x t).hasDerivAt).sub
        ((hux x t).pow 2)).const_mul (-I)
    rw [h_inner_deriv.deriv]
    have hI : I * I = (-1 : ℂ) := I_mul_I
    push_cast
    linear_combination
      -(deriv (deriv (fun z ↦ g z t)) x + deriv (deriv (fun z ↦ h z t)) x -
        2 * hirotaWaveC f f' x t *
          (I * (deriv (fun y ↦ g y t) x - deriv (fun y ↦ h y t) x))) * hI

/-- **Hirota-to-Benjamin–Ono Bridge Theorem (Real)**:
Under the hypotheses of `isComplexBOSolution_of_hirotaBilinear` together with reality
`(hirotaWaveC f f' x t).im = 0`, `hirotaWave f f'` is a classical real solution of the
Benjamin–Ono equation (`IsBOSolution (hirotaWave f f')`). -/
theorem isBOSolution_of_hirotaBilinear {f f' : ℝ → ℝ → ℂ}
    (hB : IsHirotaBilinear f f')
    (hf0 : ∀ x t : ℝ, f x t ≠ 0) (hf'0 : ∀ x t : ℝ, f' x t ≠ 0)
    (hg_diff1 : ∀ x t : ℝ, DifferentiableAt ℝ
      (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t) x)
    (hh_diff1 : ∀ x t : ℝ, DifferentiableAt ℝ
      (fun y ↦ deriv (fun z ↦ f z t) y / f y t) x)
    (hg_diff2 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t)) x)
    (hh_diff2 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t)) x)
    (hg_diff3 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t))) x)
    (hh_diff3 : ∀ x t : ℝ, DifferentiableAt ℝ
      (deriv (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t))) x)
    (hu_dt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ hirotaWaveC f f' x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ f' y τ) t / f' y t -
        deriv (fun τ ↦ f y τ) t / f y t) x) t)
    (G₂ H₂ : ℝ → ℂ → ℂ) (C : ℝ → ℝ)
    (hG₂_restr : ∀ x t : ℝ,
      G₂ t x = deriv (deriv (fun y ↦ deriv (fun z ↦ f' z t) y / f' y t)) x)
    (hH₂_restr : ∀ x t : ℝ,
      H₂ t x = deriv (deriv (fun y ↦ deriv (fun z ↦ f z t) y / f y t)) x)
    (hG₂_holo : ∀ t : ℝ, ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z)
    (hH₂_holo : ∀ t : ℝ, ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z)
    (hC_nonneg : ∀ t : ℝ, 0 ≤ C t)
    (hG₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C t / (1 + y))
    (hH₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C t / (1 + y))
    (hReal : ∀ x t : ℝ, (hirotaWaveC f f' x t).im = 0) :
    IsBOSolution (hirotaWave f f') :=
  (isComplexBOSolution_of_hirotaBilinear hB hf0 hf'0 hg_diff1 hh_diff1 hg_diff2 hh_diff2
    hg_diff3 hh_diff3 hu_dt G₂ H₂ C hG₂_restr hH₂_restr hG₂_holo hH₂_holo hC_nonneg
    hG₂_decay hH₂_decay).re_isBOSolution hReal

end Papers.arxiv_2312_10268

end
