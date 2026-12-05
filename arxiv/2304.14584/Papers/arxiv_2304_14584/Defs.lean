module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Rotating Shallow Water Waves with Bottom Friction

Core definitions and two-dimensional spatial calculus infrastructure for the formalization of
Chang Liu and Antwan D. Clark, *Analysing the impact of bottom friction on shallow water waves
over idealised bottom topographies* (`arXiv:2304.14584v1`).

## Main declarations

* Spatial and temporal partial derivatives: `dx`, `dy`, `dt`, `vorticity`, Clairaut symmetry
  `dx_dy_comm`, and polynomial classification theorems `eq_const_of_dx_dy_eq_zero`,
  `eq_affine_of_second_partials_eq_zero`, `eq_quadratic_of_third_partials_eq_zero`.
* Shallow-water PDE and topography: `idealTopography`, `IsSWESolutionOn`, `IsSWESolution`.
* Adomian decomposition method: `adomianPoly`, `partialSum`, `IsADMSeq`, `admSeq`.

## Source correspondence

Formalizes the governing system (`eq:SWE_non_dimen`), idealized parabolic bottom topography
(`eq:idealBottomForm`), initial conditions (`eq:SWE_initial`), Adomian decomposition recurrence
(`eq:ADM_iter_Linv`, `eq:ADM_An`), and partial sums (`eq:partial_sum`) of
`main.tex` (`arXiv:2304.14584v1`, Section 2).

## Formalization notes

Core governing definitions match `main.tex` verbatim (see
`Papers/arxiv-2304.14584/README.md` under `## Formalization Notes` for downstream statement
discrepancies in Theorem 4 and Corollary 1).
-/

public section

namespace Papers.arxiv_2304_14584

open MeasureTheory

/-! ### 1. Spatial and temporal partial derivatives -/

/-- Partial derivative with respect to the first spatial variable `x` for a field `ℝ → ℝ → ℝ`. -/
noncomputable def dx (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ f s y) x

/-- Partial derivative with respect to the second spatial variable `y` for a field `ℝ → ℝ → ℝ`. -/
noncomputable def dy (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ f x s) y

/-- Partial derivative with respect to time `t` for a field `ℝ → ℝ → ℝ → ℝ`. -/
noncomputable def dt (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ f x y s) t

/-- Relative vertical vorticity `∂v/∂x - ∂u/∂y` for 2D velocity components `u, v : ℝ → ℝ → ℝ`. -/
noncomputable def vorticity (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  dx v x y - dy u x y

/-- Unfolding equation for `dx`. -/
theorem dx_def (f : ℝ → ℝ → ℝ) : dx f = fun x y ↦ deriv (fun s ↦ f s y) x := by rfl
/-- Unfolding equation for `dy`. -/
theorem dy_def (f : ℝ → ℝ → ℝ) : dy f = fun x y ↦ deriv (fun s ↦ f x s) y := by rfl
/-- Unfolding equation for `dt`. -/
theorem dt_def (f : ℝ → ℝ → ℝ → ℝ) : dt f = fun x y t ↦ deriv (fun s ↦ f x y s) t := by rfl
/-- Unfolding equation for `vorticity`. -/
theorem vorticity_def (u v : ℝ → ℝ → ℝ) : vorticity u v = fun x y ↦ dx v x y - dy u x y := by rfl

@[simp]
theorem dx_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) : dx f x y = deriv (fun s ↦ f s y) x := by rfl

@[simp]
theorem dy_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) : dy f x y = deriv (fun s ↦ f x s) y := by rfl

@[simp]
theorem dt_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dt f x y t = deriv (fun s ↦ f x y s) t := by rfl

@[simp]
theorem vorticity_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    vorticity u v x y = dx v x y - dy u x y := by rfl

/-! ### 2. Calculus rules and Clairaut symmetry for `dx` and `dy` -/

private lemma hasDerivAt_fst_slice {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f s y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hf.hasFDerivAt.comp_hasDerivAt x hlin

private lemma hasDerivAt_snd_slice {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f x s) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y hlin

/-- Expresses `dx f x y` via the Fréchet derivative of `Function.uncurry f`. -/
theorem dx_eq_fderiv {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    dx f x y = fderiv ℝ (Function.uncurry f) (x, y) (1, 0) :=
  (hasDerivAt_fst_slice hf).deriv

/-- Expresses `dy f x y` via the Fréchet derivative of `Function.uncurry f`. -/
theorem dy_eq_fderiv {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    dy f x y = fderiv ℝ (Function.uncurry f) (x, y) (0, 1) :=
  (hasDerivAt_snd_slice hf).deriv

/-- Differentiating a `C^{n+1}` function in `x` yields a `C^n` function. -/
theorem contDiff_dx {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dx f)) := by
  have hfun : Function.uncurry (dx f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨x, y⟩
    exact dx_eq_fderiv (hf.differentiable (by norm_cast) (x, y))
  rw [hfun]
  have hf' : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
  exact hf'.clm_apply contDiff_const

/-- Differentiating a `C^{n+1}` function in `y` yields a `C^n` function. -/
theorem contDiff_dy {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dy f)) := by
  have hfun : Function.uncurry (dy f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨x, y⟩
    exact dy_eq_fderiv (hf.differentiable (by norm_cast) (x, y))
  rw [hfun]
  have hf' : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
  exact hf'.clm_apply contDiff_const

/-- Clairaut's theorem on `ℝ × ℝ`: `dx (dy f) x y = dy (dx f) x y` for `C^2` functions. -/
theorem dx_dy_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    dx (dy f) x y = dy (dx f) x y := by
  have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    hf1.differentiable (by simp) (x, y)
  have hdy : Function.uncurry (dy f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨a, b⟩
    exact dy_eq_fderiv (hf.differentiable (by norm_num) (a, b))
  have hdx : Function.uncurry (dx f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨a, b⟩
    exact dx_eq_fderiv (hf.differentiable (by norm_num) (a, b))
  have h1 : dx (dy f) x y =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (x, y) (1, 0) := by
    have hdiff_dy : DifferentiableAt ℝ (Function.uncurry (dy f)) (x, y) := by
      rw [hdy]
      exact hfd.clm_apply (differentiableAt_const _)
    rw [dx_eq_fderiv hdiff_dy, hdy]
  have h2 : dy (dx f) x y =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (x, y) (0, 1) := by
    have hdiff_dx : DifferentiableAt ℝ (Function.uncurry (dx f)) (x, y) := by
      rw [hdx]
      exact hfd.clm_apply (differentiableAt_const _)
    rw [dy_eq_fderiv hdiff_dx, hdx]
  rw [h1, h2]
  have hc1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x, y))
  have hc2 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, y))
  rw [hc1.fderiv, hc2.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

/-- Partial derivative in `x` of a constant function vanishes. -/
theorem dx_const (c : ℝ) (x y : ℝ) : dx (fun _ _ ↦ c) x y = 0 := by
  simp [deriv_const]

/-- Partial derivative in `y` of a constant function vanishes. -/
theorem dy_const (c : ℝ) (x y : ℝ) : dy (fun _ _ ↦ c) x y = 0 := by
  simp [deriv_const]

/-- Linearity of `dx` under pointwise addition. -/
theorem dx_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x) (hg : DifferentiableAt ℝ (fun s ↦ g s y) x) :
    dx (fun a b ↦ f a b + g a b) x y = dx f x y + dx g x y := by
  simp only [dx_apply]
  exact deriv_fun_add hf hg

/-- Linearity of `dy` under pointwise addition. -/
theorem dy_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y) (hg : DifferentiableAt ℝ (fun s ↦ g x s) y) :
    dy (fun a b ↦ f a b + g a b) x y = dy f x y + dy g x y := by
  simp only [dy_apply]
  exact deriv_fun_add hf hg

/-- Linearity of `dx` under pointwise subtraction. -/
theorem dx_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x) (hg : DifferentiableAt ℝ (fun s ↦ g s y) x) :
    dx (fun a b ↦ f a b - g a b) x y = dx f x y - dx g x y := by
  simp only [dx_apply]
  exact deriv_fun_sub hf hg

/-- Linearity of `dy` under pointwise subtraction. -/
theorem dy_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y) (hg : DifferentiableAt ℝ (fun s ↦ g x s) y) :
    dy (fun a b ↦ f a b - g a b) x y = dy f x y - dy g x y := by
  simp only [dy_apply]
  exact deriv_fun_sub hf hg

/-- Scalar multiplication rule for `dx`. -/
theorem dx_const_mul (c : ℝ) {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x) :
    dx (fun a b ↦ c * f a b) x y = c * dx f x y := by
  simp only [dx_apply]
  exact (hf.hasDerivAt.const_mul c).deriv

/-- Scalar multiplication rule for `dy`. -/
theorem dy_const_mul (c : ℝ) {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y) :
    dy (fun a b ↦ c * f a b) x y = c * dy f x y := by
  simp only [dy_apply]
  exact (hf.hasDerivAt.const_mul c).deriv

/-- Product rule for `dx`. -/
theorem dx_mul {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x) (hg : DifferentiableAt ℝ (fun s ↦ g s y) x) :
    dx (fun a b ↦ f a b * g a b) x y = dx f x y * g x y + f x y * dx g x y := by
  simp only [dx_apply]
  exact deriv_fun_mul hf hg

/-- Product rule for `dy`. -/
theorem dy_mul {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y) (hg : DifferentiableAt ℝ (fun s ↦ g x s) y) :
    dy (fun a b ↦ f a b * g a b) x y = dy f x y * g x y + f x y * dy g x y := by
  simp only [dy_apply]
  exact deriv_fun_mul hf hg

private lemma hasDerivAt_affine_x (a b c x y : ℝ) :
    HasDerivAt (fun s ↦ a + b * s + c * y) b x := by
  have h1 := hasDerivAt_const x a
  have h2 := (hasDerivAt_id' x).const_mul b
  have h3 := hasDerivAt_const x (c * y)
  have hsum := (h1.fun_add h2).fun_add h3
  convert hsum using 1
  ring

private lemma hasDerivAt_affine_y (a b c x y : ℝ) :
    HasDerivAt (fun t ↦ a + b * x + c * t) c y := by
  have h1 := hasDerivAt_const y (a + b * x)
  have h2 := (hasDerivAt_id' y).const_mul c
  have hsum := h1.fun_add h2
  convert hsum using 1
  ring

/-- Partial derivative in `x` of an affine function `a + b * x + c * y`. -/
theorem dx_affine (a b c x y : ℝ) : dx (fun s t ↦ a + b * s + c * t) x y = b :=
  (hasDerivAt_affine_x a b c x y).deriv

/-- Partial derivative in `y` of an affine function `a + b * x + c * y`. -/
theorem dy_affine (a b c x y : ℝ) : dy (fun s t ↦ a + b * s + c * t) x y = c :=
  (hasDerivAt_affine_y a b c x y).deriv

/-- Smoothness of an affine function on `ℝ²`. -/
theorem contDiff_affine (a b c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry fun x y : ℝ ↦ a + b * x + c * y) := by
  have hfun : (Function.uncurry fun x y : ℝ ↦ a + b * x + c * y) =
      fun p : ℝ × ℝ ↦ a + b * p.1 + c * p.2 := rfl
  rw [hfun]
  exact ((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul contDiff_snd))

private lemma hasDerivAt_quad_x (c₀ cx cy cxx cyy cxy x y : ℝ) :
    HasDerivAt (fun s ↦ c₀ + cx * s + cy * y + (1 / 2) * cxx * s ^ 2 +
        (1 / 2) * cyy * y ^ 2 + cxy * s * y)
      (cx + cxx * x + cxy * y) x := by
  have hlin := hasDerivAt_affine_x c₀ cx cy x y
  have hsq : HasDerivAt (fun s ↦ (1 / 2) * cxx * s ^ 2) ((1 / 2) * cxx * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul ((1 / 2) * cxx)
  have hcyy := hasDerivAt_const x ((1 / 2) * cyy * y ^ 2)
  have hmix : HasDerivAt (fun s ↦ cxy * s * y) (cxy * 1 * y) x :=
    ((hasDerivAt_id' x).const_mul cxy).mul_const y
  have hsum := (((hlin.fun_add hsq).fun_add hcyy).fun_add hmix)
  convert hsum using 1
  ring

private lemma hasDerivAt_quad_y (c₀ cx cy cxx cyy cxy x y : ℝ) :
    HasDerivAt (fun s ↦ c₀ + cx * x + cy * s + (1 / 2) * cxx * x ^ 2 +
        (1 / 2) * cyy * s ^ 2 + cxy * x * s)
      (cy + cxy * x + cyy * y) y := by
  have hlin := hasDerivAt_affine_y c₀ cx cy x y
  have hcxx := hasDerivAt_const y ((1 / 2) * cxx * x ^ 2)
  have hsq : HasDerivAt (fun s ↦ (1 / 2) * cyy * s ^ 2) ((1 / 2) * cyy * (2 * y ^ 1)) y :=
    (hasDerivAt_pow 2 y).const_mul ((1 / 2) * cyy)
  have hmix : HasDerivAt (fun s ↦ cxy * x * s) (cxy * x * 1) y :=
    (hasDerivAt_id' y).const_mul (cxy * x)
  have hsum := (((hlin.fun_add hcxx).fun_add hsq).fun_add hmix)
  convert hsum using 1
  ring

/-- Partial derivative in `x` of a quadratic polynomial on `ℝ²`. -/
theorem dx_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    dx (fun s t ↦ c₀ + cx * s + cy * t + (1 / 2) * cxx * s ^ 2 +
      (1 / 2) * cyy * t ^ 2 + cxy * s * t) x y = cx + cxx * x + cxy * y :=
  (hasDerivAt_quad_x c₀ cx cy cxx cyy cxy x y).deriv

/-- Partial derivative in `y` of a quadratic polynomial on `ℝ²`. -/
theorem dy_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    dy (fun s t ↦ c₀ + cx * s + cy * t + (1 / 2) * cxx * s ^ 2 +
      (1 / 2) * cyy * t ^ 2 + cxy * s * t) x y = cy + cxy * x + cyy * y :=
  (hasDerivAt_quad_y c₀ cx cy cxx cyy cxy x y).deriv

/-- Smoothness of a quadratic polynomial on `ℝ²`. -/
theorem contDiff_quad (c₀ cx cy cxx cyy cxy : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry fun x y : ℝ ↦
      c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) := by
  have hfun : (Function.uncurry fun x y : ℝ ↦
      c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) =
      fun p : ℝ × ℝ ↦
        c₀ + cx * p.1 + cy * p.2 + (1 / 2) * cxx * p.1 ^ 2 +
          (1 / 2) * cyy * p.2 ^ 2 + cxy * p.1 * p.2 := rfl
  rw [hfun]
  exact (((((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul contDiff_snd)).add
    (contDiff_const.mul (contDiff_fst.pow 2))).add
    (contDiff_const.mul (contDiff_snd.pow 2))).add
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd))

/-! ### 3. Polynomial classification via vanishing partial derivatives -/

/-- A `C^1` function on `ℝ²` with `∂f/∂x = 0` and `∂f/∂y = 0` everywhere is constant. -/
theorem eq_const_of_dx_dy_eq_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hx : ∀ x y, dx f x y = 0) (hy : ∀ x y, dy f x y = 0) (x y : ℝ) :
    f x y = f 0 0 := by
  have hdiff : ∀ a b, DifferentiableAt ℝ (Function.uncurry f) (a, b) := fun a b ↦
    hf.differentiable (by norm_num) (a, b)
  have h1 : ∀ b, ∀ a, f a b = f 0 b := by
    intro b
    have hd : Differentiable ℝ (fun s ↦ f s b) := fun a ↦
      (hasDerivAt_fst_slice (hdiff a b)).differentiableAt
    intro a
    exact is_const_of_deriv_eq_zero hd (fun s ↦ hx s b) a 0
  have h2 : ∀ b, f 0 b = f 0 0 := by
    have hd : Differentiable ℝ (fun s ↦ f 0 s) := fun b ↦
      (hasDerivAt_snd_slice (hdiff 0 b)).differentiableAt
    intro b
    exact is_const_of_deriv_eq_zero hd (fun s ↦ hy 0 s) b 0
  rw [h1 y x, h2 y]

/-- A `C^2` function on `ℝ²` with all second partial derivatives vanishing is affine linear. -/
theorem eq_affine_of_second_partials_eq_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hxx : ∀ x y, dx (dx f) x y = 0)
    (hyy : ∀ x y, dy (dy f) x y = 0)
    (hxy : ∀ x y, dx (dy f) x y = 0) :
    ∃ a b c : ℝ, ∀ x y, f x y = a + b * x + c * y := by
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (by norm_num)
  have hdx1 : ContDiff ℝ 1 (Function.uncurry (dx f)) := contDiff_dx hf
  have hdy1 : ContDiff ℝ 1 (Function.uncurry (dy f)) := contDiff_dy hf
  have hyx : ∀ x y, dy (dx f) x y = 0 := fun x y ↦ by rw [← dx_dy_comm hf]; exact hxy x y
  have hdx_const : ∀ x y, dx f x y = dx f 0 0 :=
    eq_const_of_dx_dy_eq_zero hdx1 hxx hyx
  have hdy_const : ∀ x y, dy f x y = dy f 0 0 :=
    eq_const_of_dx_dy_eq_zero hdy1 hxy hyy
  refine ⟨f 0 0, dx f 0 0, dy f 0 0, ?_⟩
  let g : ℝ → ℝ → ℝ := fun x y ↦ f x y - (f 0 0 + dx f 0 0 * x + dy f 0 0 * y)
  have hg : ContDiff ℝ 1 (Function.uncurry g) := by
    have hfun : Function.uncurry g =
        fun p : ℝ × ℝ ↦ Function.uncurry f p -
          Function.uncurry (fun x y : ℝ ↦ f 0 0 + dx f 0 0 * x + dy f 0 0 * y) p := rfl
    rw [hfun]
    exact hf1.sub (contDiff_affine (f 0 0) (dx f 0 0) (dy f 0 0))
  have hgx : ∀ x y, dx g x y = 0 := by
    intro x y
    have hfd : DifferentiableAt ℝ (fun s ↦ f s y) x :=
      (hasDerivAt_fst_slice (hf1.differentiable (by norm_num) (x, y))).differentiableAt
    have hlin := hasDerivAt_affine_x (f 0 0) (dx f 0 0) (dy f 0 0) x y
    have hsub := dx_sub (g := fun s t ↦ f 0 0 + dx f 0 0 * s + dy f 0 0 * t)
      hfd hlin.differentiableAt
    change dx g x y = dx f x y - dx (fun s t ↦ f 0 0 + dx f 0 0 * s + dy f 0 0 * t) x y at hsub
    rw [hsub, dx_affine, hdx_const x y, sub_self]
  have hgy : ∀ x y, dy g x y = 0 := by
    intro x y
    have hfd : DifferentiableAt ℝ (fun s ↦ f x s) y :=
      (hasDerivAt_snd_slice (hf1.differentiable (by norm_num) (x, y))).differentiableAt
    have hlin := hasDerivAt_affine_y (f 0 0) (dx f 0 0) (dy f 0 0) x y
    have hsub := dy_sub (g := fun s t ↦ f 0 0 + dx f 0 0 * s + dy f 0 0 * t)
      hfd hlin.differentiableAt
    change dy g x y = dy f x y - dy (fun s t ↦ f 0 0 + dx f 0 0 * s + dy f 0 0 * t) x y at hsub
    rw [hsub, dy_affine, hdy_const x y, sub_self]
  intro x y
  have hconst := eq_const_of_dx_dy_eq_zero hg hgx hgy x y
  have hg0 : g 0 0 = 0 := by simp [g]
  rw [hg0] at hconst
  linarith [show g x y = f x y - (f 0 0 + dx f 0 0 * x + dy f 0 0 * y) from rfl]

/-- A `C^3` function on `ℝ²` with all third partial derivatives vanishing is quadratic. -/
theorem eq_quadratic_of_third_partials_eq_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 3 (Function.uncurry f))
    (hxxx : ∀ x y, dx (dx (dx f)) x y = 0)
    (hyyy : ∀ x y, dy (dy (dy f)) x y = 0)
    (hxxy : ∀ x y, dx (dx (dy f)) x y = 0)
    (hxyy : ∀ x y, dx (dy (dy f)) x y = 0) :
    ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y,
      f x y = c₀ + cx * x + cy * y +
        (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y := by
  have hf2 : ContDiff ℝ 2 (Function.uncurry f) := hf.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (by norm_num)
  have hdx2 : ContDiff ℝ 2 (Function.uncurry (dx f)) := contDiff_dx hf
  have hdy2 : ContDiff ℝ 2 (Function.uncurry (dy f)) := contDiff_dy hf
  have hdx_xxy : ∀ x y, dx (dy (dx f)) x y = 0 := by
    intro x y
    have hcomm : dy (dx f) = dx (dy f) := by ext a b; exact (dx_dy_comm hf2 a b).symm
    rw [hcomm]
    exact hxxy x y
  have hdx_yy : ∀ x y, dy (dy (dx f)) x y = 0 := by
    intro x y
    have hcomm1 : dy (dx f) = dx (dy f) := by ext a b; exact (dx_dy_comm hf2 a b).symm
    rw [hcomm1]
    rw [← dx_dy_comm hdy2 x y]
    exact hxyy x y
  obtain ⟨cx, cxx, cxy, hdx_eq⟩ :=
    eq_affine_of_second_partials_eq_zero hdx2 hxxx hdx_yy hdx_xxy
  obtain ⟨cy, cyx, cyy, hdy_eq⟩ :=
    eq_affine_of_second_partials_eq_zero hdy2 hxxy hyyy hxyy
  have hc_symm : cxy = cyx := by
    have h1 : dy (dx f) 0 0 = cxy := by
      have hfun : dx f = fun x y ↦ cx + cxx * x + cxy * y := by ext a b; exact hdx_eq a b
      rw [hfun, dy_affine]
    have h2 : dx (dy f) 0 0 = cyx := by
      have hfun : dy f = fun x y ↦ cy + cyx * x + cyy * y := by ext a b; exact hdy_eq a b
      rw [hfun, dx_affine]
    rw [← h1, ← h2, dx_dy_comm hf2]
  subst hc_symm
  refine ⟨f 0 0, cx, cy, cxx, cyy, cxy, ?_⟩
  let q : ℝ → ℝ → ℝ := fun x y ↦
    f x y - (f 0 0 + cx * x + cy * y +
      (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y)
  have hq : ContDiff ℝ 1 (Function.uncurry q) := by
    have hfun : Function.uncurry q = fun p : ℝ × ℝ ↦ Function.uncurry f p -
        Function.uncurry (fun x y : ℝ ↦ f 0 0 + cx * x + cy * y +
          (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) p := rfl
    rw [hfun]
    exact hf1.sub (contDiff_quad (f 0 0) cx cy cxx cyy cxy)
  have hqx : ∀ x y, dx q x y = 0 := by
    intro x y
    have hfd : DifferentiableAt ℝ (fun s ↦ f s y) x :=
      (hasDerivAt_fst_slice (hf1.differentiable (by norm_num) (x, y))).differentiableAt
    have hp := hasDerivAt_quad_x (f 0 0) cx cy cxx cyy cxy x y
    have hsub := dx_sub (g := fun s t ↦ f 0 0 + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t) hfd hp.differentiableAt
    change dx q x y = dx f x y - dx (fun s t ↦ f 0 0 + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t) x y at hsub
    rw [hsub, dx_quad, hdx_eq x y, sub_self]
  have hqy : ∀ x y, dy q x y = 0 := by
    intro x y
    have hfd : DifferentiableAt ℝ (fun s ↦ f x s) y :=
      (hasDerivAt_snd_slice (hf1.differentiable (by norm_num) (x, y))).differentiableAt
    have hp := hasDerivAt_quad_y (f 0 0) cx cy cxx cyy cxy x y
    have hsub := dy_sub (g := fun s t ↦ f 0 0 + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t) hfd hp.differentiableAt
    change dy q x y = dy f x y - dy (fun s t ↦ f 0 0 + cx * s + cy * t +
      (1 / 2) * cxx * s ^ 2 + (1 / 2) * cyy * t ^ 2 + cxy * s * t) x y at hsub
    rw [hsub, dy_quad, hdy_eq x y, sub_self]
  intro x y
  have hconst := eq_const_of_dx_dy_eq_zero hq hqx hqy x y
  have hq0 : q 0 0 = 0 := by simp [q]
  rw [hq0] at hconst
  linarith [show q x y = f x y - (f 0 0 + cx * x + cy * y +
    (1 / 2) * cxx * x ^ 2 + (1 / 2) * cyy * y ^ 2 + cxy * x * y) from rfl]

/-! ### 4. Governing shallow-water equations and Adomian decomposition -/

/-- Idealized parabolic bottom topography `D(x, y) = D₀ (1 - x² / L² - y² / l²)`. -/
noncomputable def idealTopography (D₀ L l x y : ℝ) : ℝ :=
  D₀ * (1 - x ^ 2 / L ^ 2 - y ^ 2 / l ^ 2)

/-- Unfolding equation for `idealTopography`. -/
theorem idealTopography_def (D₀ L l : ℝ) :
    idealTopography D₀ L l = fun x y ↦ D₀ * (1 - x ^ 2 / L ^ 2 - y ^ 2 / l ^ 2) := by rfl

@[simp]
theorem idealTopography_apply (D₀ L l x y : ℝ) :
    idealTopography D₀ L l x y = D₀ * (1 - x ^ 2 / L ^ 2 - y ^ 2 / l ^ 2) := by rfl

/-- Flat bottom topography specialization `D₀ = 0` (`idealTopography 0 L l x y = 0`). -/
theorem idealTopography_zero (L l x y : ℝ) :
    idealTopography 0 L l x y = 0 := by
  simp [idealTopography_apply]

/-- Smoothness of the idealized parabolic bottom topography on `ℝ²`. -/
theorem contDiff_idealTopography (D₀ L l : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (idealTopography D₀ L l)) := by
  have hfun : Function.uncurry (idealTopography D₀ L l) = fun p : ℝ × ℝ ↦
      D₀ - (D₀ / L ^ 2) * p.1 ^ 2 - (D₀ / l ^ 2) * p.2 ^ 2 := by
    ext ⟨x, y⟩
    simp [idealTopography_apply]
    ring
  rw [hfun]
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_fst.pow 2))).sub
    (contDiff_const.mul (contDiff_snd.pow 2))

/-- Adomian polynomial `A_n(a, b) = ∑_{j=0}^n a_j b_{n-j}` for quadratic nonlinearities. -/
noncomputable def adomianPoly (a b : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j x y t * b (n - j) x y t

/-- Unfolding equation for `adomianPoly`. -/
theorem adomianPoly_def (a b : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    adomianPoly a b n = fun x y t ↦
      ∑ j ∈ Finset.range (n + 1), a j x y t * b (n - j) x y t := by rfl

@[simp]
theorem adomianPoly_apply (a b : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    adomianPoly a b n x y t =
      ∑ j ∈ Finset.range (n + 1), a j x y t * b (n - j) x y t := by rfl

/-- Zeroth Adomian polynomial `A₀(a, b) = a₀ b₀`. -/
theorem adomianPoly_zero (a b : ℕ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    adomianPoly a b 0 x y t = a 0 x y t * b 0 x y t := by
  simp [adomianPoly_apply]

/-- `N`-th partial sum `S_N(f) = ∑_{n=0}^N f_n` of an Adomian series. -/
noncomputable def partialSum (f : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), f n x y t

/-- Unfolding equation for `partialSum`. -/
theorem partialSum_def (f : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) :
    partialSum f N = fun x y t ↦ ∑ n ∈ Finset.range (N + 1), f n x y t := by rfl

@[simp]
theorem partialSum_apply (f : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) :
    partialSum f N x y t = ∑ n ∈ Finset.range (N + 1), f n x y t := by rfl

/-- Predicate expressing that `(uSeq, vSeq, hSeq)` satisfies the Adomian decomposition
recurrence (`eq:ADM_iter_Linv`, `main.tex:98`) for the rotating shallow-water equations with
topography `D` and initial data `(u₀, v₀, h₀)`. -/
def IsADMSeq (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y t, uSeq 0 x y t = u₀ x y ∧ vSeq 0 x y t = v₀ x y ∧ hSeq 0 x y t = h₀ x y) ∧
  (∀ n x y t,
    uSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
      (adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ uSeq k x' y' r) a b) n x y s +
        adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ uSeq k x' y' r) a b) n x y s +
        (1 / F ^ 2) * dx (fun x' y' ↦ hSeq n x' y' s) x y -
        fBar * vSeq n x y s + tauBar * uSeq n x y s) ∧
    vSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
      (adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ vSeq k x' y' r) a b) n x y s +
        adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ vSeq k x' y' r) a b) n x y s +
        (1 / F ^ 2) * dy (fun x' y' ↦ hSeq n x' y' s) x y +
        fBar * uSeq n x y s + tauBar * vSeq n x y s) ∧
    hSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
      (dx (fun x' y' ↦ adomianPoly uSeq hSeq n x' y' s) x y +
        dy (fun x' y' ↦ adomianPoly vSeq hSeq n x' y' s) x y +
        dx (fun x' y' ↦ uSeq n x' y' s * D x' y') x y +
        dy (fun x' y' ↦ vSeq n x' y' s * D x' y') x y))

/-- Unfolding equivalence for `IsADMSeq`. -/
theorem isADMSeq_iff (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) :
    IsADMSeq F fBar tauBar D u₀ v₀ h₀ uSeq vSeq hSeq ↔
      ((∀ x y t, uSeq 0 x y t = u₀ x y ∧ vSeq 0 x y t = v₀ x y ∧ hSeq 0 x y t = h₀ x y) ∧
       (∀ n x y t,
        uSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
          (adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ uSeq k x' y' r) a b) n x y s +
            adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ uSeq k x' y' r) a b) n x y s +
            (1 / F ^ 2) * dx (fun x' y' ↦ hSeq n x' y' s) x y -
            fBar * vSeq n x y s + tauBar * uSeq n x y s) ∧
        vSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
          (adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ vSeq k x' y' r) a b) n x y s +
            adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ vSeq k x' y' r) a b) n x y s +
            (1 / F ^ 2) * dy (fun x' y' ↦ hSeq n x' y' s) x y +
            fBar * uSeq n x y s + tauBar * vSeq n x y s) ∧
        hSeq (n + 1) x y t = -∫ s in (0 : ℝ)..t,
          (dx (fun x' y' ↦ adomianPoly uSeq hSeq n x' y' s) x y +
            dy (fun x' y' ↦ adomianPoly vSeq hSeq n x' y' s) x y +
            dx (fun x' y' ↦ uSeq n x' y' s * D x' y') x y +
            dy (fun x' y' ↦ vSeq n x' y' s * D x' y') x y))) := by rfl

private noncomputable def admStepTriple (F fBar tauBar : ℝ) (D : ℝ → ℝ → ℝ)
    (u v h : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) :=
  (fun x y t ↦ -∫ s in (0 : ℝ)..t,
    (adomianPoly u (fun k a b r ↦ dx (fun x' y' ↦ u k x' y' r) a b) n x y s +
      adomianPoly v (fun k a b r ↦ dy (fun x' y' ↦ u k x' y' r) a b) n x y s +
      (1 / F ^ 2) * dx (fun x' y' ↦ h n x' y' s) x y -
      fBar * v n x y s + tauBar * u n x y s),
   fun x y t ↦ -∫ s in (0 : ℝ)..t,
    (adomianPoly u (fun k a b r ↦ dx (fun x' y' ↦ v k x' y' r) a b) n x y s +
      adomianPoly v (fun k a b r ↦ dy (fun x' y' ↦ v k x' y' r) a b) n x y s +
      (1 / F ^ 2) * dy (fun x' y' ↦ h n x' y' s) x y +
      fBar * u n x y s + tauBar * v n x y s),
   fun x y t ↦ -∫ s in (0 : ℝ)..t,
    (dx (fun x' y' ↦ adomianPoly u h n x' y' s) x y +
      dy (fun x' y' ↦ adomianPoly v h n x' y' s) x y +
      dx (fun x' y' ↦ u n x' y' s * D x' y') x y +
      dy (fun x' y' ↦ v n x' y' s * D x' y') x y))

private noncomputable def admPrefix (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) :
    ℕ → ℕ → (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)
  | 0, _ => (fun x y _ ↦ u₀ x y, fun x y _ ↦ v₀ x y, fun x y _ ↦ h₀ x y)
  | N + 1, k =>
    if k ≤ N then admPrefix F fBar tauBar D u₀ v₀ h₀ N k
    else
      let u := fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ N j).1
      let v := fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ N j).2.1
      let h := fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ N j).2.2
      admStepTriple F fBar tauBar D u v h N

private lemma admPrefix_agree (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    {M N k : ℕ} (hkM : k ≤ M) (hMN : M ≤ N) :
    admPrefix F fBar tauBar D u₀ v₀ h₀ N k = admPrefix F fBar tauBar D u₀ v₀ h₀ M k := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.le_zero.mp hMN
    subst hM0; rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hMN with hlt | rfl
    · have hMn : M ≤ n := Nat.lt_succ_iff.mp hlt
      have hkn : k ≤ n := Nat.le_trans hkM hMn
      simp only [admPrefix, hkn, ↓reduceIte]
      exact ih hMn
    · rfl

/-- Canonical `n`-th Adomian component tuple `(u_n, v_n, h_n)` generated from `(u₀, v₀, h₀)`. -/
noncomputable def admSeq (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) :=
  admPrefix F fBar tauBar D u₀ v₀ h₀ n n

private lemma admPrefix_eq_admSeq (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    {N k : ℕ} (hk : k ≤ N) :
    admPrefix F fBar tauBar D u₀ v₀ h₀ N k = admSeq F fBar tauBar D u₀ v₀ h₀ k :=
  admPrefix_agree F fBar tauBar D u₀ v₀ h₀ le_rfl hk

private lemma adomianPoly_congr {a₁ a₂ b₁ b₂ : ℕ → ℝ → ℝ → ℝ → ℝ} {k : ℕ}
    (ha : ∀ i ≤ k, a₁ i = a₂ i) (hb : ∀ i ≤ k, b₁ i = b₂ i) :
    adomianPoly a₁ b₁ k = adomianPoly a₂ b₂ k := by
  ext x y t
  simp only [adomianPoly_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj2 : k - j ≤ k := Nat.sub_le k j
  rw [ha j hj1, hb (k - j) hj2]

private lemma admStepTriple_congr {F fBar tauBar : ℝ} {D : ℝ → ℝ → ℝ}
    {u₁ u₂ v₁ v₂ h₁ h₂ : ℕ → ℝ → ℝ → ℝ → ℝ} {k : ℕ}
    (hu : ∀ i ≤ k, u₁ i = u₂ i) (hv : ∀ i ≤ k, v₁ i = v₂ i)
    (hh : ∀ i ≤ k, h₁ i = h₂ i) :
    admStepTriple F fBar tauBar D u₁ v₁ h₁ k =
      admStepTriple F fBar tauBar D u₂ v₂ h₂ k := by
  have hdx_u : ∀ i ≤ k, (fun a b r ↦ dx (fun x' y' ↦ u₁ i x' y' r) a b) =
      fun a b r ↦ dx (fun x' y' ↦ u₂ i x' y' r) a b := fun i hi ↦ by rw [hu i hi]
  have hdy_u : ∀ i ≤ k, (fun a b r ↦ dy (fun x' y' ↦ u₁ i x' y' r) a b) =
      fun a b r ↦ dy (fun x' y' ↦ u₂ i x' y' r) a b := fun i hi ↦ by rw [hu i hi]
  have hdx_v : ∀ i ≤ k, (fun a b r ↦ dx (fun x' y' ↦ v₁ i x' y' r) a b) =
      fun a b r ↦ dx (fun x' y' ↦ v₂ i x' y' r) a b := fun i hi ↦ by rw [hv i hi]
  have hdy_v : ∀ i ≤ k, (fun a b r ↦ dy (fun x' y' ↦ v₁ i x' y' r) a b) =
      fun a b r ↦ dy (fun x' y' ↦ v₂ i x' y' r) a b := fun i hi ↦ by rw [hv i hi]
  have h1 := adomianPoly_congr hu hdx_u
  have h2 := adomianPoly_congr hv hdy_u
  have h3 := adomianPoly_congr hu hdx_v
  have h4 := adomianPoly_congr hv hdy_v
  have h5 := adomianPoly_congr hu hh
  have h6 := adomianPoly_congr hv hh
  simp only [admStepTriple]
  rw [h1, h2, h3, h4, h5, h6, hu k le_rfl, hv k le_rfl, hh k le_rfl]

@[simp]
theorem admSeq_zero_fst (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    (admSeq F fBar tauBar D u₀ v₀ h₀ 0).1 x y t = u₀ x y := by rfl

@[simp]
theorem admSeq_zero_snd_fst (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    (admSeq F fBar tauBar D u₀ v₀ h₀ 0).2.1 x y t = v₀ x y := by rfl

@[simp]
theorem admSeq_zero_snd_snd (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    (admSeq F fBar tauBar D u₀ v₀ h₀ 0).2.2 x y t = h₀ x y := by rfl

/-- The canonical `admSeq` satisfies `IsADMSeq`. -/
theorem isADMSeq_admSeq (F fBar tauBar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) :
    IsADMSeq F fBar tauBar D u₀ v₀ h₀
      (fun n ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ n).1)
      (fun n ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ n).2.1)
      (fun n ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ n).2.2) := by
  rw [isADMSeq_iff]
  refine ⟨fun x y t ↦ ⟨rfl, rfl, rfl⟩, fun n x y t ↦ ?_⟩
  have hsucc : admSeq F fBar tauBar D u₀ v₀ h₀ (n + 1) =
      admStepTriple F fBar tauBar D
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).1)
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).2.1)
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).2.2) n := by
    simp [admSeq, admPrefix]
  have hcongr :
      admStepTriple F fBar tauBar D
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).1)
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).2.1)
        (fun j ↦ (admPrefix F fBar tauBar D u₀ v₀ h₀ n j).2.2) n =
      admStepTriple F fBar tauBar D
        (fun k ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ k).1)
        (fun k ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ k).2.1)
        (fun k ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ k).2.2) n :=
    admStepTriple_congr
      (fun i hi ↦ by rw [admPrefix_eq_admSeq F fBar tauBar D u₀ v₀ h₀ hi])
      (fun i hi ↦ by rw [admPrefix_eq_admSeq F fBar tauBar D u₀ v₀ h₀ hi])
      (fun i hi ↦ by rw [admPrefix_eq_admSeq F fBar tauBar D u₀ v₀ h₀ hi])
  rw [hsucc, hcongr]
  exact ⟨rfl, rfl, rfl⟩

/-- Any sequence satisfying `IsADMSeq` coincides componentwise with `admSeq`. -/
theorem eq_admSeq_of_isADMSeq {F fBar tauBar : ℝ} {D u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar D u₀ v₀ h₀ uSeq vSeq hSeq) (n : ℕ) :
    uSeq n = (admSeq F fBar tauBar D u₀ v₀ h₀ n).1 ∧
    vSeq n = (admSeq F fBar tauBar D u₀ v₀ h₀ n).2.1 ∧
    hSeq n = (admSeq F fBar tauBar D u₀ v₀ h₀ n).2.2 := by
  have hcan := isADMSeq_admSeq F fBar tauBar D u₀ v₀ h₀
  rw [isADMSeq_iff] at hadm hcan
  have strong : ∀ m, ∀ j ≤ m,
      uSeq j = (admSeq F fBar tauBar D u₀ v₀ h₀ j).1 ∧
      vSeq j = (admSeq F fBar tauBar D u₀ v₀ h₀ j).2.1 ∧
      hSeq j = (admSeq F fBar tauBar D u₀ v₀ h₀ j).2.2 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      refine ⟨?_, ?_, ?_⟩ <;> ext x y t
      · rw [(hadm.1 x y t).1, (hcan.1 x y t).1]
      · rw [(hadm.1 x y t).2.1, (hcan.1 x y t).2.1]
      · rw [(hadm.1 x y t).2.2, (hcan.1 x y t).2.2]
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · have hstep := admStepTriple_congr (F := F) (fBar := fBar) (tauBar := tauBar) (D := D)
          (fun i hi ↦ (ih i hi).1) (fun i hi ↦ (ih i hi).2.1) (fun i hi ↦ (ih i hi).2.2)
        have hhadm_step :
            (uSeq (k + 1), vSeq (k + 1), hSeq (k + 1)) =
              admStepTriple F fBar tauBar D uSeq vSeq hSeq k := by
          ext x y t
          · exact (hadm.2 k x y t).1
          · exact (hadm.2 k x y t).2.1
          · exact (hadm.2 k x y t).2.2
        have hcan_step :
            ((admSeq F fBar tauBar D u₀ v₀ h₀ (k + 1)).1,
             (admSeq F fBar tauBar D u₀ v₀ h₀ (k + 1)).2.1,
             (admSeq F fBar tauBar D u₀ v₀ h₀ (k + 1)).2.2) =
              admStepTriple F fBar tauBar D
                (fun i ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ i).1)
                (fun i ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ i).2.1)
                (fun i ↦ (admSeq F fBar tauBar D u₀ v₀ h₀ i).2.2) k := by
          ext x y t
          · exact (hcan.2 k x y t).1
          · exact (hcan.2 k x y t).2.1
          · exact (hcan.2 k x y t).2.2
        have heq := hhadm_step.trans (hstep.trans hcan_step.symm)
        exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
          congrArg (fun p ↦ p.2.2) heq⟩
  exact strong n n le_rfl

/-- Classical solution of the non-dimensional rotating shallow-water equations (`eq:SWE_non_dimen`,
`main.tex:57`) on a time domain `T : Set ℝ` with spatial differentiability and pointwise time
derivatives. -/
def IsSWESolutionOn (F fBar tauBar : ℝ) (D : ℝ → ℝ → ℝ) (T : Set ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y t, t ∈ T →
    DifferentiableAt ℝ (Function.uncurry fun a b ↦ u a b t) (x, y) ∧
    DifferentiableAt ℝ (Function.uncurry fun a b ↦ v a b t) (x, y) ∧
    DifferentiableAt ℝ (Function.uncurry fun a b ↦ h a b t) (x, y) ∧
    DifferentiableAt ℝ (Function.uncurry D) (x, y)) ∧
  (∀ x y t, t ∈ T →
    HasDerivAt (fun s ↦ u x y s)
      (-u x y t * dx (fun a b ↦ u a b t) x y -
        v x y t * dy (fun a b ↦ u a b t) x y -
        (1 / F ^ 2) * dx (fun a b ↦ h a b t) x y +
        fBar * v x y t - tauBar * u x y t) t ∧
    HasDerivAt (fun s ↦ v x y s)
      (-u x y t * dx (fun a b ↦ v a b t) x y -
        v x y t * dy (fun a b ↦ v a b t) x y -
        (1 / F ^ 2) * dy (fun a b ↦ h a b t) x y -
        fBar * u x y t - tauBar * v x y t) t ∧
    HasDerivAt (fun s ↦ h x y s)
      (-dx (fun a b ↦ u a b t * (D a b + h a b t)) x y -
        dy (fun a b ↦ v a b t * (D a b + h a b t)) x y) t)

/-- Unfolding equivalence for `IsSWESolutionOn`. -/
theorem isSWESolutionOn_iff (F fBar tauBar : ℝ) (D : ℝ → ℝ → ℝ) (T : Set ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsSWESolutionOn F fBar tauBar D T u v h ↔
      ((∀ x y t, t ∈ T →
        DifferentiableAt ℝ (Function.uncurry fun a b ↦ u a b t) (x, y) ∧
        DifferentiableAt ℝ (Function.uncurry fun a b ↦ v a b t) (x, y) ∧
        DifferentiableAt ℝ (Function.uncurry fun a b ↦ h a b t) (x, y) ∧
        DifferentiableAt ℝ (Function.uncurry D) (x, y)) ∧
      (∀ x y t, t ∈ T →
        HasDerivAt (fun s ↦ u x y s)
          (-u x y t * dx (fun a b ↦ u a b t) x y -
            v x y t * dy (fun a b ↦ u a b t) x y -
            (1 / F ^ 2) * dx (fun a b ↦ h a b t) x y +
            fBar * v x y t - tauBar * u x y t) t ∧
        HasDerivAt (fun s ↦ v x y s)
          (-u x y t * dx (fun a b ↦ v a b t) x y -
            v x y t * dy (fun a b ↦ v a b t) x y -
            (1 / F ^ 2) * dy (fun a b ↦ h a b t) x y -
            fBar * u x y t - tauBar * v x y t) t ∧
        HasDerivAt (fun s ↦ h x y s)
          (-dx (fun a b ↦ u a b t * (D a b + h a b t)) x y -
            dy (fun a b ↦ v a b t * (D a b + h a b t)) x y) t)) := by rfl

/-- Global classical solution of the rotating shallow-water equations (`eq:SWE_non_dimen`,
`main.tex:57`) on all `t : ℝ`. -/
def IsSWESolution (F fBar tauBar : ℝ) (D : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsSWESolutionOn F fBar tauBar D Set.univ u v h

/-- Unfolding equivalence for `IsSWESolution`. -/
theorem isSWESolution_iff (F fBar tauBar : ℝ) (D : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsSWESolution F fBar tauBar D u v h ↔
      IsSWESolutionOn F fBar tauBar D Set.univ u v h := by rfl

end Papers.arxiv_2304_14584
