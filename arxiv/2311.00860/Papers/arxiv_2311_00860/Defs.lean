module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuangdai Leng, Mallikarjun Shankar, Jeyan
   Thiyagalingam, "Zero Coordinate Shift: Whetted Automatic Differentiation for Physics-informed
   Operator Learning", arXiv:2311.00860 (v3), https://arxiv.org/abs/2311.00860v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Zero Coordinate Shift: Core Definitions and Adjoint Scalarization

Core mathematical definitions for Physics-Informed Neural Networks (PINNs), Physics-Informed
Neural Operators (PINOs), the Zero Coordinate Shift (ZCS) dummy-variable transformation, the
scalarized adjoint root `ω`, two-dimensional partial differential operators, and Algorithm 1
for computing the two-dimensional Laplacian via reverse-mode automatic differentiation.

## Main declarations

* `Papers.arxiv_2311_00860.pinnEval`: pointwise forward pass `u_j = f_θ(x_j)` for PINNs.
* `Papers.arxiv_2311_00860.pinoEval`: parameter-coordinate forward pass `u_{ij} = f_θ(p_i, x_j)`
  for PINOs.
* `Papers.arxiv_2311_00860.pinnSumField`: scalar root `∑_k f_θ(x_k)` for PINN reverse-mode AD.
* `Papers.arxiv_2311_00860.pinoLoopSumField`: per-parameter scalar root `∑_k f_θ(p_i, x_k)`
  for function-loop PINO reverse-mode AD.
* `Papers.arxiv_2311_00860.pinoDataVectSumField`: upscaled scalar root `∑_{i,j} f_θ(p_i, x_{ij})`
  for data-vectorised PINO reverse-mode AD.
* `Papers.arxiv_2311_00860.zcsShiftField`: ZCS shifted field `v_{ij}(z) = f_θ(p_i, x_j + z)`.
* `Papers.arxiv_2311_00860.zcsOmega`: scalarized ZCS root `ω(a, z) = ∑_{i,j} a_{ij} v_{ij}(z)`.
* `Papers.arxiv_2311_00860.partialX`, `Papers.arxiv_2311_00860.partialY`,
  `Papers.arxiv_2311_00860.partialXX`, `Papers.arxiv_2311_00860.partialYY`,
  `Papers.arxiv_2311_00860.partialXY`: first- and second-order partial derivatives on `ℝ × ℝ`.
* `Papers.arxiv_2311_00860.zcsOmega2D`: two-dimensional ZCS scalarized root with shifts
  `(z_x, z_y)`.
* `Papers.arxiv_2311_00860.loopLaplacianAlgorithm` and
  `Papers.arxiv_2311_00860.zcsLaplacianAlgorithm`: loop-based baseline and ZCS two-dimensional
  Laplacian procedures.

## Source correspondence

* Section 2.2 (`\label{sec:ad}`, `eq:pinn`, `eq:pino`, `eq:loop`, `eq:dvec`),
  `main.tex` lines 187–225.
* Section 2.3 (`\label{sec:method}`, `eq:z`, `eq:aij`),
  `main.tex` lines 227–316.
* Section 2.4, `main.tex` lines 329–365.
* Appendix A, `main.tex` lines 587–630.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00860

section ForwardPass

variable {ι ιp ιx : Type*} {P E F : Type*}

/-- Pointwise PINN forward pass `u_j = f_θ(x_j)` evaluated at collocation points `x : ι → E`. -/
def pinnEval (f : E → F) (x : ι → E) (j : ι) : F :=
  f (x j)

@[simp]
lemma pinnEval_apply (f : E → F) (x : ι → E) (j : ι) :
    pinnEval f x j = f (x j) := by rfl

lemma pinnEval_def (f : E → F) (x : ι → E) :
    pinnEval f x = fun j ↦ f (x j) := by rfl

/-- PINO forward pass `u_{ij} = f_θ(p_i, x_j)` over parameter index `i` and collocation
point index `j`. -/
def pinoEval (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) : F :=
  f (p i) (x j)

@[simp]
lemma pinoEval_apply (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    pinoEval f p x i j = f (p i) (x j) := by rfl

lemma pinoEval_def (f : P → E → F) (p : ιp → P) (x : ιx → E) :
    pinoEval f p x = fun i j ↦ f (p i) (x j) := by rfl

/-- Scalar sum of PINN outputs `∑ j, f(x_j)` used as the single root in reverse-mode AD. -/
def pinnSumField [Fintype ι] [AddCommMonoid F] (f : E → F) (x : ι → E) : F :=
  ∑ j : ι, f (x j)

@[simp]
lemma pinnSumField_apply [Fintype ι] [AddCommMonoid F] (f : E → F) (x : ι → E) :
    pinnSumField f x = ∑ j : ι, f (x j) := by rfl

/-- Per-parameter scalar sum `∑ j, f(p_i, x_j)` used in the function-loop PINO baseline. -/
def pinoLoopSumField [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x : ιx → E) : F :=
  ∑ j : ιx, f (p i) (x j)

@[simp]
lemma pinoLoopSumField_apply [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x : ιx → E) :
    pinoLoopSumField f p i x = ∑ j : ιx, f (p i) (x j) := by rfl

/-- Upscaled coordinate-indexed scalar sum `∑ (i, j), f(p_i, x̂_{ij})` used in the
data-vectorised PINO baseline. -/
def pinoDataVectSumField [Fintype ιp] [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (xHat : ιp × ιx → E) : F :=
  ∑ ij : ιp × ιx, f (p ij.1) (xHat ij)

@[simp]
lemma pinoDataVectSumField_apply [Fintype ιp] [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (xHat : ιp × ιx → E) :
    pinoDataVectSumField f p xHat = ∑ ij : ιp × ιx, f (p ij.1) (xHat ij) := by rfl

end ForwardPass

section ZCSCore

variable {ιp ιx : Type*} {P E F R : Type*}

/-- Zero Coordinate Shift (ZCS) shifted field `v_{ij}(z) := f_θ(p_i, x_j + z)` introducing
a single shared shift variable `z` across all parameters and collocation points. -/
def zcsShiftField [Add E] (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) (z : E) : F :=
  f (p i) (x j + z)

@[simp]
lemma zcsShiftField_apply [Add E] (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) (z : E) :
    zcsShiftField f p x i j z = f (p i) (x j + z) := by rfl

lemma zcsShiftField_def [Add E] (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) :
    zcsShiftField f p x i j = fun z ↦ f (p i) (x j + z) := by rfl

lemma zcsShiftField_zero [AddZeroClass E] (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) :
    zcsShiftField f p x i j 0 = pinoEval f p x i j := by
  simp [zcsShiftField, pinoEval]

/-- Scalarized ZCS root `ω(a, z) := ∑_{i,j} a_{ij} • v_{ij}(z)` aggregating the shifted
PINO outputs against arbitrary dummy adjoint weights `a : ιp × ιx → R`. -/
def zcsOmega [Fintype ιp] [Fintype ιx] [Add E] [Semiring R] [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R) (z : E) : F :=
  ∑ ij : ιp × ιx, a ij • zcsShiftField f p x ij.1 ij.2 z

@[simp]
lemma zcsOmega_apply [Fintype ιp] [Fintype ιx] [Add E] [Semiring R]
    [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R) (z : E) :
    zcsOmega f p x a z = ∑ ij : ιp × ιx, a ij • f (p ij.1) (x ij.2 + z) := by rfl

lemma zcsOmega_def [Fintype ιp] [Fintype ιx] [Add E] [Semiring R]
    [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R) :
    zcsOmega f p x a = fun z ↦ ∑ ij : ιp × ιx, a ij • f (p ij.1) (x ij.2 + z) := by rfl

lemma zcsOmega_zero [Fintype ιp] [Fintype ιx] [AddZeroClass E] [Semiring R]
    [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R) :
    zcsOmega f p x a 0 = ∑ ij : ιp × ιx, a ij • pinoEval f p x ij.1 ij.2 := by
  simp [zcsOmega]

lemma zcsOmega_update_eq [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [Add E] [Semiring R] [AddCommGroup F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R)
    (i : ιp) (j : ιx) (t : R) (z : E) :
    zcsOmega f p x (Function.update a (i, j) t) z =
      t • zcsShiftField f p x i j z +
        (zcsOmega f p x a z - a (i, j) • zcsShiftField f p x i j z) := by
  simp only [zcsOmega_apply, zcsShiftField_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
  have hrest :
      ∑ k ∈ Finset.univ.erase (i, j),
        Function.update a (i, j) t k • f (p k.1) (x k.2 + z) =
      ∑ k ∈ Finset.univ.erase (i, j), a k • f (p k.1) (x k.2 + z) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]
  abel

/-- Differentiating the scalarized root `ω` with respect to the dummy weight `a_{ij}`
recovers `v_{ij}(z)` (`∂ω / ∂a_{ij} = v_{ij}`). -/
lemma hasDerivAt_zcsOmega_update [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [Add E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (z : E) :
    HasDerivAt (fun t : ℝ ↦ zcsOmega f p x (Function.update a (i, j) t) z)
      (zcsShiftField f p x i j z) (a (i, j)) := by
  have hfun : (fun t : ℝ ↦ zcsOmega f p x (Function.update a (i, j) t) z) =
      fun t : ℝ ↦ t • zcsShiftField f p x i j z +
        (zcsOmega f p x a z - a (i, j) • zcsShiftField f p x i j z) :=
    funext fun t ↦ zcsOmega_update_eq f p x a i j t z
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ t • zcsShiftField f p x i j z)
      ((1 : ℝ) • zcsShiftField f p x i j z) (a (i, j)) :=
    (hasDerivAt_id (a (i, j))).smul_const (zcsShiftField f p x i j z)
  rw [one_smul] at hlin
  exact hlin.add_const _

/-- Equation (`eq:aij`): partial derivative of the scalarized ZCS root `ω` with respect to
`a_{ij}` evaluates to `v_{ij}(z)`. -/
lemma deriv_zcsOmega_update [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [Add E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (z : E) :
    deriv (fun t : ℝ ↦ zcsOmega f p x (Function.update a (i, j) t) z) (a (i, j)) =
      zcsShiftField f p x i j z :=
  (hasDerivAt_zcsOmega_update f p x a i j z).deriv

/-- Because `ω` is affine in `a_{ij}`, its second partial derivative with respect to `a_{ij}`
vanishes identically (`∂²ω / ∂a_{ij}² = 0`). -/
lemma iteratedDeriv_two_zcsOmega_update [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [Add E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (t : ℝ) (z : E) :
    iteratedDeriv (2 : ℕ) (fun s : ℝ ↦ zcsOmega f p x (Function.update a (i, j) s) z) t = 0 := by
  have hfun : (fun s : ℝ ↦ zcsOmega f p x (Function.update a (i, j) s) z) =
      fun s : ℝ ↦ s • zcsShiftField f p x i j z +
        (zcsOmega f p x a z - a (i, j) • zcsShiftField f p x i j z) :=
    funext fun s ↦ zcsOmega_update_eq f p x a i j s z
  have hderiv : deriv (fun s : ℝ ↦ zcsOmega f p x (Function.update a (i, j) s) z) =
      fun _ : ℝ ↦ zcsShiftField f p x i j z := by
    ext s
    rw [hfun]
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • zcsShiftField f p x i j z)
        ((1 : ℝ) • zcsShiftField f p x i j z) s :=
      (hasDerivAt_id s).smul_const (zcsShiftField f p x i j z)
    rw [one_smul] at hlin
    exact (hlin.add_const _).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact deriv_const t (zcsShiftField f p x i j z)

end ZCSCore

section TwoDimOperators

variable {ιp ιx : Type*} {P F : Type*}

/-- First-order partial derivative `∂u / ∂x` on `ℝ × ℝ`. -/
noncomputable def partialX [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) : F :=
  deriv (fun ξ : ℝ ↦ u (ξ, y)) x

@[simp]
lemma partialX_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) :
    partialX u x y = deriv (fun ξ : ℝ ↦ u (ξ, y)) x := by rfl

/-- First-order partial derivative `∂u / ∂y` on `ℝ × ℝ`. -/
noncomputable def partialY [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) : F :=
  deriv (fun η : ℝ ↦ u (x, η)) y

@[simp]
lemma partialY_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) :
    partialY u x y = deriv (fun η : ℝ ↦ u (x, η)) y := by rfl

/-- Second-order pure partial derivative `∂²u / ∂x²` on `ℝ × ℝ`. -/
noncomputable def partialXX [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) : F :=
  iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x

@[simp]
lemma partialXX_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) :
    partialXX u x y = iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x := by rfl

/-- Second-order pure partial derivative `∂²u / ∂y²` on `ℝ × ℝ`. -/
noncomputable def partialYY [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) : F :=
  iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (x, η)) y

@[simp]
lemma partialYY_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) :
    partialYY u x y = iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (x, η)) y := by rfl

/-- Second-order mixed partial derivative `∂²u / (∂x ∂y)` on `ℝ × ℝ`. -/
noncomputable def partialXY [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) : F :=
  deriv (fun ξ : ℝ ↦ partialY u ξ y) x

@[simp]
lemma partialXY_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (x y : ℝ) :
    partialXY u x y = deriv (fun ξ : ℝ ↦ deriv (fun η : ℝ ↦ u (ξ, η)) y) x := by rfl

/-- Two-dimensional ZCS shifted field `v_{ij}(z_x, z_y) := f_θ(p_i, (x_j + z_x, y_j + z_y))`. -/
def zcsShiftField2D (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (i : ιp) (j : ιx) (zx zy : ℝ) : F :=
  f (p i) (x j + zx, y j + zy)

@[simp]
lemma zcsShiftField2D_apply (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (i : ιp) (j : ιx) (zx zy : ℝ) :
    zcsShiftField2D f p x y i j zx zy = f (p i) (x j + zx, y j + zy) := by rfl

lemma zcsShiftField2D_zero (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (i : ιp) (j : ιx) :
    zcsShiftField2D f p x y i j 0 0 = pinoEval f p (fun k ↦ (x k, y k)) i j := by
  simp [zcsShiftField2D, pinoEval]

/-- Two-dimensional scalarized ZCS root `ω(a, z_x, z_y) = ∑_{i,j} a_{ij} v_{ij}(z_x, z_y)`. -/
def zcsOmega2D [Fintype ιp] [Fintype ιx] [AddCommMonoid F] [Module ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (zx zy : ℝ) : F :=
  ∑ ij : ιp × ιx, a ij • zcsShiftField2D f p x y ij.1 ij.2 zx zy

@[simp]
lemma zcsOmega2D_apply [Fintype ιp] [Fintype ιx] [AddCommMonoid F] [Module ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (zx zy : ℝ) :
    zcsOmega2D f p x y a zx zy =
      ∑ ij : ιp × ιx, a ij • f (p ij.1) (x ij.2 + zx, y ij.2 + zy) := by rfl

/-- First-order `x`-derivative vector `q_k = ∂(∑_m u_{im}) / ∂x_k` in the loop-based
Laplacian baseline (Algorithm 1, baseline line 4). -/
noncomputable def loopGradX [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (k : ιx) : F :=
  deriv (fun ξ : ℝ ↦ ∑ m : ιx, f (p i) (Function.update x k ξ m, y m)) (x k)

@[simp]
lemma loopGradX_apply [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (k : ιx) :
    loopGradX f p x y i k =
      deriv (fun ξ : ℝ ↦ ∑ m : ιx, f (p i) (Function.update x k ξ m, y m)) (x k) := by rfl

/-- First-order `y`-derivative vector `r_k = ∂(∑_m u_{im}) / ∂y_k` in the loop-based
Laplacian baseline (Algorithm 1, baseline line 4). -/
noncomputable def loopGradY [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (k : ιx) : F :=
  deriv (fun η : ℝ ↦ ∑ m : ιx, f (p i) (x m, Function.update y k η m)) (y k)

@[simp]
lemma loopGradY_apply [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (k : ιx) :
    loopGradY f p x y i k =
      deriv (fun η : ℝ ↦ ∑ m : ιx, f (p i) (x m, Function.update y k η m)) (y k) := by rfl

/-- Loop-based baseline computation of the two-dimensional Laplacian `u_{xx} + u_{yy}`
(Algorithm 1, baseline lines 1–6). -/
noncomputable def loopLaplacianAlgorithm [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx) : F :=
  let s := deriv (fun ξ : ℝ ↦ ∑ k : ιx, loopGradX f p (Function.update x j ξ) y i k) (x j)
  let t := deriv (fun η : ℝ ↦ ∑ k : ιx, loopGradY f p x (Function.update y j η) i k) (y j)
  s + t

lemma loopLaplacianAlgorithm_def [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx) :
    loopLaplacianAlgorithm f p x y i j =
      deriv (fun ξ : ℝ ↦ ∑ k : ιx, loopGradX f p (Function.update x j ξ) y i k) (x j) +
      deriv (fun η : ℝ ↦ ∑ k : ιx, loopGradY f p x (Function.update y j η) i k) (y j) := by rfl

/-- ZCS algorithm for computing the two-dimensional Laplacian `u_{xx} + u_{yy}` by
reverse-mode AD with scalar shifts `z_x, z_y` and unit dummy weights `a_{ij} = 1`
(Algorithm 1, ZCS steps 1–10). -/
noncomputable def zcsLaplacianAlgorithm [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx) : F :=
  let a0 : ιp × ιx → ℝ := fun _ ↦ 1
  let q := fun (a : ιp × ιx → ℝ) (zx zy : ℝ) ↦
    deriv (fun ξ : ℝ ↦ zcsOmega2D f p x y a ξ zy) zx
  let r := fun (a : ιp × ιx → ℝ) (zx zy : ℝ) ↦
    deriv (fun η : ℝ ↦ zcsOmega2D f p x y a zx η) zy
  let s := fun (a : ιp × ιx → ℝ) ↦ deriv (fun ξ : ℝ ↦ q a ξ 0) 0
  let t := fun (a : ιp × ιx → ℝ) ↦ deriv (fun η : ℝ ↦ r a 0 η) 0
  let g := fun (a : ιp × ιx → ℝ) ↦ s a + t a
  deriv (fun τ : ℝ ↦ g (Function.update a0 (i, j) τ)) (a0 (i, j))

lemma zcsLaplacianAlgorithm_def [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx) :
    zcsLaplacianAlgorithm f p x y i j =
      let a0 : ιp × ιx → ℝ := fun _ ↦ 1
      deriv (fun τ : ℝ ↦
        deriv (fun ξ : ℝ ↦
          deriv (fun ξ' : ℝ ↦ zcsOmega2D f p x y (Function.update a0 (i, j) τ) ξ' 0) ξ) 0 +
        deriv (fun η : ℝ ↦
          deriv (fun η' : ℝ ↦ zcsOmega2D f p x y (Function.update a0 (i, j) τ) 0 η') η) 0)
        (a0 (i, j)) := by rfl

end TwoDimOperators

end Papers.arxiv_2311_00860

end
