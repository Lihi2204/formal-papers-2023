module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Appendix A Kernel Examples and Errata Repairs (`arXiv:2311.12624v1`)

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the seven kernel families listed in Appendix A of Boumediene Hamzi, Marcus Hutter, and Houman
Owhadi, *"Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel
Learning"* (`arXiv:2311.12624v1`, lines 474–482), establishing positive semidefiniteness, strict
positive definiteness (or failure thereof), and compiling counterexamples and repairs for
Examples (6) and (7):

1. **Example (1) — Constant kernel** $K(x, y) = k$: positive semidefinite for $k \ge 0$ (in
   particular $k > 0$), and never strictly positive definite on any nontrivial domain or subset.
2. **Example (2) — Linear kernel** $K(x, y) = \langle x, y \rangle_{\mathbb{R}}$ on
   $\mathbb{R}^n$: positive semidefinite for all $n$, and never strictly positive definite when
   $n > 0$ (even on the compact unit ball $\overline{B}(0, 1)$, witnessed by $0$ and $e_0$).
3. **Example (3) — Polynomial kernel** $K(x, y) = (1 + \langle x, y \rangle_{\mathbb{R}})^d$ on
   $\mathbb{R}^n$: positive semidefinite for all $n, d \in \mathbb{N}$ (in particular $d \ge 1$).
4. **Example (5) — Gaussian kernel**
   $K(x, y) = \exp(-\|x - y\|_2^2 / \sigma^2)$ on $\mathbb{R}^n$: positive semidefinite for all
   $\sigma \in \mathbb{R}$, and strictly positive definite for all $\sigma \ne 0$ (proved via the
   characteristic function of an $n$-fold product of centered real Gaussian measures).
5. **Example (4) — Laplace kernel**
   $K(x, y) = \exp(-\|x - y\|_2 / \sigma)$ on $\mathbb{R}^n$: positive semidefinite and strictly
   positive definite for all $\sigma > 0$, deduced from the Gaussian kernel via the Gaussian
   scale-mixture integral identity
   $$\int_0^\infty \mathrm{e}^{-s^2 - a^2 / (4 s^2)}\,\mathrm{d}s
     = \frac{\sqrt{\pi}}{2}\,\mathrm{e}^{-a} \qquad (a \ge 0).$$
6. **Example (6) — Squared-distance triangular kernel erratum and repairs**:
   - *Disproof*: The paper's formula $K(x, y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma^2\}$ fails
     positive semidefiniteness already in dimension $n = 1$ on the compact unit interval
     $\overline{B}(0, 1) \subset \mathbb{R}^1$ at $\sigma = 1$ (3-node witness $0, 1/2, 1$ with
     weights $(2, -3, 2)$ giving quadratic form $-1 < 0$).
   - *Repairs*: Both the 1D triangular tent kernel $\max\{0, 1 - |x - y| / \sigma\}$ ($\sigma > 0$,
     proved both positive semidefinite and strictly positive definite via Pólya's criterion and
     Wendland's $L^1$ theorem) and the $n$-dimensional compactly supported radial ball-overlap
     kernel $\mathrm{vol}(B(x, r) \cap B(y, r))$ ($r > 0$, proved both positive semidefinite and
     strictly positive definite via $L^2$ indicator overlaps) are genuine reproducing kernels.
7. **Example (7) — Radial locally periodic kernel erratum and repairs**:
   - *Disproof*: The paper's radial formula
     $K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2)
     \exp(-\|x - y\|_2^2 / \ell^2)$ fails positive semidefiniteness in dimension $n = 2$ on the
     compact unit disk $\overline{B}(0, 1) \subset \mathbb{R}^2$ at $\sigma = 1, \ell = 2, p = 1$
     (5-node witness $(0,0), (\pm 1, 0), (0, \pm 1)$ with weights $(-3, 1, 1, 1, 1)$).
   - *Repairs*: In dimension $n = 1$, the locally periodic kernel is both positive semidefinite and
     strictly positive definite for all $\sigma, \ell, p > 0$; in arbitrary dimension $n$, the
     coordinatewise product locally periodic kernel
     $\prod_{k=1}^n K_1(x_k, y_k; \sigma_k, \ell_k, p_k)$ is both positive semidefinite and
     strictly positive definite.

## Main declarations

* `Papers.arxiv_2311_12624.constKernel`, `posSemidef_constKernel`,
  `not_isStrictlyPosDef_constKernel`.
* `Papers.arxiv_2311_12624.linearKernel`, `posSemidef_linearKernel`,
  `not_isStrictlyPosDef_linearKernel`.
* `Papers.arxiv_2311_12624.polyKernel`, `posSemidef_polyKernel`.
* `Papers.arxiv_2311_12624.gaussianKernel`, `posSemidef_gaussianKernel`,
  `isStrictlyPosDef_gaussianKernel`.
* `Papers.arxiv_2311_12624.laplaceKernel`, `exp_neg_eq_integral_gaussian`,
  `posSemidef_laplaceKernel`, `isStrictlyPosDef_laplaceKernel`.
* `Papers.arxiv_2311_12624.paperTriangularKernel`,
  `not_posSemidef_paperTriangularKernel_finOne`,
  `not_posSemidef_paperTriangularKernel_finOne_on_closedBall`, `tentKernel1D`, `tentKernelFinOne`,
  `posSemidef_tentKernel_finOne`, `isStrictlyPosDef_tentKernel_finOne`, `ballOverlapKernel`,
  `posSemidef_ballOverlapKernel`, `isStrictlyPosDef_ballOverlapKernel`.
* `Papers.arxiv_2311_12624.paperLocallyPeriodicKernel`,
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo`,
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall`,
  `posSemidef_paperLocallyPeriodicKernel_finOne`,
  `isStrictlyPosDef_paperLocallyPeriodicKernel_finOne`, `productLocallyPeriodicKernel`,
  `posSemidef_productLocallyPeriodicKernel`, `isStrictlyPosDef_productLocallyPeriodicKernel`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex`, Appendix A, lines 474–482:
  - Example (1) (line 475): `constKernel`
  - Example (2) (line 476): `linearKernel`
  - Example (3) (line 477): `polyKernel`
  - Example (4) (line 478): `laplaceKernel`
  - Example (5) (line 479): `gaussianKernel`
  - Example (6) (line 480): `paperTriangularKernel` (erratum), `tentKernel1D`, `tentKernelFinOne`,
    `ballOverlapKernel` (repairs)
  - Example (7) (line 481): `paperLocallyPeriodicKernel` (erratum in $n \ge 2$, valid in $n = 1$),
    `productLocallyPeriodicKernel` (repair in arbitrary $n$).

## Formalization Notes

* **Appendix A, Example (6) (line 480)**: Claims $K(x, y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma^2\}$
  ($\sigma > 0$) on a compact domain $\mathcal{X} \subset \mathbb{R}^n$ is a reproducing kernel.
  Disproved on $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^1$ at $\sigma = 1$ by
  `not_posSemidef_paperTriangularKernel_finOne_on_closedBall`.
* **Appendix A, Example (7) (line 481)**: Claims
  $K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2)\exp(-\|x - y\|_2^2 / \ell^2)$
  ($\sigma, \ell, p > 0$) on a compact domain $\mathcal{X} \subset \mathbb{R}^n$ is a reproducing
  kernel. While true for $n = 1$ (`posSemidef_paperLocallyPeriodicKernel_finOne`), it fails
  positive semidefiniteness for $n \ge 2$, disproved on
  $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^2$ at $\sigma = 1, \ell = 2, p = 1$ by
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall`.
-/

public section

set_option linter.style.longFile 1700

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2311_12624

/-! ### Helper lemmas on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` -/

private def toFinOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma toFinOne_injective : Function.Injective toFinOne :=
  fun _ _ hab ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab

private lemma norm_sub_finOne (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

private lemma norm_sub_toFinOne (a b : ℝ) :
    ‖toFinOne a - toFinOne b‖ = |a - b| :=
  norm_sub_finOne (toFinOne a) (toFinOne b)

private lemma norm_finTwo (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma sub_finTwo (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d] = !₂[a - c, b - d] := by
  ext i
  fin_cases i <;> simp

/-! ### Constant kernel -/

section ConstantKernel

/-- Constant kernel: `constKernel k x y = k`. -/
@[expose] def constKernel {X : Type*} (k : ℝ) (_ _ : X) : ℝ := k

/-- Definitional unfolding of `constKernel`. -/
theorem constKernel_def {X : Type*} (k : ℝ) :
    constKernel (X := X) k = fun _ _ ↦ k := rfl

/-- Pointwise evaluation formula for `constKernel`. -/
@[simp, grind =]
theorem constKernel_apply {X : Type*} (k : ℝ) (x y : X) :
    constKernel k x y = k := rfl

/-- For `0 ≤ k`, the constant kernel `constKernel k` is positive semidefinite on any type `X`. -/
theorem posSemidef_constKernel {X : Type*} {k : ℝ} (hk : 0 ≤ k) :
    Matrix.PosSemidef (constKernel (X := X) k) :=
  TauCeti.posSemidef_const_of_nonneg hk

/-- For `0 < k`, the constant kernel `constKernel k` is positive semidefinite on any type `X`. -/
theorem posSemidef_constKernel_of_pos {X : Type*} {k : ℝ} (hk : 0 < k) :
    Matrix.PosSemidef (constKernel (X := X) k) :=
  posSemidef_constKernel hk.le

/-- For `0 ≤ k`, the restriction of `constKernel k` to any subset `S ⊆ X` is positive
semidefinite. -/
theorem posSemidef_constKernel_on {X : Type*} (S : Set X) {k : ℝ} (hk : 0 ≤ k) :
    Matrix.PosSemidef (fun x y : S ↦ constKernel k x.1 y.1) :=
  (posSemidef_constKernel hk).submatrix Subtype.val

/-- On any nontrivial domain `X`, the constant kernel `constKernel k` is not strictly positive
definite. -/
theorem not_isStrictlyPosDef_constKernel {X : Type*} [Nontrivial X] (k : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (constKernel (X := X) k) :=
  Matrix.not_isStrictlyPosDef_const k

/-- On any nontrivial subset `S ⊆ X`, the restriction of `constKernel k` is not strictly positive
definite. -/
theorem not_isStrictlyPosDef_constKernel_on {X : Type*} (S : Set X) [Nontrivial S] (k : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (fun x y : S ↦ constKernel k x.1 y.1) :=
  Matrix.not_isStrictlyPosDef_const k

end ConstantKernel

/-! ### Linear kernel -/

section LinearKernel

/-- Linear kernel: `linearKernel x y = ⟪x, y⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def linearKernel {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪x, y⟫_ℝ

/-- Definitional unfolding of `linearKernel`. -/
theorem linearKernel_def {n : ℕ} :
    linearKernel (n := n) = fun x y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ := rfl

/-- Pointwise evaluation formula for `linearKernel`. -/
@[simp, grind =]
theorem linearKernel_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    linearKernel x y = ⟪x, y⟫_ℝ := rfl

/-- The linear kernel `linearKernel` is positive semidefinite on `EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_linearKernel (n : ℕ) :
    Matrix.PosSemidef (linearKernel (n := n)) :=
  TauCeti.posSemidef_gram ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- The restriction of `linearKernel` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is positive
semidefinite. -/
theorem posSemidef_linearKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    Matrix.PosSemidef (fun x y : S ↦ linearKernel x.1 y.1) :=
  (posSemidef_linearKernel n).submatrix Subtype.val

/-- For `0 < n`, `linearKernel` is not strictly positive definite on `EuclideanSpace ℝ (Fin n)`,
witnessed by `0` and the first standard basis vector `e₀`. -/
theorem not_isStrictlyPosDef_linearKernel {n : ℕ} (hn : 0 < n) :
    ¬ Matrix.IsStrictlyPosDef (linearKernel (n := n)) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hne : (0 : EuclideanSpace ℝ (Fin n)) ≠ e₀ := fun heq ↦ by
    have h0 : (0 : ℝ) = e₀ ⟨0, hn⟩ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) heq
    simp [e₀] at h0
  let x : Fin 2 → EuclideanSpace ℝ (Fin n) := ![0, e₀]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hc : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp h).2 2 x hx ![1, 0] hc
  simp [x, Fin.sum_univ_two] at hpos

/-- For `0 < n`, the restriction of `linearKernel` to the compact unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` is not strictly positive definite. -/
theorem not_isStrictlyPosDef_linearKernel_on_closedBall {n : ℕ} (hn : 0 < n) :
    ¬ Matrix.IsStrictlyPosDef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ linearKernel x.1 y.1) := by
  intro h
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := Metric.mem_closedBall_self zero_le_one
  have he₀_mem : e₀ ∈ S := by rw [Metric.mem_closedBall, dist_zero_right]; simp [e₀]
  have hne : (⟨0, h0_mem⟩ : S) ≠ ⟨e₀, he₀_mem⟩ := fun heq ↦ by
    have h0 : (0 : ℝ) = e₀ ⟨0, hn⟩ := congrArg (fun v : S ↦ v.1 ⟨0, hn⟩) heq
    simp [e₀] at h0
  let x : Fin 2 → S := ![⟨0, h0_mem⟩, ⟨e₀, he₀_mem⟩]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hc : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := (Matrix.isStrictlyPosDef_iff_sum_pos.mp h).2 2 x hx ![1, 0] hc
  simp [x, Fin.sum_univ_two] at hpos

end LinearKernel

/-! ### Polynomial kernel -/

section PolynomialKernel

/-- Polynomial kernel: `polyKernel d x y = (1 + ⟪x, y⟫_ℝ) ^ d` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def polyKernel {n : ℕ} (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ⟪x, y⟫_ℝ) ^ d

/-- Definitional unfolding of `polyKernel`. -/
theorem polyKernel_def {n : ℕ} (d : ℕ) :
    polyKernel (n := n) d = fun x y : EuclideanSpace ℝ (Fin n) ↦ (1 + ⟪x, y⟫_ℝ) ^ d := rfl

/-- Pointwise evaluation formula for `polyKernel`. -/
@[simp, grind =]
theorem polyKernel_apply {n : ℕ} (d : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    polyKernel d x y = (1 + ⟪x, y⟫_ℝ) ^ d := rfl

/-- For every `n, d : ℕ` (including `1 ≤ d`), `polyKernel d` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_polyKernel (n d : ℕ) :
    Matrix.PosSemidef (polyKernel (n := n) d) := by
  have heq : polyKernel (n := n) d = RKHS.polyKernel 1 1 d := by ext x y; simp [add_comm]
  exact heq ▸ RKHS.posSemidef_polyKernel zero_le_one zero_le_one d

/-- The restriction of `polyKernel d` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is positive
semidefinite. -/
theorem posSemidef_polyKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (d : ℕ) :
    Matrix.PosSemidef (fun x y : S ↦ polyKernel d x.1 y.1) :=
  (posSemidef_polyKernel n d).submatrix Subtype.val

end PolynomialKernel

/-! ### Gaussian kernel -/

section GaussianKernel

/-- Gaussian kernel: `gaussianKernel σ x y = Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def gaussianKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2)

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def {n : ℕ} (σ : ℝ) :
    gaussianKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- Pointwise evaluation formula for `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x y = Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2) := rfl

private lemma neg_norm_sub_sq_div_eq {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    - ‖x - y‖ ^ 2 / σ ^ 2 =
      - ‖x‖ ^ 2 / σ ^ 2 + 2 * ⟪σ⁻¹ • x, σ⁻¹ • y⟫_ℝ + - ‖y‖ ^ 2 / σ ^ 2 := by
  rw [norm_sub_sq_real x y, real_inner_smul_left, real_inner_smul_right]
  have hinv : σ⁻¹ * (σ⁻¹ * ⟪x, y⟫_ℝ) = ⟪x, y⟫_ℝ / σ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [hinv]; ring

/-- For every `n : ℕ` and `σ : ℝ`, `gaussianKernel σ` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_gaussianKernel (n : ℕ) (σ : ℝ) :
    Matrix.PosSemidef (gaussianKernel (n := n) σ) := by
  let K₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ Real.exp (2 * ⟪σ⁻¹ • x, σ⁻¹ • y⟫_ℝ)
  have hK₁ : Matrix.PosSemidef K₁ :=
    ((TauCeti.posSemidef_gram ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ σ⁻¹ • x)).smul
      (a := (2 : ℝ)) zero_le_two).real_exp
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (- ‖x‖ ^ 2 / σ ^ 2)
  have hK₂ : Matrix.PosSemidef (fun x y ↦ g x * g y) := by
    simpa only [star_trivial] using TauCeti.posSemidef_rankOne g
  have heq : gaussianKernel (n := n) σ = fun x y ↦ K₁ x y * (g x * g y) := by
    ext x y
    rw [gaussianKernel_apply, neg_norm_sub_sq_div_eq, Real.exp_add, Real.exp_add]
    dsimp [K₁, g]; ring
  exact heq ▸ hK₁.hadamard hK₂

/-- The restriction of `gaussianKernel σ` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is
positive semidefinite. -/
theorem posSemidef_gaussianKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (σ : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ gaussianKernel σ x.1 y.1) :=
  (posSemidef_gaussianKernel n σ).submatrix Subtype.val

/-- For every `n : ℕ` and `σ ≠ 0` (in particular `σ > 0`), `gaussianKernel σ` is strictly
positive definite on `EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_gaussianKernel (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (gaussianKernel (n := n) σ) := by
  let v : ℝ≥0 := ⟨2 / σ ^ 2, by positivity⟩
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact div_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  have hγ_open : γ.IsOpenPosMeasure := ⟨fun U hU hU_ne hγU ↦
    hU.measure_ne_zero MeasureTheory.volume hU_ne
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv hγU)⟩
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ γ)
  have hμ_pi_open : μ_pi.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hmeas : μ_pi (Metric.ball x r) ≠ 0 := by
      rw [ball_pi x hr, Measure.pi_pi, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hγ_open.open_pos (Metric.ball (x i) r) Metric.isOpen_ball
        ⟨x i, Metric.mem_ball_self hr⟩
    exact fun hU0 ↦ hmeas (measure_mono_null hball hU0)⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μ_pi.map (WithLp.toLp 2)
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_open : μ.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    rw [Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable hU.measurableSet]
    exact hμ_pi_open.open_pos (WithLp.toLp 2 ⁻¹' U)
      (hU.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)))
      ⟨WithLp.ofLp x, by simpa using hx⟩⟩
  have hchar : ∀ w : EuclideanSpace ℝ (Fin n),
      MeasureTheory.charFun μ w = ((Real.exp (- ‖w‖ ^ 2 / σ ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [MeasureTheory.charFun_apply,
      integral_map (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).aemeasurable (by fun_prop)]
    have hprod : (fun y : Fin n → ℝ ↦ Complex.exp (⟪WithLp.toLp 2 y, w⟫_ℝ * Complex.I)) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I) := by
      ext y
      rw [PiLp.inner_apply, ← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hpi_int :
        (∫ y : Fin n → ℝ, ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I)
          ∂Measure.pi (fun _ : Fin n ↦ γ)) =
        ∏ i : Fin n, ∫ t : ℝ, Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I) ∂γ :=
      MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun i t ↦ Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I))
    rw [hprod]
    change (∫ y : Fin n → ℝ, ∏ i : Fin n, Complex.exp (((w i * y i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin n ↦ γ)) = _
    rw [hpi_int]
    have hfac (i : Fin n) :
        (∫ t : ℝ, Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I) ∂γ) =
          Complex.exp (- (w i : ℂ) ^ 2 / (σ : ℂ) ^ 2) := by
      simp_rw [Complex.ofReal_mul]
      rw [← MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
      have hv_coe : ((v : ℝ) : ℂ) = 2 / (σ : ℂ) ^ 2 := by
        change ((2 / σ ^ 2 : ℝ) : ℂ) = _; push_cast; rfl
      rw [hv_coe]; simp; congr 1; ring
    simp_rw [hfac, ← Complex.exp_sum]
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    congr 1; push_cast
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  have hsub := (@TauCeti.isStrictlyPositiveDefiniteSub_charFun (EuclideanSpace ℝ (Fin n))
    _ _ _ _ μ hμ_fin hμ_open).re
  rw [TauCeti.isStrictlyPositiveDefiniteSub_iff] at hsub
  have heq : (fun x y : EuclideanSpace ℝ (Fin n) ↦
      ((MeasureTheory.charFun μ (x - y)).re : ℂ)) =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ (gaussianKernel σ x y : ℂ) := by
    ext x y; rw [hchar (x - y), Complex.ofReal_re, gaussianKernel_apply]
  rw [heq] at hsub
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hsub

/-- For every `n : ℕ` and `σ ≠ 0` (in particular `σ > 0`), the restriction of `gaussianKernel σ`
to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_gaussianKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ gaussianKernel σ x.1 y.1) :=
  (isStrictlyPosDef_gaussianKernel n hσ).comp_injective Subtype.val_injective

end GaussianKernel

/-! ### Laplace kernel -/

section LaplaceKernel

/-- Laplace kernel: `laplaceKernel σ x y = Real.exp (- ‖x - y‖ / σ)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def laplaceKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (- ‖x - y‖ / σ)

/-- Definitional unfolding of `laplaceKernel`. -/
theorem laplaceKernel_def {n : ℕ} (σ : ℝ) :
    laplaceKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (- ‖x - y‖ / σ) := rfl

/-- Pointwise evaluation formula for `laplaceKernel`. -/
@[simp, grind =]
theorem laplaceKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    laplaceKernel σ x y = Real.exp (- ‖x - y‖ / σ) := rfl

/-- Gaussian scale-mixture integral identity for exponential decay: for all `a ≥ 0`,
`∫ s in Set.Ioi 0, Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2)) = (√Real.pi / 2) * Real.exp (-a)`. -/
theorem exp_neg_eq_integral_gaussian {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2)) =
      (√Real.pi / 2) * Real.exp (-a) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      neg_zero, Real.exp_zero, mul_one]
    simpa using integral_gaussian_Ioi (1 : ℝ)
  · let f₁ : ℝ → ℝ := fun s ↦ Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2))
    let f₂ : ℝ → ℝ := fun s ↦ (a / (2 * s ^ 2)) * Real.exp (- s ^ 2 - a ^ 2 / (4 * s ^ 2))
    let φ₁ : ℝ → ℝ := fun s ↦ a / (2 * s)
    let φ₁' : ℝ → ℝ := fun s ↦ - a / (2 * s ^ 2)
    have hφ₁_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₁ (φ₁' s) (Set.Ioi 0) s :=
      fun s (hs : 0 < s) ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ (a / 2) * t⁻¹) ((a / 2) * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_inv hs.ne').const_mul (a / 2)
        rw [show (fun t : ℝ ↦ (a / 2) * t⁻¹) = φ₁ from funext fun t ↦ by dsimp [φ₁]; ring,
          show (a / 2) * (-(s ^ 2)⁻¹) = φ₁' s from by dsimp [φ₁']; ring] at hd
        exact hd.hasDerivWithinAt
    have hφ₁_inj : InjOn φ₁ (Set.Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
      dsimp [φ₁] at hxy; have h2 : 2 * x = 2 * y := by field_simp at hxy; linarith
      linarith
    have hφ₁_im : φ₁ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi, φ₁]
      exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ by positivity,
        fun hu ↦ ⟨a / (2 * u), by positivity, by field_simp⟩⟩
    have hpt₁ : ∀ s ∈ Set.Ioi (0 : ℝ), |φ₁' s| • f₁ (φ₁ s) = f₂ s :=
      fun s (hs : 0 < s) ↦ by
        have habs : |φ₁' s| = a / (2 * s ^ 2) := by
          dsimp [φ₁']; rw [abs_div, abs_neg, abs_of_pos ha_pos, abs_of_pos (by positivity)]
        have hcomp : f₁ (φ₁ s) = f₁ s := by
          dsimp [f₁, φ₁]; congr 1; field_simp; ring
        rw [smul_eq_mul, habs, hcomp]
    have hcov₁ : (∫ s in Set.Ioi (0 : ℝ), f₁ s) = ∫ s in Set.Ioi (0 : ℝ), f₂ s := by
      have him := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ₁_deriv hφ₁_inj f₁
      rw [hφ₁_im] at him
      exact him.trans (setIntegral_congr_fun measurableSet_Ioi hpt₁)
    have hf₁_int : IntegrableOn f₁ (Set.Ioi (0 : ℝ)) := by
      refine Integrable.mono' (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
        (by fun_prop : Measurable f₁).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by
        have : 0 ≤ a ^ 2 / (4 * s ^ 2) := by positivity
        rw [show (-1 : ℝ) * s ^ 2 = - s ^ 2 by ring]; linarith)
    have hf₂_int : IntegrableOn f₂ (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hφ₁_deriv hφ₁_inj f₁).mp (hφ₁_im.symm ▸ hf₁_int)).congr_fun
        hpt₁ measurableSet_Ioi
    let φ₂ : ℝ → ℝ := fun s ↦ s - a / (2 * s)
    let φ₂' : ℝ → ℝ := fun s ↦ 1 + a / (2 * s ^ 2)
    have hφ₂_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ₂ (φ₂' s) (Set.Ioi 0) s :=
      fun s (hs : 0 < s) ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ t - (a / 2) * t⁻¹) (1 - (a / 2) * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_id s).sub ((hasDerivAt_inv hs.ne').const_mul (a / 2))
        rw [show (fun t : ℝ ↦ t - (a / 2) * t⁻¹) = φ₂ from funext fun t ↦ by dsimp [φ₂]; ring,
          show 1 - (a / 2) * (-(s ^ 2)⁻¹) = φ₂' s from by dsimp [φ₂']; ring] at hd
        exact hd.hasDerivWithinAt
    have hφ₂_inj : InjOn φ₂ (Set.Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
      dsimp [φ₂] at hxy
      have hprod : (x - y) * (2 * x * y + a) = 0 := by field_simp at hxy; linarith
      rcases mul_eq_zero.mp hprod with hsub | hpos
      · linarith
      · exact absurd hpos (by positivity)
    have hφ₂_im : φ₂ '' Set.Ioi (0 : ℝ) = Set.univ := by
      ext u; simp only [mem_image, mem_Ioi, mem_univ, iff_true, φ₂]
      let r : ℝ := √(u ^ 2 + 2 * a)
      have hr_gt : |u| < r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      have hpos_num : 0 < u + r := by linarith [neg_abs_le u]
      refine ⟨(u + r) / 2, by positivity, ?_⟩
      have hr_sq : r ^ 2 = u ^ 2 + 2 * a := Real.sq_sqrt (by positivity)
      field_simp; linarith
    have hgauss_eq :
        (∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2)) = √Real.pi := by
      have him := integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hφ₂_deriv hφ₂_inj (fun u : ℝ ↦ Real.exp (- u ^ 2))
      rw [hφ₂_im, setIntegral_univ, show (∫ u : ℝ, Real.exp (- u ^ 2)) = √Real.pi by
        simpa using integral_gaussian (1 : ℝ)] at him
      rw [him]
      exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [smul_eq_mul, abs_of_pos (by dsimp [φ₂']; positivity)]
    have hsum_eq :
        2 * (∫ s in Set.Ioi (0 : ℝ), f₁ s) =
          Real.exp (-a) * ∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2) := by
      calc 2 * (∫ s in Set.Ioi (0 : ℝ), f₁ s)
          = (∫ s in Set.Ioi (0 : ℝ), f₁ s) + ∫ s in Set.Ioi (0 : ℝ), f₂ s := by
            rw [← hcov₁, two_mul]
        _ = ∫ s in Set.Ioi (0 : ℝ), (f₁ s + f₂ s) := (integral_add hf₁_int hf₂_int).symm
        _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a) * (φ₂' s * Real.exp (- (φ₂ s) ^ 2)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            dsimp [f₁, f₂, φ₂, φ₂']
            rw [show - s ^ 2 - a ^ 2 / (4 * s ^ 2) = -a + - (s - a / (2 * s)) ^ 2 by
              field_simp; ring, Real.exp_add]
            ring
        _ = Real.exp (-a) * ∫ s in Set.Ioi (0 : ℝ), φ₂' s * Real.exp (- (φ₂ s) ^ 2) :=
            integral_const_mul _ _
    rw [hgauss_eq] at hsum_eq
    linarith

/-- Scale-mixture representation of `laplaceKernel σ` in terms of `gaussianKernel (2 * s * σ)`
for `σ > 0`. -/
theorem laplaceKernel_eq_integral_gaussian {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (√Real.pi / 2) * laplaceKernel σ x y =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y := by
  have hid := exp_neg_eq_integral_gaussian (a := ‖x - y‖ / σ) (by positivity)
  rw [laplaceKernel_apply, neg_div, ← hid]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [gaussianKernel_apply, ← Real.exp_add]
  congr 1; field_simp; ring

private lemma integrableOn_gaussianKernel_scale {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y)
      (Set.Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq zero_lt_one).integrableOn ?_ ?_
  · simp_rw [gaussianKernel_apply]
    exact (by fun_prop : Measurable fun s : ℝ ↦
      Real.exp (- s ^ 2) * Real.exp (- ‖x - y‖ ^ 2 / (2 * s * σ) ^ 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hnonneg : 0 ≤ Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) x y := by
      rw [gaussianKernel_apply]; positivity
    rw [Real.norm_of_nonneg hnonneg, gaussianKernel_apply]
    have hle : Real.exp (- ‖x - y‖ ^ 2 / (2 * s * σ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
    simpa using mul_le_of_le_one_right (Real.exp_pos _).le hle

private lemma laplaceKernel_quadForm_eq_integral {n m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ) :
    (√Real.pi / 2) * (∑ i, ∑ j, c i * laplaceKernel σ (x i) (x j) * c j) =
      ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (- s ^ 2) *
          (∑ i, ∑ j, c i * gaussianKernel (2 * s * σ) (x i) (x j) * c j) := by
  have hint (i j : Fin m) :
      IntegrableOn (fun s : ℝ ↦ c i * c j *
        (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_gaussianKernel_scale σ (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : Fin m) :
      (√Real.pi / 2) * (c i * laplaceKernel σ (x i) (x j) * c j) =
        ∫ s in Set.Ioi (0 : ℝ), c i * c j *
          (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) := by
    calc (√Real.pi / 2) * (c i * laplaceKernel σ (x i) (x j) * c j)
        = (c i * c j) * ((√Real.pi / 2) * laplaceKernel σ (x i) (x j)) := by ring
      _ = (c i * c j) * ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j) := by
          rw [laplaceKernel_eq_integral_gaussian hσ]
      _ = ∫ s in Set.Ioi (0 : ℝ), c i * c j *
            (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) :=
          (integral_const_mul _ _).symm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every `n : ℕ` and `σ > 0`, `laplaceKernel σ` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_laplaceKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (laplaceKernel (n := n) σ) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [laplaceKernel_apply, norm_sub_rev]
  · simp only [star_trivial]
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hq : (∑ i : ι, ∑ j : ι, c i * laplaceKernel σ (x i) (x j) * c j) =
        ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          (c ∘ e) i * laplaceKernel σ ((x ∘ e) i) ((x ∘ e) j) * (c ∘ e) j := by
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ (e.sum_comp _).symm
    rw [hq]
    have hpi : 0 < √Real.pi / 2 := div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two
    have hint : 0 ≤ (√Real.pi / 2) *
        (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          (c ∘ e) i * laplaceKernel σ ((x ∘ e) i) ((x ∘ e) j) * (c ∘ e) j) := by
      rw [laplaceKernel_quadForm_eq_integral hσ (x ∘ e) (c ∘ e)]
      refine integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le ?_
      simpa using (TauCeti.posSemidef_iff_finite_sum.mp
        (posSemidef_gaussianKernel n (2 * s * σ))).2 (x ∘ e) (c ∘ e)
    exact nonneg_of_mul_nonneg_right hint hpi

/-- For every `n : ℕ` and `σ > 0`, the restriction of `laplaceKernel σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_laplaceKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (fun x y : S ↦ laplaceKernel σ x.1 y.1) :=
  (posSemidef_laplaceKernel n hσ).submatrix Subtype.val

/-- For every `n : ℕ` and `σ > 0`, `laplaceKernel σ` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_laplaceKernel (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (laplaceKernel (n := n) σ) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [laplaceKernel_apply, norm_sub_rev]
  · have hpi : 0 < √Real.pi / 2 := div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two
    let g : ℝ → ℝ := fun s ↦
      Real.exp (- s ^ 2) * (∑ i : Fin m, ∑ j : Fin m,
        c i * gaussianKernel (2 * s * σ) (x i) (x j) * c j)
    have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun s ↦
      mul_nonneg (Real.exp_pos _).le <| by
        simpa using (TauCeti.posSemidef_iff_finite_sum.mp
          (posSemidef_gaussianKernel n (2 * s * σ))).2 x c
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
      have hterm (i j : Fin m) :
          IntegrableOn (fun s : ℝ ↦ c i * c j *
            (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)))
            (Set.Ioi (0 : ℝ)) :=
        (integrableOn_gaussianKernel_scale σ (x i) (x j)).const_mul (c i * c j)
      have heq : g = fun s : ℝ ↦ ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * (Real.exp (- s ^ 2) * gaussianKernel (2 * s * σ) (x i) (x j)) := by
        ext s; dsimp [g]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hg1_pos : 0 < g 1 := by
      have hgauss := (Matrix.isStrictlyPosDef_iff_sum_pos.mp
        (isStrictlyPosDef_gaussianKernel n (by positivity : 2 * σ ≠ 0))).2 m x hx c hc
      change 0 < ∑ i : Fin m, ∑ j : Fin m,
        c i * gaussianKernel (2 * σ) (x i) (x j) * c j at hgauss
      dsimp [g]; rw [mul_one]; exact mul_pos (Real.exp_pos _) hgauss
    have hg_cont : ContinuousAt g 1 := by dsimp [g]; fun_prop (disch := positivity)
    have hnhds : Function.support g ∩ Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) :=
      Filter.inter_mem (hg_cont.eventually_ne hg1_pos.ne') (isOpen_Ioi.mem_nhds zero_lt_one)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hg_meas : Measurable g := by dsimp [g]; fun_prop
    have hsupp_pos : 0 < MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)) (Function.support g) := by
      rw [Measure.restrict_apply (measurableSet_support hg_meas)]
      exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume 1 hr) (measure_mono hball)
    have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), g s :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int).mpr hsupp_pos
    rw [← laplaceKernel_quadForm_eq_integral hσ x c] at hint_pos
    exact pos_of_mul_pos_right hint_pos hpi.le

/-- For every `n : ℕ` and `σ > 0`, the restriction of `laplaceKernel σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_laplaceKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ laplaceKernel σ x.1 y.1) :=
  (isStrictlyPosDef_laplaceKernel n hσ).comp_injective Subtype.val_injective

end LaplaceKernel

/-! ### Squared-distance triangular kernel erratum and repairs -/

section TriangularKernel

/-- Paper's squared-distance triangular kernel:
`paperTriangularKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def paperTriangularKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2)

/-- Definitional unfolding of `paperTriangularKernel`. -/
theorem paperTriangularKernel_def {n : ℕ} (σ : ℝ) :
    paperTriangularKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- Pointwise evaluation formula for `paperTriangularKernel`. -/
@[simp, grind =]
theorem paperTriangularKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    paperTriangularKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- **Disproof of the squared-distance triangular kernel on a compact domain**: even restricted
to the compact unit ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`,
`paperTriangularKernel (n := 1) 1` fails positive semidefiniteness, witnessed by nodes `0, 1/2, 1`
and weights `![2, -3, 2]` (giving quadratic form `-1 < 0`). -/
theorem not_posSemidef_paperTriangularKernel_finOne_on_closedBall :
    ¬ Matrix.PosSemidef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        paperTriangularKernel 1 x.1 y.1) := by
  intro hpsd
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hmem : ∀ t : ℝ, |t| ≤ 1 → toFinOne t ∈ S := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_zero (toFinOne t),
      show (0 : EuclideanSpace ℝ (Fin 1)) = toFinOne 0 from rfl, norm_sub_toFinOne, sub_zero]
    exact ht
  let x : Fin 3 → S := fun i ↦ match i with
    | 0 => ⟨toFinOne 0, hmem 0 (by norm_num)⟩
    | 1 => ⟨toFinOne (1 / 2), hmem (1 / 2) (by norm_num)⟩
    | 2 => ⟨toFinOne 1, hmem 1 (by norm_num)⟩
  let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 2 | 1 => -3 | 2 => 2
  have hq := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x c
  simp only [Fin.sum_univ_three, star_trivial] at hq
  dsimp [x, c] at hq
  rw [norm_sub_toFinOne 0 (1 / 2), norm_sub_toFinOne 0 1, norm_sub_toFinOne (1 / 2) 0,
    norm_sub_toFinOne (1 / 2) 1, norm_sub_toFinOne 1 0, norm_sub_toFinOne 1 (1 / 2)] at hq
  norm_num at hq

/-- **Disproof of the squared-distance triangular kernel on `EuclideanSpace ℝ (Fin 1)`**:
`paperTriangularKernel (n := 1) 1` is not positive semidefinite. -/
theorem not_posSemidef_paperTriangularKernel_finOne :
    ¬ Matrix.PosSemidef (paperTriangularKernel (n := 1) 1) :=
  fun h ↦ not_posSemidef_paperTriangularKernel_finOne_on_closedBall (h.submatrix Subtype.val)

/-- **1D triangular tent kernel repair on `ℝ`**:
`tentKernel1D σ x y = max 0 (1 - |x - y| / σ)`. -/
@[expose] noncomputable def tentKernel1D (σ x y : ℝ) : ℝ := max 0 (1 - |x - y| / σ)

/-- Definitional unfolding of `tentKernel1D`. -/
theorem tentKernel1D_def (σ : ℝ) :
    tentKernel1D σ = fun x y : ℝ ↦ max 0 (1 - |x - y| / σ) := rfl

/-- Pointwise evaluation formula for `tentKernel1D`. -/
@[simp, grind =]
theorem tentKernel1D_apply (σ x y : ℝ) :
    tentKernel1D σ x y = max 0 (1 - |x - y| / σ) := rfl

private lemma indicator_Ioo_mul_eq (σ x y : ℝ) :
    (fun z : ℝ ↦
      (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) =
      (Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  by_cases hx : z ∈ Set.Ioo x (x + σ) <;> by_cases hy : z ∈ Set.Ioo y (y + σ) <;> simp [hx, hy]

private lemma integrable_Ioo_indicator_mul (σ x y : ℝ) :
    Integrable (fun z : ℝ ↦
      (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) := by
  have hmeas : MeasureTheory.volume (Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ)) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  exact (indicator_Ioo_mul_eq σ x y) ▸
    (integrableOn_const (C := (1 : ℝ)) (hs := hmeas.ne)).integrable_indicator
      (measurableSet_Ioo.inter measurableSet_Ioo)

private lemma integral_Ioo_indicator_mul {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    (∫ z : ℝ, (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) =
      σ * tentKernel1D σ x y := by
  have hinter : Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ) =
      Set.Ioo (max x y) (min (x + σ) (y + σ)) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]; tauto
  rw [indicator_Ioo_mul_eq, hinter,
    integral_indicator_const (1 : ℝ) measurableSet_Ioo, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]
  have hdiff : min (x + σ) (y + σ) - max x y = σ - |x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left (add_le_add_left h σ), max_eq_right h,
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right (add_le_add_left h σ), max_eq_left h,
        abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  rw [hdiff, tentKernel1D_apply, mul_max_of_nonneg _ _ hσ.le, mul_zero, mul_sub, mul_one,
    mul_div_cancel₀ _ hσ.ne']

private lemma tentKernel1D_quadForm_eq_integral {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 < σ)
    (x : ι → ℝ) (c : ι → ℝ) :
    σ * (∑ i : ι, ∑ j : ι, c i * tentKernel1D σ (x i) (x j) * c j) =
      ∫ z : ℝ, (∑ i : ι, c i * (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z) ^ 2 := by
  let φ : ι → ℝ → ℝ := fun i z ↦ (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z
  have hprod_int (i j : ι) : Integrable (fun z : ℝ ↦ c i * c j * (φ i z * φ j z)) :=
    (integrable_Ioo_indicator_mul σ (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : ι) :
      σ * (c i * tentKernel1D σ (x i) (x j) * c j) =
        ∫ z : ℝ, c i * c j * (φ i z * φ j z) := by
    calc σ * (c i * tentKernel1D σ (x i) (x j) * c j)
        = (c i * c j) * (σ * tentKernel1D σ (x i) (x j)) := by ring
      _ = (c i * c j) * ∫ z : ℝ, φ i z * φ j z := by rw [integral_Ioo_indicator_mul hσ]
      _ = ∫ z : ℝ, c i * c j * (φ i z * φ j z) := (integral_const_mul _ _).symm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hprod_int _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [φ]; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `σ > 0`, `tentKernel1D σ` is positive semidefinite on `ℝ`. -/
theorem posSemidef_tentKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (tentKernel1D σ) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [tentKernel1D_apply, abs_sub_comm]
  · simp only [star_trivial]
    have hnn : 0 ≤ σ * ∑ i : ι, ∑ j : ι, c i * tentKernel1D σ (x i) (x j) * c j := by
      rw [tentKernel1D_quadForm_eq_integral hσ x c]
      exact integral_nonneg fun z ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right hnn hσ

/-- For `σ > 0`, `tentKernel1D σ` is strictly positive definite on `ℝ`. -/
theorem isStrictlyPosDef_tentKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (tentKernel1D σ) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun a b ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [tentKernel1D_apply, abs_sub_comm]
  · let φ : Fin m → ℝ → ℝ :=
      fun i z ↦ (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z
    let Ψ : ℝ → ℝ := fun z ↦ (∑ i : Fin m, c i * φ i z) ^ 2
    have hΨ_int : Integrable Ψ := by
      have heq : Ψ = fun z : ℝ ↦
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (φ i z * φ j z) := by
        ext z; dsimp [Ψ]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
        fun j _ ↦ (integrable_Ioo_indicator_mul σ (x i) (x j)).const_mul (c i * c j)
    let supp : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
    have hsupp : supp.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_max_image supp x hsupp
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let rest := supp.erase i₀
    have ha : ∃ a : ℝ, a < x i₀ + σ ∧ x i₀ ≤ a ∧ ∀ j ∈ rest, x j + σ ≤ a := by
      by_cases hrest : rest.Nonempty
      · obtain ⟨j₀, hj₀, hjmax⟩ := Finset.exists_max_image rest x hrest
        have hj₀_supp : j₀ ∈ supp := Finset.mem_of_mem_erase hj₀
        have hj₀_lt : x j₀ < x i₀ :=
          lt_of_le_of_ne (himax j₀ hj₀_supp) fun heq ↦
            (Finset.ne_of_mem_erase hj₀) (hx heq)
        refine ⟨max (x i₀) (x j₀ + σ), max_lt (by linarith) (by linarith), le_max_left _ _,
          fun j hj ↦ ?_⟩
        exact le_trans (add_le_add_left (hjmax j hj) σ) (le_max_right _ _)
      · exact ⟨x i₀, by linarith, le_rfl, fun j hj ↦ absurd ⟨j, hj⟩ hrest⟩
    obtain ⟨a, ha_lt, ha_ge, ha_rest⟩ := ha
    have hsub : Set.Ioo a (x i₀ + σ) ⊆ Function.support Ψ := fun z ⟨hz_lo, hz_hi⟩ ↦ by
      have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · have hzi₀ : z ∈ Set.Ioo (x i₀) (x i₀ + σ) := ⟨lt_of_le_of_lt ha_ge hz_lo, hz_hi⟩
          simp [φ, hzi₀]
        · intro j _ hj
          by_cases hj_supp : j ∈ supp
          · have hzj : z ∉ Set.Ioo (x j) (x j + σ) := fun hmem ↦
              not_lt_of_ge (ha_rest j (Finset.mem_erase.mpr ⟨hj, hj_supp⟩))
                (lt_of_lt_of_le hz_lo hmem.2.le)
            simp [φ, hzj]
          · simp [show c j = 0 by simpa [supp] using hj_supp]
        · exact fun hmem ↦ absurd (Finset.mem_univ i₀) hmem
      simp [Ψ, hsum, hci₀]
    have hsupp_pos : 0 < MeasureTheory.volume (Function.support Ψ) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
    have hint_pos : 0 < ∫ z : ℝ, Ψ z :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _) hΨ_int).mpr
        hsupp_pos
    change 0 < ∑ i : Fin m, ∑ j : Fin m, c i * tentKernel1D σ (x i) (x j) * c j
    rw [← tentKernel1D_quadForm_eq_integral hσ x c] at hint_pos
    exact pos_of_mul_pos_right hint_pos hσ.le

/-- **1D triangular tent kernel repair on `EuclideanSpace ℝ (Fin 1)`**:
`tentKernelFinOne σ x y = max 0 (1 - ‖x - y‖ / σ)`. -/
@[expose] noncomputable def tentKernelFinOne (σ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (1 - ‖x - y‖ / σ)

/-- Definitional unfolding of `tentKernelFinOne`. -/
theorem tentKernelFinOne_def (σ : ℝ) :
    tentKernelFinOne σ =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ max 0 (1 - ‖x - y‖ / σ) := rfl

/-- Pointwise evaluation formula for `tentKernelFinOne`. -/
@[simp, grind =]
theorem tentKernelFinOne_apply (σ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    tentKernelFinOne σ x y = max 0 (1 - ‖x - y‖ / σ) := rfl

/-- For `σ > 0`, `tentKernelFinOne σ` is positive semidefinite on `EuclideanSpace ℝ (Fin 1)`. -/
theorem posSemidef_tentKernel_finOne {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (tentKernelFinOne σ) := by
  have heq : tentKernelFinOne σ = fun x y : EuclideanSpace ℝ (Fin 1) ↦
      tentKernel1D σ (x 0) (y 0) := by
    ext x y; rw [tentKernelFinOne_apply, tentKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (posSemidef_tentKernel1D hσ).submatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)

/-- For `σ > 0`, the restriction of `tentKernelFinOne σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is positive semidefinite. -/
theorem posSemidef_tentKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (fun x y : S ↦ tentKernelFinOne σ x.1 y.1) :=
  (posSemidef_tentKernel_finOne hσ).submatrix Subtype.val

/-- For `σ > 0`, `tentKernelFinOne σ` is strictly positive definite on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isStrictlyPosDef_tentKernel_finOne {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (tentKernelFinOne σ) := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    fun x y hxy ↦ by ext i; fin_cases i; exact hxy
  have heq : tentKernelFinOne σ = fun x y : EuclideanSpace ℝ (Fin 1) ↦
      tentKernel1D σ (x 0) (y 0) := by
    ext x y; rw [tentKernelFinOne_apply, tentKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (isStrictlyPosDef_tentKernel1D hσ).comp_injective hinj

/-- For `σ > 0`, the restriction of `tentKernelFinOne σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is strictly positive definite. -/
theorem isStrictlyPosDef_tentKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ tentKernelFinOne σ x.1 y.1) :=
  (isStrictlyPosDef_tentKernel_finOne hσ).comp_injective Subtype.val_injective

/-- **$n$-dimensional compactly supported radial ball-overlap kernel**:
`ballOverlapKernel r x y = MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r)`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def ballOverlapKernel {n : ℕ} (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r)

/-- Definitional unfolding of `ballOverlapKernel`. -/
theorem ballOverlapKernel_def {n : ℕ} (r : ℝ) :
    ballOverlapKernel (n := n) r =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r) := rfl

/-- Pointwise evaluation formula for `ballOverlapKernel`. -/
@[simp, grind =]
theorem ballOverlapKernel_apply {n : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ballOverlapKernel r x y = MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r) := rfl

/-- `ballOverlapKernel r` is compactly supported in distance: it vanishes whenever
`2 * r ≤ dist x y`. -/
theorem ballOverlapKernel_eq_zero_of_le_dist {n : ℕ} (r : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : 2 * r ≤ dist x y) :
    ballOverlapKernel r x y = 0 := by
  have hinter : Metric.ball x r ∩ Metric.ball y r = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzx hzy; have htr := dist_triangle x z y; rw [dist_comm x z] at htr; linarith
  rw [ballOverlapKernel_apply, hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero]

/-- `ballOverlapKernel r` vanishes whenever `2 * r ≤ ‖x - y‖`. -/
theorem ballOverlapKernel_eq_zero_of_le_norm {n : ℕ} (r : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : 2 * r ≤ ‖x - y‖) :
    ballOverlapKernel r x y = 0 :=
  ballOverlapKernel_eq_zero_of_le_dist r (by simpa [dist_eq_norm] using h)

private lemma indicator_ball_mul_eq {n : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (fun z : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) z *
        (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z) =
      (Metric.ball x r ∩ Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  by_cases hx : z ∈ Metric.ball x r <;> by_cases hy : z ∈ Metric.ball y r <;> simp [hx, hy]

private lemma integrable_ball_indicator_mul {n : ℕ} (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) z *
        (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z) := by
  have hmeas : MeasureTheory.volume (Metric.ball x r ∩ Metric.ball y r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top
  exact (indicator_ball_mul_eq r x y) ▸
    (integrableOn_const (C := (1 : ℝ)) (hs := hmeas.ne)).integrable_indicator
      (measurableSet_ball.inter measurableSet_ball)

private lemma ballOverlapKernel_quadForm_eq_integral {n : ℕ} {ι : Type*} [Fintype ι] (r : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, c i * ballOverlapKernel r (x i) (x j) * c j) =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (∑ i : ι, c i * (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z) ^ 2 := by
  let φ : ι → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z
  have hprod_int (i j : ι) :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ c i * c j * (φ i z * φ j z)) :=
    (integrable_ball_indicator_mul r (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : ι) :
      c i * ballOverlapKernel r (x i) (x j) * c j =
        ∫ z : EuclideanSpace ℝ (Fin n), c i * c j * (φ i z * φ j z) := by
    have hker : ballOverlapKernel r (x i) (x j) = ∫ z, φ i z * φ j z := by
      rw [show (fun z ↦ φ i z * φ j z) =
        (Metric.ball (x i) r ∩ Metric.ball (x j) r).indicator (fun _ ↦ (1 : ℝ)) from
        indicator_ball_mul_eq r (x i) (x j),
        integral_indicator_const (1 : ℝ) (measurableSet_ball.inter measurableSet_ball),
        smul_eq_mul, mul_one, ballOverlapKernel_apply]
    rw [mul_comm _ (c j), ← mul_assoc, hker, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hprod_int _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [φ]; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every `n : ℕ` and `r : ℝ` (in particular `r > 0`), `ballOverlapKernel r` is positive
semidefinite on `EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_ballOverlapKernel (n : ℕ) (r : ℝ) :
    Matrix.PosSemidef (ballOverlapKernel (n := n) r) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [ballOverlapKernel_apply, Set.inter_comm]
  · simp only [star_trivial]
    rw [ballOverlapKernel_quadForm_eq_integral]
    exact integral_nonneg fun z ↦ sq_nonneg _

/-- For every `n : ℕ` and `r : ℝ`, the restriction of `ballOverlapKernel r` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_ballOverlapKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ ballOverlapKernel r x.1 y.1) :=
  (posSemidef_ballOverlapKernel n r).submatrix Subtype.val

/-- For every `n : ℕ` and `r > 0`, `ballOverlapKernel r` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_ballOverlapKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Matrix.IsStrictlyPosDef (ballOverlapKernel (n := n) r) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [ballOverlapKernel_apply, Set.inter_comm]
  · let φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i z ↦ (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z
    let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (∑ i : Fin m, c i * φ i z) ^ 2
    have hΨ_int : Integrable Ψ := by
      have heq : Ψ = fun z : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (φ i z * φ j z) := by
        ext z; dsimp [Ψ]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
        fun j _ ↦ (integrable_ball_indicator_mul r (x i) (x j)).const_mul (c i * c j)
    change 0 < ∑ i : Fin m, ∑ j : Fin m, c i * ballOverlapKernel r (x i) (x j) * c j
    rw [ballOverlapKernel_quadForm_eq_integral,
      integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _) hΨ_int]
    let supp : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
    have hsupp : supp.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin n))
    · obtain ⟨i₀, hi₀⟩ := hsupp
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hunique : ∀ i : Fin m, i = i₀ := fun i ↦ hx (Subsingleton.elim (x i) (x i₀))
      have hU_sub : Metric.ball (x i₀) r ⊆ Function.support Ψ := fun z hz ↦ by
        have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ :=
          Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hunique j) hj)
            (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem) |>.trans (by simp [φ, hz])
        simp [Ψ, hsum, hci₀]
      exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume (x i₀) hr)
        (measure_mono hU_sub)
    · rw [not_subsingleton_iff_nontrivial] at hsub
      let pairs := {p : supp × supp // p.1.1 ≠ p.2.1}
      obtain ⟨w, hw⟩ := InnerProductSpace.exists_forall_inner_ne_zero
        (u := fun p : pairs ↦ x p.1.1 - x p.1.2) (fun p ↦ sub_ne_zero.mpr fun h ↦ p.2 (hx h))
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      let w' : EuclideanSpace ℝ (Fin n) := if w = 0 then u₀ else w
      have hw'_ne : w' ≠ 0 := by dsimp [w']; split_ifs <;> assumption
      have hw'_sep : ∀ i ∈ supp, ∀ j ∈ supp, i ≠ j → ⟪x i - x j, w'⟫_ℝ ≠ 0 := by
        intro i hi j hj hij; dsimp [w']; split_ifs with hw0
        · exact absurd (hw ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩) (by simp [hw0])
        · exact hw ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩
      let u : EuclideanSpace ℝ (Fin n) := ‖w'‖⁻¹ • w'
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hw'_ne
      obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_max_image supp (fun i ↦ ⟪x i, u⟫_ℝ) hsupp
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      let rest := supp.erase i₀
      have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ rest, δ ≤ ⟪x i₀ - x j, u⟫_ℝ := by
        by_cases hrest : rest.Nonempty
        · obtain ⟨j₀, hj₀, hjmin⟩ :=
            Finset.exists_min_image rest (fun j ↦ ⟪x i₀ - x j, u⟫_ℝ) hrest
          have hj₀_supp : j₀ ∈ supp := Finset.mem_of_mem_erase hj₀
          have hne0 : ⟪x i₀ - x j₀, u⟫_ℝ ≠ 0 := by
            rw [show u = ‖w'‖⁻¹ • w' from rfl, inner_smul_right]
            exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw'_ne))
              (hw'_sep i₀ hi₀ j₀ hj₀_supp (Finset.ne_of_mem_erase hj₀).symm)
          have hpos : 0 < ⟪x i₀ - x j₀, u⟫_ℝ := by
            rw [inner_sub_left] at hne0 ⊢
            exact lt_of_le_of_ne (sub_nonneg.mpr (himax j₀ hj₀_supp)) hne0.symm
          exact ⟨⟪x i₀ - x j₀, u⟫_ℝ, hpos, hjmin⟩
        · exact ⟨1, zero_lt_one, fun j hj ↦ absurd ⟨j, hj⟩ hrest⟩
      obtain ⟨δ, hδ, hδ_le⟩ := hdelta
      let ε : ℝ := min (r / 2) (r * δ / (2 * (r + δ)))
      have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
      have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      let z₀ : EuclideanSpace ℝ (Fin n) := x i₀ + (r - ε) • u
      have hz₀_in : z₀ ∈ Metric.ball (x i₀) r := by
        rw [Metric.mem_ball, dist_eq_norm, show z₀ - x i₀ = (r - ε) • u by dsimp [z₀]; abel,
          norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hz₀_out : ∀ j ∈ rest, z₀ ∉ Metric.closedBall (x j) r := fun j hj hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have hsq_le : ‖z₀ - x j‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmem 2
        have hsq_ge : r ^ 2 < ‖z₀ - x j‖ ^ 2 := by
          rw [show z₀ - x j = (x i₀ - x j) + (r - ε) • u by dsimp [z₀]; abel,
            norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
          have h1 : 0 ≤ ‖x i₀ - x j‖ ^ 2 := sq_nonneg _
          have h2 : δ ≤ ⟪x i₀ - x j, u⟫_ℝ := hδ_le j hj
          have h3 : 2 * (r - ε) * δ ≤ 2 * ⟪x i₀ - x j, (r - ε) • u⟫_ℝ := by
            rw [inner_smul_right, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 (by linarith)
          have h4 : 2 * (r + δ) * ε ≤ r * δ := by
            have hle := min_le_right (r / 2) (r * δ / (2 * (r + δ)))
            change ε ≤ r * δ / (2 * (r + δ)) at hle
            rwa [le_div_iff₀ (by positivity), mul_comm] at hle
          have hre_ge : r / 2 ≤ r - ε := by linarith [min_le_left (r / 2) (r * δ / (2 * (r + δ)))]
          nlinarith [sq_pos_of_pos hε_pos]
        linarith
      let U : Set (EuclideanSpace ℝ (Fin n)) :=
        Metric.ball (x i₀) r ∩ (⋃ j ∈ rest, Metric.closedBall (x j) r)ᶜ
      have hU_open : IsOpen U := Metric.isOpen_ball.inter
        (isClosed_biUnion_finset fun j _ ↦ Metric.isClosed_closedBall).isOpen_compl
      have hz₀_U : z₀ ∈ U := ⟨hz₀_in, by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact hz₀_out⟩
      have hU_sub : U ⊆ Function.support Ψ := fun z ⟨hz_in, hz_out⟩ ↦ by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz_out
        have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp [φ, hz_in]
          · intro j _ hj
            by_cases hj_supp : j ∈ supp
            · have hj_not : z ∉ Metric.ball (x j) r := fun hmem ↦
                hz_out j (Finset.mem_erase.mpr ⟨hj, hj_supp⟩) (Metric.ball_subset_closedBall hmem)
              simp [φ, hj_not]
            · simp [show c j = 0 by simpa [supp] using hj_supp]
          · exact fun hmem ↦ absurd (Finset.mem_univ i₀) hmem
        simp [Ψ, hsum, hci₀]
      exact lt_of_lt_of_le (hU_open.measure_pos MeasureTheory.volume ⟨z₀, hz₀_U⟩)
        (measure_mono hU_sub)

/-- For every `n : ℕ` and `r > 0`, the restriction of `ballOverlapKernel r` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_ballOverlapKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ ballOverlapKernel r x.1 y.1) :=
  (isStrictlyPosDef_ballOverlapKernel n hr).comp_injective Subtype.val_injective

end TriangularKernel

/-! ### Locally periodic kernel erratum and repairs -/

section LocallyPeriodicKernel

/-- Paper's radial locally periodic kernel:
`paperLocallyPeriodicKernel σ ℓ p x y =
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def paperLocallyPeriodicKernel {n : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2)

/-- Definitional unfolding of `paperLocallyPeriodicKernel`. -/
theorem paperLocallyPeriodicKernel_def {n : ℕ} (σ ℓ p : ℝ) :
    paperLocallyPeriodicKernel (n := n) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
          Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2) := rfl

/-- Pointwise evaluation formula for `paperLocallyPeriodicKernel`. -/
@[simp, grind =]
theorem paperLocallyPeriodicKernel_apply {n : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    paperLocallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2) := rfl

private lemma three_fourths_lt_sin_pi_mul_sqrt_two_sq :
    (3 : ℝ) / 4 < Real.sin (Real.pi * √2) ^ 2 := by
  have hsqrt2_lo : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : √2 < (1.42 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let θ : ℝ := Real.pi * (√2 - 1)
  have hθ_gt : Real.pi / 3 < θ := by
    have h1 : Real.pi / 3 < (1.05 : ℝ) := by linarith
    have h2 : (1.05 : ℝ) < 3.14 * 0.41 := by norm_num
    have h3 : (3.14 : ℝ) * 0.41 < Real.pi * (√2 - 1) := by nlinarith
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    have h1 : Real.pi * (√2 - 1) < 3.15 * 0.42 := by nlinarith
    have h2 : (3.15 : ℝ) * 0.42 < 3.14 / 2 := by norm_num
    have h3 : (3.14 : ℝ) / 2 < Real.pi / 2 := by linarith
    linarith
  have hsin_lt : √3 / 2 < Real.sin θ := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_lt.le⟩ hθ_gt
  rw [show Real.pi * √2 = θ + Real.pi by dsimp [θ]; ring, Real.sin_add_pi, neg_sq]
  have hpos : (0 : ℝ) < √3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two
  have hsq : (√3 / 2) ^ 2 < Real.sin θ ^ 2 := sq_lt_sq' (by linarith) hsin_lt
  have hval : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private lemma paperLocallyPeriodicKernel_finTwo_adj_lt :
    paperLocallyPeriodicKernel (n := 2) 1 2 1 !₂[1, 0] !₂[0, 1] < Real.exp (- 7 / 8) := by
  have hnorm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 1]‖ = √2 := by
    rw [sub_finTwo, norm_finTwo]; norm_num
  rw [paperLocallyPeriodicKernel_apply, hnorm]
  have hsin : (3 : ℝ) / 4 < Real.sin (Real.pi * √2) ^ 2 := three_fourths_lt_sin_pi_mul_sqrt_two_sq
  have hexp :
      (1 : ℝ) ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * √2 / 1) ^ 2 / 2 ^ 2) *
        Real.exp (- (√2) ^ 2 / 2 ^ 2) =
        Real.exp (- Real.sin (Real.pi * √2) ^ 2 / 2 - 1 / 2) := by
    rw [one_pow, one_mul, ← Real.exp_add, div_one, Real.sq_sqrt zero_le_two]
    congr 1; ring
  rw [hexp]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- **Disproof of the radial locally periodic kernel in dimension 2 on the compact unit disk**:
restricted to `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`paperLocallyPeriodicKernel (n := 2) 1 2 1` fails positive semidefiniteness, witnessed by the
5 nodes `(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)` and weights `![-3, 1, 1, 1, 1]`. -/
theorem not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall :
    ¬ Matrix.PosSemidef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        paperLocallyPeriodicKernel 1 2 1 x.1 y.1) := by
  intro hpsd
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ S := fun a b hab ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finTwo]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  let x : Fin 5 → S :=
    ![⟨!₂[0, 0], hmem 0 0 (by norm_num)⟩, ⟨!₂[1, 0], hmem 1 0 (by norm_num)⟩,
      ⟨!₂[-1, 0], hmem (-1) 0 (by norm_num)⟩, ⟨!₂[0, 1], hmem 0 1 (by norm_num)⟩,
      ⟨!₂[0, -1], hmem 0 (-1) (by norm_num)⟩]
  let c : Fin 5 → ℝ := ![-3, 1, 1, 1, 1]
  have hq := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x c
  let K := paperLocallyPeriodicKernel (n := 2) 1 2 1
  have hsym (u v : EuclideanSpace ℝ (Fin 2)) : K u v = K v u := by simp [K, norm_sub_rev]
  have hdiag (v : EuclideanSpace ℝ (Fin 2)) : K v v = 1 := by simp [K]
  have hdist1 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      K !₂[a, b] !₂[0, 0] = Real.exp (- 1 / 4) := by
    have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
      rw [sub_finTwo, norm_finTwo, sub_zero, sub_zero, hab, Real.sqrt_one]
    simp only [K, paperLocallyPeriodicKernel_apply, hn, mul_one, div_one, Real.sin_pi,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, one_pow]
    ring_nf
  have hdist2 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      K !₂[a, b] !₂[-a, -b] = Real.exp (- 1) := by
    have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[-a, -b]‖ = 2 := by
      rw [sub_finTwo, norm_finTwo, show (a - -a) ^ 2 + (b - -b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by ring,
        hab, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsin2 : Real.sin (Real.pi * 2 / 1) = 0 := by
      rw [div_one, mul_comm, Real.sin_two_mul, Real.sin_pi, mul_zero, zero_mul]
    simp only [K, paperLocallyPeriodicKernel_apply, hn, hsin2, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero, one_pow, mul_one]
    ring_nf
  have hadj (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
      K !₂[a, 0] !₂[0, b] = K !₂[1, 0] !₂[0, 1] := by
    have hn1 : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, b]‖ = √2 := by
      rw [sub_finTwo, norm_finTwo, sub_zero, zero_sub, neg_sq, ha, hb]; norm_num
    have hn2 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 1]‖ = √2 := by
      rw [sub_finTwo, norm_finTwo]; norm_num
    simp [K, hn1, hn2]
  change 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, c i * K (x i).1 (x j).1 * c j at hq
  simp only [Fin.sum_univ_five, Fin.isValue] at hq
  dsimp [x, c] at hq
  rw [hdiag !₂[0, 0], hdiag !₂[1, 0], hdiag !₂[-1, 0], hdiag !₂[0, 1], hdiag !₂[0, -1],
    hsym !₂[0, 0] !₂[1, 0], hsym !₂[0, 0] !₂[-1, 0], hsym !₂[0, 0] !₂[0, 1],
    hsym !₂[0, 0] !₂[0, -1], hdist1 1 0 (by norm_num), hdist1 (-1) 0 (by norm_num),
    hdist1 0 1 (by norm_num), hdist1 0 (-1) (by norm_num),
    show K !₂[1, 0] !₂[-1, 0] = Real.exp (- 1) by simpa using hdist2 1 0 (by norm_num),
    show K !₂[-1, 0] !₂[1, 0] = Real.exp (- 1) by simpa using hdist2 (-1) 0 (by norm_num),
    show K !₂[0, 1] !₂[0, -1] = Real.exp (- 1) by simpa using hdist2 0 1 (by norm_num),
    show K !₂[0, -1] !₂[0, 1] = Real.exp (- 1) by simpa using hdist2 0 (-1) (by norm_num),
    hsym !₂[0, 1] !₂[1, 0], hsym !₂[0, -1] !₂[1, 0], hsym !₂[0, 1] !₂[-1, 0],
    hsym !₂[0, -1] !₂[-1, 0], hadj 1 1 (by norm_num) (by norm_num),
    hadj 1 (-1) (by norm_num) (by norm_num), hadj (-1) 1 (by norm_num) (by norm_num),
    hadj (-1) (-1) (by norm_num) (by norm_num)] at hq
  have hadj_lt : K !₂[1, 0] !₂[0, 1] < Real.exp (- 7 / 8) :=
    paperLocallyPeriodicKernel_finTwo_adj_lt
  have hexp_quarter : (64 : ℝ) / 83 ≤ Real.exp ((-1 : ℝ) / 4) := by
    have hb :=
      Real.exp_bound' (x := (1 : ℝ) / 4) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
    have hinv := inv_anti₀ (Real.exp_pos _)
      (show Real.exp (1 / 4) ≤ 83 / 64 by norm_num at hb; exact hb)
    rw [show (-1 : ℝ) / 4 = -(1 / 4) by ring, Real.exp_neg]; norm_num at hinv; exact hinv
  have hexp_one : Real.exp (- 1) ≤ 3 / 8 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hs
    have hinv := inv_anti₀ (by norm_num) (show (8 : ℝ) / 3 ≤ Real.exp 1 by norm_num at hs; exact hs)
    rw [Real.exp_neg]; norm_num at hinv; exact hinv
  have hexp_seven_eighths : Real.exp ((-7 : ℝ) / 8) ≤ 128 / 289 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 8) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hs
    have hinv := inv_anti₀ (by norm_num)
      (show (289 : ℝ) / 128 ≤ Real.exp (7 / 8) by norm_num at hs; exact hs)
    rw [show (-7 : ℝ) / 8 = -(7 / 8) by ring, Real.exp_neg]; norm_num at hinv; exact hinv
  linarith

/-- **Disproof of the radial locally periodic kernel on `EuclideanSpace ℝ (Fin 2)`**:
`paperLocallyPeriodicKernel (n := 2) 1 2 1` is not positive semidefinite. -/
theorem not_posSemidef_paperLocallyPeriodicKernel_finTwo :
    ¬ Matrix.PosSemidef (paperLocallyPeriodicKernel (n := 2) 1 2 1) :=
  fun h ↦ not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall (h.submatrix Subtype.val)

/-- **1D locally periodic kernel on `ℝ`**:
`locallyPeriodicKernel1D σ ℓ p x y =
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- |x - y| ^ 2 / ℓ ^ 2)`. -/
@[expose] noncomputable def locallyPeriodicKernel1D (σ ℓ p x y : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- |x - y| ^ 2 / ℓ ^ 2)

/-- Definitional unfolding of `locallyPeriodicKernel1D`. -/
theorem locallyPeriodicKernel1D_def (σ ℓ p : ℝ) :
    locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦
        σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
          Real.exp (- |x - y| ^ 2 / ℓ ^ 2) := rfl

/-- Pointwise evaluation formula for `locallyPeriodicKernel1D`. -/
@[simp, grind =]
theorem locallyPeriodicKernel1D_apply (σ ℓ p x y : ℝ) :
    locallyPeriodicKernel1D σ ℓ p x y =
      σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
        Real.exp (- |x - y| ^ 2 / ℓ ^ 2) := rfl

private lemma sin_pi_abs_div_sq (p x y : ℝ) :
    Real.sin (Real.pi * |x - y| / p) ^ 2 = Real.sin (Real.pi * (x - y) / p) ^ 2 := by
  rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, show Real.pi * -(x - y) / p = -(Real.pi * (x - y) / p) by ring, Real.sin_neg, neg_sq]

private noncomputable def periodicFactor1D (ℓ p x y : ℝ) : ℝ :=
  Real.exp ((ℓ⁻¹ * Real.cos (2 * Real.pi * x / p)) * (ℓ⁻¹ * Real.cos (2 * Real.pi * y / p)) +
    (ℓ⁻¹ * Real.sin (2 * Real.pi * x / p)) * (ℓ⁻¹ * Real.sin (2 * Real.pi * y / p)))

private lemma posSemidef_periodicFactor1D (ℓ p : ℝ) :
    Matrix.PosSemidef (periodicFactor1D ℓ p) := by
  have hc : Matrix.PosSemidef
      (fun x y : ℝ ↦ (ℓ⁻¹ * Real.cos (2 * Real.pi * x / p)) *
        (ℓ⁻¹ * Real.cos (2 * Real.pi * y / p))) := by
    simpa only [star_trivial] using
      TauCeti.posSemidef_rankOne (fun x : ℝ ↦ ℓ⁻¹ * Real.cos (2 * Real.pi * x / p))
  have hs : Matrix.PosSemidef
      (fun x y : ℝ ↦ (ℓ⁻¹ * Real.sin (2 * Real.pi * x / p)) *
        (ℓ⁻¹ * Real.sin (2 * Real.pi * y / p))) := by
    simpa only [star_trivial] using
      TauCeti.posSemidef_rankOne (fun x : ℝ ↦ ℓ⁻¹ * Real.sin (2 * Real.pi * x / p))
  exact (hc.add hs).real_exp

private lemma locallyPeriodicKernel1D_eq_decomp (σ ℓ p x y : ℝ) :
    locallyPeriodicKernel1D σ ℓ p x y =
      (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) := by
  rw [locallyPeriodicKernel1D_apply, periodicFactor1D, sin_pi_abs_div_sq]
  have hcos : Real.cos (2 * Real.pi * x / p - 2 * Real.pi * y / p) =
      Real.cos (2 * Real.pi * x / p) * Real.cos (2 * Real.pi * y / p) +
        Real.sin (2 * Real.pi * x / p) * Real.sin (2 * Real.pi * y / p) :=
    Real.cos_sub _ _
  have hsin_sq : Real.sin (Real.pi * (x - y) / p) ^ 2 =
      (1 - Real.cos (2 * Real.pi * x / p - 2 * Real.pi * y / p)) / 2 := by
    rw [show 2 * Real.pi * x / p - 2 * Real.pi * y / p = 2 * (Real.pi * (x - y) / p) by ring,
      Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - y) / p)]
  rw [hsin_sq, hcos, mul_assoc (σ ^ 2), ← Real.exp_add, mul_assoc (σ ^ 2),
    ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- For all `σ, ℓ, p : ℝ`, `locallyPeriodicKernel1D σ ℓ p` is positive semidefinite on `ℝ`. -/
theorem posSemidef_locallyPeriodicKernel1D (σ ℓ p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel1D σ ℓ p) := by
  have hG : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) := by
    have heq : (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) =
        fun x y : ℝ ↦ gaussianKernel (n := 1) ℓ (toFinOne x) (toFinOne y) := by
      ext x y; rw [gaussianKernel_apply, norm_sub_toFinOne]
    exact heq ▸ (posSemidef_gaussianKernel 1 ℓ).submatrix toFinOne
  have hprod : Matrix.PosSemidef
      (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    hG.hadamard (posSemidef_periodicFactor1D ℓ p)
  have heq : locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦ (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    funext fun x ↦ funext fun y ↦ locallyPeriodicKernel1D_eq_decomp σ ℓ p x y
  exact heq ▸ hprod.smul (a := σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) (by positivity)

/-- For `σ ≠ 0` and `ℓ ≠ 0`, `locallyPeriodicKernel1D σ ℓ p` is strictly positive definite
on `ℝ`. -/
theorem isStrictlyPosDef_locallyPeriodicKernel1D {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) (p : ℝ) :
    Matrix.IsStrictlyPosDef (locallyPeriodicKernel1D σ ℓ p) := by
  have hG : Matrix.IsStrictlyPosDef (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) := by
    have heq : (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) =
        fun x y : ℝ ↦ gaussianKernel (n := 1) ℓ (toFinOne x) (toFinOne y) := by
      ext x y; rw [gaussianKernel_apply, norm_sub_toFinOne]
    exact heq ▸ (isStrictlyPosDef_gaussianKernel 1 hℓ).comp_injective toFinOne_injective
  have hprod : Matrix.IsStrictlyPosDef
      (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    hG.hadamard_posSemidef (posSemidef_periodicFactor1D ℓ p)
      (fun x ↦ by rw [RCLike.re_to_real]; exact Real.exp_pos _)
  have heq : locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦ (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    funext fun x ↦ funext fun y ↦ locallyPeriodicKernel1D_eq_decomp σ ℓ p x y
  exact heq ▸ hprod.const_mul_of_pos (mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _))

/-- **1D locally periodic kernel positive semidefiniteness**: for all `σ, ℓ, p : ℝ` (in
particular `σ, ℓ, p > 0`), `paperLocallyPeriodicKernel (n := 1) σ ℓ p` is positive semidefinite
on `EuclideanSpace ℝ (Fin 1)`. -/
theorem posSemidef_paperLocallyPeriodicKernel_finOne {σ ℓ p : ℝ} :
    Matrix.PosSemidef (paperLocallyPeriodicKernel (n := 1) σ ℓ p) := by
  have heq : paperLocallyPeriodicKernel (n := 1) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ locallyPeriodicKernel1D σ ℓ p (x 0) (y 0) := by
    ext x y; rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (posSemidef_locallyPeriodicKernel1D σ ℓ p).submatrix
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)

/-- The restriction of `paperLocallyPeriodicKernel (n := 1) σ ℓ p` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is positive semidefinite. -/
theorem posSemidef_paperLocallyPeriodicKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    (σ ℓ p : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ paperLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (posSemidef_paperLocallyPeriodicKernel_finOne).submatrix Subtype.val

/-- **1D locally periodic kernel strict positive definiteness**: for all
`σ, ℓ > 0` and `p : ℝ`, `paperLocallyPeriodicKernel (n := 1) σ ℓ p` is strictly positive definite on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isStrictlyPosDef_paperLocallyPeriodicKernel_finOne {σ ℓ : ℝ}
    (hσ : 0 < σ) (hℓ : 0 < ℓ) (p : ℝ) :
    Matrix.IsStrictlyPosDef (paperLocallyPeriodicKernel (n := 1) σ ℓ p) := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    fun x y hxy ↦ by ext i; fin_cases i; exact hxy
  have heq : paperLocallyPeriodicKernel (n := 1) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ locallyPeriodicKernel1D σ ℓ p (x 0) (y 0) := by
    ext x y; rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (isStrictlyPosDef_locallyPeriodicKernel1D hσ.ne' hℓ.ne' p).comp_injective hinj

/-- For all `σ, ℓ > 0` and `p : ℝ`, the restriction of `paperLocallyPeriodicKernel (n := 1) σ ℓ p`
to any subset `S ⊆ EuclideanSpace ℝ (Fin 1)` is strictly positive definite. -/
theorem isStrictlyPosDef_paperLocallyPeriodicKernel_finOne_on
    (S : Set (EuclideanSpace ℝ (Fin 1))) {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) (p : ℝ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ paperLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (isStrictlyPosDef_paperLocallyPeriodicKernel_finOne hσ hℓ p).comp_injective Subtype.val_injective

/-- **$n$-dimensional coordinatewise product locally periodic kernel**:
`productLocallyPeriodicKernel σ ℓ p x y =
  ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
    (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k))`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def productLocallyPeriodicKernel {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
    (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k))

/-- Definitional unfolding of `productLocallyPeriodicKernel`. -/
theorem productLocallyPeriodicKernel_def {n : ℕ} (σ ℓ p : Fin n → ℝ) :
    productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
        (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k)) := rfl

/-- Pointwise evaluation formula for `productLocallyPeriodicKernel`. -/
@[simp, grind =]
theorem productLocallyPeriodicKernel_apply {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    productLocallyPeriodicKernel σ ℓ p x y =
      ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
        (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k)) := rfl

/-- Coordinatewise product expression for `productLocallyPeriodicKernel` in terms of
`locallyPeriodicKernel1D`. -/
theorem productLocallyPeriodicKernel_eq_prod_1D {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    productLocallyPeriodicKernel σ ℓ p x y =
      ∏ k : Fin n, locallyPeriodicKernel1D (σ k) (ℓ k) (p k) (x k) (y k) := by
  rw [productLocallyPeriodicKernel_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]; simp

/-- **Positive semidefiniteness of the product locally periodic kernel**: for all
`σ, ℓ, p : Fin n → ℝ`, `productLocallyPeriodicKernel σ ℓ p` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_productLocallyPeriodicKernel {n : ℕ} (σ ℓ p : Fin n → ℝ) :
    Matrix.PosSemidef (productLocallyPeriodicKernel σ ℓ p) := by
  have heq : productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      ∏ k : Fin n, locallyPeriodicKernel1D (σ k) (ℓ k) (p k) (x k) (y k) :=
    funext fun x ↦ funext fun y ↦ productLocallyPeriodicKernel_eq_prod_1D σ ℓ p x y
  rw [heq]
  exact TauCeti.posSemidef_schur_finset_prod fun k _ ↦
    (posSemidef_locallyPeriodicKernel1D (σ k) (ℓ k) (p k)).submatrix
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x k)

/-- The restriction of `productLocallyPeriodicKernel σ ℓ p` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_productLocallyPeriodicKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (σ ℓ p : Fin n → ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ productLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (posSemidef_productLocallyPeriodicKernel σ ℓ p).submatrix Subtype.val

/-- **Strict positive definiteness of the product locally periodic kernel**: for all
`σ, ℓ : Fin n → ℝ` with `∀ k, 0 < σ k`, `∀ k, 0 < ℓ k`, and `p : Fin n → ℝ`,
`productLocallyPeriodicKernel σ ℓ p` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_productLocallyPeriodicKernel {n : ℕ} {σ ℓ : Fin n → ℝ}
    (hσ : ∀ k, 0 < σ k) (hℓ : ∀ k, 0 < ℓ k) (p : Fin n → ℝ) :
    Matrix.IsStrictlyPosDef (productLocallyPeriodicKernel σ ℓ p) := by
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun k : Fin n ↦ (ℓ k)⁻¹ * x k)
  have hT_inj : Function.Injective T := fun x y hxy ↦ by
    ext k; exact mul_left_cancel₀ (inv_ne_zero (hℓ k).ne')
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hxy)
  have hG : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin n) ↦ gaussianKernel (n := n) 1 (T x) (T y)) :=
    (isStrictlyPosDef_gaussianKernel n one_ne_zero).comp_injective hT_inj
  have hG_eq : (fun x y : EuclideanSpace ℝ (Fin n) ↦ gaussianKernel (n := n) 1 (T x) (T y)) =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        ∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2) := by
    ext x y
    rw [gaussianKernel_apply, one_pow, div_one, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hTk : (T x - T y) k = (ℓ k)⁻¹ * (x k - y k) := by simp [T, mul_sub]
    rw [PiLp.sub_apply] at hTk ⊢; rw [hTk, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ∏ k : Fin n, periodicFactor1D (ℓ k) (p k) (x k) (y k)
  have hP_psd : Matrix.PosSemidef P := TauCeti.posSemidef_schur_finset_prod fun k _ ↦
    (posSemidef_periodicFactor1D (ℓ k) (p k)).submatrix (fun x : EuclideanSpace ℝ (Fin n) ↦ x k)
  have hprod : Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin n) ↦
      (∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2)) * P x y) :=
    (hG_eq ▸ hG).hadamard_posSemidef hP_psd fun x ↦ by
      rw [RCLike.re_to_real]; exact Finset.prod_pos fun k _ ↦ Real.exp_pos _
  have hc_pos : 0 < ∏ k : Fin n, σ k ^ 2 * Real.exp (- 1 / ℓ k ^ 2) :=
    Finset.prod_pos fun k _ ↦ mul_pos (sq_pos_of_pos (hσ k)) (Real.exp_pos _)
  have heq : productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      (∏ k : Fin n, σ k ^ 2 * Real.exp (- 1 / ℓ k ^ 2)) *
        ((∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2)) * P x y) := by
    ext x y
    rw [productLocallyPeriodicKernel_eq_prod_1D]
    simp_rw [locallyPeriodicKernel1D_eq_decomp]
    dsimp [P]; simp only [Finset.prod_mul_distrib, mul_assoc]
  exact heq ▸ hprod.const_mul_of_pos hc_pos

/-- For all `σ, ℓ > 0` and `p : Fin n → ℝ`, the restriction of
`productLocallyPeriodicKernel σ ℓ p` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is strictly
positive definite. -/
theorem isStrictlyPosDef_productLocallyPeriodicKernel_on {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) {σ ℓ : Fin n → ℝ}
    (hσ : ∀ k, 0 < σ k) (hℓ : ∀ k, 0 < ℓ k) (p : Fin n → ℝ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ productLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (isStrictlyPosDef_productLocallyPeriodicKernel hσ hℓ p).comp_injective Subtype.val_injective

end LocallyPeriodicKernel

end Papers.arxiv_2311_12624
