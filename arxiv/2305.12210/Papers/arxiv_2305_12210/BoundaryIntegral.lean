module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Alipour, "The dual reciprocity
   boundary elements method for one-dimensional nonlinear parabolic partial differential
   equations", arXiv:2305.12210, https://arxiv.org/abs/2305.12210v1, DOI:
   https://doi.org/10.22541/au.168434996.63834082/v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Boundary Integral Identity and Radial Basis Particular Solutions

This module formalizes the analytical foundations of Section 2 of Peyman Alipour,
*"The dual reciprocity boundary elements method for one-dimensional nonlinear parabolic partial
differential equations"* (`arXiv:2305.12210v1`), under standard Lean axioms.

Starting from the one-dimensional Laplace fundamental solution $G(x, \xi) = \frac{1}{2}|x - \xi|$
and its spatial derivative $G'(x, \xi) = \frac{1}{2}\mathrm{sgn}(x - \xi)$, we establish the exact
one-dimensional Green's boundary integral identity on $[a, b]$ with boundary jump coefficient
$c(\xi) \in \{\frac{1}{2}, 1\}$ (accounting for the endpoint factor $\frac{1}{2}$ at
$\xi \in \{a, b\}$ and interior factor $1$ on $(a, b)$), the distributional Dirac delta pairing
against test functions with vanishing boundary traces, the global $C^2(\mathbb{R})$ regularity and
second-derivative identity $\psi_j'' = \phi_j$ for the particular solution
$\psi_j(x) = \frac{1}{2}|x - x_j|^2 + \frac{1}{6}|x - x_j|^3$ associated with the linear radial
basis function $\phi_j(x) = 1 + |x - x_j|$, the dual reciprocity conversion of the domain integral
$\int_a^b b(x) G(x, \xi)\,dx$ into pure boundary evaluations, and strict interior-boundary
collocation grids on $[a, b]$.

## Main declarations

* `Papers.arxiv_2305_12210.laplaceFundamental`: one-dimensional Laplace fundamental solution
  $G(x, \xi) = \frac{1}{2}|x - \xi|$.
* `Papers.arxiv_2305_12210.laplaceFundamentalDeriv`: spatial derivative
  $G'(x, \xi) = \frac{1}{2}\mathrm{sgn}(x - \xi)$.
* `Papers.arxiv_2305_12210.integral_laplaceFundamental_mul_deriv_deriv_eq_eval`: distributional
  identity $\int_a^b G(x, \xi)\,\varphi''(x)\,dx = \varphi(\xi)$ for $\xi \in (a, b)$ and test
  functions $\varphi$ with vanishing boundary traces $\varphi(a) = \varphi(b) = \varphi'(a) =
  \varphi'(b) = 0$.
* `Papers.arxiv_2305_12210.boundaryJumpFactor`: boundary jump factor $c(\xi) = \frac{1}{2}$ at
  $\xi \in \{a, b\}$ and $c(\xi) = 1$ otherwise.
* `Papers.arxiv_2305_12210.boundaryIntegralLHS`: boundary trace and jump functional
  $[G_\xi u']_a^b - [G_\xi' u]_a^b + c(\xi)u(\xi)$.
* `Papers.arxiv_2305_12210.boundaryIntegralLHS_eq_integral`: Green's boundary integral identity
  equating `boundaryIntegralLHS a b xi u` to $\int_a^b u''(x) G(x, \xi)\,dx$ for all
  $\xi \in [a, b]$.
* `Papers.arxiv_2305_12210.linearRBF`, `Papers.arxiv_2305_12210.rbfParticular`,
  `Papers.arxiv_2305_12210.rbfParticularDeriv`: linear radial basis function $\phi_j(x) = 1 +
  |x - x_j|$ and its global $C^2(\mathbb{R})$ particular solution $\psi_j$ and first derivative
  $\psi_j'$.
* `Papers.arxiv_2305_12210.deriv_deriv_rbfParticular` and
  `Papers.arxiv_2305_12210.contDiff_two_rbfParticular`: global identity $\psi_j''(x) = \phi_j(x)$
  for every $x, x_j \in \mathbb{R}$ and global $C^2$ smoothness of $\psi_j$.
* `Papers.arxiv_2305_12210.rbfExpansion`,
  `Papers.arxiv_2305_12210.integral_rbfExpansion_mul_laplaceFundamental`, and
  `Papers.arxiv_2305_12210.drbemBoundaryIntegralEq`: dual reciprocity domain-to-boundary
  reduction and boundary integral equation.
* `Papers.arxiv_2305_12210.IsInteriorBoundaryGrid` and
  `Papers.arxiv_2305_12210.uniformGrid`: strictly monotone collocation nodes
  $a = x_0 < x_1 < \dots < x_{m+1} = b$ and their canonical uniform realization.

## Source correspondence

* Section 2, Eq. (4) and Eq. (5): `laplaceFundamental`,
  `laplaceFundamentalDeriv`, `hasDerivAt_laplaceFundamental`, `hasDerivAt_laplaceFundamentalDeriv`,
  `integral_laplaceFundamental_mul_deriv_deriv_eq_eval`.
* Section 2, Eq. (7): `boundaryJumpFactor`, `boundaryIntegralLHS`,
  `boundaryIntegralLHS_eq_integral`, `boundaryIntegralLHS_eq_integral_of_contDiff`.
* Section 2, Eq. (8) (collocation nodes): `IsInteriorBoundaryGrid`, `uniformGrid`,
  `isInteriorBoundaryGrid_uniformGrid`.
* Section 2, Eq. (9): `rbfExpansion`.
* Section 2, Eqs. (10)–(12): `linearRBF`, `rbfParticular`,
  `rbfParticularDeriv`, `hasDerivAt_rbfParticular`, `hasDerivAt_rbfParticularDeriv`,
  `deriv_deriv_rbfParticular`, `contDiff_two_rbfParticular`.
* Section 2, Eq. (13) and Eq. (14):
  `integral_rbfExpansion_mul_laplaceFundamental`, `drbemBoundaryIntegralEq`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2305_12210

/-! ### 1. One-dimensional Laplace fundamental solution and derivative -/

/-- One-dimensional Laplace fundamental solution $G(x, \xi) = \frac{1}{2}|x - \xi|$ centered at
source point $\xi \in \mathbb{R}$. -/
noncomputable def laplaceFundamental (xi x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |x - xi|

/-- Definitional unfolding of `laplaceFundamental`. -/
theorem laplaceFundamental_def (xi x : ℝ) :
    laplaceFundamental xi x = (1 / 2 : ℝ) * |x - xi| := by rfl

/-- Pointwise evaluation of `laplaceFundamental`. -/
@[simp, grind =]
theorem laplaceFundamental_apply (xi x : ℝ) :
    laplaceFundamental xi x = (1 / 2 : ℝ) * |x - xi| := by rfl

/-- The Laplace fundamental solution vanishes on the diagonal $x = \xi$. -/
@[simp high]
theorem laplaceFundamental_self (xi : ℝ) :
    laplaceFundamental xi xi = 0 := by
  simp [laplaceFundamental_apply]

/-- Symmetry $G(x, \xi) = G(\xi, x)$ of the one-dimensional Laplace fundamental solution. -/
theorem laplaceFundamental_comm (xi x : ℝ) :
    laplaceFundamental xi x = laplaceFundamental x xi := by
  simp only [laplaceFundamental_apply, abs_sub_comm]

/-- Nonnegativity of the one-dimensional Laplace fundamental solution. -/
theorem laplaceFundamental_nonneg (xi x : ℝ) :
    0 ≤ laplaceFundamental xi x := by
  rw [laplaceFundamental_apply]
  positivity

/-- The Laplace fundamental solution vanishes if and only if field and source points coincide. -/
theorem laplaceFundamental_eq_zero_iff {xi x : ℝ} :
    laplaceFundamental xi x = 0 ↔ x = xi := by
  simp [laplaceFundamental_apply, sub_eq_zero]

/-- Continuity of $x \mapsto G(x, \xi)$ on $\mathbb{R}$ for fixed source point $\xi$. -/
theorem continuous_laplaceFundamental (xi : ℝ) :
    Continuous (laplaceFundamental xi) := by
  change Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * |x - xi|)
  fun_prop

/-- Spatial derivative $G'(x, \xi) = \frac{1}{2}\mathrm{sgn}(x - \xi)$ of the one-dimensional
Laplace fundamental solution, taking value $0$ at $x = \xi$. -/
noncomputable def laplaceFundamentalDeriv (xi x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sign (x - xi)

/-- Definitional unfolding of `laplaceFundamentalDeriv`. -/
theorem laplaceFundamentalDeriv_def (xi x : ℝ) :
    laplaceFundamentalDeriv xi x = (1 / 2 : ℝ) * Real.sign (x - xi) := by rfl

/-- Pointwise evaluation of `laplaceFundamentalDeriv`. -/
@[simp, grind =]
theorem laplaceFundamentalDeriv_apply (xi x : ℝ) :
    laplaceFundamentalDeriv xi x = (1 / 2 : ℝ) * Real.sign (x - xi) := by rfl

/-- On the diagonal $x = \xi$, `laplaceFundamentalDeriv` evaluates to $0$. -/
@[simp high]
theorem laplaceFundamentalDeriv_self (xi : ℝ) :
    laplaceFundamentalDeriv xi xi = 0 := by
  simp [laplaceFundamentalDeriv_apply]

/-- For $x < \xi$, the spatial derivative $G'(x, \xi)$ equals $-1 / 2$. -/
theorem laplaceFundamentalDeriv_of_lt {xi x : ℝ} (h : x < xi) :
    laplaceFundamentalDeriv xi x = -1 / 2 := by
  rw [laplaceFundamentalDeriv_apply, Real.sign_of_neg (sub_neg.mpr h)]
  ring

/-- For $\xi < x$, the spatial derivative $G'(x, \xi)$ equals $1 / 2$. -/
theorem laplaceFundamentalDeriv_of_gt {xi x : ℝ} (h : xi < x) :
    laplaceFundamentalDeriv xi x = 1 / 2 := by
  rw [laplaceFundamentalDeriv_apply, Real.sign_of_pos (sub_pos.mpr h)]
  ring

/-- Off the diagonal $x \neq \xi$, the fundamental solution $x \mapsto G(x, \xi)$ has derivative
$G'(x, \xi)$. -/
theorem hasDerivAt_laplaceFundamental {xi x : ℝ} (hx : x ≠ xi) :
    HasDerivAt (laplaceFundamental xi) (laplaceFundamentalDeriv xi x) x := by
  rcases hx.lt_or_gt with hlt | hgt
  · rw [laplaceFundamentalDeriv_of_lt hlt]
    have hd : HasDerivAt (fun y : ℝ ↦ (-1 / 2 : ℝ) * (y - xi)) (-1 / 2) x := by
      simpa using ((hasDerivAt_id x).sub_const xi).const_mul (-1 / 2 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    have hneg : y - xi < 0 := sub_neg.mpr hy
    rw [laplaceFundamental_apply, abs_of_neg hneg]
    ring
  · rw [laplaceFundamentalDeriv_of_gt hgt]
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - xi)) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).sub_const xi).const_mul (1 / 2 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    have hpos : 0 < y - xi := sub_pos.mpr hy
    rw [laplaceFundamental_apply, abs_of_pos hpos]

/-- Off the diagonal $x \neq \xi$, `deriv (laplaceFundamental xi) x` equals
`laplaceFundamentalDeriv xi x`. -/
theorem deriv_laplaceFundamental {xi x : ℝ} (hx : x ≠ xi) :
    deriv (laplaceFundamental xi) x = laplaceFundamentalDeriv xi x :=
  (hasDerivAt_laplaceFundamental hx).deriv

/-- Off the diagonal $x \neq \xi$, `laplaceFundamentalDeriv xi` is locally constant and therefore
has derivative $0$. -/
theorem hasDerivAt_laplaceFundamentalDeriv {xi x : ℝ} (hx : x ≠ xi) :
    HasDerivAt (laplaceFundamentalDeriv xi) 0 x := by
  rcases hx.lt_or_gt with hlt | hgt
  · refine (hasDerivAt_const x (-1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact laplaceFundamentalDeriv_of_lt hy
  · refine (hasDerivAt_const x (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact laplaceFundamentalDeriv_of_gt hy

/-- Off the diagonal $x \neq \xi$, the second derivative of the Laplace fundamental solution
vanishes. -/
theorem deriv_laplaceFundamentalDeriv {xi x : ℝ} (hx : x ≠ xi) :
    deriv (laplaceFundamentalDeriv xi) x = 0 :=
  (hasDerivAt_laplaceFundamentalDeriv hx).deriv

/-! ### 2. Boundary jump factor and one-dimensional Green's boundary integral identity -/

/-- Boundary jump coefficient $c(\xi)$ equal to $1 / 2$ when $\xi$ lies at the boundary endpoints
$a$ or $b$, and $1$ when $\xi$ lies strictly inside $(a, b)$. -/
noncomputable def boundaryJumpFactor (a b xi : ℝ) : ℝ :=
  if xi = a ∨ xi = b then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `boundaryJumpFactor`. -/
theorem boundaryJumpFactor_def (a b xi : ℝ) :
    boundaryJumpFactor a b xi = if xi = a ∨ xi = b then (1 / 2 : ℝ) else 1 := by rfl

/-- At the left endpoint $\xi = a$, the boundary jump factor equals $1 / 2$. -/
@[simp]
theorem boundaryJumpFactor_left (a b : ℝ) :
    boundaryJumpFactor a b a = 1 / 2 := by
  simp [boundaryJumpFactor_def]

/-- At the right endpoint $\xi = b$, the boundary jump factor equals $1 / 2$. -/
@[simp]
theorem boundaryJumpFactor_right (a b : ℝ) :
    boundaryJumpFactor a b b = 1 / 2 := by
  simp [boundaryJumpFactor_def]

/-- At any interior point $\xi \in (a, b)$, the boundary jump factor equals $1$. -/
theorem boundaryJumpFactor_of_mem_Ioo {a b xi : ℝ} (hxi : xi ∈ Set.Ioo a b) :
    boundaryJumpFactor a b xi = 1 := by
  rw [boundaryJumpFactor_def, ite_eq_right_iff]
  rintro (rfl | rfl)
  · exact absurd hxi.1 (lt_irrefl _)
  · exact absurd hxi.2 (lt_irrefl _)

/-- Left-hand side $[G_\xi u']_a^b - [G_\xi' u]_a^b + c(\xi) u(\xi)$ of the one-dimensional
boundary integral identity on $[a, b]$. -/
noncomputable def boundaryIntegralLHS (a b xi : ℝ) (u : ℝ → ℝ) : ℝ :=
  (laplaceFundamental xi b * deriv u b - laplaceFundamental xi a * deriv u a) -
    (laplaceFundamentalDeriv xi b * u b - laplaceFundamentalDeriv xi a * u a) +
    boundaryJumpFactor a b xi * u xi

/-- Definitional unfolding of `boundaryIntegralLHS`. -/
theorem boundaryIntegralLHS_def (a b xi : ℝ) (u : ℝ → ℝ) :
    boundaryIntegralLHS a b xi u =
      (laplaceFundamental xi b * deriv u b - laplaceFundamental xi a * deriv u a) -
        (laplaceFundamentalDeriv xi b * u b - laplaceFundamentalDeriv xi a * u a) +
        boundaryJumpFactor a b xi * u xi := by rfl

/-- Pointwise evaluation of `boundaryIntegralLHS`. -/
@[simp, grind =]
theorem boundaryIntegralLHS_apply (a b xi : ℝ) (u : ℝ → ℝ) :
    boundaryIntegralLHS a b xi u =
      (laplaceFundamental xi b * deriv u b - laplaceFundamental xi a * deriv u a) -
        (laplaceFundamentalDeriv xi b * u b - laplaceFundamentalDeriv xi a * u a) +
        boundaryJumpFactor a b xi * u xi := by rfl

/-- Fundamental-theorem-of-calculus evaluation on any subinterval $[p, q] \subseteq [a, b]$ where
$|x - \xi| = s (x - \xi)$ has constant sign $s \in \mathbb{R}$. -/
private theorem subinterval_green_eval {a b p q xi s : ℝ} {u : ℝ → ℝ}
    (hpq : p < q) (hsub : Set.Icc p q ⊆ Set.Icc a b)
    (habs : ∀ x ∈ Set.Icc p q, |x - xi| = s * (x - xi))
    (hu : ContinuousOn u (Set.Icc a b))
    (hu' : ContinuousOn (deriv u) (Set.Icc a b))
    (hu'' : ContinuousOn (deriv (deriv u)) (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) :
    ∫ x in p..q, deriv (deriv u) x * laplaceFundamental xi x =
      (1 / 2 : ℝ) * s * ((q - xi) * deriv u q - u q) -
        (1 / 2 : ℝ) * s * ((p - xi) * deriv u p - u p) := by
  let W : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * s * ((x - xi) * deriv u x - u x)
  let g : ℝ → ℝ := fun x ↦ deriv (deriv u) x * ((1 / 2 : ℝ) * (s * (x - xi)))
  have hW_cont : ContinuousOn W (Set.Icc p q) := by
    refine continuousOn_const.mul ?_
    exact ((continuousOn_id.sub continuousOn_const).mul (hu'.mono hsub)).sub (hu.mono hsub)
  have hg_cont : ContinuousOn g (Set.Icc p q) := by
    refine (hu''.mono hsub).mul ?_
    exact continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hW_deriv : ∀ x ∈ Set.Ioo p q, HasDerivAt W (g x) x := by
    intro x hx
    have hx_ab : x ∈ Set.Ioo a b := by
      have hp_ab : p ∈ Set.Icc a b := hsub ⟨le_rfl, hpq.le⟩
      have hq_ab : q ∈ Set.Icc a b := hsub ⟨hpq.le, le_rfl⟩
      exact ⟨lt_of_le_of_lt hp_ab.1 hx.1, lt_of_lt_of_le hx.2 hq_ab.2⟩
    obtain ⟨hdu, hdu'⟩ := hd x hx_ab
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - xi) * deriv u y - u y)
        ((1 * deriv u x + (x - xi) * deriv (deriv u) x) - deriv u x) x :=
      (((hasDerivAt_id x).sub_const xi).mul hdu'.hasDerivAt).sub hdu.hasDerivAt
    have h2 := h1.const_mul ((1 / 2 : ℝ) * s)
    convert h2 using 1
    dsimp [g]
    ring
  have hg_int : IntervalIntegrable g MeasureTheory.volume p q :=
    hg_cont.intervalIntegrable_of_Icc hpq.le
  have hcongr : ∫ x in p..q, deriv (deriv u) x * laplaceFundamental xi x = ∫ x in p..q, g x := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hpq.le]
    intro x hx
    dsimp [g]
    rw [laplaceFundamental_apply, habs x hx]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq.le hW_cont hW_deriv hg_int]

/-- One-dimensional Green's boundary integral identity on $[a, b]$: for every source point
$\xi \in [a, b]$ and twice-differentiable function $u$ with continuous derivatives up to second
order on $[a, b]$, the boundary functional `[G_xi u']_a^b - [G_xi' u]_a^b + c(xi) u(xi)` equals
the domain integral $\int_a^b u''(x) G(x, \xi)\,dx$. -/
theorem boundaryIntegralLHS_eq_integral {a b xi : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hxi : xi ∈ Set.Icc a b)
    (hu : ContinuousOn u (Set.Icc a b))
    (hu' : ContinuousOn (deriv u) (Set.Icc a b))
    (hu'' : ContinuousOn (deriv (deriv u)) (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) :
    boundaryIntegralLHS a b xi u =
      ∫ x in a..b, deriv (deriv u) x * laplaceFundamental xi x := by
  rcases eq_or_lt_of_le hxi.1 with rfl | hax
  · -- Left boundary case: `xi = a`.
    have heval := subinterval_green_eval (s := 1) hab Set.Subset.rfl
      (fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx.1), one_mul]) hu hu' hu'' hd
    rw [heval, boundaryIntegralLHS_apply, boundaryJumpFactor_left, laplaceFundamental_self,
      laplaceFundamentalDeriv_self, laplaceFundamentalDeriv_of_gt hab, laplaceFundamental_apply,
      abs_of_pos (sub_pos.mpr hab)]
    ring
  · rcases eq_or_lt_of_le hxi.2 with rfl | hxb
    · -- Right boundary case: `xi = b`.
      have heval := subinterval_green_eval (s := -1) hab Set.Subset.rfl
        (fun x hx ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring) hu hu' hu'' hd
      rw [heval, boundaryIntegralLHS_apply, boundaryJumpFactor_right, laplaceFundamental_self,
        laplaceFundamentalDeriv_self, laplaceFundamentalDeriv_of_lt hab, laplaceFundamental_apply,
        abs_of_neg (sub_neg.mpr hab)]
      ring
    · -- Interior case: `a < xi < b`.
      have hsub_left : Set.Icc a xi ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc_right hxb.le
      have hsub_right : Set.Icc xi b ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc_left hax.le
      have hint_cont : ContinuousOn (fun x ↦ deriv (deriv u) x * laplaceFundamental xi x)
          (Set.Icc a b) :=
        hu''.mul (continuous_laplaceFundamental xi).continuousOn
      have hint_left : IntervalIntegrable (fun x ↦ deriv (deriv u) x * laplaceFundamental xi x)
          MeasureTheory.volume a xi :=
        (hint_cont.mono hsub_left).intervalIntegrable_of_Icc hax.le
      have hint_right : IntervalIntegrable (fun x ↦ deriv (deriv u) x * laplaceFundamental xi x)
          MeasureTheory.volume xi b :=
        (hint_cont.mono hsub_right).intervalIntegrable_of_Icc hxb.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
      have heval_left := subinterval_green_eval (s := -1) hax hsub_left
        (fun x hx ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring) hu hu' hu'' hd
      have heval_right := subinterval_green_eval (s := 1) hxb hsub_right
        (fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx.1), one_mul]) hu hu' hu'' hd
      rw [heval_left, heval_right, boundaryIntegralLHS_apply,
        boundaryJumpFactor_of_mem_Ioo ⟨hax, hxb⟩, laplaceFundamentalDeriv_of_lt hax,
        laplaceFundamentalDeriv_of_gt hxb, laplaceFundamental_apply, laplaceFundamental_apply,
        abs_of_pos (sub_pos.mpr hxb), abs_of_neg (sub_neg.mpr hax)]
      ring

/-- Specialization of `boundaryIntegralLHS_eq_integral` to globally $C^2$ functions on
$\mathbb{R}$. -/
theorem boundaryIntegralLHS_eq_integral_of_contDiff {a b xi : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hxi : xi ∈ Set.Icc a b) (hu : ContDiff ℝ 2 u) :
    boundaryIntegralLHS a b xi u =
      ∫ x in a..b, deriv (deriv u) x * laplaceFundamental xi x := by
  have hu2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) u := hu
  obtain ⟨hdiff_u, -, hu1⟩ := contDiff_succ_iff_deriv.mp hu2
  obtain ⟨hdiff_du, hcont_ddu⟩ := contDiff_one_iff_deriv.mp hu1
  exact boundaryIntegralLHS_eq_integral hab hxi hdiff_u.continuous.continuousOn
    hdiff_du.continuous.continuousOn hcont_ddu.continuousOn
    (fun x _ ↦ ⟨hdiff_u x, hdiff_du x⟩)

/-- Distributional Dirac delta identity for the one-dimensional Laplace fundamental solution:
for $\xi \in (a, b)$ and any test function $\varphi$ on $[a, b]$ with vanishing boundary traces
$\varphi(a) = \varphi(b) = \varphi'(a) = \varphi'(b) = 0$, integrating $G(x, \xi)\,\varphi''(x)$
over $[a, b]$ recovers $\varphi(\xi)$. -/
theorem integral_laplaceFundamental_mul_deriv_deriv_eq_eval {a b xi : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hxi : xi ∈ Set.Ioo a b)
    (hφ : ContinuousOn φ (Set.Icc a b))
    (hφ' : ContinuousOn (deriv φ) (Set.Icc a b))
    (hφ'' : ContinuousOn (deriv (deriv φ)) (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x)
    (ha : φ a = 0) (hb : φ b = 0) (ha' : deriv φ a = 0) (hb' : deriv φ b = 0) :
    ∫ x in a..b, laplaceFundamental xi x * deriv (deriv φ) x = φ xi := by
  have hcomm : (∫ x in a..b, laplaceFundamental xi x * deriv (deriv φ) x) =
      ∫ x in a..b, deriv (deriv φ) x * laplaceFundamental xi x := by
    refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hcomm, ← boundaryIntegralLHS_eq_integral hab (Set.Ioo_subset_Icc_self hxi) hφ hφ' hφ'' hd]
  simp [boundaryIntegralLHS_apply, boundaryJumpFactor_of_mem_Ioo hxi, ha, hb, ha', hb']

/-! ### 3. Linear radial basis function and global $C^2$ particular solution -/

/-- Linear radial basis function $\phi_j(x) = 1 + |x - x_j|$ centered at $x_j \in \mathbb{R}$. -/
noncomputable def linearRBF (xj x : ℝ) : ℝ :=
  1 + |x - xj|

/-- Definitional unfolding of `linearRBF`. -/
theorem linearRBF_def (xj x : ℝ) :
    linearRBF xj x = 1 + |x - xj| := by rfl

/-- Pointwise evaluation of `linearRBF`. -/
@[simp, grind =]
theorem linearRBF_apply (xj x : ℝ) :
    linearRBF xj x = 1 + |x - xj| := by rfl

/-- At the center $x = x_j$, the linear radial basis function takes value $1$. -/
@[simp high]
theorem linearRBF_self (xj : ℝ) :
    linearRBF xj xj = 1 := by
  simp [linearRBF_apply]

/-- Symmetry $\phi_j(x) = \phi_x(x_j)$ of the linear radial basis function. -/
theorem linearRBF_comm (xj x : ℝ) :
    linearRBF xj x = linearRBF x xj := by
  simp only [linearRBF_apply, abs_sub_comm]

/-- Strict positivity $0 < 1 + |x - x_j|$ of the linear radial basis function. -/
theorem linearRBF_pos (xj x : ℝ) :
    0 < linearRBF xj x := by
  rw [linearRBF_apply]
  positivity

/-- Global continuity of $x \mapsto \phi_j(x)$ on $\mathbb{R}$. -/
theorem continuous_linearRBF (xj : ℝ) :
    Continuous (linearRBF xj) := by
  change Continuous (fun x : ℝ ↦ 1 + |x - xj|)
  fun_prop

/-- Particular solution $\psi_j(x) = \frac{1}{2}|x - x_j|^2 + \frac{1}{6}|x - x_j|^3$ satisfying
$\psi_j''(x) = 1 + |x - x_j|$ everywhere on $\mathbb{R}$. -/
noncomputable def rbfParticular (xj x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |x - xj| ^ 2 + (1 / 6 : ℝ) * |x - xj| ^ 3

/-- Definitional unfolding of `rbfParticular`. -/
theorem rbfParticular_def (xj x : ℝ) :
    rbfParticular xj x = (1 / 2 : ℝ) * |x - xj| ^ 2 + (1 / 6 : ℝ) * |x - xj| ^ 3 := by rfl

/-- Pointwise evaluation of `rbfParticular`. -/
@[simp, grind =]
theorem rbfParticular_apply (xj x : ℝ) :
    rbfParticular xj x = (1 / 2 : ℝ) * |x - xj| ^ 2 + (1 / 6 : ℝ) * |x - xj| ^ 3 := by rfl

/-- At the center $x = x_j$, the particular solution $\psi_j$ vanishes. -/
@[simp high]
theorem rbfParticular_self (xj : ℝ) :
    rbfParticular xj xj = 0 := by
  simp [rbfParticular_apply]

/-- Symmetry $\psi_j(x) = \psi_x(x_j)$ of the radial basis particular solution. -/
theorem rbfParticular_comm (xj x : ℝ) :
    rbfParticular xj x = rbfParticular x xj := by
  simp only [rbfParticular_apply, abs_sub_comm]

/-- Nonnegativity of the radial basis particular solution $\psi_j(x)$ for all
$x, x_j \in \mathbb{R}$. -/
theorem rbfParticular_nonneg (xj x : ℝ) :
    0 ≤ rbfParticular xj x := by
  rw [rbfParticular_apply]
  positivity

/-- First spatial derivative $\psi_j'(x) = (x - x_j)\left(1 + \frac{1}{2}|x - x_j|\right)$ of the
radial basis particular solution. -/
noncomputable def rbfParticularDeriv (xj x : ℝ) : ℝ :=
  (x - xj) * (1 + (1 / 2 : ℝ) * |x - xj|)

/-- Definitional unfolding of `rbfParticularDeriv`. -/
theorem rbfParticularDeriv_def (xj x : ℝ) :
    rbfParticularDeriv xj x = (x - xj) * (1 + (1 / 2 : ℝ) * |x - xj|) := by rfl

/-- Pointwise evaluation of `rbfParticularDeriv`. -/
@[simp, grind =]
theorem rbfParticularDeriv_apply (xj x : ℝ) :
    rbfParticularDeriv xj x = (x - xj) * (1 + (1 / 2 : ℝ) * |x - xj|) := by rfl

/-- At the center $x = x_j$, the first derivative $\psi_j'$ vanishes. -/
@[simp high]
theorem rbfParticularDeriv_self (xj : ℝ) :
    rbfParticularDeriv xj xj = 0 := by
  simp [rbfParticularDeriv_apply]

/-- Antisymmetry $\psi_{x_j}'(x) = -\psi_x'(x_j)$ of `rbfParticularDeriv`. -/
theorem rbfParticularDeriv_antisymm (xj x : ℝ) :
    rbfParticularDeriv xj x = -rbfParticularDeriv x xj := by
  simp only [rbfParticularDeriv_apply, abs_sub_comm x xj]
  ring

/-- Polynomial derivative of the left branch $\frac{1}{2}(y - x_j)^2 - \frac{1}{6}(y - x_j)^3$ of
`rbfParticular`. -/
private theorem hasDerivAt_rbfParticular_leftPoly (xj x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - xj) ^ 2 - (1 / 6 : ℝ) * (y - xj) ^ 3)
      ((x - xj) * (1 - (1 / 2 : ℝ) * (x - xj))) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - xj) 1 x := (hasDerivAt_id x).sub_const xj
  have hpoly := ((hd.pow 2).const_mul (1 / 2 : ℝ)).sub ((hd.pow 3).const_mul (1 / 6 : ℝ))
  convert hpoly using 1
  ring

/-- Polynomial derivative of the right branch $\frac{1}{2}(y - x_j)^2 + \frac{1}{6}(y - x_j)^3$ of
`rbfParticular`. -/
private theorem hasDerivAt_rbfParticular_rightPoly (xj x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - xj) ^ 2 + (1 / 6 : ℝ) * (y - xj) ^ 3)
      ((x - xj) * (1 + (1 / 2 : ℝ) * (x - xj))) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - xj) 1 x := (hasDerivAt_id x).sub_const xj
  have hpoly := ((hd.pow 2).const_mul (1 / 2 : ℝ)).add ((hd.pow 3).const_mul (1 / 6 : ℝ))
  convert hpoly using 1
  ring

/-- For every center $x_j \in \mathbb{R}$ and every point $x \in \mathbb{R}$ (including $x = x_j$),
`rbfParticular xj` has derivative `rbfParticularDeriv xj x` at $x$. -/
theorem hasDerivAt_rbfParticular (xj x : ℝ) :
    HasDerivAt (rbfParticular xj) (rbfParticularDeriv xj x) x := by
  obtain hlt | rfl | hgt := lt_trichotomy x xj
  · have htarget : rbfParticularDeriv xj x = (x - xj) * (1 - (1 / 2 : ℝ) * (x - xj)) := by
      rw [rbfParticularDeriv_apply, abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [htarget]
    refine (hasDerivAt_rbfParticular_leftPoly xj x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    rw [rbfParticular_apply, abs_of_neg (sub_neg.mpr hy)]
    ring
  · rw [rbfParticularDeriv_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
    have hleft : HasDerivWithinAt (rbfParticular x) 0 (Set.Iic x) x := by
      have hp : HasDerivWithinAt
          (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - x) ^ 2 - (1 / 6 : ℝ) * (y - x) ^ 3) 0 (Set.Iic x) x := by
        simpa using (hasDerivAt_rbfParticular_leftPoly x x).hasDerivWithinAt
      refine hp.congr (fun y hy ↦ ?_) (by simp)
      rw [rbfParticular_apply, abs_of_nonpos (sub_nonpos.mpr hy)]
      ring
    have hright : HasDerivWithinAt (rbfParticular x) 0 (Set.Ici x) x := by
      have hp : HasDerivWithinAt
          (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - x) ^ 2 + (1 / 6 : ℝ) * (y - x) ^ 3) 0 (Set.Ici x) x := by
        simpa using (hasDerivAt_rbfParticular_rightPoly x x).hasDerivWithinAt
      refine hp.congr (fun y hy ↦ ?_) (by simp)
      rw [rbfParticular_apply, abs_of_nonneg (sub_nonneg.mpr hy)]
    exact hleft.union hright
  · have htarget : rbfParticularDeriv xj x = (x - xj) * (1 + (1 / 2 : ℝ) * (x - xj)) := by
      rw [rbfParticularDeriv_apply, abs_of_pos (sub_pos.mpr hgt)]
    rw [htarget]
    refine (hasDerivAt_rbfParticular_rightPoly xj x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    rw [rbfParticular_apply, abs_of_pos (sub_pos.mpr hy)]

/-- Global first derivative formula $\psi_j'(x) = (x - x_j)\left(1 + \frac{1}{2}|x - x_j|\right)$
for all $x_j, x \in \mathbb{R}$. -/
@[simp]
theorem deriv_rbfParticular (xj x : ℝ) :
    deriv (rbfParticular xj) x = rbfParticularDeriv xj x :=
  (hasDerivAt_rbfParticular xj x).deriv

/-- Polynomial derivative of the left branch $(y - x_j) - \frac{1}{2}(y - x_j)^2$ of
`rbfParticularDeriv`. -/
private theorem hasDerivAt_rbfParticularDeriv_leftPoly (xj x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - xj) - (1 / 2 : ℝ) * (y - xj) ^ 2) (1 - (x - xj)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - xj) 1 x := (hasDerivAt_id x).sub_const xj
  have hpoly := hd.sub ((hd.pow 2).const_mul (1 / 2 : ℝ))
  convert hpoly using 1
  ring

/-- Polynomial derivative of the right branch $(y - x_j) + \frac{1}{2}(y - x_j)^2$ of
`rbfParticularDeriv`. -/
private theorem hasDerivAt_rbfParticularDeriv_rightPoly (xj x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - xj) + (1 / 2 : ℝ) * (y - xj) ^ 2) (1 + (x - xj)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - xj) 1 x := (hasDerivAt_id x).sub_const xj
  have hpoly := hd.add ((hd.pow 2).const_mul (1 / 2 : ℝ))
  convert hpoly using 1
  ring

/-- For every center $x_j \in \mathbb{R}$ and every point $x \in \mathbb{R}$ (including $x = x_j$),
`rbfParticularDeriv xj` has derivative `linearRBF xj x` at $x$. -/
theorem hasDerivAt_rbfParticularDeriv (xj x : ℝ) :
    HasDerivAt (rbfParticularDeriv xj) (linearRBF xj x) x := by
  obtain hlt | rfl | hgt := lt_trichotomy x xj
  · have htarget : linearRBF xj x = 1 - (x - xj) := by
      rw [linearRBF_apply, abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [htarget]
    refine (hasDerivAt_rbfParticularDeriv_leftPoly xj x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    rw [rbfParticularDeriv_apply, abs_of_neg (sub_neg.mpr hy)]
    ring
  · rw [linearRBF_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
    have hleft : HasDerivWithinAt (rbfParticularDeriv x) 1 (Set.Iic x) x := by
      have hp : HasDerivWithinAt
          (fun y : ℝ ↦ (y - x) - (1 / 2 : ℝ) * (y - x) ^ 2) 1 (Set.Iic x) x := by
        simpa using (hasDerivAt_rbfParticularDeriv_leftPoly x x).hasDerivWithinAt
      refine hp.congr (fun y hy ↦ ?_) (by simp)
      rw [rbfParticularDeriv_apply, abs_of_nonpos (sub_nonpos.mpr hy)]
      ring
    have hright : HasDerivWithinAt (rbfParticularDeriv x) 1 (Set.Ici x) x := by
      have hp : HasDerivWithinAt
          (fun y : ℝ ↦ (y - x) + (1 / 2 : ℝ) * (y - x) ^ 2) 1 (Set.Ici x) x := by
        simpa using (hasDerivAt_rbfParticularDeriv_rightPoly x x).hasDerivWithinAt
      refine hp.congr (fun y hy ↦ ?_) (by simp)
      rw [rbfParticularDeriv_apply, abs_of_nonneg (sub_nonneg.mpr hy)]
      ring
    exact hleft.union hright
  · have htarget : linearRBF xj x = 1 + (x - xj) := by
      rw [linearRBF_apply, abs_of_pos (sub_pos.mpr hgt)]
    rw [htarget]
    refine (hasDerivAt_rbfParticularDeriv_rightPoly xj x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    rw [rbfParticularDeriv_apply, abs_of_pos (sub_pos.mpr hy)]
    ring

/-- Global derivative formula $(\psi_j')'(x) = 1 + |x - x_j|$ for all $x_j, x \in \mathbb{R}$. -/
@[simp]
theorem deriv_rbfParticularDeriv (xj x : ℝ) :
    deriv (rbfParticularDeriv xj) x = linearRBF xj x :=
  (hasDerivAt_rbfParticularDeriv xj x).deriv

/-- Global second-derivative particular-solution identity $\psi_j''(x) = \phi_j(x)$ on all of
$\mathbb{R}$, including at the singular node $x = x_j$. -/
@[simp]
theorem deriv_deriv_rbfParticular (xj x : ℝ) :
    deriv (deriv (rbfParticular xj)) x = linearRBF xj x := by
  rw [funext (deriv_rbfParticular xj), deriv_rbfParticularDeriv]

/-- The radial basis particular solution $\psi_j$ belongs globally to $C^2(\mathbb{R})$. -/
theorem contDiff_two_rbfParticular (xj : ℝ) :
    ContDiff ℝ 2 (rbfParticular xj) := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (rbfParticular xj)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_rbfParticular xj x).differentiableAt, by simp, ?_⟩
  rw [funext (deriv_rbfParticular xj), contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_rbfParticularDeriv xj x).differentiableAt, ?_⟩
  rw [funext (deriv_rbfParticularDeriv xj)]
  exact continuous_linearRBF xj

/-- Explicit expansion of `boundaryIntegralLHS` applied to `rbfParticular xj` in terms of
`rbfParticularDeriv xj` and `rbfParticular xj`. -/
theorem boundaryIntegralLHS_rbfParticular (a b xi xj : ℝ) :
    boundaryIntegralLHS a b xi (rbfParticular xj) =
      (laplaceFundamental xi b * rbfParticularDeriv xj b -
        laplaceFundamental xi a * rbfParticularDeriv xj a) -
        (laplaceFundamentalDeriv xi b * rbfParticular xj b -
          laplaceFundamentalDeriv xi a * rbfParticular xj a) +
        boundaryJumpFactor a b xi * rbfParticular xj xi := by
  simp [boundaryIntegralLHS_apply]

/-! ### 4. Dual reciprocity domain-to-boundary identity and boundary integral equation -/

/-- Radial basis function expansion $\sum_{j=1}^N \alpha_j \phi_j(x)$ over $N$ collocation
centers $x_j$. -/
noncomputable def rbfExpansion {N : ℕ} (xj α : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, α j * linearRBF (xj j) x

/-- Definitional unfolding of `rbfExpansion`. -/
theorem rbfExpansion_def {N : ℕ} (xj α : Fin N → ℝ) (x : ℝ) :
    rbfExpansion xj α x = ∑ j : Fin N, α j * linearRBF (xj j) x := by rfl

/-- Pointwise evaluation of `rbfExpansion`. -/
@[simp, grind =]
theorem rbfExpansion_apply {N : ℕ} (xj α : Fin N → ℝ) (x : ℝ) :
    rbfExpansion xj α x = ∑ j : Fin N, α j * linearRBF (xj j) x := by rfl

/-- Global continuity of the radial basis expansion `rbfExpansion xj α`. -/
theorem continuous_rbfExpansion {N : ℕ} (xj α : Fin N → ℝ) :
    Continuous (rbfExpansion xj α) := by
  change Continuous (fun x : ℝ ↦ ∑ j : Fin N, α j * linearRBF (xj j) x)
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_linearRBF (xj j))

/-- Dual reciprocity domain-to-boundary identity: integrating the radial basis expansion
$\sum_j \alpha_j \phi_j(x)$ against the Laplace fundamental solution $G(x, \xi)$ over $[a, b]$
reduces to the weighted sum of boundary functionals of the particular solutions $\psi_j$. -/
theorem integral_rbfExpansion_mul_laplaceFundamental {N : ℕ} {a b xi : ℝ}
    (hab : a < b) (hxi : xi ∈ Set.Icc a b) (xj α : Fin N → ℝ) :
    ∫ x in a..b, rbfExpansion xj α x * laplaceFundamental xi x =
      ∑ j : Fin N, boundaryIntegralLHS a b xi (rbfParticular (xj j)) * α j := by
  have hsum : (fun x : ℝ ↦ rbfExpansion xj α x * laplaceFundamental xi x) =
      fun x : ℝ ↦ ∑ j : Fin N, α j * (linearRBF (xj j) x * laplaceFundamental xi x) := by
    ext x
    simp only [rbfExpansion_apply, Finset.sum_mul, mul_assoc]
  rw [hsum, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hlap : (∫ x in a..b, linearRBF (xj j) x * laplaceFundamental xi x) =
        boundaryIntegralLHS a b xi (rbfParticular (xj j)) := by
      rw [boundaryIntegralLHS_eq_integral_of_contDiff hab hxi (contDiff_two_rbfParticular (xj j))]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [deriv_deriv_rbfParticular]
    rw [hlap, mul_comm]
  · intro j _
    exact (continuous_const.mul
      ((continuous_linearRBF (xj j)).mul (continuous_laplaceFundamental xi))).intervalIntegrable a b

/-- Dual reciprocity boundary integral equation on $[a, b]$: whenever $u''$ coincides on $[a, b]$
with the radial basis expansion $\sum_j \alpha_j \phi_j$, the boundary integral functional of $u$
equals the corresponding linear combination of boundary functionals of $\psi_j$. -/
theorem drbemBoundaryIntegralEq {N : ℕ} {a b xi : ℝ} {u : ℝ → ℝ} {xj α : Fin N → ℝ}
    (hab : a < b) (hxi : xi ∈ Set.Icc a b)
    (hu : ContinuousOn u (Set.Icc a b))
    (hu' : ContinuousOn (deriv u) (Set.Icc a b))
    (hu'' : ContinuousOn (deriv (deriv u)) (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x)
    (hb : ∀ x ∈ Set.Icc a b, deriv (deriv u) x = rbfExpansion xj α x) :
    boundaryIntegralLHS a b xi u =
      ∑ j : Fin N, boundaryIntegralLHS a b xi (rbfParticular (xj j)) * α j := by
  rw [boundaryIntegralLHS_eq_integral hab hxi hu hu' hu'' hd,
    ← integral_rbfExpansion_mul_laplaceFundamental hab hxi xj α]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hab.le]
  intro x hx
  dsimp only
  rw [hb x hx]

/-! ### 5. Interior-boundary collocation grids -/

/-- Predicate asserting that $x : \mathrm{Fin}(m + 2) \to \mathbb{R}$ is a strictly increasing
collocation grid $a = x_0 < x_1 < \dots < x_{m+1} = b$ on a nondegenerate interval $[a, b]$. -/
def IsInteriorBoundaryGrid {m : ℕ} (a b : ℝ) (x : Fin (m + 2) → ℝ) : Prop :=
  a < b ∧ StrictMono x ∧ x 0 = a ∧ x (Fin.last (m + 1)) = b

/-- Definitional unfolding of `IsInteriorBoundaryGrid`. -/
theorem isInteriorBoundaryGrid_def {m : ℕ} (a b : ℝ) (x : Fin (m + 2) → ℝ) :
    IsInteriorBoundaryGrid a b x =
      (a < b ∧ StrictMono x ∧ x 0 = a ∧ x (Fin.last (m + 1)) = b) := by rfl

/-- Logical characterization of `IsInteriorBoundaryGrid`. -/
@[simp, grind =]
theorem isInteriorBoundaryGrid_iff {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ} :
    IsInteriorBoundaryGrid a b x ↔
      a < b ∧ StrictMono x ∧ x 0 = a ∧ x (Fin.last (m + 1)) = b := by rfl

namespace IsInteriorBoundaryGrid

/-- An interior-boundary collocation grid requires a nondegenerate interval $a < b$. -/
theorem lt {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) : a < b :=
  hx.1

/-- Strictly increasing ordering of collocation nodes. -/
theorem strictMono {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) : StrictMono x :=
  hx.2.1

/-- Injectivity of the collocation node map. -/
theorem injective {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) : Function.Injective x :=
  hx.2.1.injective

/-- The initial grid node $x_0$ coincides with the left endpoint $a$. -/
theorem zero_eq {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) : x 0 = a :=
  hx.2.2.1

/-- The terminal grid node $x_{m+1}$ coincides with the right endpoint $b$. -/
theorem last_eq {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) : x (Fin.last (m + 1)) = b :=
  hx.2.2.2

/-- Every collocation node lies in the closed interval $[a, b]$. -/
theorem mem_Icc {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (i : Fin (m + 2)) :
    x i ∈ Set.Icc a b :=
  ⟨hx.2.2.1 ▸ hx.2.1.monotone (Fin.zero_le i), hx.2.2.2 ▸ hx.2.1.monotone (Fin.le_last i)⟩

/-- Every interior collocation node $x_{k+1}$ ($0 \le k < m$) lies strictly inside $(a, b)$. -/
theorem mem_Ioo_of_interior {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (k : Fin m) :
    x (Fin.succ (Fin.castSucc k)) ∈ Set.Ioo a b := by
  have h0 : (0 : Fin (m + 2)) < Fin.succ (Fin.castSucc k) := Fin.succ_pos _
  have hlast : Fin.succ (Fin.castSucc k) < Fin.last (m + 1) := by
    rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    exact Nat.succ_lt_succ k.isLt
  exact ⟨hx.2.2.1 ▸ hx.2.1 h0, hx.2.2.2 ▸ hx.2.1 hlast⟩

/-- The boundary jump factor at the initial node $x_0 = a$ equals $1 / 2$. -/
theorem boundaryJumpFactor_zero {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) :
    boundaryJumpFactor a b (x 0) = 1 / 2 := by
  rw [hx.2.2.1, boundaryJumpFactor_left]

/-- The boundary jump factor at the terminal node $x_{m+1} = b$ equals $1 / 2$. -/
theorem boundaryJumpFactor_last {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) :
    boundaryJumpFactor a b (x (Fin.last (m + 1))) = 1 / 2 := by
  rw [hx.2.2.2, boundaryJumpFactor_right]

/-- The boundary jump factor at every interior node $x_{k+1}$ equals $1$. -/
theorem boundaryJumpFactor_interior {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (k : Fin m) :
    boundaryJumpFactor a b (x (Fin.succ (Fin.castSucc k))) = 1 :=
  boundaryJumpFactor_of_mem_Ioo (hx.mem_Ioo_of_interior k)

end IsInteriorBoundaryGrid

/-- Uniform collocation grid $x_i = a + i \frac{b - a}{m + 1}$ with $m$ interior nodes and $2$
boundary endpoints on $[a, b]$. -/
noncomputable def uniformGrid (a b : ℝ) (m : ℕ) : Fin (m + 2) → ℝ :=
  fun i ↦ a + (i.val : ℝ) * ((b - a) / ((m : ℝ) + 1))

/-- Definitional unfolding of `uniformGrid`. -/
theorem uniformGrid_def (a b : ℝ) (m : ℕ) :
    uniformGrid a b m = fun i ↦ a + (i.val : ℝ) * ((b - a) / ((m : ℝ) + 1)) := by rfl

/-- Pointwise evaluation of `uniformGrid`. -/
@[simp, grind =]
theorem uniformGrid_apply (a b : ℝ) (m : ℕ) (i : Fin (m + 2)) :
    uniformGrid a b m i = a + (i.val : ℝ) * ((b - a) / ((m : ℝ) + 1)) := by rfl

/-- At index $0$, the uniform collocation grid evaluates to the left endpoint $a$. -/
@[simp high]
theorem uniformGrid_zero (a b : ℝ) (m : ℕ) :
    uniformGrid a b m 0 = a := by
  simp [uniformGrid_apply]

/-- At the terminal index `Fin.last (m + 1)`, the uniform collocation grid evaluates to $b$. -/
@[simp high]
theorem uniformGrid_last (a b : ℝ) (m : ℕ) :
    uniformGrid a b m (Fin.last (m + 1)) = b := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [uniformGrid_apply, Fin.val_last, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm]
  ring

/-- For any $a < b$ and $m \in \mathbb{N}$, `uniformGrid a b m` forms a valid interior-boundary
collocation grid on $[a, b]$. -/
theorem isInteriorBoundaryGrid_uniformGrid {a b : ℝ} (m : ℕ) (hab : a < b) :
    IsInteriorBoundaryGrid a b (uniformGrid a b m) := by
  refine ⟨hab, ?_, uniformGrid_zero a b m, uniformGrid_last a b m⟩
  intro i j hij
  have hstep : 0 < (b - a) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr hab) (by positivity)
  have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  rw [uniformGrid_apply, uniformGrid_apply]
  linarith [mul_lt_mul_of_pos_right hij_real hstep]

end Papers.arxiv_2305_12210
