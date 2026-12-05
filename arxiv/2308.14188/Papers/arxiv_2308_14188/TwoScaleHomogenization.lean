module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-Scale Homogenization and Downscaling Operator Formulation

This module formalizes the multiscale elliptic homogenization theory and the homogenized-to-fine
downscaling operator on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

Starting from the oscillatory divergence-form elliptic boundary value problem
`-\sum_{i,j} \partial_{x_i}(a_{ij}(x/\varepsilon) \partial_{x_j} u_\varepsilon(x)) = f(x)` on a
domain `\Omega \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)` with homogeneous
Dirichlet boundary conditions, we formalize the two-scale evaluation
`x \mapsto U(x, \varepsilon^{-1} \cdot x)`, the truncated two-scale asymptotic expansion
`u_0 + \varepsilon u_1 + \varepsilon^2 u_2`, the scale-separated partial differential operators
`A_1`, `A_2`, `A_3`, the exact `C^2` two-scale chain-rule decomposition
`A^\varepsilon = \varepsilon^{-2} A_1 + \varepsilon^{-1} A_2 + \varepsilon^0 A_3`, the 5-power
polynomial expansion of `A^\varepsilon(u_0 + \varepsilon u_1 + \varepsilon^2 u_2)` yielding the
cascade `A_1 u_0 = 0`, `A_1 u_1 + A_2 u_0 = 0`, and `A_1 u_2 + A_2 u_1 + A_3 u_0 = f`, the periodic
ODE energy uniqueness theorem showing smooth 1-periodic solutions of `-(a w')' = 0` (`a > 0`) are
constant, the unit-cell periodic corrector problem for `\chi_j`, the first-order corrector
separation of variables `u_1(x, y) = \sum_j \chi_j(y) \partial_{x_j} u_0(x)`, the first-order
fine-scale approximation `u_{\varepsilon,1}(x) = u_0(x) + \varepsilon \sum_j \chi_j(x/\varepsilon)
\partial_{x_j} u_0(x)`, its linear operator formulation `G(u_0) = u_{\varepsilon,1}`, and an
explicit closed-form non-constant trigonometric instantiation of the periodic cell corrector in
every spatial dimension `d \ge 1`.

## Main declarations

* `Papers.arxiv_2308_14188.coordPartial`, `Papers.arxiv_2308_14188.multiscaleEllipticOp`,
  `Papers.arxiv_2308_14188.IsMultiscaleEllipticDirichletSol`: coordinate partial derivative
  `\partial_{x_i} u(x) = D u(x)(e_i)` on `EuclideanSpace ℝ (Fin d)` and multiscale divergence-form
  elliptic operator `A^\varepsilon` with homogeneous Dirichlet boundary condition on `\Omega`.
* `Papers.arxiv_2308_14188.twoScaleEval`, `Papers.arxiv_2308_14188.twoScaleAnsatz`,
  `Papers.arxiv_2308_14188.unitCell`, `Papers.arxiv_2308_14188.IsUnitCellPeriodic`,
  `Papers.arxiv_2308_14188.HasZeroUnitCellMean`: two-scale evaluation, second-order asymptotic
  ansatz, unit cell `[0, 1]^d`, lattice `1`-periodicity, and zero unit-cell mean.
* `Papers.arxiv_2308_14188.twoScaleOpA1`, `Papers.arxiv_2308_14188.twoScaleOpA2`,
  `Papers.arxiv_2308_14188.twoScaleOpA3`,
  `Papers.arxiv_2308_14188.multiscaleEllipticOp_twoScaleEval`,
  `Papers.arxiv_2308_14188.multiscaleEllipticOp_twoScaleAnsatz`,
  `Papers.arxiv_2308_14188.twoScaleAnsatz_cascade_eq_forcing`,
  `Papers.arxiv_2308_14188.exists_ne_typo_twoScaleDecomposition`: scale-separated operators
  `A_1, A_2, A_3`, exact `C^2` two-scale chain-rule decomposition of `A^\varepsilon`, 5-power
  expansion under the homogenization cascade, and counterexample to the `\varepsilon A_3` typo.
* `Papers.arxiv_2308_14188.periodic_ode_energy_eq_zero`,
  `Papers.arxiv_2308_14188.periodic_ode_isConst_of_pos`,
  `Papers.arxiv_2308_14188.IsPeriodicCellCorrector`,
  `Papers.arxiv_2308_14188.firstOrderCorrectorProfile`,
  `Papers.arxiv_2308_14188.twoScaleOpA1_add_twoScaleOpA2_firstOrderCorrectorProfile`: periodic 1D
  ODE energy uniqueness, periodic unit-cell corrector specification, separation-of-variables profile
  `u_1(x, y) = \sum_j \chi_j(y) \partial_{x_j} u_0(x)`, and cancellation `A_1 u_1 + A_2 u_0 = 0`.
* `Papers.arxiv_2308_14188.firstOrderFineApprox`, `Papers.arxiv_2308_14188.downscalingOperator`,
  `Papers.arxiv_2308_14188.downscalingLinearMap`,
  `Papers.arxiv_2308_14188.isPeriodicCellCorrector_trig`: first-order fine-scale approximation
  `u_{\varepsilon,1}`, linear homogenized-to-fine-scale operator `G(u_0) = u_{\varepsilon,1}`, and
  explicit non-constant oscillatory trigonometric periodic cell corrector for all `d \ge 1`.

## Source correspondence

* `main.tex` (`arXiv:2308.14188v1`), Section 2
  (`\label{sec:problem-formulation}`, lines 110–186):
  * `\label{eq:homogeneization-multiscale}` (lines 114–119) — `multiscaleEllipticOp`,
    `IsMultiscaleEllipticDirichletSol`.
  * `\label{eqn_homg_asym}` (lines 120–125) — `twoScaleEval`, `twoScaleAnsatz`,
    `IsUnitCellPeriodic`.
  * Scale-separated operators and chain rule (lines 126–146) — `twoScaleOpA1`, `twoScaleOpA2`,
    `twoScaleOpA3`, `multiscaleEllipticOp_twoScaleEval`, `exists_ne_typo_twoScaleDecomposition`.
  * `\label{homog_u0}`, `\label{homog_u2}` (lines 147–163) —
    `multiscaleEllipticOp_twoScaleAnsatz`, `twoScaleAnsatz_cascade_eq_forcing`,
    `periodic_ode_energy_eq_zero`, `periodic_ode_isConst_of_pos`, `twoScaleOpA1_slowScaleLift`,
    `twoScaleOpA2_slowScaleLift`, `homog_u1_iff_slowScaleLift`.
  * Cell problem and first-order corrector (lines 164–174) — `unitCell`, `HasZeroUnitCellMean`,
    `IsPeriodicCellCorrector`, `firstOrderCorrectorProfile`,
    `twoScaleOpA1_add_twoScaleOpA2_firstOrderCorrectorProfile`, `isPeriodicCellCorrector_trig`.
  * `\label{eqn_key_eqn}` and operator form `G(u_0)` (lines 175–186) — `firstOrderFineApprox`,
    `downscalingOperator`, `downscalingOperator_apply`, `downscalingLinearMap`.

## Formalization Notes

* In `main.tex` (`arXiv:2308.14188v1`), line 133 states the operator
  decomposition `A^\varepsilon = \varepsilon^{-2} A_1 + \varepsilon^{-1} A_2 + \varepsilon^0 A_3`,
  whereas line 146 writes `\varepsilon^{-2} A_1 u_\varepsilon + \varepsilon^{-1} A_2 u_\varepsilon +
  \varepsilon A_3 u_\varepsilon = f` with `\varepsilon A_3` in place of `\varepsilon^0 A_3 = A_3`
  before equating powers of `\varepsilon` to obtain `A_1 u_2 + A_2 u_1 + A_3 u_0 = f` (line 150).
  Theorem `exists_ne_typo_twoScaleDecomposition` demonstrates on `d = 1` with smooth constant
  permeability `a \equiv 1`, smooth profile `U(x, y) = \frac{1}{2} x_0^2`, and `\varepsilon = 1/2`
  that `\varepsilon^{-2} A_1 + \varepsilon^{-1} A_2 + \varepsilon A_3` evaluates to `-1/2 \neq -1 =
  A^\varepsilon(U(\cdot, \varepsilon^{-1}\cdot))`, while `multiscaleEllipticOp_twoScaleEval` proves
  the exact identity with `\varepsilon^0 A_3 = A_3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14188

open MeasureTheory Set Filter Topology

/-! ### Part 1: Coordinate partial derivatives and multiscale elliptic operator -/

section CoordPartial

variable {d : ℕ}

/-- Directional coordinate partial derivative `\partial_{x_i} u(x) = D u(x)(e_i)` along the `i`-th
standard basis vector of `EuclideanSpace ℝ (Fin d)`. -/
def coordPartial (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ := fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Function-level unfolding of `coordPartial`. -/
theorem coordPartial_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    coordPartial u i = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by
  ext x; rw [coordPartial]

@[simp, grind =]
theorem coordPartial_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := by rw [coordPartial]

theorem coordPartial_const (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ ↦ c) i x = 0 := by simp [coordPartial]

@[grind =]
theorem coordPartial_zero (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (0 : EuclideanSpace ℝ (Fin d) → ℝ) i x = 0 := coordPartial_const 0 i x

/-- Additivity of `coordPartial` for differentiable functions at `x`. -/
theorem coordPartial_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    coordPartial (fun z ↦ u z + v z) i x = coordPartial u i x + coordPartial v i x := by
  change fderiv ℝ (u + v) x (EuclideanSpace.single i 1) = _; rw [fderiv_add hu hv]; rfl

/-- Subtraction rule for `coordPartial` for differentiable functions at `x`. -/
theorem coordPartial_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    coordPartial (fun z ↦ u z - v z) i x = coordPartial u i x - coordPartial v i x := by
  change fderiv ℝ (u - v) x (EuclideanSpace.single i 1) = _; rw [fderiv_sub hu hv]; rfl

/-- Scalar-multiplication linearity of `coordPartial`. -/
theorem coordPartial_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun z ↦ c * u z) i x = c * coordPartial u i x := by
  change fderiv ℝ (c • u) x (EuclideanSpace.single i 1) = c * coordPartial u i x
  rw [fderiv_const_smul_field]; simp [coordPartial]

/-- Scalar-multiplication linearity of `coordPartial` for `c • u`. -/
@[grind =]
theorem coordPartial_const_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (c • u) i x = c * coordPartial u i x := coordPartial_const_mul c u i x

/-- Finite-sum linearity of `coordPartial`. -/
theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, DifferentiableAt ℝ (u k) x) (i : Fin d) :
    coordPartial (fun z ↦ ∑ k ∈ s, u k z) i x = ∑ k ∈ s, coordPartial (u k) i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_d : ∀ k ∈ s, DifferentiableAt ℝ (u k) x := fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [coordPartial_add (hu a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs_d),
      ih hs_d]

/-- Leibniz product rule for `coordPartial`. -/
theorem coordPartial_mul {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    coordPartial (fun z ↦ u z * v z) i x =
      coordPartial u i x * v x + u x * coordPartial v i x := by
  change fderiv ℝ (u * v) x (EuclideanSpace.single i 1) = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, coordPartial_apply, smul_eq_mul]; ring

/-- Rescaling chain rule `\partial_{x_i}(w(\varepsilon^{-1} \cdot x)) = \varepsilon^{-1}
(\partial_{y_i} w)(\varepsilon^{-1} \cdot x)`. -/
theorem coordPartial_comp_inv_smul {w : EuclideanSpace ℝ (Fin d) → ℝ} (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hw : DifferentiableAt ℝ w (ε⁻¹ • x)) (i : Fin d) :
    coordPartial (fun z ↦ w (ε⁻¹ • z)) i x = ε⁻¹ * coordPartial w i (ε⁻¹ • x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hcomp : HasFDerivAt (fun z ↦ w (L z)) ((fderiv ℝ w (L x)).comp L) x :=
    hw.hasFDerivAt.comp x L.hasFDerivAt
  change fderiv ℝ (fun z ↦ w (L z)) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]; simp [L, coordPartial]

/-- Coordinate evaluation `x \mapsto x_j` has partial derivative `\delta_{ij}`. -/
theorem coordPartial_ofLp_apply (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp j) i x = if i = j then 1 else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  change coordPartial L i x = _; rw [coordPartial, L.fderiv]; simp [L, eq_comm]

/-- Smoothness of `coordPartial u i` of order `n` when `u` is `C^{n+1}`. -/
theorem contDiff_coordPartial {n : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (n + 1) u) (i : Fin d) : ContDiff ℝ n (coordPartial u i) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hu.fderiv_right le_rfl)

/-- Differentiability of `coordPartial u i` when `u` is `C^2`. -/
theorem differentiable_coordPartial {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin d) : Differentiable ℝ (coordPartial u i) :=
  (contDiff_coordPartial (n := 1) hu i).differentiable one_ne_zero

/-- Symmetry of mixed second coordinate partial derivatives for `C^2` functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem coordPartial_comm {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    coordPartial (coordPartial u j) i x = coordPartial (coordPartial u i) j x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_eval : ∀ a b : Fin d, coordPartial (coordPartial u b) a x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
    have hcomp : HasFDerivAt (fun z ↦ ev (fderiv ℝ u z)) (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    change (fderiv ℝ (fun z ↦ ev (fderiv ℝ u z)) x) (EuclideanSpace.single a 1) = _
    rw [hcomp.fderiv]; rfl
  rw [h_eval i j, h_eval j i]
  exact (hu.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- In dimension `d = 1`, `coordPartial` along coordinate `0` coincides with the 1D `deriv` along
the basis line `t \mapsto t \cdot e_0`. -/
theorem coordPartial_fin1_eq_deriv (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    coordPartial u 0 x = deriv (fun t : ℝ ↦ u (EuclideanSpace.single 0 t)) (x.ofLp 0) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hLx : L (x.ofLp 0) = x := by ext i; fin_cases i; simp [L]
  have hfun : (fun t : ℝ ↦ u (EuclideanSpace.single 0 t)) = fun t : ℝ ↦ u (L t) := by
    ext t; congr 1; ext i; fin_cases i; simp [L]
  rw [hfun]
  by_cases hu : DifferentiableAt ℝ u x
  · have hf : HasFDerivAt u (fderiv ℝ u (L (x.ofLp 0))) (L (x.ofLp 0)) := by
      rw [hLx]; exact hu.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ u (L t)) (fderiv ℝ u (L (x.ofLp 0)) (L 1)) (x.ofLp 0) :=
      hf.comp_hasDerivAt (x.ofLp 0) (by simpa using L.hasDerivAt)
    rw [hcomp.deriv, hLx]; simp [L, coordPartial]
  · have hnot : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ u (L t)) (x.ofLp 0) := fun hd ↦ hu <| by
      let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hu_eq : u = (fun t : ℝ ↦ u (L t)) ∘ P := by
        ext z; change u z = u (L (z.ofLp 0)); congr 1; ext i; fin_cases i; simp [L]
      rw [hu_eq]; exact hd.comp x P.differentiableAt
    rw [coordPartial, fderiv_zero_of_not_differentiableAt hu,
      deriv_zero_of_not_differentiableAt hnot]; simp

/-- For a scalar function `g : ℝ → ℝ` lifted to `EuclideanSpace ℝ (Fin 1)`, `coordPartial` recovers
`deriv g`. -/
theorem coordPartial_fin1_comp_ofLp (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z.ofLp 0)) 0 x = deriv g (x.ofLp 0) := by
  rw [coordPartial_fin1_eq_deriv]
  have h : (fun t : ℝ ↦ g ((EuclideanSpace.single (0 : Fin 1) t).ofLp 0)) = g := by ext t; simp
  rw [h]

end CoordPartial

/-! ### Multiscale divergence-form elliptic operator and Dirichlet BVP -/

section MultiscaleElliptic

variable {d : ℕ}

/-- Multiscale divergence-form elliptic operator
`(A^\varepsilon u)(x) = -\sum_{i, j} \partial_{x_i}(a_{ij}(\varepsilon^{-1} \cdot x)\,
\partial_{x_j} u(x))` on `EuclideanSpace ℝ (Fin d)`. -/
def multiscaleEllipticOp (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d, coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z) i x

theorem multiscaleEllipticOp_def (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiscaleEllipticOp a ε u = fun x ↦ -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z) i x := by
  ext x; rw [multiscaleEllipticOp]

@[simp, grind =]
theorem multiscaleEllipticOp_apply (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiscaleEllipticOp a ε u x = -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z) i x := by
  rw [multiscaleEllipticOp]

theorem multiscaleEllipticOp_const (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiscaleEllipticOp a ε (fun _ ↦ c) x = 0 := by simp [multiscaleEllipticOp]

@[grind =]
theorem multiscaleEllipticOp_zero (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : multiscaleEllipticOp a ε 0 x = 0 :=
  multiscaleEllipticOp_const a ε 0 x

/-- Scalar-multiplication linearity of `multiscaleEllipticOp`. -/
theorem multiscaleEllipticOp_const_mul (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiscaleEllipticOp a ε (fun z ↦ c * u z) x = c * multiscaleEllipticOp a ε u x := by
  rw [multiscaleEllipticOp_apply, multiscaleEllipticOp_apply]
  have h : ∀ i j : Fin d,
      coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (fun w ↦ c * u w) j z) i x =
        c * coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z) i x := fun i j ↦ by
    have hfun : (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (fun w ↦ c * u w) j z) =
        fun z ↦ c * (a i j (ε⁻¹ • z) * coordPartial u j z) := by
      ext z; rw [coordPartial_const_mul]; ring
    rw [hfun, coordPartial_const_mul]
  simp_rw [h, ← Finset.mul_sum]; ring

/-- Additivity of `multiscaleEllipticOp` for `C^2` functions with differentiable permeability. -/
theorem multiscaleEllipticOp_add {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {ε : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i j, DifferentiableAt ℝ (a i j) (ε⁻¹ • x))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    multiscaleEllipticOp a ε (fun z ↦ u z + v z) x =
      multiscaleEllipticOp a ε u x + multiscaleEllipticOp a ε v x := by
  rw [multiscaleEllipticOp_apply, multiscaleEllipticOp_apply, multiscaleEllipticOp_apply]
  have h1 : ∀ i j : Fin d,
      coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (fun w ↦ u w + v w) j z) i x =
        coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z) i x +
          coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial v j z) i x := fun i j ↦ by
    have hfun : (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (fun w ↦ u w + v w) j z) =
        fun z ↦ a i j (ε⁻¹ • z) * coordPartial u j z +
          a i j (ε⁻¹ • z) * coordPartial v j z := by
      ext z
      rw [coordPartial_add (hu.differentiable two_ne_zero z) (hv.differentiable two_ne_zero z)]
      ring
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    have ha_comp : DifferentiableAt ℝ (fun z ↦ a i j (ε⁻¹ • z)) x :=
      (ha i j).comp x L.differentiableAt
    rw [hfun]
    exact coordPartial_add (ha_comp.mul (differentiable_coordPartial hu j x))
      (ha_comp.mul (differentiable_coordPartial hv j x)) i
  simp_rw [h1, Finset.sum_add_distrib]; ring

/-- Classical homogeneous Dirichlet boundary value problem for the multiscale elliptic PDE:
`(A^\varepsilon u)(x) = f(x)` on `\Omega` and `u(x) = 0` on `\partial \Omega = \mathrm{frontier}\;
\Omega`. -/
def IsMultiscaleEllipticDirichletSol (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)) (ε : ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, multiscaleEllipticOp a ε u x = f x) ∧ (∀ x ∈ frontier Ω, u x = 0)

@[simp, grind =]
theorem isMultiscaleEllipticDirichletSol_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)) (ε : ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMultiscaleEllipticDirichletSol Ω a ε f u ↔
      (∀ x ∈ Ω, multiscaleEllipticOp a ε u x = f x) ∧ (∀ x ∈ frontier Ω, u x = 0) := by
  rw [IsMultiscaleEllipticDirichletSol]

end MultiscaleElliptic

/-! ### Part 2: Two-scale evaluation, unit-cell periodicity, and operators `A_1`, `A_2`, `A_3` -/

section TwoScaleOperators

variable {d : ℕ}

/-- Two-scale diagonal evaluation `(x \mapsto U(x, \varepsilon^{-1} \cdot x))` of `U(x, y)`. -/
def twoScaleEval (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := U x (ε⁻¹ • x)

theorem twoScaleEval_def (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    twoScaleEval U ε = fun x ↦ U x (ε⁻¹ • x) := by ext x; rw [twoScaleEval]

@[simp, grind =]
theorem twoScaleEval_apply (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : twoScaleEval U ε x = U x (ε⁻¹ • x) := by
  rw [twoScaleEval]

/-- Truncated second-order two-scale asymptotic expansion
`u_0(x, \varepsilon^{-1} x) + \varepsilon u_1(x, \varepsilon^{-1} x) +
\varepsilon^2 u_2(x, \varepsilon^{-1} x)`. -/
def twoScaleAnsatz (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u₀ x (ε⁻¹ • x) + ε * u₁ x (ε⁻¹ • x) + ε ^ 2 * u₂ x (ε⁻¹ • x)

theorem twoScaleAnsatz_def (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) : twoScaleAnsatz u₀ u₁ u₂ ε = fun x ↦
      u₀ x (ε⁻¹ • x) + ε * u₁ x (ε⁻¹ • x) + ε ^ 2 * u₂ x (ε⁻¹ • x) := by
  ext x; rw [twoScaleAnsatz]

@[simp, grind =]
theorem twoScaleAnsatz_apply (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : twoScaleAnsatz u₀ u₁ u₂ ε x =
      u₀ x (ε⁻¹ • x) + ε * u₁ x (ε⁻¹ • x) + ε ^ 2 * u₂ x (ε⁻¹ • x) := by rw [twoScaleAnsatz]

/-- Equivalence between `twoScaleAnsatz` and a linear combination of `twoScaleEval` terms. -/
theorem twoScaleAnsatz_eq_twoScaleEval
    (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : twoScaleAnsatz u₀ u₁ u₂ ε x =
      twoScaleEval u₀ ε x + ε * twoScaleEval u₁ ε x + ε ^ 2 * twoScaleEval u₂ ε x := by simp

/-- The unit hypercube `Y = [0, 1]^d` in `EuclideanSpace ℝ (Fin d)`, serving as the periodic
reference cell in the fast variable `y`. -/
def unitCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y.ofLp i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCell_def (d : ℕ) :
    unitCell d = {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
  rw [unitCell]

@[simp, grind =]
theorem mem_unitCell_iff {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ unitCell d ↔ ∀ i : Fin d, y.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by rw [unitCell]; rfl

/-- Unit-cell `1`-periodicity along every integer lattice vector `k \in \mathbb{Z}^d` on
`EuclideanSpace ℝ (Fin d)`. -/
def IsUnitCellPeriodic (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), w (y + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = w y

theorem isUnitCellPeriodic_def (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsUnitCellPeriodic w = ∀ (y : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      w (y + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = w y := by rw [IsUnitCellPeriodic]

@[simp, grind =]
theorem isUnitCellPeriodic_iff (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsUnitCellPeriodic w ↔ ∀ (y : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      w (y + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = w y := by rw [IsUnitCellPeriodic]

/-- Zero-mean normalization on the unit cell `Y = [0, 1]^d`, combining integrability on `unitCell d`
with vanishing integral `\int_{y \in [0, 1]^d} w(y) \, dy = 0`. -/
def HasZeroUnitCellMean (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IntegrableOn w (unitCell d) volume ∧ ∫ y in unitCell d, w y = 0

@[simp, grind =]
theorem hasZeroUnitCellMean_iff (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasZeroUnitCellMean w ↔ IntegrableOn w (unitCell d) volume ∧ ∫ y in unitCell d, w y = 0 := by
  rw [HasZeroUnitCellMean]

/-- Fast-scale elliptic operator
`(A_1 U)(x, y) = -\sum_{i, j} \partial_{y_i}(a_{ij}(y)\, \partial_{y_j} U(x, y))`. -/
def twoScaleOpA1 (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d,
    coordPartial (fun y' ↦ a i j y' * coordPartial (fun y'' ↦ U x y'') j y') i y

theorem twoScaleOpA1_def (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    twoScaleOpA1 a U = fun x y ↦ -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun y' ↦ a i j y' * coordPartial (fun y'' ↦ U x y'') j y') i y := by
  ext x y; rw [twoScaleOpA1]

@[simp, grind =]
theorem twoScaleOpA1_apply (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : twoScaleOpA1 a U x y = -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun y' ↦ a i j y' * coordPartial (fun y'' ↦ U x y'') j y') i y := by
  rw [twoScaleOpA1]

/-- Mixed slow-fast operator
`(A_2 U)(x, y) = -\sum_{i, j} \partial_{x_i}(a_{ij}(y)\, \partial_{y_j} U(x, y))
- \sum_{i, j} \partial_{y_i}(a_{ij}(y)\, \partial_{x_j} U(x, y))`. -/
def twoScaleOpA2 (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun x' ↦ a i j y * coordPartial (fun y' ↦ U x' y') j y) i x) -
    ∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun y' ↦ a i j y' * coordPartial (fun x' ↦ U x' y') j x) i y

theorem twoScaleOpA2_def (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    twoScaleOpA2 a U = fun x y ↦ -(∑ i : Fin d, ∑ j : Fin d,
        coordPartial (fun x' ↦ a i j y * coordPartial (fun y' ↦ U x' y') j y) i x) -
      ∑ i : Fin d, ∑ j : Fin d,
        coordPartial (fun y' ↦ a i j y' * coordPartial (fun x' ↦ U x' y') j x) i y := by
  ext x y; rw [twoScaleOpA2]

@[simp, grind =]
theorem twoScaleOpA2_apply (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : twoScaleOpA2 a U x y = -(∑ i : Fin d, ∑ j : Fin d,
        coordPartial (fun x' ↦ a i j y * coordPartial (fun y' ↦ U x' y') j y) i x) -
      ∑ i : Fin d, ∑ j : Fin d,
        coordPartial (fun y' ↦ a i j y' * coordPartial (fun x' ↦ U x' y') j x) i y := by
  rw [twoScaleOpA2]

/-- Since `a_{ij}(y)` depends only on `y`, `\partial_{x_i}(a_{ij}(y) \partial_{y_j} U(x, y))`
factors out `a_{ij}(y)` unconditionally, giving the simplified form of `A_2`. -/
theorem twoScaleOpA2_eq_pulled_out (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : twoScaleOpA2 a U x y = -(∑ i : Fin d, ∑ j : Fin d,
        a i j y * coordPartial (fun x' ↦ coordPartial (fun y' ↦ U x' y') j y) i x) -
      ∑ i : Fin d, ∑ j : Fin d,
        coordPartial (fun y' ↦ a i j y' * coordPartial (fun x' ↦ U x' y') j x) i y := by
  rw [twoScaleOpA2_apply]; simp_rw [coordPartial_const_mul]

/-- Slow-scale elliptic operator
`(A_3 U)(x, y) = -\sum_{i, j} \partial_{x_i}(a_{ij}(y)\, \partial_{x_j} U(x, y))`. -/
def twoScaleOpA3 (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d,
    coordPartial (fun x' ↦ a i j y * coordPartial (fun x'' ↦ U x'' y) j x') i x

theorem twoScaleOpA3_def (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    twoScaleOpA3 a U = fun x y ↦ -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun x' ↦ a i j y * coordPartial (fun x'' ↦ U x'' y) j x') i x := by
  ext x y; rw [twoScaleOpA3]

@[simp, grind =]
theorem twoScaleOpA3_apply (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : twoScaleOpA3 a U x y = -∑ i : Fin d, ∑ j : Fin d,
      coordPartial (fun x' ↦ a i j y * coordPartial (fun x'' ↦ U x'' y) j x') i x := by
  rw [twoScaleOpA3]

/-- Since `a_{ij}(y)` depends only on `y`, `\partial_{x_i}(a_{ij}(y) \partial_{x_j} U(x, y))`
factors out `a_{ij}(y)` unconditionally in `A_3`. -/
theorem twoScaleOpA3_eq_pulled_out (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : twoScaleOpA3 a U x y = -∑ i : Fin d, ∑ j : Fin d,
      a i j y * coordPartial (coordPartial (fun x' ↦ U x' y) j) i x := by
  rw [twoScaleOpA3_apply]; simp_rw [coordPartial_const_mul]

/-- Uncurried product-domain representation of a two-scale profile `U(x, y)`. -/
def uncurryTwoScale (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ U p.1 p.2

/-- First-order two-scale chain rule: for a differentiable two-scale profile `U(x, y)`,
`\partial_{x_i}(U(x, \varepsilon^{-1} x)) = (\partial_{x_i} U)(x, \varepsilon^{-1} x) +
\varepsilon^{-1} (\partial_{y_i} U)(x, \varepsilon^{-1} x)`. -/
theorem coordPartial_twoScaleEval {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ (uncurryTwoScale U) (x, ε⁻¹ • x)) (i : Fin d) :
    coordPartial (twoScaleEval U ε) i x =
      coordPartial (fun x' ↦ U x' (ε⁻¹ • x)) i x +
        ε⁻¹ * coordPartial (fun y' ↦ U x y') i (ε⁻¹ • x) := by
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod (ε⁻¹ • ContinuousLinearMap.id ℝ _)
  have hDx : D x = (x, ε⁻¹ • x) := rfl
  have hcomp : HasFDerivAt (fun z ↦ uncurryTwoScale U (D z))
      ((fderiv ℝ (uncurryTwoScale U) (D x)).comp D) x := by
    have hU' : HasFDerivAt (uncurryTwoScale U) (fderiv ℝ (uncurryTwoScale U) (D x)) (D x) := by
      rw [hDx]; exact hU.hasFDerivAt
    exact hU'.comp x D.hasFDerivAt
  have hinl : HasFDerivAt (fun x' ↦ uncurryTwoScale U (x', ε⁻¹ • x))
      ((fderiv ℝ (uncurryTwoScale U) (x, ε⁻¹ • x)).comp
        (ContinuousLinearMap.inl ℝ _ _)) x := by
    have hp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', ε⁻¹ • x))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const (ε⁻¹ • x) x)
    exact hU.hasFDerivAt.comp x hp
  have hinr : HasFDerivAt (fun y' ↦ uncurryTwoScale U (x, y'))
      ((fderiv ℝ (uncurryTwoScale U) (x, ε⁻¹ • x)).comp
        (ContinuousLinearMap.inr ℝ _ _)) (ε⁻¹ • x) := by
    have hp : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ (x, y'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (ε⁻¹ • x) :=
      (hasFDerivAt_const x (ε⁻¹ • x)).prodMk (hasFDerivAt_id (ε⁻¹ • x))
    exact hU.hasFDerivAt.comp (ε⁻¹ • x) hp
  change fderiv ℝ (fun z ↦ uncurryTwoScale U (D z)) x (EuclideanSpace.single i 1) =
    fderiv ℝ (fun x' ↦ uncurryTwoScale U (x', ε⁻¹ • x)) x (EuclideanSpace.single i 1) +
      ε⁻¹ * fderiv ℝ (fun y' ↦ uncurryTwoScale U (x, y')) (ε⁻¹ • x) (EuclideanSpace.single i 1)
  rw [hcomp.fderiv, hinl.fderiv, hinr.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hsplit : D (EuclideanSpace.single i 1) =
      (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : EuclideanSpace ℝ (Fin d)), ε⁻¹ • EuclideanSpace.single i 1) := by simp [D]
  rw [hDx, hsplit, map_add]
  have h0 : ((0 : EuclideanSpace ℝ (Fin d)), ε⁻¹ • EuclideanSpace.single i (1 : ℝ)) =
      ε⁻¹ • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single i (1 : ℝ)) := by simp
  rw [h0, map_smul, smul_eq_mul]; rfl

private lemma contDiff_partialX_twoScale
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 (uncurryTwoScale U)) (j : Fin d) :
    ContDiff ℝ 1 (uncurryTwoScale (fun x y ↦ coordPartial (fun x' ↦ U x' y) j x)) := by
  let ev : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1, 0)
  have h_eq : uncurryTwoScale (fun x y ↦ coordPartial (fun x' ↦ U x' y) j x) =
      ev ∘ fderiv ℝ (uncurryTwoScale U) := by
    ext ⟨x, y⟩
    have hp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', y))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hinl := ((hU.differentiable two_ne_zero (x, y)).hasFDerivAt.comp x hp).fderiv
    change (fderiv ℝ (uncurryTwoScale U ∘ fun x' ↦ (x', y)) x) (EuclideanSpace.single j 1) = _
    rw [hinl]; rfl
  rw [h_eq]; exact ev.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_partialY_twoScale
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 (uncurryTwoScale U)) (j : Fin d) :
    ContDiff ℝ 1 (uncurryTwoScale (fun x y ↦ coordPartial (fun y' ↦ U x y') j y)) := by
  let ev : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)
  have h_eq : uncurryTwoScale (fun x y ↦ coordPartial (fun y' ↦ U x y') j y) =
      ev ∘ fderiv ℝ (uncurryTwoScale U) := by
    ext ⟨x, y⟩
    have hp : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ (x, y'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have hinr := ((hU.differentiable two_ne_zero (x, y)).hasFDerivAt.comp y hp).fderiv
    change (fderiv ℝ (uncurryTwoScale U ∘ fun y' ↦ (x, y')) y) (EuclideanSpace.single j 1) = _
    rw [hinr]; rfl
  rw [h_eq]; exact ev.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))

/-- Exact `C^2` two-scale chain-rule decomposition of `A^\varepsilon`:
for any `\varepsilon \neq 0`, differentiable permeability `a`, and `C^2` two-scale profile `U`,
`(A^\varepsilon (U(\cdot, \varepsilon^{-1}\cdot)))(x) =
\varepsilon^{-2}(A_1 U)(x, \varepsilon^{-1} x) + \varepsilon^{-1}(A_2 U)(x, \varepsilon^{-1} x) +
(A_3 U)(x, \varepsilon^{-1} x)`. -/
theorem multiscaleEllipticOp_twoScaleEval
    {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} (hε : ε ≠ 0)
    (ha : ∀ i j, Differentiable ℝ (a i j))
    (hU : ContDiff ℝ 2 (uncurryTwoScale U))
    (x : EuclideanSpace ℝ (Fin d)) :
    multiscaleEllipticOp a ε (twoScaleEval U ε) x =
      (ε ^ 2)⁻¹ * twoScaleOpA1 a U x (ε⁻¹ • x) +
        ε⁻¹ * twoScaleOpA2 a U x (ε⁻¹ • x) +
        twoScaleOpA3 a U x (ε⁻¹ • x) := by
  let Ux : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x' y' ↦ coordPartial (fun x'' ↦ U x'' y') j x'
  let Uy : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x' y' ↦ coordPartial (fun y'' ↦ U x' y'') j y'
  have hU_diff : Differentiable ℝ (uncurryTwoScale U) := hU.differentiable two_ne_zero
  have hUx_diff : ∀ j, Differentiable ℝ (uncurryTwoScale (Ux j)) :=
    fun j ↦ (contDiff_partialX_twoScale hU j).differentiable one_ne_zero
  have hUy_diff : ∀ j, Differentiable ℝ (uncurryTwoScale (Uy j)) :=
    fun j ↦ (contDiff_partialY_twoScale hU j).differentiable one_ne_zero
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod (ε⁻¹ • ContinuousLinearMap.id ℝ _)
  have hterm : ∀ i j : Fin d,
      coordPartial (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (twoScaleEval U ε) j z) i x =
        coordPartial (fun x' ↦ a i j (ε⁻¹ • x) * Ux j x' (ε⁻¹ • x)) i x +
          ε⁻¹ * coordPartial (fun y' ↦ a i j y' * Ux j x y') i (ε⁻¹ • x) +
          ε⁻¹ * coordPartial (fun x' ↦ a i j (ε⁻¹ • x) * Uy j x' (ε⁻¹ • x)) i x +
          (ε⁻¹ * ε⁻¹) * coordPartial (fun y' ↦ a i j y' * Uy j x y') i (ε⁻¹ • x) := fun i j ↦ by
    let Φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x' y' ↦ a i j y' * Ux j x' y'
    let Φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x' y' ↦ a i j y' * Uy j x' y'
    have hflux_eq : (fun z ↦ a i j (ε⁻¹ • z) * coordPartial (twoScaleEval U ε) j z) =
        fun z ↦ twoScaleEval Φ₁ ε z + ε⁻¹ * twoScaleEval Φ₂ ε z := by
      ext z; rw [coordPartial_twoScaleEval (hU_diff (z, ε⁻¹ • z)) j]
      simp only [twoScaleEval_apply, Φ₁, Φ₂, Ux, Uy]; ring
    have ha_snd : Differentiable ℝ
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ a i j p.2) :=
      (ha i j).comp differentiable_snd
    have hΦ₁_diff : Differentiable ℝ (uncurryTwoScale Φ₁) := ha_snd.mul (hUx_diff j)
    have hΦ₂_diff : Differentiable ℝ (uncurryTwoScale Φ₂) := ha_snd.mul (hUy_diff j)
    have hd1 : DifferentiableAt ℝ (twoScaleEval Φ₁ ε) x :=
      (hΦ₁_diff (D x)).comp x D.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun z ↦ ε⁻¹ * twoScaleEval Φ₂ ε z) x :=
      ((hΦ₂_diff (D x)).comp x D.differentiableAt).const_mul ε⁻¹
    rw [hflux_eq, coordPartial_add hd1 hd2 i, coordPartial_const_mul,
      coordPartial_twoScaleEval (hΦ₁_diff (x, ε⁻¹ • x)) i,
      coordPartial_twoScaleEval (hΦ₂_diff (x, ε⁻¹ • x)) i]
    simp only [Φ₁, Φ₂]; ring
  rw [multiscaleEllipticOp_apply, twoScaleOpA1_apply, twoScaleOpA2_apply, twoScaleOpA3_apply]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Ux, Uy]
  field_simp [hε]; ring

/-- Smoothness transfer from `uncurryTwoScale U` to `twoScaleEval U ε`. -/
theorem contDiff_twoScaleEval {n : WithTop ℕ∞}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ n (uncurryTwoScale U)) (ε : ℝ) :
    ContDiff ℝ n (twoScaleEval U ε) := by
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod (ε⁻¹ • ContinuousLinearMap.id ℝ _)
  exact hU.comp D.contDiff

/-- Full 5-power polynomial expansion of `A^\varepsilon` applied to the second-order two-scale
ansatz `u_0 + \varepsilon u_1 + \varepsilon^2 u_2`:
`A^\varepsilon(u_0 + \varepsilon u_1 + \varepsilon^2 u_2)(x) =
\varepsilon^{-2} (A_1 u_0) + \varepsilon^{-1} (A_1 u_1 + A_2 u_0) +
(A_1 u_2 + A_2 u_1 + A_3 u_0) + \varepsilon (A_2 u_2 + A_3 u_1) + \varepsilon^2 (A_3 u_2)`. -/
theorem multiscaleEllipticOp_twoScaleAnsatz
    {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} (hε : ε ≠ 0)
    (ha : ∀ i j, Differentiable ℝ (a i j))
    (hu₀ : ContDiff ℝ 2 (uncurryTwoScale u₀))
    (hu₁ : ContDiff ℝ 2 (uncurryTwoScale u₁))
    (hu₂ : ContDiff ℝ 2 (uncurryTwoScale u₂))
    (x : EuclideanSpace ℝ (Fin d)) :
    multiscaleEllipticOp a ε (twoScaleAnsatz u₀ u₁ u₂ ε) x =
      (ε ^ 2)⁻¹ * twoScaleOpA1 a u₀ x (ε⁻¹ • x) +
        ε⁻¹ * (twoScaleOpA1 a u₁ x (ε⁻¹ • x) + twoScaleOpA2 a u₀ x (ε⁻¹ • x)) +
        (twoScaleOpA1 a u₂ x (ε⁻¹ • x) + twoScaleOpA2 a u₁ x (ε⁻¹ • x) +
          twoScaleOpA3 a u₀ x (ε⁻¹ • x)) +
        ε * (twoScaleOpA2 a u₂ x (ε⁻¹ • x) + twoScaleOpA3 a u₁ x (ε⁻¹ • x)) +
        ε ^ 2 * twoScaleOpA3 a u₂ x (ε⁻¹ • x) := by
  have hc0 : ContDiff ℝ 2 (twoScaleEval u₀ ε) := contDiff_twoScaleEval hu₀ ε
  have hc1 : ContDiff ℝ 2 (fun z ↦ ε * twoScaleEval u₁ ε z) :=
    contDiff_const.mul (contDiff_twoScaleEval hu₁ ε)
  have hc2 : ContDiff ℝ 2 (fun z ↦ ε ^ 2 * twoScaleEval u₂ ε z) :=
    contDiff_const.mul (contDiff_twoScaleEval hu₂ ε)
  have hfun : twoScaleAnsatz u₀ u₁ u₂ ε =
      fun z ↦ (twoScaleEval u₀ ε z + ε * twoScaleEval u₁ ε z) + ε ^ 2 * twoScaleEval u₂ ε z :=
    funext fun z ↦ twoScaleAnsatz_eq_twoScaleEval u₀ u₁ u₂ ε z
  have ha_at : ∀ i j, DifferentiableAt ℝ (a i j) (ε⁻¹ • x) := fun i j ↦ ha i j (ε⁻¹ • x)
  rw [hfun, multiscaleEllipticOp_add ha_at (hc0.add hc1) hc2,
    multiscaleEllipticOp_add ha_at hc0 hc1, multiscaleEllipticOp_const_mul,
    multiscaleEllipticOp_const_mul, multiscaleEllipticOp_twoScaleEval hε ha hu₀ x,
    multiscaleEllipticOp_twoScaleEval hε ha hu₁ x, multiscaleEllipticOp_twoScaleEval hε ha hu₂ x]
  field_simp [hε]; ring

/-- When `(u_0, u_1, u_2)` satisfies the three-stage homogenization cascade `A_1 u_0 = 0`,
`A_1 u_1 + A_2 u_0 = 0`, and `A_1 u_2 + A_2 u_1 + A_3 u_0 = f`, the singular `\varepsilon^{-2}` and
`\varepsilon^{-1}` powers cancel identically and `A^\varepsilon(u_0 + \varepsilon u_1 +
\varepsilon^2 u_2)(x) = f(x) + \varepsilon (A_2 u_2 + A_3 u_1) + \varepsilon^2 (A_3 u_2)`. -/
theorem twoScaleAnsatz_cascade_eq_forcing
    {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ha : ∀ i j, Differentiable ℝ (a i j))
    (hu₀ : ContDiff ℝ 2 (uncurryTwoScale u₀)) (hu₁ : ContDiff ℝ 2 (uncurryTwoScale u₁))
    (hu₂ : ContDiff ℝ 2 (uncurryTwoScale u₂)) {x : EuclideanSpace ℝ (Fin d)}
    (h0 : twoScaleOpA1 a u₀ x (ε⁻¹ • x) = 0)
    (h1 : twoScaleOpA1 a u₁ x (ε⁻¹ • x) + twoScaleOpA2 a u₀ x (ε⁻¹ • x) = 0)
    (h2 : twoScaleOpA1 a u₂ x (ε⁻¹ • x) + twoScaleOpA2 a u₁ x (ε⁻¹ • x) +
      twoScaleOpA3 a u₀ x (ε⁻¹ • x) = f x) :
    multiscaleEllipticOp a ε (twoScaleAnsatz u₀ u₁ u₂ ε) x =
      f x + ε * (twoScaleOpA2 a u₂ x (ε⁻¹ • x) + twoScaleOpA3 a u₁ x (ε⁻¹ • x)) +
        ε ^ 2 * twoScaleOpA3 a u₂ x (ε⁻¹ • x) := by
  rw [multiscaleEllipticOp_twoScaleAnsatz hε ha hu₀ hu₁ hu₂ x, h0, h1, h2]; ring

/-- Counterexample to a typographical `\varepsilon A_3` factor in the two-scale operator
decomposition: on `d = 1` with smooth strictly positive constant permeability `a \equiv 1`, smooth
quadratic profile `U(x, y) = \frac{1}{2} x_0^2`, and `\varepsilon = 1/2 \in (0, 1)`, the expression
`\varepsilon^{-2} A_1 U + \varepsilon^{-1} A_2 U + \varepsilon A_3 U` evaluates to `-1/2`, whereas
`A^\varepsilon(U(\cdot, \varepsilon^{-1}\cdot))` and `\varepsilon^{-2} A_1 U + \varepsilon^{-1}
A_2 U + A_3 U` both equal `-1`. -/
theorem exists_ne_typo_twoScaleDecomposition :
    ∃ (a : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℝ (Fin 1) → ℝ))
      (U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ε : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      0 < ε ∧ ε < 1 ∧ (∀ y, 0 < a 0 0 y) ∧ (∀ i j, ContDiff ℝ ⊤ (a i j)) ∧
      ContDiff ℝ ⊤ (uncurryTwoScale U) ∧
      multiscaleEllipticOp a ε (twoScaleEval U ε) x = -1 ∧
      (ε ^ 2)⁻¹ * twoScaleOpA1 a U x (ε⁻¹ • x) + ε⁻¹ * twoScaleOpA2 a U x (ε⁻¹ • x) +
          twoScaleOpA3 a U x (ε⁻¹ • x) = -1 ∧
      (ε ^ 2)⁻¹ * twoScaleOpA1 a U x (ε⁻¹ • x) + ε⁻¹ * twoScaleOpA2 a U x (ε⁻¹ • x) +
          ε * twoScaleOpA3 a U x (ε⁻¹ • x) = -(1 / 2) ∧
      multiscaleEllipticOp a ε (twoScaleEval U ε) x ≠
        (ε ^ 2)⁻¹ * twoScaleOpA1 a U x (ε⁻¹ • x) + ε⁻¹ * twoScaleOpA2 a U x (ε⁻¹ • x) +
          ε * twoScaleOpA3 a U x (ε⁻¹ • x) := by
  let a : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℝ (Fin 1) → ℝ) := Matrix.of fun _ _ _ ↦ (1 : ℝ)
  let U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x _ ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2
  let ε : ℝ := 1 / 2
  let x : EuclideanSpace ℝ (Fin 1) := 0
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 1),
      coordPartial (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w.ofLp 0) ^ 2) 0 z =
        z.ofLp 0 := fun z ↦ by
    rw [coordPartial_fin1_comp_ofLp (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) z]
    exact (((hasDerivAt_pow 2 (z.ofLp 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hLHS : multiscaleEllipticOp a ε (twoScaleEval U ε) x = -1 := by
    rw [multiscaleEllipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    have hflux : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        a 0 0 (ε⁻¹ • z) * coordPartial (twoScaleEval U ε) 0 z) = fun z ↦ z.ofLp 0 := by
      ext z; change 1 * _ = _; rw [one_mul]; exact hsq z
    rw [hflux, coordPartial_ofLp_apply]; norm_num
  have hA1 : twoScaleOpA1 a U x (ε⁻¹ • x) = 0 := by
    rw [twoScaleOpA1_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : (fun y' : EuclideanSpace ℝ (Fin 1) ↦
        a 0 0 y' * coordPartial (fun y'' ↦ U x y'') 0 y') = fun _ ↦ 0 := by ext y'; simp [U]
    rw [h0, coordPartial_const]; norm_num
  have hA2 : twoScaleOpA2 a U x (ε⁻¹ • x) = 0 := by
    rw [twoScaleOpA2_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have h1 : (fun x' : EuclideanSpace ℝ (Fin 1) ↦
        a 0 0 (ε⁻¹ • x) * coordPartial (fun y' ↦ U x' y') 0 (ε⁻¹ • x)) = fun _ ↦ 0 := by
      ext x'; simp [U]
    have h2 : (fun y' : EuclideanSpace ℝ (Fin 1) ↦
        a 0 0 y' * coordPartial (fun x' ↦ U x' y') 0 x) = fun _ ↦ x.ofLp 0 := by
      ext y'; change 1 * _ = _; rw [one_mul]; exact hsq x
    rw [h1, h2, coordPartial_const, coordPartial_const]; norm_num
  have hA3 : twoScaleOpA3 a U x (ε⁻¹ • x) = -1 := by
    rw [twoScaleOpA3_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    have h3 : (fun x' : EuclideanSpace ℝ (Fin 1) ↦
        a 0 0 (ε⁻¹ • x) * coordPartial (fun x'' ↦ U x'' (ε⁻¹ • x)) 0 x') = fun x' ↦ x'.ofLp 0 := by
      ext x'; change 1 * _ = _; rw [one_mul]; exact hsq x'
    rw [h3, coordPartial_ofLp_apply]; norm_num
  refine ⟨a, U, ε, x, by norm_num [ε], by norm_num [ε], fun _ ↦ by norm_num [a], ?_, ?_,
    hLHS, by rw [hA1, hA2, hA3]; norm_num, by rw [hA1, hA2, hA3]; norm_num [ε],
    by rw [hLHS, hA1, hA2, hA3]; norm_num [ε]⟩
  · intro i j; fin_cases i; fin_cases j; exact contDiff_const
  · let P : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
    exact contDiff_const.mul (P.contDiff.pow 2)

end TwoScaleOperators

/-! ### Part 3: Slow-variable independence, cell problem, and downscaling operator `G` -/

section PeriodicODEUniqueness

/-- Energy identity for the 1D periodic fast-scale ODE: if `a` is `C^1`, `w` is `C^2`, both are
`1`-periodic, and `-\partial_y (a(y) \partial_y w(y)) = 0` on `[0, 1]`, then
`\int_0^1 a(y) (w'(y))^2 \, dy = 0`. -/
theorem periodic_ode_energy_eq_zero {a w : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hw : ContDiff ℝ 2 w)
    (ha_per : ∀ y : ℝ, a (y + 1) = a y) (hw_per : ∀ y : ℝ, w (y + 1) = w y)
    (hpde : ∀ y ∈ Set.Icc (0 : ℝ) 1, -deriv (fun t ↦ a t * deriv w t) y = 0) :
    ∫ y in (0 : ℝ)..1, a y * (deriv w y) ^ 2 = 0 := by
  let flux : ℝ → ℝ := fun y ↦ a y * deriv w y
  have hw1 : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w from hw)).2.2
  have hflux_c1 : ContDiff ℝ 1 flux := ha.mul hw1
  have hflux_diff : Differentiable ℝ flux := hflux_c1.differentiable one_ne_zero
  have hw_diff : Differentiable ℝ w := hw.differentiable two_ne_zero
  have hibp : ∫ y in (0 : ℝ)..1, flux y * deriv w y =
      flux 1 * w 1 - flux 0 * w 0 - ∫ y in (0 : ℝ)..1, deriv flux y * w y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hflux_diff y).hasDerivAt) (fun y _ ↦ (hw_diff y).hasDerivAt)
      ((hflux_c1.continuous_deriv le_rfl).intervalIntegrable 0 1)
      (hw1.continuous.intervalIntegrable 0 1)
  have hw_per' : deriv w 1 = deriv w 0 := by
    have hcomp : deriv (fun y : ℝ ↦ w (y + 1)) 0 = deriv w 0 :=
      congrArg (fun f ↦ deriv f 0) (funext hw_per)
    have hchain : HasDerivAt (fun y : ℝ ↦ w (y + 1)) (deriv w (0 + 1) * 1) 0 :=
      (hw_diff (0 + 1)).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).add_const 1)
    rw [hchain.deriv, zero_add, mul_one] at hcomp; exact hcomp
  have hflux_bdry : flux 1 * w 1 - flux 0 * w 0 = 0 := by
    have ha1 : a 1 = a 0 := by simpa using ha_per 0
    have hw10 : w 1 = w 0 := by simpa using hw_per 0
    simp only [flux, ha1, hw_per', hw10, sub_self]
  have hpde_int : ∫ y in (0 : ℝ)..1, deriv flux y * w y = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    simp only [mul_eq_zero]
    exact Or.inl (neg_eq_zero.mp (hpde y ⟨hy.1.le, hy.2⟩))
  have hrew : (fun y : ℝ ↦ a y * (deriv w y) ^ 2) = fun y ↦ flux y * deriv w y := by
    ext y; simp only [flux]; ring
  rw [hrew, hibp, hflux_bdry, hpde_int]; ring

/-- Constancy of `1`-periodic smooth solutions of the fast-scale 1D ODE: if `a(y) > 0` is `C^1` and
`1`-periodic, and `w` is `C^2`, `1`-periodic, and satisfies `-\partial_y (a(y) \partial_y w(y)) = 0`
everywhere, then `w` is globally constant (`\forall y,\; w(y) = w(0)`). -/
theorem periodic_ode_isConst_of_pos {a w : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hw : ContDiff ℝ 2 w)
    (ha_pos : ∀ y : ℝ, 0 < a y) (ha_per : ∀ y : ℝ, a (y + 1) = a y)
    (hw_per : ∀ y : ℝ, w (y + 1) = w y)
    (hpde : ∀ y : ℝ, -deriv (fun t ↦ a t * deriv w t) y = 0) : ∀ y : ℝ, w y = w 0 := by
  have henergy : ∫ y in (0 : ℝ)..1, a y * (deriv w y) ^ 2 = 0 :=
    periodic_ode_energy_eq_zero ha hw ha_per hw_per (fun y _ ↦ hpde y)
  let g : ℝ → ℝ := fun y ↦ a y * (deriv w y) ^ 2
  have hw1 : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w from hw)).2.2
  have hg_cont : Continuous g := ha.continuous.mul (hw1.continuous.pow 2)
  have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), g y = 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_of_all _ fun y ↦ mul_nonneg (ha_pos y).le (sq_nonneg _))
      (hg_cont.intervalIntegrable 0 1)).mp henergy
  have hg_zero_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, g y = 0 := by
    intro y hy; by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg_cont continuous_const) y hne
    let l := max 0 (y - δ / 2)
    let r := min 1 (y + δ / 2)
    have hlr : l < r := max_lt (lt_min zero_lt_one (by linarith [hy.1]))
      (lt_min (by linarith [hy.2]) (by linarith))
    have hsub_Ioc : Set.Ioc l r ⊆ Set.Ioc (0 : ℝ) 1 := fun z hz ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2.trans (min_le_left _ _)⟩
    have hsub_ball : Set.Ioc l r ⊆ {z : ℝ | g z ≠ 0} := fun z hz ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hz.1],
        by linarith [hz.2.trans (min_le_right _ _)]⟩
    have hae' : ∀ᵐ z ∂volume, z ∈ Set.Ioc (0 : ℝ) 1 → g z = 0 :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae
    have hsub_null : Set.Ioc l r ⊆ {z : ℝ | ¬(z ∈ Set.Ioc (0 : ℝ) 1 → g z = 0)} :=
      fun z hz himp ↦ hsub_ball hz (himp (hsub_Ioc hz))
    have hmeas_zero : volume (Set.Ioc l r) = 0 := measure_mono_null hsub_null (ae_iff.mp hae')
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hmeas_zero; linarith
  have hderiv_Icc : ∀ y ∈ Set.Icc (0 : ℝ) 1, deriv w y = 0 := by
    have hderiv_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv w y = 0 := fun y hy ↦
      (mul_eq_zero.mp (hg_zero_Ioo y hy)).resolve_left (ha_pos y).ne' |> sq_eq_zero_iff.mp
    intro y hy; rw [← closure_Ioo zero_ne_one] at hy
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hlim : Tendsto (deriv w ∘ u) atTop (𝓝 (deriv w y)) :=
      hw1.continuous.continuousAt.tendsto.comp hu_lim
    rw [show deriv w ∘ u = fun _ ↦ (0 : ℝ) from funext fun n ↦ hderiv_Ioo (u n) (hu_mem n)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hw_shift_int : ∀ (k : ℤ) (y : ℝ), w (y + k) = w y := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [show y + (((n : ℤ) + 1 : ℤ) : ℝ) = (y + (n : ℤ)) + 1 from by push_cast; ring, hw_per, ih]
    | pred n ih =>
      intro y
      have hstep : w (y + ((-(n : ℤ) - 1 : ℤ) : ℝ)) = w (y + ((-(n : ℤ) : ℤ) : ℝ)) := by
        rw [← hw_per (y + ((-(n : ℤ) - 1 : ℤ) : ℝ))]; congr 1; push_cast; ring
      exact hstep.trans (ih y)
  have hderiv_all : ∀ y : ℝ, deriv w y = 0 := fun y ↦ by
    let k : ℤ := ⌊y⌋
    let r : ℝ := y - k
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
    have hshift_fun : (fun z : ℝ ↦ w (z + k)) = w := funext fun z ↦ hw_shift_int k z
    have hchain : HasDerivAt (fun z : ℝ ↦ w (z + k)) (deriv w (r + k) * 1) r :=
      (hw.differentiable two_ne_zero (r + k)).hasDerivAt.comp r ((hasDerivAt_id r).add_const _)
    have hd_eq : deriv w (r + k) = deriv w r := by
      have h1 := hchain.deriv; rw [hshift_fun, mul_one] at h1; exact h1.symm
    rw [← sub_add_cancel y k, hd_eq]; exact hderiv_Icc r hr_mem
  exact fun y ↦ is_const_of_deriv_eq_zero (hw.differentiable two_ne_zero) hderiv_all y 0

end PeriodicODEUniqueness

section CellProblemAndCorrector

variable {d : ℕ}

/-- Lift of a coarse slow-scale function `u_0` on `EuclideanSpace ℝ (Fin d)` to a two-scale profile
`(x, y) \mapsto u_0(x)` independent of the fast variable `y`. -/
def slowScaleLift (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x _y : EuclideanSpace ℝ (Fin d)) : ℝ := u₀ x

@[simp, grind =]
theorem slowScaleLift_apply (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : slowScaleLift u₀ x y = u₀ x := by rw [slowScaleLift]

/-- If `u_0` is independent of the fast variable `y`, then `A_1 u_0 = 0` identically. -/
@[grind =]
theorem twoScaleOpA1_slowScaleLift (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    twoScaleOpA1 a (slowScaleLift u₀) x y = 0 := by simp [twoScaleOpA1]

/-- If `u_0` is independent of `y`, then `(A_2 u_0)(x, y) = -\sum_{i, j} (\partial_{y_i} a_{ij}(y))
\partial_{x_j} u_0(x)`. -/
theorem twoScaleOpA2_slowScaleLift (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    twoScaleOpA2 a (slowScaleLift u₀) x y =
      -∑ i : Fin d, ∑ j : Fin d, coordPartial (a i j) i y * coordPartial u₀ j x := by
  rw [twoScaleOpA2_apply]
  have h1 : ∀ i j : Fin d,
      coordPartial (fun x' ↦ a i j y * coordPartial (fun y' ↦ slowScaleLift u₀ x' y') j y) i x =
        0 := fun _ _ ↦ by simp
  have h2 : ∀ i j : Fin d,
      coordPartial (fun y' ↦ a i j y' * coordPartial (fun x' ↦ slowScaleLift u₀ x' y') j x) i y =
        coordPartial (a i j) i y * coordPartial u₀ j x := fun i j ↦ by
    have hfun : (fun y' ↦ a i j y' * coordPartial (fun x' ↦ slowScaleLift u₀ x' y') j x) =
        fun y' ↦ coordPartial u₀ j x * a i j y' := by ext y'; simp [mul_comm]
    rw [hfun, coordPartial_const_mul, mul_comm]
  simp_rw [h1, h2, Finset.sum_const_zero, neg_zero, zero_sub]

/-- Consequently, when `u_0` is independent of `y`, the `\varepsilon^{-1}` cascade equation
`A_1 u_1 + A_2 u_0 = 0` is equivalent to `(A_1 u_1)(x, y) = \sum_{i, j} (\partial_{y_i} a_{ij}(y))
\partial_{x_j} u_0(x)`. -/
theorem homog_u1_iff_slowScaleLift (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoScaleOpA1 a u₁ x y + twoScaleOpA2 a (slowScaleLift u₀) x y = 0 ↔
      twoScaleOpA1 a u₁ x y =
        ∑ i : Fin d, ∑ j : Fin d, coordPartial (a i j) i y * coordPartial u₀ j x := by
  rw [twoScaleOpA2_slowScaleLift]; constructor <;> intro h <;> linarith

/-- Fast-scale elliptic operator acting on a single-scale cell profile `w(y)`:
`(A_{1,\mathrm{cell}} w)(y) = -\sum_{i, k} \partial_{y_i}(a_{ik}(y)\, \partial_{y_k} w(y))`. -/
def cellEllipticOp (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, ∑ k : Fin d, coordPartial (fun y' ↦ a i k y' * coordPartial w k y') i y

theorem cellEllipticOp_def (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : cellEllipticOp a w = fun y ↦
      -∑ i : Fin d, ∑ k : Fin d, coordPartial (fun y' ↦ a i k y' * coordPartial w k y') i y := by
  ext y; rw [cellEllipticOp]

@[simp, grind =]
theorem cellEllipticOp_apply (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : cellEllipticOp a w y =
      -∑ i : Fin d, ∑ k : Fin d, coordPartial (fun y' ↦ a i k y' * coordPartial w k y') i y := by
  rw [cellEllipticOp]

/-- Periodic unit-cell corrector family `\chi`: each `\chi_j` is `C^2`, `1`-periodic on the integer
lattice, has zero mean over `Y = [0, 1]^d`, and solves the cell PDE
`-\sum_{i, k} \partial_{y_i}(a_{ik}(y) \partial_{y_k} \chi_j(y)) = \sum_i \partial_{y_i} a_{ij}(y)`.
-/
structure IsPeriodicCellCorrector
    (a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ))
    (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Twice continuous differentiability of each cell corrector `\chi_j`. -/
  contDiff_corrector : ∀ j : Fin d, ContDiff ℝ 2 (χ j)
  /-- Unit-cell `1`-periodicity of each `\chi_j` in the fast variable `y`. -/
  periodic_corrector : ∀ j : Fin d, IsUnitCellPeriodic (χ j)
  /-- Zero-mean normalization `\int_{Y} \chi_j(y)\, dy = 0` on `Y = [0, 1]^d`. -/
  zeroMean_corrector : ∀ j : Fin d, HasZeroUnitCellMean (χ j)
  /-- Pointwise cell PDE `-\sum_{i,k} \partial_{y_i}(a_{ik}(y) \partial_{y_k} \chi_j(y)) =
  \sum_i \partial_{y_i} a_{ij}(y)`. -/
  cell_pde : ∀ (j : Fin d) (y : EuclideanSpace ℝ (Fin d)),
    cellEllipticOp a (χ j) y = ∑ i : Fin d, coordPartial (a i j) i y

/-- Separation-of-variables representation of the first-order corrector profile
`u_1(x, y) = \sum_j \chi_j(y) \partial_{x_j} u_0(x)`. -/
def firstOrderCorrectorProfile (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, χ j y * coordPartial u₀ j x

theorem firstOrderCorrectorProfile_def (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    firstOrderCorrectorProfile χ u₀ = fun x y ↦ ∑ j : Fin d, χ j y * coordPartial u₀ j x := by
  ext x y; rw [firstOrderCorrectorProfile]

@[simp, grind =]
theorem firstOrderCorrectorProfile_apply (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    firstOrderCorrectorProfile χ u₀ x y = ∑ j : Fin d, χ j y * coordPartial u₀ j x := by
  rw [firstOrderCorrectorProfile]

/-- Fast-scale periodicity of `firstOrderCorrectorProfile χ u₀ x` inherited from `\chi`. -/
theorem isUnitCellPeriodic_firstOrderCorrectorProfile {χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ j : Fin d, IsUnitCellPeriodic (χ j)) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsUnitCellPeriodic (firstOrderCorrectorProfile χ u₀ x) := fun y k ↦ by
  simp only [firstOrderCorrectorProfile_apply, hper _ y k]

/-- When `\chi` satisfies `IsPeriodicCellCorrector a χ` with differentiable `a`, the separated
profile `u_1(x, y) = \sum_j \chi_j(y) \partial_{x_j} u_0(x)` satisfies
`(A_1 u_1)(x, y) = \sum_{i, j} (\partial_{y_i} a_{ij}(y)) \partial_{x_j} u_0(x)`. -/
theorem twoScaleOpA1_firstOrderCorrectorProfile
    {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (ha : ∀ i k, Differentiable ℝ (a i k))
    (hχ : IsPeriodicCellCorrector a χ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoScaleOpA1 a (firstOrderCorrectorProfile χ u₀) x y =
      ∑ i : Fin d, ∑ j : Fin d, coordPartial (a i j) i y * coordPartial u₀ j x := by
  have hχ_diff : ∀ j y', DifferentiableAt ℝ (χ j) y' :=
    fun j y' ↦ (hχ.contDiff_corrector j).differentiable two_ne_zero y'
  have hχ_part_diff : ∀ j k y', DifferentiableAt ℝ (coordPartial (χ j) k) y' :=
    fun j k y' ↦ differentiable_coordPartial (hχ.contDiff_corrector j) k y'
  have hinner : ∀ (k : Fin d) (y' : EuclideanSpace ℝ (Fin d)),
      coordPartial (fun y'' ↦ firstOrderCorrectorProfile χ u₀ x y'') k y' =
        ∑ j : Fin d, coordPartial u₀ j x * coordPartial (χ j) k y' := fun k y' ↦ by
    let term : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j y'' ↦ coordPartial u₀ j x * χ j y''
    have hfun : (fun y'' ↦ firstOrderCorrectorProfile χ u₀ x y'') =
        fun y'' ↦ ∑ j ∈ Finset.univ, term j y'' := by
      ext y''; simp only [firstOrderCorrectorProfile_apply, term, mul_comm]
    rw [hfun, coordPartial_finset_sum Finset.univ term (fun j _ ↦ (hχ_diff j y').const_mul _)]
    exact Finset.sum_congr rfl fun j _ ↦ coordPartial_const_mul (coordPartial u₀ j x) (χ j) k y'
  have houter : ∀ i k : Fin d,
      coordPartial (fun y' ↦ a i k y' *
        coordPartial (fun y'' ↦ firstOrderCorrectorProfile χ u₀ x y'') k y') i y =
        ∑ j : Fin d, coordPartial u₀ j x *
          coordPartial (fun y' ↦ a i k y' * coordPartial (χ j) k y') i y := fun i k ↦ by
    let gik : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun j y' ↦ coordPartial u₀ j x * (a i k y' * coordPartial (χ j) k y')
    have hfun : (fun y' ↦ a i k y' *
        coordPartial (fun y'' ↦ firstOrderCorrectorProfile χ u₀ x y'') k y') =
        fun y' ↦ ∑ j ∈ Finset.univ, gik j y' := by
      ext y'; rw [hinner k y', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [gik]; ring
    have hg_diff : ∀ j ∈ (Finset.univ : Finset (Fin d)), DifferentiableAt ℝ (gik j) y :=
      fun j _ ↦ ((ha i k y).mul (hχ_part_diff j k y)).const_mul (coordPartial u₀ j x)
    rw [hfun, coordPartial_finset_sum Finset.univ gik hg_diff]
    exact Finset.sum_congr rfl fun j _ ↦
      coordPartial_const_mul (coordPartial u₀ j x) (fun y' ↦ a i k y' * coordPartial (χ j) k y') i y
  have hswap : -∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, coordPartial u₀ j x *
        coordPartial (fun y' ↦ a i k y' * coordPartial (χ j) k y') i y =
      ∑ j : Fin d, coordPartial u₀ j x * cellEllipticOp a (χ j) y := by
    have h_kj : ∀ i : Fin d, (∑ k : Fin d, ∑ j : Fin d, coordPartial u₀ j x *
          coordPartial (fun y' ↦ a i k y' * coordPartial (χ j) k y') i y) =
        ∑ j : Fin d, ∑ k : Fin d, coordPartial u₀ j x *
          coordPartial (fun y' ↦ a i k y' * coordPartial (χ j) k y') i y := fun _ ↦ Finset.sum_comm
    simp_rw [h_kj]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellEllipticOp_apply, mul_neg]; simp_rw [Finset.mul_sum]
  rw [twoScaleOpA1_apply]; simp_rw [houter]; rw [hswap]
  calc
    (∑ j : Fin d, coordPartial u₀ j x * cellEllipticOp a (χ j) y)
      = ∑ j : Fin d, coordPartial u₀ j x * ∑ i : Fin d, coordPartial (a i j) i y :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hχ.cell_pde j y]
    _ = ∑ i : Fin d, ∑ j : Fin d, coordPartial (a i j) i y * coordPartial u₀ j x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact cancellation `(A_1 u_1)(x, y) + (A_2 u_0)(x, y) = 0` for `u_1 =
firstOrderCorrectorProfile χ u₀` and slow-variable `u_0`. -/
theorem twoScaleOpA1_add_twoScaleOpA2_firstOrderCorrectorProfile
    {a : Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ)}
    {χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (ha : ∀ i k, Differentiable ℝ (a i k))
    (hχ : IsPeriodicCellCorrector a χ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoScaleOpA1 a (firstOrderCorrectorProfile χ u₀) x y +
      twoScaleOpA2 a (slowScaleLift u₀) x y = 0 :=
  (homog_u1_iff_slowScaleLift a u₀ (firstOrderCorrectorProfile χ u₀) x y).mpr
    (twoScaleOpA1_firstOrderCorrectorProfile ha hχ u₀ x y)

/-- First-order fine-scale approximation
`u_{\varepsilon, 1}(x) = u_0(x) + \varepsilon \sum_j \chi_j(\varepsilon^{-1} \cdot x)\,
\partial_{x_j} u_0(x)`. -/
def firstOrderFineApprox (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x

theorem firstOrderFineApprox_def (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : firstOrderFineApprox χ ε u₀ = fun x ↦
      u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x := by
  ext x; rw [firstOrderFineApprox]

@[simp, grind =]
theorem firstOrderFineApprox_apply (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    firstOrderFineApprox χ ε u₀ x =
      u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x := by rw [firstOrderFineApprox]

/-- Compatibility of `firstOrderFineApprox` with `twoScaleAnsatz` when `u_2 = 0`. -/
theorem firstOrderFineApprox_eq_twoScaleAnsatz (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    firstOrderFineApprox χ ε u₀ x =
      twoScaleAnsatz (slowScaleLift u₀) (firstOrderCorrectorProfile χ u₀) (fun _ _ ↦ 0) ε x := by
  simp [firstOrderFineApprox_apply, twoScaleAnsatz_apply]

/-- Homogenized-to-fine-scale downscaling operator `G(u_0) = u_{\varepsilon, 1}` mapping a coarse
homogenized solution `u_0` to its first-order fine-scale multiscale approximation. -/
def downscalingOperator (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  firstOrderFineApprox χ ε u₀

theorem downscalingOperator_def (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    downscalingOperator χ ε u₀ = firstOrderFineApprox χ ε u₀ := by rw [downscalingOperator]

@[simp, grind =]
theorem downscalingOperator_apply (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    downscalingOperator χ ε u₀ x =
      u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x := by
  rw [downscalingOperator, firstOrderFineApprox]

/-- At `\varepsilon = 0`, `downscalingOperator` reduces to the identity map on `u_0`. -/
@[grind =]
theorem downscalingOperator_zero_scale (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    downscalingOperator χ 0 u₀ x = u₀ x := by simp

/-- Scalar homogeneity `G(c \cdot u_0) = c \cdot G(u_0)` of `downscalingOperator`. -/
theorem downscalingOperator_const_mul (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε c : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    downscalingOperator χ ε (fun z ↦ c * u₀ z) x = c * downscalingOperator χ ε u₀ x := by
  simp only [downscalingOperator_apply, coordPartial_const_mul]
  have hsum : (∑ j : Fin d, χ j (ε⁻¹ • x) * (c * coordPartial u₀ j x)) =
      c * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Additivity `G(u_0 + v_0)(x) = G(u_0)(x) + G(v_0)(x)` of `downscalingOperator` at any point `x`
where `u_0` and `v_0` are differentiable. -/
theorem downscalingOperator_add (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu₀ : DifferentiableAt ℝ u₀ x) (hv₀ : DifferentiableAt ℝ v₀ x) :
    downscalingOperator χ ε (fun z ↦ u₀ z + v₀ z) x =
      downscalingOperator χ ε u₀ x + downscalingOperator χ ε v₀ x := by
  simp only [downscalingOperator_apply, coordPartial_add hu₀ hv₀]
  have hsum : (∑ j : Fin d, χ j (ε⁻¹ • x) * (coordPartial u₀ j x + coordPartial v₀ j x)) =
      (∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x) +
        ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial v₀ j x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
  rw [hsum]; ring

/-- Submodule of globally differentiable coarse-scale functions on `EuclideanSpace ℝ (Fin d)`. -/
def differentiableSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | Differentiable ℝ u}
  zero_mem' := differentiable_const 0
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.const_smul c

/-- Bundled `ℝ`-linear homogenized-to-fine-scale operator `G` on the space of differentiable
coarse-scale functions on `EuclideanSpace ℝ (Fin d)`. -/
def downscalingLinearMap (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    differentiableSubmodule d →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun u := downscalingOperator χ ε u.1
  map_add' u v := funext fun x ↦ downscalingOperator_add χ ε (u.2 x) (v.2 x)
  map_smul' c u := funext fun x ↦ downscalingOperator_const_mul χ ε c u.1 x

@[simp, grind =]
theorem downscalingLinearMap_apply (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : differentiableSubmodule d) (x : EuclideanSpace ℝ (Fin d)) :
    downscalingLinearMap χ ε u x = downscalingOperator χ ε u.1 x := by
  rw [downscalingLinearMap]; rfl

end CellProblemAndCorrector

/-! ### Explicit trigonometric instantiation of `IsPeriodicCellCorrector` for all `d \ge 1` -/

section TrigCellCorrectorWitness

/-- Scalar 1D oscillatory harmonic-closed-form permeability `\kappa(t) = (2 + \cos(2\pi t))^{-1}`,
which is smooth, `1`-periodic, strictly positive (`[1/3, 1]`), and genuinely non-constant. -/
def trigScalarPermeability (t : ℝ) : ℝ := (2 + Real.cos (2 * Real.pi * t))⁻¹

/-- Diagonal `d \times d` oscillatory permeability tensor `a_{ij}(y) = (2 + \cos(2\pi y_0))^{-1}
\delta_{ij}` on `EuclideanSpace ℝ (Fin d)` for `d \ge 1`. -/
def trigPermeabilityMatrix (d : ℕ) [NeZero d] :
    Matrix (Fin d) (Fin d) (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Matrix.of fun i j y ↦ if i = j then trigScalarPermeability (y.ofLp 0) else 0

/-- Explicit closed-form unit-cell corrector family `\chi_0(y) = (4\pi)^{-1} \sin(2\pi y_0)` and
`\chi_j(y) = 0` (`j \neq 0`) for `trigPermeabilityMatrix d`. -/
def trigCellCorrector (d : ℕ) [NeZero d] (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j = 0 then (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * y.ofLp 0) else 0

private lemma two_add_cos_pos (θ : ℝ) : 0 < 2 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]

/-- Strict positivity and non-degeneracy of `trigScalarPermeability`. -/
theorem trigScalarPermeability_pos_and_nonconst :
    (∀ t : ℝ, 0 < trigScalarPermeability t) ∧
      trigScalarPermeability 0 ≠ trigScalarPermeability (1 / 2) := by
  refine ⟨fun t ↦ inv_pos.mpr (two_add_cos_pos _), ?_⟩
  simp only [trigScalarPermeability]
  have hc0 : Real.cos (2 * Real.pi * 0) = 1 := by simp
  have hc1 : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi from by ring, Real.cos_pi]
  rw [hc0, hc1]; norm_num

private lemma contDiff_trigScalarPermeability : ContDiff ℝ ⊤ trigScalarPermeability :=
  (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).inv
    fun _ ↦ (two_add_cos_pos _).ne'

private lemma differentiable_trigScalarPermeability : Differentiable ℝ trigScalarPermeability :=
  (contDiff_trigScalarPermeability.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable
    one_ne_zero

private lemma hasDerivAt_trigScalarPermeability (t : ℝ) :
    HasDerivAt trigScalarPermeability
      (2 * Real.pi * Real.sin (2 * Real.pi * t) / (2 + Real.cos (2 * Real.pi * t)) ^ 2) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hden : HasDerivAt (fun s : ℝ ↦ 2 + Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    simpa using ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t harg).const_add 2
  exact (hden.inv (two_add_cos_pos _).ne').congr_deriv (by ring)

private lemma hasDerivAt_trigCorrectorScalar (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s))
      ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t harg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact (hsin.const_mul (4 * Real.pi)⁻¹).congr_deriv (by field_simp [hpi]; ring)

private lemma coordPartial_comp_proj {d : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (m i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin d) ↦ g (z.ofLp m)) i y =
      if i = m then deriv g (y.ofLp m) else 0 := by
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj m
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ g (P z))
      ((fderiv ℝ g (P y)).comp P) y := (hg (P y)).hasFDerivAt.comp y P.hasFDerivAt
  change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ g (P z)) y (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
  have hPi : P (EuclideanSpace.single i 1) = if i = m then 1 else 0 := by simp [P, eq_comm]
  have hPy : P y = y.ofLp m := rfl
  rw [hPi, hPy]; split_ifs <;> ring

private lemma hasZeroUnitCellMean_comp_proj0 (d : ℕ) [NeZero d] {g : ℝ → ℝ}
    (hg : Continuous g) (hmean : ∫ t in (0 : ℝ)..1, g t = 0) :
    HasZeroUnitCellMean (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y.ofLp 0)) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hS_mem : ∀ x : Fin d → ℝ, x ∈ S ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    change x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ↔ _; exact Set.mem_univ_pi
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' S = unitCell d := by ext y; exact hS_mem y.ofLp
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  let P0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
  have hcompact : IsCompact (unitCell d) := by
    have heq : unitCell d = (@WithLp.toLp 2 (Fin d → ℝ)) '' S := by
      ext y; exact ⟨fun hy ↦ ⟨y.ofLp, (hS_mem y.ofLp).mpr hy, @WithLp.toLp_ofLp 2 (Fin d → ℝ) y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hS_mem x).mp hx⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  refine ⟨(hg.comp P0.continuous).continuousOn.integrableOn_compact hcompact, ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  have htrans : ∫ y in unitCell d, g (y.ofLp 0) = ∫ z in S, g (z 0) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  have hvol_pi : (volume : Measure (Fin d → ℝ)).restrict S = Measure.pi (fun _ ↦ μI) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict S = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  have hIcc : ∫ t : ℝ, g t ∂μI = ∫ t in (0 : ℝ)..1, g t := by
    change ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [htrans, hvol_pi,
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin d ↦ μI) (i := 0) hg.aestronglyMeasurable,
    hIcc, hmean]

/-- Smoothness of every entry of `trigPermeabilityMatrix d`. -/
theorem contDiff_trigPermeabilityMatrix (d : ℕ) [NeZero d] (i j : Fin d) :
    ContDiff ℝ ⊤ (trigPermeabilityMatrix d i j) := by
  let P0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
  by_cases hij : i = j
  · have hfun : trigPermeabilityMatrix d i j = fun y ↦ trigScalarPermeability (P0 y) := by
      ext y; simp [trigPermeabilityMatrix, hij, P0]
    rw [hfun]; exact contDiff_trigScalarPermeability.comp P0.contDiff
  · have hfun : trigPermeabilityMatrix d i j = fun _ ↦ 0 := by
      ext y; simp [trigPermeabilityMatrix, hij]
    rw [hfun]; exact contDiff_const

/-- In every spatial dimension `d \ge 1`, `trigCellCorrector d` is a genuine periodic zero-mean
unit-cell corrector for the non-constant smooth oscillatory permeability `trigPermeabilityMatrix d`.
-/
theorem isPeriodicCellCorrector_trig (d : ℕ) [NeZero d] :
    IsPeriodicCellCorrector (trigPermeabilityMatrix d) (trigCellCorrector d) := by
  have hg_diff : Differentiable ℝ trigScalarPermeability := differentiable_trigScalarPermeability
  let P0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
  let c0 : ℝ → ℝ := fun s ↦ (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s)
  have hc0_smooth : ContDiff ℝ ⊤ c0 :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hc0_diff : Differentiable ℝ c0 :=
    (hc0_smooth.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · have hfun : trigCellCorrector d j = fun y ↦ c0 (P0 y) := by
        ext y; simp [trigCellCorrector, hj, c0, P0]
      rw [hfun]; exact (hc0_smooth.comp P0.contDiff).of_le le_top
    · have hfun : trigCellCorrector d j = fun _ ↦ 0 := by ext y; simp [trigCellCorrector, hj]
      rw [hfun]; exact contDiff_const
  · intro j y k
    by_cases hj : j = 0
    · simp only [trigCellCorrector, hj, ↓reduceIte, PiLp.add_apply]
      rw [show 2 * Real.pi * (y.ofLp 0 + (k 0 : ℝ)) =
          2 * Real.pi * y.ofLp 0 + (k 0) * (2 * Real.pi) from by ring, Real.sin_add_int_mul_two_pi]
    · simp [trigCellCorrector, hj]
  · intro j
    by_cases hj : j = 0
    · have hfun : trigCellCorrector d j = fun y ↦ c0 (y.ofLp 0) := by
        ext y; simp [trigCellCorrector, hj, c0]
      rw [hfun]
      refine hasZeroUnitCellMean_comp_proj0 d hc0_smooth.continuous ?_
      have hprim : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ -(8 * Real.pi ^ 2)⁻¹ * Real.cos (2 * Real.pi * s)) (c0 t) t := fun t ↦ by
        have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        have hcos := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t harg
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        exact (hcos.const_mul (-(8 * Real.pi ^ 2)⁻¹)).congr_deriv (by
          simp only [c0]; field_simp [hpi]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
        (hc0_smooth.continuous.intervalIntegrable 0 1)]
      simp [Real.cos_two_pi]
    · have hfun : trigCellCorrector d j = fun _ ↦ (0 : ℝ) := by ext y; simp [trigCellCorrector, hj]
      rw [hfun]; exact hasZeroUnitCellMean_comp_proj0 d continuous_const (by simp)
  · intro j y
    by_cases hj : j = 0
    · subst hj
      have hRHS : (∑ i : Fin d, coordPartial (trigPermeabilityMatrix d i 0) i y) =
          2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
            (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2 := by
        have hterm : ∀ i : Fin d, coordPartial (trigPermeabilityMatrix d i 0) i y =
            if i = 0 then deriv trigScalarPermeability (y.ofLp 0) else 0 := fun i ↦ by
          by_cases hi : i = 0
          · subst hi
            have hfun : trigPermeabilityMatrix d 0 0 =
                fun z : EuclideanSpace ℝ (Fin d) ↦ trigScalarPermeability (z.ofLp 0) := by
              ext z; simp [trigPermeabilityMatrix]
            rw [hfun, coordPartial_comp_proj hg_diff 0 0 y]
          · have hfun : trigPermeabilityMatrix d i 0 = fun _ ↦ 0 := by
              ext z; simp [trigPermeabilityMatrix, hi]
            rw [hfun, coordPartial_const]; simp [hi]
        simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (hasDerivAt_trigScalarPermeability (y.ofLp 0)).deriv
      have hLHS : cellEllipticOp (trigPermeabilityMatrix d) (trigCellCorrector d 0) y =
          2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
            (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2 := by
        rw [cellEllipticOp_apply]
        have hχ0 : trigCellCorrector d 0 = fun z ↦ c0 (z.ofLp 0) := by
          ext z; simp [trigCellCorrector, c0]
        let q : ℝ → ℝ := fun s ↦
          trigScalarPermeability s * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * s))
        have hq_eq : ∀ s : ℝ, q s = (1 / 2 : ℝ) - trigScalarPermeability s := fun s ↦ by
          have hpos : 2 + Real.cos (2 * Real.pi * s) ≠ 0 := (two_add_cos_pos _).ne'
          simp only [q, trigScalarPermeability]; field_simp [hpos]; ring
        have hq_diff : Differentiable ℝ q := by
          rw [funext hq_eq]; exact (differentiable_const _).sub hg_diff
        have hq_deriv : deriv q (y.ofLp 0) =
            -(2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
              (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2) := by
          have hd : HasDerivAt q
              (0 - 2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp 0) /
                (2 + Real.cos (2 * Real.pi * y.ofLp 0)) ^ 2) (y.ofLp 0) := by
            rw [funext hq_eq]
            exact (hasDerivAt_const (y.ofLp 0) (1 / 2 : ℝ)).sub
              (hasDerivAt_trigScalarPermeability (y.ofLp 0))
          simpa using hd.deriv
        have hsum_inner : ∀ i k : Fin d,
            coordPartial (fun y' ↦
              trigPermeabilityMatrix d i k y' * coordPartial (trigCellCorrector d 0) k y') i y =
              if i = 0 ∧ k = 0 then deriv q (y.ofLp 0) else 0 := fun i k ↦ by
          by_cases hik : i = 0 ∧ k = 0
          · rcases hik with ⟨rfl, rfl⟩
            have hflux : (fun y' : EuclideanSpace ℝ (Fin d) ↦
                trigPermeabilityMatrix d 0 0 y' * coordPartial (trigCellCorrector d 0) 0 y') =
                fun y' ↦ q (y'.ofLp 0) := by
              ext y'; rw [hχ0, coordPartial_comp_proj hc0_diff 0 0 y']
              simp only [↓reduceIte, trigPermeabilityMatrix, Matrix.of_apply, q]
              rw [(hasDerivAt_trigCorrectorScalar (y'.ofLp 0)).deriv]
            rw [hflux, coordPartial_comp_proj hq_diff 0 0 y]; simp
          · have hzero : (fun y' : EuclideanSpace ℝ (Fin d) ↦
                trigPermeabilityMatrix d i k y' * coordPartial (trigCellCorrector d 0) k y') =
                fun _ ↦ 0 := by
              ext y'
              by_cases hk : k = 0
              · subst hk
                have hi0 : i ≠ 0 := fun hi ↦ hik ⟨hi, rfl⟩
                simp [trigPermeabilityMatrix, hi0]
              · rw [hχ0, coordPartial_comp_proj hc0_diff 0 k y']; simp [hk]
            rw [hzero, coordPartial_const]; simp [hik]
        simp_rw [hsum_inner]
        have hsum0 : (∑ i : Fin d, ∑ k : Fin d,
            if i = 0 ∧ k = 0 then deriv q (y.ofLp 0) else 0) = deriv q (y.ofLp 0) := by
          have h1 : ∀ i : Fin d, (∑ k : Fin d,
              if i = 0 ∧ k = 0 then deriv q (y.ofLp 0) else 0) =
              if i = 0 then deriv q (y.ofLp 0) else 0 := fun i ↦ by
            by_cases hi : i = 0; · subst hi; simp
            · simp [hi]
          simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum0, hq_deriv, neg_neg]
      rw [hLHS, hRHS]
    · have hχj : trigCellCorrector d j = fun _ ↦ 0 := by ext z; simp [trigCellCorrector, hj]
      have hLHS : cellEllipticOp (trigPermeabilityMatrix d) (trigCellCorrector d j) y = 0 := by
        rw [hχj]; simp [cellEllipticOp]
      have hRHS : (∑ i : Fin d, coordPartial (trigPermeabilityMatrix d i j) i y) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          have hfun : trigPermeabilityMatrix d i i =
              fun z : EuclideanSpace ℝ (Fin d) ↦ trigScalarPermeability (z.ofLp 0) := by
            ext z; simp [trigPermeabilityMatrix]
          rw [hfun, coordPartial_comp_proj hg_diff 0 i y]; simp [hj]
        · have hfun : trigPermeabilityMatrix d i j = fun _ ↦ 0 := by
            ext z; simp [trigPermeabilityMatrix, hij]
          rw [hfun, coordPartial_const]
      rw [hLHS, hRHS]

end TrigCellCorrectorWitness

end Papers.arxiv_2308_14188
end
