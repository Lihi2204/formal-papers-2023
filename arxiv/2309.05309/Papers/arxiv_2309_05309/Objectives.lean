module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Panos Parpas, "Simba: A
   Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of Flat Areas and Saddle
   Points", arXiv:2309.05309v1, https://arxiv.org/abs/2309.05309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Empirical Risk Objectives, Smooth Strong Convexity, and Sigmoid Nonlinear Least Squares

This module formalizes under standard Lean axioms the objective-function models, smooth
strong-convexity assumptions, fundamental first-order inequalities, anisotropic quadratic
benchmarks, and non-convex sigmoid nonlinear least-squares problems studied in Nick Tsipinakis
and Panos Parpas, *Simba: A Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of
Flat Areas and Saddle Points* (`arXiv:2309.05309v1`).

## Main declarations

* `Papers.arxiv_2309_05309.empiricalRisk`, `gradient_empiricalRisk`,
  `hasLipschitzGrad_empiricalRisk`, `strongConvexOn_empiricalRisk`: uniform finite-sum empirical
  risk minimization objective `x ↦ m⁻¹ * ∑ i, f_comp i x` on `EuclideanSpace ℝ (Fin n)` and its
  gradient, smoothness, and strong-convexity preservation theorems.
* `Papers.arxiv_2309_05309.decoupledParamEquiv`, `sum_norm_sq_eq_sum_sq_decoupledParamEquiv`,
  `inner_decoupledParamEquiv`: linear isometric equivalence between layerwise decoupled parameter
  tuples `PiLp 2 (fun l ↦ EuclideanSpace ℝ (Fin (dims l)))` and flattened Euclidean parameter
  space `EuclideanSpace ℝ (Fin (∑ l, dims l))`.
* `Papers.arxiv_2309_05309.IsStronglyConvexSmooth`,
  `isStronglyConvexSmooth_iff_grad_lipschitz_and_tangent`, `minimizer`: smooth strongly convex
  objective predicate (`0 < μ < L`, `L`-Lipschitz gradient, and `μ`-strong convexity), exact
  two-condition characterization, unique global minimizer, Fermat stationarity, descent bound,
  strong-convexity gradient co-bound, Polyak–Łojasiewicz inequality, and self-bounding gradient
  estimates.
* `Papers.arxiv_2309_05309.diagQuadObj`, `hasGradientAt_diagQuadObj`,
  `isStronglyConvexSmooth_diagQuadObj`, `minimizer_diagQuadObj`: concrete anisotropic diagonal
  quadratic family `x ↦ (1 / 2) * ∑ i, w i * (x i) ^ 2 + c` with explicit gradient and unique
  global minimizer at the origin.
* `Papers.arxiv_2309_05309.logisticLink`, `sigmoidNLLS`, `gradient_sigmoidNLLS`,
  `exists_not_convexOn_sigmoidNLLS`: logistic link function `ω ↦ 1 / (1 + exp ω)`, sigmoid
  nonlinear least-squares empirical risk objective, its closed-form gradient, and formal proof of
  non-convexity in every positive ambient dimension `n ≥ 1`.

## Source correspondence

From `template.tex` (`arXiv:2309.05309v1`):

* Section 1, Equation `\label{fine model}` (lines 115–117): `empiricalRisk`,
  `gradient_empiricalRisk`, `hasLipschitzGrad_empiricalRisk`, `strongConvexOn_empiricalRisk`,
  `isStronglyConvexSmooth_empiricalRisk`.
* Section 1 & Section 2.2, decoupled layerwise parameter model (lines 118, 244):
  `decoupledParamEquiv`, `decoupledParamEquiv_apply_finSigmaFinEquiv`,
  `decoupledParamEquiv_symm_apply`, `sum_norm_sq_eq_sum_sq_decoupledParamEquiv`,
  `sum_inner_eq_inner_decoupledParamEquiv`.
* Section 3, Assumption `\label{ass: f}` (lines 281–294): `IsStronglyConvexSmooth`,
  `isStronglyConvexSmooth_iff_grad_lipschitz_and_tangent`, `existsUnique_minimizer`, `minimizer`.
* Section 3, proof inequalities `\label{ineq: L-lipschitz}` and `\label{ineq: strong convexity}`
  (lines 334–348): `IsStronglyConvexSmooth.apply_le_add_inner_add_half_lipschitz`,
  `IsStronglyConvexSmooth.apply_le_add_inner_add_inv_two_mu_grad_sub_sq`,
  `IsStronglyConvexSmooth.sub_minimizer_le_inv_two_mu_norm_grad_sq`,
  `IsStronglyConvexSmooth.norm_grad_sq_le_two_mul_lipschitz_sub_minimizer`,
  `IsStronglyConvexSmooth.mu_mul_norm_sub_minimizer_le_norm_grad`.
* Concrete smooth strongly convex benchmark family: `diagQuadObj`, `ofLp_gradient_diagQuadObj`,
  `isStronglyConvexSmooth_diagQuadObj`, `minimizer_diagQuadObj`.
* Section 4.1, nonlinear least-squares problem (lines 513–523): `logisticLink`,
  `hasDerivAt_logisticLink`, `sigmoidNLLS`, `sigmoidNLLS_eq_empiricalRisk`,
  `gradient_sigmoidNLLS`, `exists_not_convexOn_sigmoidNLLS`.

## Formalization Notes

In `arXiv:2309.05309v1`, Assumption 3.1(2) (`\label{ass: f}`, line 291) and the proof displays in
Section 3 (`\label{ineq: L-lipschitz}` on line 336, the unnumbered display on line 340, and
`\label{ineq: strong convexity}` on line 344) omit the exponent `2` on the Euclidean norms
`‖y - x‖_2`, `‖∇f(x) - ∇f(y)‖_2`, and `‖∇f(x_k)‖_2`. The subsequent derivations in the same proof
(lines 368 and 374) apply these bounds with squared Euclidean norms. All four inequalities fail
for `f(x) = x₁²` (`μ = 1`, `L = 3`) when written with unsquared norms (see
`not_unsquared_strong_convexity_bound_diagQuadObj`,
`not_unsquared_lipschitz_upper_bound_diagQuadObj`, and
`not_unsquared_pl_bound_diagQuadObj`), and hold globally with squared Euclidean norms.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_05309

/-! ### Empirical risk minimization and decoupled layerwise parameters -/

/-- Uniform empirical risk objective `(m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i x` over `m` component
loss functions on `EuclideanSpace ℝ (Fin n)`. -/
def empiricalRisk {m n : ℕ} (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i x

/-- Definitional formula for `empiricalRisk`. -/
theorem empiricalRisk_def {m n : ℕ} (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    empiricalRisk f_comp x = (m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i x :=
  rfl

/-- Pointwise evaluation of `empiricalRisk`. -/
@[simp, grind =]
theorem empiricalRisk_apply {m n : ℕ} (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    empiricalRisk f_comp x = (m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i x :=
  rfl

/-- Differentiability of `empiricalRisk f_comp` at `x` from componentwise differentiability. -/
theorem differentiableAt_empiricalRisk {m n : ℕ}
    (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (f_comp i) x) :
    DifferentiableAt ℝ (empiricalRisk f_comp) x :=
  (DifferentiableAt.fun_sum fun i _ ↦ hd i).const_mul (m : ℝ)⁻¹

/-- Global differentiability of `empiricalRisk f_comp` from differentiable components. -/
theorem differentiable_empiricalRisk {m n : ℕ}
    (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i : Fin m, Differentiable ℝ (f_comp i)) :
    Differentiable ℝ (empiricalRisk f_comp) :=
  fun x ↦ differentiableAt_empiricalRisk f_comp (fun i ↦ hd i x)

/-- The gradient of `empiricalRisk f_comp` at `x` equals the sample average of the component
gradients `(m : ℝ)⁻¹ • ∑ i, gradient (f_comp i) x`. -/
theorem gradient_empiricalRisk {m n : ℕ} (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hd : ∀ i : Fin m, DifferentiableAt ℝ (f_comp i) x) :
    gradient (empiricalRisk f_comp) x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f_comp i) x :=
  PaperLib.Optimization.gradient_avg f_comp hd

/-- If every component `f_comp i` has `L`-Lipschitz gradient (`0 ≤ L`), then `empiricalRisk f_comp`
has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_empiricalRisk {m n : ℕ} {L : ℝ}
    {f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hL : 0 ≤ L)
    (hcomp : ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f_comp i) (gradient (f_comp i))) :
    TauCeti.HasLipschitzGrad L (empiricalRisk f_comp) (gradient (empiricalRisk f_comp)) :=
  PaperLib.Optimization.hasLipschitzGrad_avg hL hcomp

/-- Convexity of `empiricalRisk f_comp` on `Set.univ` when every component `f_comp i` is convex on
`Set.univ`. -/
theorem convexOn_empiricalRisk {m n : ℕ} {f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcomp : ∀ i : Fin m, ConvexOn ℝ univ (f_comp i)) :
    ConvexOn ℝ univ (empiricalRisk f_comp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [empiricalRisk_apply, smul_eq_mul]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i (a • x + b • y)
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (a * f_comp i x + b * f_comp i y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg m))
        simpa only [smul_eq_mul] using (hcomp i).2 (mem_univ x) (mem_univ y) ha hb hab
    _ = a * ((m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i x) +
          b * ((m : ℝ)⁻¹ * ∑ i : Fin m, f_comp i y) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- For a nonempty sample (`0 < m`), `μ`-strong convexity of each component `f_comp i` on
`Set.univ` implies `μ`-strong convexity of `empiricalRisk f_comp` on `Set.univ`. -/
theorem strongConvexOn_empiricalRisk {m n : ℕ} {μ : ℝ}
    {f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hm : 0 < m)
    (hcomp : ∀ i : Fin m, StrongConvexOn univ μ (f_comp i)) :
    StrongConvexOn univ μ (empiricalRisk f_comp) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ i : Fin m, f_comp i (a • x + b • y) ≤
      a * (∑ i : Fin m, f_comp i x) + b * (∑ i : Fin m, f_comp i y) -
        (m : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    calc ∑ i : Fin m, f_comp i (a • x + b • y)
        ≤ ∑ i : Fin m, (a * f_comp i x + b * f_comp i y -
            a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [smul_eq_mul] using (hcomp i).2 (mem_univ x) (mem_univ y) ha hb hab
      _ = a * (∑ i : Fin m, f_comp i x) + b * (∑ i : Fin m, f_comp i y) -
            (m : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  simp only [empiricalRisk_apply, smul_eq_mul]
  refine hmul.trans_eq ?_
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]

/-- Linear isometric equivalence identifying a decoupled tuple of `L_layers` layer parameter
vectors `x ∈ PiLp 2 (fun l ↦ EuclideanSpace ℝ (Fin (dims l)))` with a single flattened Euclidean
parameter vector in `EuclideanSpace ℝ (Fin (∑ l, dims l))` via `finSigmaFinEquiv`. -/
def decoupledParamEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ) :
    PiLp 2 (fun l ↦ EuclideanSpace ℝ (Fin (dims l))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (∑ l, dims l)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun l : Fin L_layers ↦ fun _ : Fin (dims l) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSigmaFinEquiv)

/-- Definitional formula for `decoupledParamEquiv`. -/
theorem decoupledParamEquiv_def {L_layers : ℕ} (dims : Fin L_layers → ℕ) :
    decoupledParamEquiv dims =
      (LinearIsometryEquiv.piLpCurry ℝ 2
        (fun l : Fin L_layers ↦ fun _ : Fin (dims l) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSigmaFinEquiv) :=
  rfl

/-- Coordinate evaluation of `decoupledParamEquiv` at the flattened block index
`finSigmaFinEquiv ⟨l, j⟩`. -/
@[simp, grind =]
theorem decoupledParamEquiv_apply_finSigmaFinEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (x : PiLp 2 fun l ↦ EuclideanSpace ℝ (Fin (dims l))) (l : Fin L_layers) (j : Fin (dims l)) :
    (decoupledParamEquiv dims x).ofLp (finSigmaFinEquiv ⟨l, j⟩) = (x l).ofLp j := by
  suffices (x.ofLp (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)).1).ofLp
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)).2 = (x.ofLp l).ofLp j by
    simpa [decoupledParamEquiv_def, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', Sigma.uncurry] using this
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Layerwise coordinate evaluation of `(decoupledParamEquiv dims).symm`. -/
@[simp, grind =]
theorem decoupledParamEquiv_symm_apply {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (y : EuclideanSpace ℝ (Fin (∑ l, dims l))) (l : Fin L_layers) (j : Fin (dims l)) :
    ((decoupledParamEquiv dims).symm y l).ofLp j = y.ofLp (finSigmaFinEquiv ⟨l, j⟩) := by
  simp [decoupledParamEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Sigma.curry]

/-- Euclidean norm preservation under `decoupledParamEquiv`. -/
@[grind =]
theorem norm_decoupledParamEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (x : PiLp 2 fun l ↦ EuclideanSpace ℝ (Fin (dims l))) :
    ‖decoupledParamEquiv dims x‖ = ‖x‖ :=
  (decoupledParamEquiv dims).norm_map x

/-- Inner-product preservation under `decoupledParamEquiv`. -/
@[grind =]
theorem inner_decoupledParamEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (x z : PiLp 2 fun l ↦ EuclideanSpace ℝ (Fin (dims l))) :
    ⟪decoupledParamEquiv dims x, decoupledParamEquiv dims z⟫_ℝ = ⟪x, z⟫_ℝ :=
  (decoupledParamEquiv dims).inner_map_map x z

/-- Layerwise squared `ℓ₂` norm decomposition `∑ l, ‖x l‖ ^ 2 = ∑ k, (y k) ^ 2` under
`y = decoupledParamEquiv dims x`. -/
theorem sum_norm_sq_eq_sum_sq_decoupledParamEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (x : PiLp 2 fun l ↦ EuclideanSpace ℝ (Fin (dims l))) :
    ∑ l : Fin L_layers, ‖x l‖ ^ 2 =
      ∑ k : Fin (∑ l, dims l), ((decoupledParamEquiv dims x).ofLp k) ^ 2 := by
  calc ∑ l : Fin L_layers, ‖x l‖ ^ 2
      = ‖x‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 (fun l ↦ EuclideanSpace ℝ (Fin (dims l))) x).symm
    _ = ‖decoupledParamEquiv dims x‖ ^ 2 := by rw [norm_decoupledParamEquiv]
    _ = ∑ k : Fin (∑ l, dims l), ‖(decoupledParamEquiv dims x).ofLp k‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ) (decoupledParamEquiv dims x)
    _ = ∑ k : Fin (∑ l, dims l), ((decoupledParamEquiv dims x).ofLp k) ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]

/-- Layerwise inner-product decomposition `∑ l, ⟪x l, z l⟫_ℝ = ⟪decoupledParamEquiv dims x,
decoupledParamEquiv dims z⟫_ℝ`. -/
theorem sum_inner_eq_inner_decoupledParamEquiv {L_layers : ℕ} (dims : Fin L_layers → ℕ)
    (x z : PiLp 2 fun l ↦ EuclideanSpace ℝ (Fin (dims l))) :
    ∑ l : Fin L_layers, ⟪x l, z l⟫_ℝ =
      ⟪decoupledParamEquiv dims x, decoupledParamEquiv dims z⟫_ℝ := by
  rw [inner_decoupledParamEquiv, PiLp.inner_apply]

/-! ### Smooth strongly convex objectives and fundamental first-order inequalities -/

/-- Smooth strongly convex objective predicate on `EuclideanSpace ℝ (Fin n)`: `0 < μ`, `μ < L`,
`f` has globally `L`-Lipschitz gradient `gradient f`, and `f` is `μ`-strongly convex on
`Set.univ`. -/
def IsStronglyConvexSmooth {n : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < μ ∧ μ < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧ StrongConvexOn univ μ f

/-- Definitional formula for `IsStronglyConvexSmooth`. -/
theorem isStronglyConvexSmooth_def {n : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyConvexSmooth μ L f =
      (0 < μ ∧ μ < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧ StrongConvexOn univ μ f) :=
  rfl

/-- Unfolding equivalence for `IsStronglyConvexSmooth`. -/
@[simp, grind =]
theorem isStronglyConvexSmooth_iff {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvexSmooth μ L f ↔
      0 < μ ∧ μ < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧ StrongConvexOn univ μ f :=
  Iff.rfl

namespace IsStronglyConvexSmooth

/-- Positivity of the strong-convexity parameter `0 < μ`. -/
theorem mu_pos {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : 0 < μ :=
  hf.1

/-- Strict ordering `μ < L` between strong-convexity and smoothness constants. -/
theorem mu_lt_lipschitz {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : μ < L :=
  hf.2.1

/-- Positivity of the gradient Lipschitz constant `0 < L`. -/
theorem lipschitz_pos {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : 0 < L :=
  hf.1.trans hf.2.1

/-- Nonnegativity of the gradient Lipschitz constant `0 ≤ L`. -/
theorem lipschitz_nonneg {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : 0 ≤ L :=
  hf.lipschitz_pos.le

/-- Extraction of `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem hasLipschitzGrad {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : TauCeti.HasLipschitzGrad L f (gradient f) :=
  hf.2.2.1

/-- Extraction of `StrongConvexOn Set.univ μ f`. -/
theorem strongConvexOn {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : StrongConvexOn univ μ f :=
  hf.2.2.2

/-- Global Fréchet differentiability of `f`. -/
theorem differentiable {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : Differentiable ℝ f :=
  PaperLib.Optimization.HasLipschitzGrad.differentiable hf.hasLipschitzGrad

/-- `HasGradientAt f (gradient f x) x` at every point `x`. -/
theorem hasGradientAt {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- Strict convexity of `f` on `Set.univ`. -/
theorem strictConvexOn {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : StrictConvexOn ℝ univ f :=
  hf.strongConvexOn.strictConvexOn hf.mu_pos

/-- Convexity of `f` on `Set.univ`. -/
theorem convexOn {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : ConvexOn ℝ univ f :=
  hf.strictConvexOn.convexOn

/-- Global `L`-Lipschitz continuity of `gradient f`. -/
theorem grad_lipschitz {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ :=
  hf.hasLipschitzGrad.lipschitz y x

/-- First-order quadratic tangent lower bound from `μ`-strong convexity:
`f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem tangent_lower_bound {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt (hf.hasLipschitzGrad.hasFDerivAt x) y

end IsStronglyConvexSmooth

/-- First-order two-condition characterization of `IsStronglyConvexSmooth μ L f` for differentiable
`f` with `0 < μ` and `μ < L`: global `L`-Lipschitz continuity of `gradient f` together with the
quadratic tangent lower bound `f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem isStronglyConvexSmooth_iff_grad_lipschitz_and_tangent {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hdf : Differentiable ℝ f) :
    IsStronglyConvexSmooth μ L f ↔
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) ∧
        (∀ x y : EuclideanSpace ℝ (Fin n),
          f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) := by
  refine ⟨fun hf ↦ ⟨hf.grad_lipschitz, hf.tangent_lower_bound⟩, fun ⟨hlip, htan⟩ ↦ ?_⟩
  refine ⟨hμ, hμL, ?_, ?_⟩
  · exact PaperLib.Optimization.hasLipschitzGrad_gradient_iff.mpr
      ⟨(hμ.trans hμL).le, hdf, fun x y ↦ hlip y x⟩
  · exact (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hdf x).hasGradientAt)).mpr fun x _ y _ ↦ htan x y

/-- For `0 < m`, `IsStronglyConvexSmooth μ L` is preserved by `empiricalRisk`. -/
theorem isStronglyConvexSmooth_empiricalRisk {m n : ℕ} {μ L : ℝ}
    {f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hm : 0 < m)
    (hcomp : ∀ i : Fin m, IsStronglyConvexSmooth μ L (f_comp i)) :
    IsStronglyConvexSmooth μ L (empiricalRisk f_comp) := by
  have h0 := hcomp ⟨0, hm⟩
  exact ⟨h0.mu_pos, h0.mu_lt_lipschitz,
    hasLipschitzGrad_empiricalRisk h0.lipschitz_nonneg (fun i ↦ (hcomp i).hasLipschitzGrad),
    strongConvexOn_empiricalRisk hm (fun i ↦ (hcomp i).strongConvexOn)⟩

/-- Every `IsStronglyConvexSmooth` objective on `EuclideanSpace ℝ (Fin n)` admits a unique global
minimizer on `Set.univ` (valid for all `n : ℕ`, including `n = 0`). -/
theorem existsUnique_minimizer {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn f univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn hf.mu_pos hf.strongConvexOn

/-- The unique global minimizer `x*` of an `IsStronglyConvexSmooth` objective `f`. -/
def minimizer {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_minimizer hf).choose

/-- Definitional formula for `minimizer`. -/
theorem minimizer_def {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) :
    minimizer hf = (existsUnique_minimizer hf).choose :=
  rfl

/-- `minimizer hf` is a global minimizer of `f` on `Set.univ`. -/
theorem isMinOn_minimizer {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : IsMinOn f univ (minimizer hf) :=
  (existsUnique_minimizer hf).choose_spec.1

/-- Global optimality inequality `f (minimizer hf) ≤ f x` for all `x`. -/
theorem minimizer_le {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x : EuclideanSpace ℝ (Fin n)) :
    f (minimizer hf) ≤ f x :=
  isMinOn_minimizer hf (mem_univ x)

/-- Nonnegativity of function-value suboptimality `0 ≤ f x - f (minimizer hf)`. -/
theorem suboptimality_nonneg {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ f x - f (minimizer hf) :=
  sub_nonneg.mpr (minimizer_le hf x)

/-- Uniqueness of the global minimizer: any `x` minimizing `f` on `Set.univ` equals
`minimizer hf`. -/
theorem minimizer_unique {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsMinOn f univ x) : x = minimizer hf :=
  (existsUnique_minimizer hf).choose_spec.2 x hx

/-- Equivalence between global optimality on `Set.univ` and equality with `minimizer hf`. -/
theorem isMinOn_univ_iff_eq_minimizer {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x : EuclideanSpace ℝ (Fin n)} :
    IsMinOn f univ x ↔ x = minimizer hf :=
  ⟨minimizer_unique hf, fun h ↦ h ▸ isMinOn_minimizer hf⟩

/-- Parameter independence of `minimizer`: any two `IsStronglyConvexSmooth` witnesses for the same
function `f` select the same minimizer. -/
theorem minimizer_irrel {n : ℕ} {μ₁ L₁ μ₂ L₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsStronglyConvexSmooth μ₁ L₁ f) (hf₂ : IsStronglyConvexSmooth μ₂ L₂ f) :
    minimizer hf₁ = minimizer hf₂ :=
  minimizer_unique hf₂ (isMinOn_minimizer hf₁)

/-- First-order Fermat stationarity at `minimizer hf`: `gradient f (minimizer hf) = 0`. -/
@[simp, grind =]
theorem gradient_minimizer {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) : gradient f (minimizer hf) = 0 :=
  hf.hasLipschitzGrad.grad_eq_zero_of_isMin (isMinOn_minimizer hf)

/-- For a smooth strongly convex objective, `x = minimizer hf` if and only if `gradient f x = 0`. -/
theorem eq_minimizer_iff_gradient_eq_zero {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x : EuclideanSpace ℝ (Fin n)} :
    x = minimizer hf ↔ gradient f x = 0 := by
  rw [← isMinOn_univ_iff_eq_minimizer hf,
    isMinOn_iff_gradient_eq_zero_of_convexOn hf.convexOn hf.hasGradientAt]

/-- Function-value suboptimality `f x - f (minimizer hf)` vanishes if and only if
`x = minimizer hf`. -/
theorem suboptimality_eq_zero_iff {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x : EuclideanSpace ℝ (Fin n)} :
    f x - f (minimizer hf) = 0 ↔ x = minimizer hf := by
  refine ⟨fun h ↦ minimizer_unique hf fun y _ ↦ ?_, fun h ↦ by rw [h, sub_self]⟩
  change f x ≤ f y
  linarith [minimizer_le hf y]

/-- Function-value suboptimality `f x - f (minimizer hf)` is strictly positive if and only if
`x ≠ minimizer hf`. -/
theorem suboptimality_pos_iff {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x : EuclideanSpace ℝ (Fin n)} :
    0 < f x - f (minimizer hf) ↔ x ≠ minimizer hf := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ ?_⟩
  · rw [heq, sub_self] at h
    exact lt_irrefl 0 h
  · exact lt_of_le_of_ne (suboptimality_nonneg hf x)
      (Ne.symm fun hz ↦ hne ((suboptimality_eq_zero_iff hf).mp hz))

namespace IsStronglyConvexSmooth

/-- Smooth quadratic upper bound (`L`-smoothness descent inequality):
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_half_lipschitz {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Smooth descent inequality along an additive step `x + t • d`:
`f (x + t • d) ≤ f x + t * ⟪gradient f x, d⟫_ℝ + t ^ 2 * (L / 2) * ‖d‖ ^ 2`. -/
theorem apply_add_smul_le {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) (x d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    f (x + t • d) ≤ f x + t * ⟪gradient f x, d⟫_ℝ + t ^ 2 * (L / 2) * ‖d‖ ^ 2 := by
  have hdesc := hf.apply_le_add_inner_add_half_lipschitz x (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hdesc
  linarith

/-- Strong-convexity gradient-difference upper bound: for every `x, y`,
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * μ) * ‖gradient f x - gradient f y‖ ^ 2`. -/
theorem apply_le_add_inner_add_inv_two_mu_grad_sub_sq {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      1 / (2 * μ) * ‖gradient f x - gradient f y‖ ^ 2 := by
  have hμ : 0 < μ := hf.mu_pos
  have hsc := hf.tangent_lower_bound y x
  rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_right] at hsc
  have hcs : ⟪gradient f y - gradient f x, y - x⟫_ℝ ≤
      ‖gradient f x - gradient f y‖ * ‖y - x‖ := by
    rw [norm_sub_rev (gradient f x) (gradient f y)]
    exact real_inner_le_norm (gradient f y - gradient f x) (y - x)
  have hin : ⟪gradient f y, y - x⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ =
      ⟪gradient f y - gradient f x, y - x⟫_ℝ := (inner_sub_left _ _ _).symm
  set A : ℝ := ‖gradient f x - gradient f y‖
  set B : ℝ := ‖y - x‖
  have hsq_nonneg : 0 ≤ μ / 2 * (B - A / μ) ^ 2 := by positivity
  have hsq_id : 1 / (2 * μ) * A ^ 2 - (A * B - μ / 2 * B ^ 2) = μ / 2 * (B - A / μ) ^ 2 := by
    have hμ0 : μ ≠ 0 := hμ.ne'
    field_simp [hμ0]
    ring
  linarith

/-- Polyak–Łojasiewicz gradient dominance inequality implied by `μ`-strong convexity:
`f x - f (minimizer hf) ≤ 1 / (2 * μ) * ‖gradient f x‖ ^ 2`. -/
theorem sub_minimizer_le_inv_two_mu_norm_grad_sq {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - f (minimizer hf) ≤ 1 / (2 * μ) * ‖gradient f x‖ ^ 2 := by
  have h := hf.apply_le_add_inner_add_inv_two_mu_grad_sub_sq (minimizer hf) x
  rw [gradient_minimizer hf, inner_zero_left, zero_sub, norm_neg] at h
  linarith

/-- Multiplied Polyak–Łojasiewicz bound
`2 * μ * (f x - f (minimizer hf)) ≤ ‖gradient f x‖ ^ 2`. -/
theorem two_mul_mu_mul_sub_minimizer_le_norm_grad_sq {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    2 * μ * (f x - f (minimizer hf)) ≤ ‖gradient f x‖ ^ 2 := by
  have hμ : 0 < 2 * μ := by linarith [hf.mu_pos]
  have hmul := mul_le_mul_of_nonneg_left (hf.sub_minimizer_le_inv_two_mu_norm_grad_sq x) hμ.le
  rwa [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul] at hmul

/-- One-step linear suboptimality contraction from sufficient squared-gradient decrease: if
`0 ≤ α` and `f xNext ≤ f x - α * ‖gradient f x‖ ^ 2`, then
`f xNext - f (minimizer hf) ≤ (1 - 2 * μ * α) * (f x - f (minimizer hf))`. -/
theorem sub_minimizer_le_of_grad_sq_decrease {n : ℕ} {μ L α : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {x xNext : EuclideanSpace ℝ (Fin n)} (hα : 0 ≤ α)
    (hdec : f xNext ≤ f x - α * ‖gradient f x‖ ^ 2) :
    f xNext - f (minimizer hf) ≤ (1 - 2 * μ * α) * (f x - f (minimizer hf)) := by
  have hpl := mul_le_mul_of_nonneg_left (hf.two_mul_mu_mul_sub_minimizer_le_norm_grad_sq x) hα
  linarith

/-- Self-bounding gradient inequality at the unique global minimizer:
`‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f (minimizer hf))`. -/
theorem norm_grad_sq_le_two_mul_lipschitz_sub_minimizer {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f (minimizer hf)) :=
  hf.hasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin (isMinOn_minimizer hf) x

/-- Sublevel gradient norm bound: whenever `f x ≤ f x₀`,
`‖gradient f x‖ ^ 2 ≤ 2 * L * (f x₀ - f (minimizer hf))`. -/
theorem norm_grad_sq_le_of_le {n : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexSmooth μ L f) {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : f x ≤ f x₀) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x₀ - f (minimizer hf)) :=
  (hf.norm_grad_sq_le_two_mul_lipschitz_sub_minimizer x).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hf.lipschitz_pos]))

/-- Strong-convexity gradient error bound `μ * ‖x - minimizer hf‖ ≤ ‖gradient f x‖`. -/
theorem mu_mul_norm_sub_minimizer_le_norm_grad {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ * ‖x - minimizer hf‖ ≤ ‖gradient f x‖ :=
  mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn hf.strongConvexOn hf.hasGradientAt
    (isMinOn_minimizer hf) x

/-- Quadratic suboptimality lower bound
`μ / 2 * ‖x - minimizer hf‖ ^ 2 ≤ f x - f (minimizer hf)`. -/
theorem half_mu_mul_norm_sub_minimizer_sq_le {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ / 2 * ‖x - minimizer hf‖ ^ 2 ≤ f x - f (minimizer hf) :=
  hf.strongConvexOn.half_mul_norm_sub_sq_le_of_isMin (isMinOn_minimizer hf) x

/-- Quadratic suboptimality upper bound
`f x - f (minimizer hf) ≤ L / 2 * ‖x - minimizer hf‖ ^ 2`. -/
theorem sub_minimizer_le_half_lipschitz_mul_norm_sub_sq {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - f (minimizer hf) ≤ L / 2 * ‖x - minimizer hf‖ ^ 2 :=
  hf.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin (isMinOn_minimizer hf) x

end IsStronglyConvexSmooth

/-! ### Anisotropic strongly convex quadratic benchmark family -/

/-- Concrete anisotropic diagonal quadratic objective
`x ↦ (1 / 2) * (∑ i : Fin n, w i * (x.ofLp i) ^ 2) + c` on `EuclideanSpace ℝ (Fin n)`. -/
def diagQuadObj {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, w i * (x.ofLp i) ^ 2) + c

/-- Definitional formula for `diagQuadObj`. -/
theorem diagQuadObj_def {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj w c x = (1 / 2 : ℝ) * (∑ i : Fin n, w i * (x.ofLp i) ^ 2) + c :=
  rfl

/-- Pointwise evaluation of `diagQuadObj`. -/
@[simp, grind =]
theorem diagQuadObj_apply {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj w c x = (1 / 2 : ℝ) * (∑ i : Fin n, w i * (x.ofLp i) ^ 2) + c :=
  rfl

/-- Evaluation of `diagQuadObj w c` at the origin `0` equals the constant offset `c`. -/
@[grind =]
theorem diagQuadObj_zero {n : ℕ} (w : Fin n → ℝ) (c : ℝ) : diagQuadObj w c 0 = c := by
  simp [diagQuadObj_apply]

/-- Explicit `HasGradientAt` for `diagQuadObj w c` with coordinatewise weighted gradient
`WithLp.toLp 2 (fun i ↦ w i * x.ofLp i)`. -/
theorem hasGradientAt_diagQuadObj {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (diagQuadObj w c) (WithLp.toLp 2 fun i ↦ w i * x.ofLp i) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ w i * (z.ofLp i) ^ 2)
        ((w i * (2 * (x.ofLp i) ^ (2 - 1))) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) x := fun i ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ w i * t ^ 2) (w i * (2 * (x.ofLp i) ^ (2 - 1)))
        (x.ofLp i) := (hasDerivAt_pow 2 (x.ofLp i)).const_mul (w i)
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ w i * t ^ 2)
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) x hd
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have hsum := ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).const_mul
    (1 / 2 : ℝ)).add_const c
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Global differentiability of `diagQuadObj w c`. -/
theorem differentiable_diagQuadObj {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    Differentiable ℝ (diagQuadObj w c) :=
  fun x ↦ (hasGradientAt_diagQuadObj w c x).differentiableAt

/-- Explicit vector formula for `gradient (diagQuadObj w c) x`. -/
theorem gradient_diagQuadObj {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (diagQuadObj w c) x = WithLp.toLp 2 fun i ↦ w i * x.ofLp i :=
  (hasGradientAt_diagQuadObj w c x).gradient

/-- Coordinate evaluation of `gradient (diagQuadObj w c) x`. -/
@[simp, grind =]
theorem ofLp_gradient_diagQuadObj {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient (diagQuadObj w c) x).ofLp i = w i * x.ofLp i := by
  rw [gradient_diagQuadObj]

/-- Exact second-order Bregman identity for `diagQuadObj w c`:
`diagQuadObj w c y - diagQuadObj w c x - ⟪gradient (diagQuadObj w c) x, y - x⟫_ℝ` equals
`(1 / 2) * ∑ i, w i * (y.ofLp i - x.ofLp i) ^ 2`. -/
theorem diagQuadObj_bregman_eq {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj w c y - diagQuadObj w c x - ⟪gradient (diagQuadObj w c) x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : Fin n, w i * (y.ofLp i - x.ofLp i) ^ 2 := by
  simp only [diagQuadObj_apply, gradient_diagQuadObj, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.sub_apply]
  have h1 : (1 / 2 : ℝ) * (∑ i : Fin n, w i * (y.ofLp i) ^ 2) + c -
      ((1 / 2 : ℝ) * (∑ i : Fin n, w i * (x.ofLp i) ^ 2) + c) -
      ∑ i : Fin n, (y.ofLp i - x.ofLp i) * (w i * x.ofLp i) =
      ∑ i : Fin n, ((1 / 2 : ℝ) * (w i * (y.ofLp i) ^ 2) -
        (1 / 2 : ℝ) * (w i * (x.ofLp i) ^ 2) -
        (y.ofLp i - x.ofLp i) * (w i * x.ofLp i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When `0 < μ`, `μ < L`, and every diagonal weight satisfies `μ ≤ w i ∧ w i ≤ L`,
`diagQuadObj w c` satisfies `IsStronglyConvexSmooth μ L`. -/
theorem isStronglyConvexSmooth_diagQuadObj {n : ℕ} {w : Fin n → ℝ} {c μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hw : ∀ i : Fin n, μ ≤ w i ∧ w i ≤ L) :
    IsStronglyConvexSmooth μ L (diagQuadObj w c) := by
  have hL : 0 < L := hμ.trans hμL
  rw [isStronglyConvexSmooth_iff_grad_lipschitz_and_tangent hμ hμL (differentiable_diagQuadObj w c)]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ), PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi0 : 0 ≤ w i := hμ.le.trans (hw i).1
    have hwiL : (w i) ^ 2 ≤ L ^ 2 := sq_le_sq₀ hwi0 hL.le |>.mpr (hw i).2
    simp only [PiLp.sub_apply, ofLp_gradient_diagQuadObj, Real.norm_eq_abs, sq_abs]
    rw [show w i * y.ofLp i - w i * x.ofLp i = w i * (y.ofLp i - x.ofLp i) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hwiL (sq_nonneg _)
  · have hbreg := diagQuadObj_bregman_eq w c x y
    have hlow : μ / 2 * ‖y - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, w i * (y.ofLp i - x.ofLp i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ), show μ / 2 * ∑ i : Fin n, ‖(y - x).ofLp i‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin n, μ * (y.ofLp i - x.ofLp i) ^ 2 by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]; ring_nf]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg _)
    linarith

/-- The unique global minimizer of `diagQuadObj w c` (with `0 < μ < L` and `μ ≤ w i ≤ L`) is `0`. -/
@[simp, grind =]
theorem minimizer_diagQuadObj {n : ℕ} {w : Fin n → ℝ} {c μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hw : ∀ i : Fin n, μ ≤ w i ∧ w i ≤ L) :
    minimizer (isStronglyConvexSmooth_diagQuadObj (c := c) hμ hμL hw) = 0 := by
  symm
  rw [eq_minimizer_iff_gradient_eq_zero]
  ext i
  simp

/-- The minimum value of `diagQuadObj w c` (with `0 < μ < L` and `μ ≤ w i ≤ L`) equals `c`. -/
theorem diagQuadObj_minimizer {n : ℕ} {w : Fin n → ℝ} {c μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hw : ∀ i : Fin n, μ ≤ w i ∧ w i ≤ L) :
    diagQuadObj w c (minimizer (isStronglyConvexSmooth_diagQuadObj (c := c) hμ hμL hw)) = c := by
  rw [minimizer_diagQuadObj hμ hμL hw, diagQuadObj_zero]

/-! ### Source discrepancy counterexamples for unsquared Euclidean norms -/

/-- Counterexample on `diagQuadObj (fun _ : Fin 1 ↦ 2) 0` (`μ = 1`, `L = 3`, satisfying
`IsStronglyConvexSmooth 1 3`) showing that omitting the exponent `2` on `‖y - x‖` in the strong
convexity lower bound fails near `x = 0` (`y = (1 / 4)` gives `1 / 16 < 1 / 8`). -/
theorem not_unsquared_strong_convexity_bound_diagQuadObj :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := diagQuadObj (fun _ ↦ (2 : ℝ)) 0
    IsStronglyConvexSmooth 1 3 f ∧
      ¬ ∀ x y : EuclideanSpace ℝ (Fin 1),
        f x + ⟪gradient f x, y - x⟫_ℝ + (1 : ℝ) / 2 * ‖y - x‖ ≤ f y := by
  dsimp only
  refine ⟨isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩), fun h ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)
  have hy := h 0 y
  have hnorm : ‖y‖ = 1 / 4 := by
    refine (sq_eq_sq₀ (norm_nonneg y) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    norm_num [y]
  simp only [diagQuadObj_zero, gradient_diagQuadObj, PiLp.zero_apply, mul_zero, sub_zero, y] at hy
  have hinner : ⟪(WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)),
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ))⟫_ℝ = 0 := by
    simp [PiLp.inner_apply]
  have hfy : diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ)) = 1 / 16 := by
    norm_num [diagQuadObj_apply]
  linarith

/-- Counterexample on `diagQuadObj (fun _ : Fin 1 ↦ 2) 0` (`μ = 1`, `L = 3`, satisfying
`IsStronglyConvexSmooth 1 3`) showing that omitting the exponent `2` on `‖y - x‖` in the
`L`-smoothness upper bound fails for large steps (`x = 0`, `y = (4)` gives `16 > 6`). -/
theorem not_unsquared_lipschitz_upper_bound_diagQuadObj :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := diagQuadObj (fun _ ↦ (2 : ℝ)) 0
    IsStronglyConvexSmooth 1 3 f ∧
      ¬ ∀ x y : EuclideanSpace ℝ (Fin 1),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (3 : ℝ) / 2 * ‖y - x‖ := by
  dsimp only
  refine ⟨isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩), fun h ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  have hy := h 0 y
  have hnorm : ‖y‖ = 4 := by
    refine (sq_eq_sq₀ (norm_nonneg y) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    norm_num [y]
  simp only [diagQuadObj_zero, gradient_diagQuadObj, PiLp.zero_apply, mul_zero, sub_zero, y] at hy
  have hinner : ⟪(WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)),
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ))⟫_ℝ = 0 := by
    simp [PiLp.inner_apply]
  have hfy : diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ)) = 16 := by
    norm_num [diagQuadObj_apply]
  linarith

/-- Counterexample on `diagQuadObj (fun _ : Fin 1 ↦ 2) 0` (`μ = 1`, `L = 3`, satisfying
`IsStronglyConvexSmooth 1 3`) showing that omitting the exponent `2` on `‖gradient f x‖` in the
Polyak–Łojasiewicz bound fails (`x = (4)` gives `f x - f x* = 16 > 4 = (1 / (2 * μ)) * ‖∇f x‖`). -/
theorem not_unsquared_pl_bound_diagQuadObj :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := diagQuadObj (fun _ ↦ (2 : ℝ)) 0
    let hf : IsStronglyConvexSmooth 1 3 f :=
      isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num)
        (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    ¬ ∀ x : EuclideanSpace ℝ (Fin 1),
      f x - f (minimizer hf) ≤ 1 / (2 * (1 : ℝ)) * ‖gradient f x‖ := by
  dsimp only
  intro h
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  have hx := h x
  rw [diagQuadObj_minimizer (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)] at hx
  have hfx : diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0 x = 16 := by
    norm_num [diagQuadObj_apply, x]
  have hgrad : ‖gradient (diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0) x‖ = 8 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    norm_num [ofLp_gradient_diagQuadObj, x]
  linarith

/-! ### Sigmoid nonlinear least-squares model and non-convexity -/

/-- Standard decreasing logistic link `ω ↦ 1 / (1 + Real.exp ω)` used in the nonlinear
least-squares model. -/
def logisticLink (ω : ℝ) : ℝ :=
  1 / (1 + Real.exp ω)

/-- Definitional formula for `logisticLink`. -/
theorem logisticLink_def (ω : ℝ) : logisticLink ω = 1 / (1 + Real.exp ω) :=
  rfl

/-- Pointwise evaluation of `logisticLink` in reciprocal-exponential form. -/
theorem logisticLink_eq_inv (ω : ℝ) : logisticLink ω = (1 + Real.exp ω)⁻¹ := by
  rw [logisticLink_def, one_div]

/-- Strict positivity `0 < logisticLink ω` for all `ω : ℝ`. -/
theorem logisticLink_pos (ω : ℝ) : 0 < logisticLink ω := by
  rw [logisticLink_def]
  positivity

/-- Strict upper bound `logisticLink ω < 1` for all `ω : ℝ`. -/
theorem logisticLink_lt_one (ω : ℝ) : logisticLink ω < 1 := by
  rw [logisticLink_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos ω]

/-- Evaluation `logisticLink 0 = 1 / 2`. -/
@[simp, grind =]
theorem logisticLink_zero : logisticLink 0 = 1 / 2 := by
  norm_num [logisticLink_def]

/-- Reflection identity `logisticLink (-ω) = 1 - logisticLink ω`. -/
theorem logisticLink_neg (ω : ℝ) : logisticLink (-ω) = 1 - logisticLink ω := by
  rw [logisticLink_def, logisticLink_def, Real.exp_neg]
  have h1 : 0 < 1 + Real.exp ω := by positivity
  have h2 : 0 < 1 + (Real.exp ω)⁻¹ := by positivity
  have hexp : Real.exp ω ≠ 0 := (Real.exp_pos ω).ne'
  field_simp [h1.ne', h2.ne', hexp]
  ring

/-- Derivative of `logisticLink`:
`HasDerivAt logisticLink (-(logisticLink ω * (1 - logisticLink ω))) ω`. -/
theorem hasDerivAt_logisticLink (ω : ℝ) :
    HasDerivAt logisticLink (-(logisticLink ω * (1 - logisticLink ω))) ω := by
  have hden_pos : 0 < 1 + Real.exp ω := by positivity
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp ω) ω := by
    simpa using (Real.hasDerivAt_exp ω).const_add 1
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) (-Real.exp ω / (1 + Real.exp ω) ^ 2) ω :=
    hd_den.fun_inv hden_pos.ne'
  have hfun : (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) = logisticLink := by
    ext t
    simp [logisticLink_def]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [logisticLink_def]
  field_simp [hden_pos.ne']
  ring

/-- Global differentiability of `logisticLink`. -/
theorem differentiable_logisticLink : Differentiable ℝ logisticLink :=
  fun ω ↦ (hasDerivAt_logisticLink ω).differentiableAt

/-- Explicit derivative formula
`deriv logisticLink ω = -(logisticLink ω * (1 - logisticLink ω))`. -/
@[simp, grind =]
theorem deriv_logisticLink (ω : ℝ) :
    deriv logisticLink ω = -(logisticLink ω * (1 - logisticLink ω)) :=
  (hasDerivAt_logisticLink ω).deriv

/-- Sigmoid nonlinear least-squares objective
`x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2` for feature vectors
`a : Fin m → EuclideanSpace ℝ (Fin n)` and targets `b : Fin m → ℝ`. -/
def sigmoidNLLS {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2

/-- Definitional formula for `sigmoidNLLS`. -/
theorem sigmoidNLLS_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigmoidNLLS a b x = (m : ℝ)⁻¹ * ∑ i : Fin m, (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2 :=
  rfl

/-- Pointwise evaluation of `sigmoidNLLS`. -/
@[simp, grind =]
theorem sigmoidNLLS_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigmoidNLLS a b x = (m : ℝ)⁻¹ * ∑ i : Fin m, (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2 :=
  rfl

/-- `sigmoidNLLS a b` is an instance of `empiricalRisk` with per-sample squared residual loss
`x ↦ (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2`. -/
theorem sigmoidNLLS_eq_empiricalRisk {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) :
    sigmoidNLLS a b = empiricalRisk (fun i x ↦ (b i - logisticLink ⟪a i, x⟫_ℝ) ^ 2) :=
  rfl

/-- Nonnegativity `0 ≤ sigmoidNLLS a b x` for all `m n : ℕ` and all `x`. -/
theorem sigmoidNLLS_nonneg {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sigmoidNLLS a b x := by
  rw [sigmoidNLLS_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Explicit `HasGradientAt` for `sigmoidNLLS a b` at any parameter vector `x`. -/
theorem hasGradientAt_sigmoidNLLS {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (sigmoidNLLS a b)
      ((m : ℝ)⁻¹ • ∑ i : Fin m,
        (2 * (b i - logisticLink ⟪a i, x⟫_ℝ) *
          (logisticLink ⟪a i, x⟫_ℝ * (1 - logisticLink ⟪a i, x⟫_ℝ))) • a i) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hcomp : ∀ i : Fin m,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (b i - logisticLink ⟪a i, z⟫_ℝ) ^ 2)
        ((2 * (b i - logisticLink ⟪a i, x⟫_ℝ) *
          (logisticLink ⟪a i, x⟫_ℝ * (1 - logisticLink ⟪a i, x⟫_ℝ))) • innerSL ℝ (a i)) x :=
    fun i ↦ by
      set ω : ℝ := ⟪a i, x⟫_ℝ
      have hsub : HasDerivAt (fun t : ℝ ↦ b i - logisticLink t)
          (logisticLink ω * (1 - logisticLink ω)) ω := by
        simpa using (hasDerivAt_logisticLink ω).const_sub (b i)
      have hsq : HasDerivAt (fun t : ℝ ↦ (b i - logisticLink t) ^ 2)
          (2 * (b i - logisticLink ω) * (logisticLink ω * (1 - logisticLink ω))) ω := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (b i - logisticLink ω))
            (b i - logisticLink ω) := by
          simpa using hasDerivAt_pow 2 (b i - logisticLink ω)
        exact HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ 2)
          (h := fun t : ℝ ↦ b i - logisticLink t) ω hp hsub
      exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ (b i - logisticLink t) ^ 2)
        (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a i, z⟫_ℝ) x hsq (innerSL ℝ (a i)).hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i).const_mul (m : ℝ)⁻¹
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, real_inner_smul_left, sum_inner, smul_eq_mul, Finset.mul_sum]

/-- Global Fréchet differentiability of `sigmoidNLLS a b`. -/
theorem differentiable_sigmoidNLLS {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) : Differentiable ℝ (sigmoidNLLS a b) :=
  fun x ↦ (hasGradientAt_sigmoidNLLS a b x).differentiableAt

/-- Closed-form Euclidean gradient of `sigmoidNLLS a b` at `x` (valid for all `m n : ℕ`). -/
theorem gradient_sigmoidNLLS {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (sigmoidNLLS a b) x =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        (2 * (b i - logisticLink ⟪a i, x⟫_ℝ) *
          (logisticLink ⟪a i, x⟫_ℝ * (1 - logisticLink ⟪a i, x⟫_ℝ))) • a i :=
  (hasGradientAt_sigmoidNLLS a b x).gradient

/-- Non-convexity of the sigmoid nonlinear least-squares objective: in every positive parameter
dimension `n ≥ 1`, there exist a single-sample dataset `a : Fin 1 → EuclideanSpace ℝ (Fin n)` and
`b : Fin 1 → ℝ` for which `sigmoidNLLS a b` is not convex on `Set.univ`. -/
theorem exists_not_convexOn_sigmoidNLLS {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : Fin 1 → EuclideanSpace ℝ (Fin n)) (b : Fin 1 → ℝ),
      ¬ ConvexOn ℝ univ (sigmoidNLLS a b) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  refine ⟨fun _ ↦ e₀, fun _ ↦ 0, fun hconv ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin n) := (-(2 * Real.log 3)) • e₀
  let x₂ : EuclideanSpace ℝ (Fin n) := 0
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    simp [e₀]
  have hx₁_in : ⟪e₀, x₁⟫_ℝ = -(2 * Real.log 3) := by
    dsimp only [x₁]
    rw [real_inner_smul_right, he₀_inner, mul_one]
  have hx₂_in : ⟪e₀, x₂⟫_ℝ = 0 := by
    simp [x₂]
  have hmid_in : ⟪e₀, (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂⟫_ℝ = -Real.log 3 := by
    rw [inner_add_right, real_inner_smul_right e₀ x₁, real_inner_smul_right e₀ x₂, hx₁_in, hx₂_in]
    ring
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hg₁ : logisticLink (-(2 * Real.log 3)) = 9 / 10 := by
    rw [logisticLink_def, show -(2 * Real.log 3) = -(Real.log 3 + Real.log 3) by ring,
      Real.exp_neg, Real.exp_add, hexp3]
    norm_num
  have hg_mid : logisticLink (-Real.log 3) = 3 / 4 := by
    rw [logisticLink_def, Real.exp_neg, hexp3]
    norm_num
  have hjensen := hconv.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [sigmoidNLLS_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, zero_sub,
    neg_sq, smul_eq_mul] at hjensen
  rw [hmid_in, hx₁_in, hx₂_in, hg_mid, hg₁, logisticLink_zero] at hjensen
  norm_num at hjensen

/-- Non-convexity of `sigmoidNLLS` for arbitrary positive sample count `0 < m` and positive
parameter dimension `0 < n`. -/
theorem exists_not_convexOn_sigmoidNLLS_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      ¬ ConvexOn ℝ univ (sigmoidNLLS a b) := by
  obtain ⟨a₁, b₁, hnot⟩ := exists_not_convexOn_sigmoidNLLS hn
  refine ⟨fun _ ↦ a₁ 0, fun _ ↦ b₁ 0, fun hconv ↦ hnot ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heq : sigmoidNLLS a₁ b₁ = sigmoidNLLS (fun _ : Fin m ↦ a₁ 0) (fun _ : Fin m ↦ b₁ 0) := by
    ext x
    simp [sigmoidNLLS_apply, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm_ne]
  rwa [heq]

end Papers.arxiv_2309_05309

end
