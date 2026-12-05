module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henryk Gzyl, "Ill-posed linear inverse
   problems with box constraints: A new convex optimization approach", arXiv:2307.03680,
   https://arxiv.org/abs/2307.03680. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2307_03680.BregmanComparison
public import Papers.arxiv_2307_03680.BoxEntropy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inverse Problem Duality, Slater Existence, and Additive Noise

This module formalizes Section 3 (primal-dual representation for box-constrained linear inverse
problems, Bregman divergence identity, weak and strong duality, Slater interiority existence and
uniqueness of dual maximizers, and the block-matrix extension to additive measurement noise) of
Henryk Gzyl, *Ill-posed linear inverse problems with box constraints: A new convex optimization
approach* (`arXiv:2307.03680`), under standard Lean axioms.

## Main declarations

### Primal surface, feasible set, and dual entropy
* `Papers.arxiv_2307_03680.primalMap`, `Papers.arxiv_2307_03680.dualEntropy`, and
  `Papers.arxiv_2307_03680.boxFeasible`: the exponential-family primal surface
  $\lambda \mapsto M'_{a, b}(A^\top \lambda)$, the unconstrained dual entropy objective
  $\Sigma(y, \lambda) = \langle \lambda, y \rangle - M_{a, b}(A^\top \lambda)$, and the primal
  feasible set $\{\xi \in \prod_j [a_j, b_j] \mid A \xi = y\}$.
* `Papers.arxiv_2307_03680.primalMap_mem_interior` and
  `Papers.arxiv_2307_03680.primalMap_mem_box`: range of `primalMap` in the open and closed box.
* `Papers.arxiv_2307_03680.boxBregman_primalMap_eq` and
  `Papers.arxiv_2307_03680.dualEntropy_le_boxEntropy`: Bregman divergence identity
  $\delta_\Psi^2(\xi, \eta(\lambda)) = \Psi(\xi) - \Sigma(y, \lambda)$ on the feasible set and
  weak duality $\Sigma(y, \lambda) \le \Psi(\xi)$.
* `Papers.arxiv_2307_03680.hasGradientAt_dualEntropy` and
  `Papers.arxiv_2307_03680.concaveOn_dualEntropy`: gradient
  $\nabla_\lambda \Sigma(y, \lambda) = y - A \eta(\lambda)$ on `EuclideanSpace ℝ κ` and global
  concavity of $\Sigma(y, \cdot)$.

### Primal-dual optimality characterization
* `Papers.arxiv_2307_03680.isMaxOn_dualEntropy_iff_forward_eq`: first-order characterization
  identifying global maximizers $\lambda^*$ of `dualEntropy a b A y` with solutions to
  $A \eta(\lambda^*) = y$.
* `Papers.arxiv_2307_03680.solve_boxInverse_of_isMaxOn_dualEntropy`: shows that $\xi^* =
  \eta(\lambda^*)$ lies in the open box, satisfies $A \xi^* = y$, uniquely minimizes `boxEntropy`
  on `boxFeasible a b A y`, and achieves strong duality $\Psi(\xi^*) = \Sigma(y, \lambda^*)$.

### Slater interiority existence and uniqueness
* `Papers.arxiv_2307_03680.exists_isMaxOn_dualEntropy_of_strictFeasible`: existence of a global
  maximizer $\lambda^*$ of `dualEntropy a b A y` under strict primal feasibility
  $\exists \xi_0 \in \prod_j (a_j, b_j)$ with $A \xi_0 = y$ (even when $A^\top$ has nontrivial
  kernel, via orthogonal decomposition onto $\ker(A^\top)^\perp$).
* `Papers.arxiv_2307_03680.strictConcaveOn_dualEntropy_of_injective_transpose` and
  `Papers.arxiv_2307_03680.eq_of_isMaxOn_dualEntropy_of_injective_transpose`: strict concavity of
  `dualEntropy a b A y` and uniqueness of the dual maximizer when $A^\top$ is injective.

### Extension to additive noise
* `Papers.arxiv_2307_03680.noisyBlockMatrix`, `Papers.arxiv_2307_03680.noisyMgf`,
  `Papers.arxiv_2307_03680.noisyDualEntropy`, `Papers.arxiv_2307_03680.noisyPrimalMap`, and
  `Papers.arxiv_2307_03680.noisyBoxFeasible`: block-matrix reformulation $B = [A \mid I]$ for
  $A \xi + \varepsilon = y$ with box constraints $\xi \in \prod_j [a_j, b_j]$ and
  $\varepsilon \in \prod_i [c_i, d_i]$.
* `Papers.arxiv_2307_03680.noisyDualEntropy_eq_dualEntropy`,
  `Papers.arxiv_2307_03680.noisyPrimalMap_inl`,
  `Papers.arxiv_2307_03680.noisyPrimalMap_inr`,
  `Papers.arxiv_2307_03680.injective_noisyBlockMatrix_transpose`,
  `Papers.arxiv_2307_03680.solve_noisyBoxInverse_of_isMaxOn`, and
  `Papers.arxiv_2307_03680.existsUnique_isMaxOn_noisyDualEntropy_of_strictFeasible`:
  block-sum identities, automatic injectivity of $B^\top$, primal-dual recovery of
  $(\xi^*, \varepsilon^*)$, and unique existence of the dual maximizer under strict feasibility.

## Source correspondence

Formalizes Section 3 (`\label{solinv}`, `\eqref{prob1}`–`\eqref{dualent1}`) of
`main.tex` (`arXiv:2307.03680`), supplemented by explicit Slater
interiority existence and uniqueness results for the dual maximization problem.

## Formalization Notes

Several typographical slips in Section 3 of `main.tex`
(`arXiv:2307.03680`) are corrected in the formal statements:
1. In the primal representation formulas (`\eqref{repsol1}`, `\eqref{surf}`, and `\eqref{repsol2}`),
   the denominators are printed with repeated $a_j$ exponents
   ($e^{a_j (\mathbf{A}^*\boldsymbol{\lambda})_j} + e^{a_j (\mathbf{A}^*\boldsymbol{\lambda})_j}$
   and $e^{a_j (\mathbf{A}\boldsymbol{\lambda})_j}
   + e^{a_j (\mathbf{A}^*\boldsymbol{\lambda})_j}$) instead of
   $e^{a_j (\mathbf{A}^*\boldsymbol{\lambda})_j} + e^{b_j (\mathbf{A}^*\boldsymbol{\lambda})_j}$.
2. The prose following `\eqref{dualent}` and `\eqref{repsol2}` refers to maximizing a strictly
   convex function (respectively minimizing a convex function)
   $\Sigma(\mathbf{y}, \boldsymbol{\lambda})$, whereas
   $\Sigma(\mathbf{y}, \boldsymbol{\lambda}) = \langle \boldsymbol{\lambda}, \mathbf{y} \rangle
   - M(\mathbf{A}^* \boldsymbol{\lambda})$ is concave (strictly concave when $\mathbf{A}^*$ is
   injective) and is maximized over $\mathbb{R}^M$, as stated in `\label{solinv}`.
3. Existence of a dual maximizer $\boldsymbol{\lambda}^*$ requires primal feasibility (such as
   strict Slater feasibility $\exists \boldsymbol{\xi}_0 \in \prod_j (a_j, b_j)$ with
   $\mathbf{A}\boldsymbol{\xi}_0 = \mathbf{y}$), and uniqueness of $\boldsymbol{\lambda}^*$
   requires injectivity of $\mathbf{A}^*$ (which holds unconditionally for $\mathbf{B} =
   [\mathbf{A}\ \mathbf{I}]$ in Section 3.2).
4. In Section 3.2, $\mathbf{B} = [\mathbf{A}\ \mathbf{I}]$ is printed as an $(N+M) \times M$
   matrix rather than $M \times (N+M)$, and the noise reference measure `\eqref{ref1}` prints
   $\epsilon_{c_j}(d\eta_j) + \epsilon_{a_j}(d\eta_j)$ instead of
   $\epsilon_{c_j}(d\eta_j) + \epsilon_{d_j}(d\eta_j)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_03680

open Filter Finset MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Topology

/-! ### Primal surface, feasible set, and dual entropy -/

/-- The exponential-family primal surface map `λ ↦ (j ↦ mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ λ) j))`
parameterized by dual multipliers `λ : κ → ℝ`. -/
def primalMap {ι κ : Type*} [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) : ι → ℝ :=
  fun j ↦ mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ lam) j)

/-- Definitional unfolding of `primalMap`. -/
theorem primalMap_def {ι κ : Type*} [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    primalMap a b A lam = fun j ↦ mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ lam) j) :=
  rfl

/-- Coordinate evaluation of `primalMap`. -/
@[simp, grind =]
theorem primalMap_apply {ι κ : Type*} [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) (j : ι) :
    primalMap a b A lam j = mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ lam) j) :=
  rfl

/-- The unconstrained dual entropy `Σ(y, λ) = dotProduct λ y - mgf a b (Aᵀ *ᵥ λ)`. -/
def dualEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y lam : κ → ℝ) : ℝ :=
  dotProduct lam y - mgf a b (Aᵀ *ᵥ lam)

/-- Definitional unfolding of `dualEntropy`. -/
theorem dualEntropy_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y lam : κ → ℝ) :
    dualEntropy a b A y lam = dotProduct lam y - mgf a b (Aᵀ *ᵥ lam) :=
  rfl

/-- Evaluation of `dualEntropy`. -/
@[simp, grind =]
theorem dualEntropy_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y lam : κ → ℝ) :
    dualEntropy a b A y lam = dotProduct lam y - mgf a b (Aᵀ *ᵥ lam) :=
  rfl

/-- The box-constrained linear inverse feasible set `{ξ | (∀ j, ξ j ∈ [a j, b j]) ∧ A *ᵥ ξ = y}`. -/
def boxFeasible {ι κ : Type*} [Fintype ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y : κ → ℝ) : Set (ι → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Icc (a j) (b j)) ∧ A *ᵥ ξ = y}

/-- Definitional unfolding of `boxFeasible`. -/
theorem boxFeasible_def {ι κ : Type*} [Fintype ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y : κ → ℝ) :
    boxFeasible a b A y = {ξ | (∀ j, ξ j ∈ Set.Icc (a j) (b j)) ∧ A *ᵥ ξ = y} :=
  rfl

/-- Membership characterization for `boxFeasible`. -/
@[simp, grind =]
theorem mem_boxFeasible_iff {ι κ : Type*} [Fintype ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y : κ → ℝ) (ξ : ι → ℝ) :
    ξ ∈ boxFeasible a b A y ↔ (∀ j, ξ j ∈ Set.Icc (a j) (b j)) ∧ A *ᵥ ξ = y :=
  Iff.rfl

/-- When `∀ j, a j < b j`, every point `primalMap a b A λ` lies in the open box
`∏ j, (a j, b j)`. -/
theorem primalMap_mem_interior {ι κ : Type*} [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    ∀ j, primalMap a b A lam j ∈ Set.Ioo (a j) (b j) :=
  fun j ↦ mgfDeriv1D_mem_Ioo (hab j) ((Aᵀ *ᵥ lam) j)

/-- When `∀ j, a j < b j`, every point `primalMap a b A λ` lies in the closed box
`∏ j, [a j, b j]`. -/
theorem primalMap_mem_box {ι κ : Type*} [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    ∀ j, primalMap a b A lam j ∈ Set.Icc (a j) (b j) :=
  fun j ↦ Set.Ioo_subset_Icc_self (primalMap_mem_interior hab A lam j)

private lemma boxBregman1D_mgfDeriv1D_eq {a b x t : ℝ} (hab : a < b) :
    boxBregman1D a b x (mgfDeriv1D a b t) =
      boxEntropy1D a b x - (x * t - mgf1D a b t) := by
  have hmem : mgfDeriv1D a b t ∈ Set.Ioo a b := mgfDeriv1D_mem_Ioo hab t
  have hderiv := (hasDerivAt_boxEntropy1D hab hmem).hasFDerivAt
  rw [boxBregman1D_def, hderiv.bregmanDivergence_eq x]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mgfInv1D_mgfDeriv1D hab t]
  have hdual : mgfDeriv1D a b t * t - mgf1D a b t = boxEntropy1D a b (mgfDeriv1D a b t) :=
    (mul_sub_mgf1D_eq_boxEntropy1D_iff hab (Set.Ioo_subset_Icc_self hmem) t).mpr rfl
  linarith

/-- For `∀ j, a j < b j`, any primal feasible point `ξ ∈ boxFeasible a b A y`, and any multiplier
`λ : κ → ℝ`, the box Bregman divergence between `ξ` and `primalMap a b A λ` equals the duality
gap `boxEntropy a b ξ - dualEntropy a b A y λ`. -/
theorem boxBregman_primalMap_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y : κ → ℝ} {ξ : ι → ℝ}
    (hξ : ξ ∈ boxFeasible a b A y) (lam : κ → ℝ) :
    boxBregman a b ξ (primalMap a b A lam) =
      boxEntropy a b ξ - dualEntropy a b A y lam := by
  rw [boxBregman_eq_sum_boxBregman1D hab ξ (primalMap_mem_interior hab A lam)]
  simp_rw [primalMap_apply, boxBregman1D_mgfDeriv1D_eq (hab _)]
  rw [Finset.sum_sub_distrib, ← boxEntropy_def, dualEntropy_def]
  have hdot : (∑ j, ξ j * (Aᵀ *ᵥ lam) j) = dotProduct lam y := by
    change dotProduct ξ (Aᵀ *ᵥ lam) = dotProduct lam y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hξ.2, dotProduct_comm]
  rw [Finset.sum_sub_distrib, ← mgf_def, hdot]

/-- Weak duality: for `∀ j, a j < b j`, `ξ ∈ boxFeasible a b A y`, and any `λ : κ → ℝ`,
`dualEntropy a b A y λ ≤ boxEntropy a b ξ`. -/
theorem dualEntropy_le_boxEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y : κ → ℝ} {ξ : ι → ℝ}
    (hξ : ξ ∈ boxFeasible a b A y) (lam : κ → ℝ) :
    dualEntropy a b A y lam ≤ boxEntropy a b ξ := by
  have hnonneg : 0 ≤ boxBregman a b ξ (primalMap a b A lam) :=
    boxBregman_nonneg hab hξ.1 (primalMap_mem_interior hab A lam)
  rw [boxBregman_primalMap_eq hab hξ lam] at hnonneg
  linarith

/-- On `EuclideanSpace ℝ κ`, `dualEntropy a b A y` has gradient
`WithLp.toLp 2 (y - A *ᵥ primalMap a b A λ)` at `λ`. -/
theorem hasGradientAt_dualEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y : κ → ℝ) (lam : EuclideanSpace ℝ κ) :
    HasGradientAt (fun u : EuclideanSpace ℝ κ ↦ dualEntropy a b A y u)
      (WithLp.toLp 2 (y - A *ᵥ primalMap a b A lam)) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e : EuclideanSpace ℝ κ →L[ℝ] (κ → ℝ) := (EuclideanSpace.equiv κ ℝ).toContinuousLinearMap
  let proj : κ → EuclideanSpace ℝ κ →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp e
  let ell : EuclideanSpace ℝ κ →L[ℝ] ℝ := ∑ i : κ, y i • proj i
  let rowCLM : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ := fun j ↦ ∑ i : κ, A i j • proj i
  have hrow : ∀ (j : ι) (u : EuclideanSpace ℝ κ), rowCLM j u = (Aᵀ *ᵥ (u : κ → ℝ)) j := by
    intro j u
    simp only [rowCLM, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, proj, e]
    simp [Matrix.mulVec, dotProduct]
  have hell : HasFDerivAt (fun u : EuclideanSpace ℝ κ ↦ dotProduct (u : κ → ℝ) y) ell lam := by
    have hfun : (fun u : EuclideanSpace ℝ κ ↦ dotProduct (u : κ → ℝ) y) = ell := by
      ext u
      simp only [ell, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, proj, e]
      simp [dotProduct, mul_comm]
    rw [hfun]
    exact ell.hasFDerivAt
  have hmgf : HasFDerivAt (fun u : EuclideanSpace ℝ κ ↦ mgf a b (Aᵀ *ᵥ (u : κ → ℝ)))
      (∑ j : ι, primalMap a b A lam j • rowCLM j) lam := by
    have hsum : (fun u : EuclideanSpace ℝ κ ↦ mgf a b (Aᵀ *ᵥ (u : κ → ℝ))) =
        fun u ↦ ∑ j : ι, mgf1D (a j) (b j) (rowCLM j u) := by
      ext u
      rw [mgf_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow j u]
    rw [hsum]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hd : HasDerivAt (mgf1D (a j) (b j)) (primalMap a b A lam j) (rowCLM j lam) := by
      rw [primalMap_apply, ← hrow j lam]
      exact hasDerivAt_mgf1D (a j) (b j) (rowCLM j lam)
    exact hd.comp_hasFDerivAt lam (rowCLM j).hasFDerivAt
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ κ ↦ dualEntropy a b A y u)
      (ell - ∑ j : ι, primalMap a b A lam j • rowCLM j) lam := by
    have hfun : (fun u : EuclideanSpace ℝ κ ↦ dualEntropy a b A y u) =
        fun u : EuclideanSpace ℝ κ ↦ dotProduct (u : κ → ℝ) y - mgf a b (Aᵀ *ᵥ (u : κ → ℝ)) := by
      ext u
      exact dualEntropy_def a b A y u
    rw [hfun]
    exact hell.sub hmgf
  convert hsub using 1
  ext v
  have hlhs : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
      (WithLp.toLp 2 (y - A *ᵥ primalMap a b A lam)) v =
      ∑ i : κ, v i * (y i - ∑ j : ι, A i j * primalMap a b A lam j) := by
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Pi.sub_apply]
    rfl
  have hrhs : (ell - ∑ j : ι, primalMap a b A lam j • rowCLM j) v =
      (∑ i : κ, v i * y i) -
        ∑ j : ι, primalMap a b A lam j * (∑ i : κ, A i j * v i) := by
    simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ell, rowCLM, proj, e]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm (y i) (v i)
  rw [hlhs, hrhs]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma convexOn_mgf1D_all (a b : ℝ) : ConvexOn ℝ Set.univ (mgf1D a b) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_mgf1D a b) ?_
  have hfun : deriv (mgf1D a b) = mgfDeriv1D a b := funext (deriv_mgf1D a b)
  rw [hfun]
  refine monotone_of_deriv_nonneg ((contDiff_mgfDeriv1D a b).differentiable (by simp)) fun t ↦ ?_
  have hd : HasDerivAt (mgfDeriv1D a b)
      ((b - a) ^ 2 * Real.exp ((a + b) * t) / (Real.exp (a * t) + Real.exp (b * t)) ^ 2) t := by
    have ha : HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
    have hb : HasDerivAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp
    have hnum : HasDerivAt (fun s ↦ a * Real.exp (a * s) + b * Real.exp (b * s))
        (a * (a * Real.exp (a * t)) + b * (b * Real.exp (b * t))) t :=
      (ha.const_mul a).add (hb.const_mul b)
    have hden : HasDerivAt (fun s ↦ Real.exp (a * s) + Real.exp (b * s))
        (a * Real.exp (a * t) + b * Real.exp (b * t)) t :=
      ha.add hb
    have hne : Real.exp (a * t) + Real.exp (b * t) ≠ 0 := by positivity
    have hdiv := hnum.div hden hne
    have hmgf : (fun s ↦ a * Real.exp (a * s) + b * Real.exp (b * s)) /
        (fun s ↦ Real.exp (a * s) + Real.exp (b * s)) = mgfDeriv1D a b := by
      ext s
      exact (mgfDeriv1D_def a b s).symm
    rw [hmgf] at hdiv
    refine hdiv.congr_deriv ?_
    have hexp : Real.exp ((a + b) * t) = Real.exp (a * t) * Real.exp (b * t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    ring
  rw [hd.deriv]
  positivity

/-- For any `a, b : ι → ℝ`, `A : Matrix κ ι ℝ`, and `y : κ → ℝ`, the dual entropy
`dualEntropy a b A y` is concave on `Set.univ`. -/
theorem concaveOn_dualEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y : κ → ℝ) :
    ConcaveOn ℝ Set.univ (dualEntropy a b A y) := by
  have hmgf : ConvexOn ℝ Set.univ (fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam)) := by
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ u v hu hv huv ↦ ?_⟩
    simp only [mgf_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlin : (Aᵀ *ᵥ (u • lam₁ + v • lam₂)) j =
        u * (Aᵀ *ᵥ lam₁) j + v * (Aᵀ *ᵥ lam₂) j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp [smul_eq_mul]
    rw [hlin]
    exact (convexOn_mgf1D_all (a j) (b j)).2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  have hlin : ConvexOn ℝ Set.univ (fun lam : κ → ℝ ↦ -dotProduct lam y) := by
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ u v _ _ _ ↦ ?_⟩
    change -(dotProduct (u • lam₁ + v • lam₂) y) ≤
      u • (-dotProduct lam₁ y) + v • (-dotProduct lam₂ y)
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    linarith
  have hpos : ConvexOn ℝ Set.univ
      (fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam) + -dotProduct lam y) :=
    hmgf.add hlin
  have hfun : -(fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam) + -dotProduct lam y) =
      dualEntropy a b A y := by
    ext lam
    rw [Pi.neg_apply, dualEntropy_def]
    ring
  rw [← hfun]
  exact hpos.neg

/-! ### Duality characterization of the box-constrained inverse problem -/

/-- First-order characterization of dual maximizers: `λ*` maximizes `dualEntropy a b A y` on
`Set.univ` if and only if `A *ᵥ primalMap a b A λ* = y`. -/
theorem isMaxOn_dualEntropy_iff_forward_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (y lamStar : κ → ℝ) :
    IsMaxOn (dualEntropy a b A y) Set.univ lamStar ↔ A *ᵥ primalMap a b A lamStar = y := by
  let g : EuclideanSpace ℝ κ → ℝ := fun u ↦ dualEntropy a b A y u
  let lamE : EuclideanSpace ℝ κ := WithLp.toLp 2 lamStar
  have hgrad : HasGradientAt g (WithLp.toLp 2 (y - A *ᵥ primalMap a b A lamStar)) lamE :=
    hasGradientAt_dualEntropy a b A y lamE
  constructor
  · intro hmax
    have hloc : IsLocalMax g lamE :=
      Filter.Eventually.of_forall fun u ↦ hmax (Set.mem_univ (u : κ → ℝ))
    have hfzero : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
        (WithLp.toLp 2 (y - A *ᵥ primalMap a b A lamStar)) = 0 :=
      hloc.hasFDerivAt_eq_zero hgrad.hasFDerivAt
    have hzero : WithLp.toLp 2 (y - A *ᵥ primalMap a b A lamStar) = 0 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective (by simpa using hfzero)
    have hsub : y - A *ᵥ primalMap a b A lamStar = 0 :=
      congrArg WithLp.ofLp hzero
    exact (sub_eq_zero.mp hsub).symm
  · intro heq
    rw [isMaxOn_iff]
    intro lam _
    have hfzero :
        HasFDerivAt (fun u : EuclideanSpace ℝ κ ↦ -g u) (0 : EuclideanSpace ℝ κ →L[ℝ] ℝ) lamE := by
      have hsub : y - A *ᵥ primalMap a b A lamStar = 0 := sub_eq_zero.mpr heq.symm
      have hg0 : HasGradientAt g (0 : EuclideanSpace ℝ κ) lamE := by
        simpa [hsub] using hgrad
      have hneg0 := hg0.hasFDerivAt.neg
      rwa [map_zero, neg_zero] at hneg0
    have hconv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ κ ↦ -g u) := by
      let e : EuclideanSpace ℝ κ →ₗ[ℝ] (κ → ℝ) := (EuclideanSpace.equiv κ ℝ).toLinearMap
      exact ((concaveOn_dualEntropy a b A y).comp_linearMap e).neg
    let u : EuclideanSpace ℝ κ := WithLp.toLp 2 lam
    have hline : ConvexOn ℝ Set.univ ((fun x : EuclideanSpace ℝ κ ↦ -g x) ∘
        AffineMap.lineMap lamE u) :=
      hconv.comp_affineMap (AffineMap.lineMap lamE u)
    have hderiv : HasDerivAt ((fun x : EuclideanSpace ℝ κ ↦ -g x) ∘
        AffineMap.lineMap lamE u) 0 (0 : ℝ) := by
      have hf' : HasFDerivAt (fun x : EuclideanSpace ℝ κ ↦ -g x)
          (0 : EuclideanSpace ℝ κ →L[ℝ] ℝ) (AffineMap.lineMap lamE u (0 : ℝ)) := by
        simpa only [AffineMap.lineMap_apply_zero] using hfzero
      have hline0 : HasDerivAt (AffineMap.lineMap lamE u) (u - lamE) (0 : ℝ) :=
        AffineMap.hasDerivAt_lineMap
      simpa using hf'.comp_hasDerivAt (0 : ℝ) hline0
    have hslope :=
      hline.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one hderiv
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero, div_one] at hslope
    have hge : -g lamE ≤ -g u := by linarith
    exact neg_le_neg_iff.mp hge

/-- Primal-dual optimality theorem: if `∀ j, a j < b j` and `λ*` maximizes `dualEntropy a b A y`
on `Set.univ`, then `ξ* = primalMap a b A λ*` lies in the open box `∏ j, (a j, b j)`, belongs
to `boxFeasible a b A y`, is the unique minimizer of `boxEntropy a b` on `boxFeasible a b A y`,
and achieves strong duality `boxEntropy a b ξ* = dualEntropy a b A y λ*`. -/
theorem solve_boxInverse_of_isMaxOn_dualEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y lamStar : κ → ℝ}
    (hmax : IsMaxOn (dualEntropy a b A y) Set.univ lamStar) :
    let ξStar := primalMap a b A lamStar
    (∀ j, ξStar j ∈ Set.Ioo (a j) (b j)) ∧
      ξStar ∈ boxFeasible a b A y ∧
      IsMinOn (boxEntropy a b) (boxFeasible a b A y) ξStar ∧
      (∀ ξ ∈ boxFeasible a b A y, boxEntropy a b ξ = boxEntropy a b ξStar → ξ = ξStar) ∧
      boxEntropy a b ξStar = dotProduct lamStar y - mgf a b (Aᵀ *ᵥ lamStar) ∧
      boxEntropy a b ξStar = dualEntropy a b A y lamStar := by
  intro ξStar
  have hint : ∀ j, ξStar j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lamStar
  have hbox : ∀ j, ξStar j ∈ Set.Icc (a j) (b j) := primalMap_mem_box hab A lamStar
  have hfwd : A *ᵥ ξStar = y :=
    (isMaxOn_dualEntropy_iff_forward_eq a b A y lamStar).mp hmax
  have hfeas : ξStar ∈ boxFeasible a b A y := ⟨hbox, hfwd⟩
  have hstrong : boxEntropy a b ξStar = dualEntropy a b A y lamStar := by
    have hbreg := boxBregman_primalMap_eq hab hfeas lamStar
    change boxBregman a b ξStar ξStar = boxEntropy a b ξStar - dualEntropy a b A y lamStar at hbreg
    rw [boxBregman_self] at hbreg
    linarith
  have hmin : IsMinOn (boxEntropy a b) (boxFeasible a b A y) ξStar := by
    intro ξ hξ
    rw [hstrong]
    exact dualEntropy_le_boxEntropy hab hξ lamStar
  have huniq : ∀ ξ ∈ boxFeasible a b A y, boxEntropy a b ξ = boxEntropy a b ξStar → ξ = ξStar := by
    intro ξ hξ hEq
    have hbreg : boxBregman a b ξ ξStar = 0 := by
      change boxBregman a b ξ (primalMap a b A lamStar) = 0
      rw [boxBregman_primalMap_eq hab hξ lamStar, hEq, hstrong, sub_self]
    exact (boxBregman_eq_zero_iff hab hξ.1 hint).mp hbreg
  refine ⟨hint, hfeas, hmin, huniq, ?_, hstrong⟩
  rw [hstrong, dualEntropy_def]

/-! ### Slater interiority existence and uniqueness -/

private lemma min_sub_mul_le_mgf1D_sub_mul (a b ξ t : ℝ) :
    min (ξ - a) (b - ξ) * |t| ≤ mgf1D a b t - ξ * t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, mgf1D_def]
    have hpos : Real.exp (a * t) + Real.exp (b * t) =
        Real.exp (b * t) * (Real.exp ((a - b) * t) + 1) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      ring_nf
    have hlog_nonneg : 0 ≤ Real.log (Real.exp ((a - b) * t) + 1) :=
      Real.log_nonneg (by linarith [Real.exp_pos ((a - b) * t)])
    rw [hpos, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    have hmul : min (ξ - a) (b - ξ) * t ≤ (b - ξ) * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    linarith
  · rw [abs_of_nonpos ht, mgf1D_def]
    have hpos : Real.exp (a * t) + Real.exp (b * t) =
        Real.exp (a * t) * (1 + Real.exp ((b - a) * t)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      ring_nf
    have hlog_nonneg : 0 ≤ Real.log (1 + Real.exp ((b - a) * t)) :=
      Real.log_nonneg (by linarith [Real.exp_pos ((b - a) * t)])
    rw [hpos, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    have hmul : min (ξ - a) (b - ξ) * (-t) ≤ (ξ - a) * (-t) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (neg_nonneg.mpr ht)
    linarith

/-- Existence of a dual maximizer under Slater interiority: if `∀ j, a j < b j` and there exists
a strictly interior primal feasible point `ξ₀` with `∀ j, ξ₀ j ∈ Set.Ioo (a j) (b j)` and
`A *ᵥ ξ₀ = y`, then `dualEntropy a b A y` attains a global maximum on `Set.univ`. -/
theorem exists_isMaxOn_dualEntropy_of_strictFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y : κ → ℝ}
    (hfeas : ∃ ξ₀, (∀ j, ξ₀ j ∈ Set.Ioo (a j) (b j)) ∧ A *ᵥ ξ₀ = y) :
    ∃ lamStar, IsMaxOn (dualEntropy a b A y) Set.univ lamStar := by
  obtain ⟨ξ₀, hξ₀, hy⟩ := hfeas
  rcases isEmpty_or_nonempty ι with hempty | _
  · refine ⟨0, ?_⟩
    rw [isMaxOn_iff]
    intro lam _
    have hy0 : y = 0 := by
      ext i
      rw [← hy]
      simp [Matrix.mulVec, dotProduct]
    have hmgf0 : ∀ tau : ι → ℝ, mgf a b tau = 0 := fun tau ↦ by
      rw [mgf_def]
      exact Finset.sum_eq_zero fun j _ ↦ (hempty.false j).elim
    simp only [dualEntropy_def, hy0, dotProduct_zero, hmgf0, sub_self, le_refl]
  · let V := EuclideanSpace ℝ κ
    let T : V →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun u ↦ Aᵀ *ᵥ (u : κ → ℝ)
        map_add' := fun u v ↦ Matrix.mulVec_add Aᵀ u v
        map_smul' := fun r u ↦ Matrix.mulVec_smul Aᵀ r u }
    have hdot_eq : ∀ u : V, dotProduct (u : κ → ℝ) y = dotProduct (T u) ξ₀ := by
      intro u
      rw [← hy, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose A u]
      rfl
    let K : Submodule ℝ V := LinearMap.ker T
    have hproj_eq : ∀ u : V,
        dualEntropy a b A y (u : κ → ℝ) =
          dualEntropy a b A y ((u - K.starProjection u : V) : κ → ℝ) := by
      intro u
      set p : V := K.starProjection u
      have hp : p ∈ K := K.starProjection_apply_mem u
      have hTp : T p = 0 := LinearMap.mem_ker.mp hp
      have hTu : T u = T (u - p) := by
        rw [map_sub, hTp, sub_zero]
      rw [dualEntropy_def, dualEntropy_def, hdot_eq u, hdot_eq (u - p)]
      change dotProduct (T u) ξ₀ - mgf a b (T u) =
        dotProduct (T (u - p)) ξ₀ - mgf a b (T (u - p))
      rw [hTu]
    let f : Kᗮ →ₗ[ℝ] (ι → ℝ) := T.comp Kᗮ.subtype
    have hker : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hx
      have hinner : ⟪(x : V), (x : V)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal K (x : V)).mp x.2 (x : V) hx
      exact Subtype.ext (inner_self_eq_zero.mp hinner)
    obtain ⟨C, hCpos, hC⟩ := f.exists_antilipschitzWith hker
    have hC_real : (0 : ℝ) < C := NNReal.coe_pos.mpr hCpos
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ min (ξ₀ j - a j) (b j - ξ₀ j)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact lt_min (sub_pos.mpr (hξ₀ j).1) (sub_pos.mpr (hξ₀ j).2)
    have hcoerc_T : ∀ v : V, δ * ‖T v‖ ≤ -dualEntropy a b A y (v : κ → ℝ) := by
      intro v
      set tau : ι → ℝ := T v
      have hterm : ∀ j : ι, δ * |tau j| ≤ mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j := by
        intro j
        have hmin_le : δ ≤ min (ξ₀ j - a j) (b j - ξ₀ j) :=
          Finset.inf'_le _ (Finset.mem_univ j)
        have hmul : δ * |tau j| ≤ min (ξ₀ j - a j) (b j - ξ₀ j) * |tau j| :=
          mul_le_mul_of_nonneg_right hmin_le (abs_nonneg _)
        exact hmul.trans (min_sub_mul_le_mgf1D_sub_mul (a j) (b j) (ξ₀ j) (tau j))
      have hnonneg : ∀ j : ι, 0 ≤ mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j := fun j ↦
        le_trans (mul_nonneg hδ_pos.le (abs_nonneg _)) (hterm j)
      have hneg_eq : -dualEntropy a b A y (v : κ → ℝ) =
          ∑ j : ι, (mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j) := by
        rw [dualEntropy_def, hdot_eq v, mgf_def]
        change -(dotProduct tau ξ₀ - ∑ j, mgf1D (a j) (b j) (tau j)) =
          ∑ j, (mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j)
        simp_rw [dotProduct, mul_comm (tau _) (ξ₀ _), Finset.sum_sub_distrib]
        ring
      rw [hneg_eq]
      have hnonneg_sum : 0 ≤ (∑ j : ι, (mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j)) / δ :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg j) hδ_pos.le
      have hpi : ‖tau‖ ≤ (∑ j : ι, (mgf1D (a j) (b j) (tau j) - ξ₀ j * tau j)) / δ := by
        rw [pi_norm_le_iff_of_nonneg hnonneg_sum]
        intro j
        rw [le_div_iff₀ hδ_pos, mul_comm, Real.norm_eq_abs]
        exact (hterm j).trans
          (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
      rwa [le_div_iff₀ hδ_pos, mul_comm] at hpi
    let α : ℝ := δ * (C : ℝ)⁻¹
    have hα_pos : 0 < α := mul_pos hδ_pos (inv_pos.mpr hC_real)
    let φ : Kᗮ → ℝ := fun x ↦ -dualEntropy a b A y ((x : V) : κ → ℝ)
    have hcoerc : ∀ x : Kᗮ, α * ‖x‖ ≤ φ x := by
      intro x
      have hbound : ‖x‖ ≤ (C : ℝ) * ‖f x‖ := ZeroHomClass.bound_of_antilipschitz f hC x
      have hfx : f x = T (x : V) := rfl
      rw [hfx] at hbound
      have hinv : (C : ℝ)⁻¹ * ‖x‖ ≤ ‖T (x : V)‖ := by
        rw [inv_mul_le_iff₀ hC_real]
        exact hbound
      calc α * ‖x‖ = δ * ((C : ℝ)⁻¹ * ‖x‖) := by dsimp [α]; ring
        _ ≤ δ * ‖T (x : V)‖ := mul_le_mul_of_nonneg_left hinv hδ_pos.le
        _ ≤ φ x := hcoerc_T (x : V)
    have hcont : Continuous φ := by
      have hdiff : Differentiable ℝ (fun u : V ↦ dualEntropy a b A y (u : κ → ℝ)) :=
        fun u ↦ (hasGradientAt_dualEntropy a b A y u).differentiableAt
      exact (hdiff.continuous.comp continuous_subtype_val).neg
    let R : ℝ := (φ 0 + 1) / α
    have h0_nonneg : 0 ≤ φ 0 := by
      have hle : dualEntropy a b A y 0 ≤ boxEntropy a b ξ₀ :=
        dualEntropy_le_boxEntropy hab ⟨fun j ↦ Set.Ioo_subset_Icc_self (hξ₀ j), hy⟩ 0
      have hbox_le : boxEntropy a b ξ₀ ≤ 0 :=
        boxEntropy_nonpos hab fun j ↦ Set.Ioo_subset_Icc_self (hξ₀ j)
      change 0 ≤ -dualEntropy a b A y ((0 : V) : κ → ℝ)
      have hzero : ((0 : V) : κ → ℝ) = 0 := rfl
      rw [hzero]
      linarith
    have hR_pos : 0 < R := div_pos (by linarith) hα_pos
    have hmem0 : (0 : Kᗮ) ∈ Metric.closedBall (0 : Kᗮ) R :=
      Metric.mem_closedBall_self hR_pos.le
    obtain ⟨xStar, _, hxStar⟩ :=
      (isCompact_closedBall (0 : Kᗮ) R).exists_isMinOn ⟨0, hmem0⟩ hcont.continuousOn
    have hxStar_global : ∀ x : Kᗮ, φ xStar ≤ φ x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Kᗮ) R
      · exact hxStar hx
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hlt1 : φ xStar ≤ φ 0 := hxStar hmem0
        have hlt2 : φ 0 < φ 0 + 1 := lt_add_one _
        have hlt3 : φ 0 + 1 = α * R := by
          dsimp [R]
          field_simp [hα_pos.ne']
        have hlt4 : α * R < α * ‖x‖ := mul_lt_mul_of_pos_left hx hα_pos
        linarith [hcoerc x]
    refine ⟨((xStar : V) : κ → ℝ), ?_⟩
    rw [isMaxOn_iff]
    intro lam _
    let u : V := WithLp.toLp 2 lam
    let q : Kᗮ := ⟨u - K.starProjection u, K.sub_starProjection_mem_orthogonal u⟩
    have hdual_eq : dualEntropy a b A y lam = -φ q := by
      dsimp [φ, q]
      rw [neg_neg]
      exact hproj_eq u
    have hstar_eq : dualEntropy a b A y ((xStar : V) : κ → ℝ) = -φ xStar := by
      dsimp [φ]
      rw [neg_neg]
    rw [hdual_eq, hstar_eq]
    exact neg_le_neg (hxStar_global q)

/-- When `∀ j, a j < b j` and `Aᵀ *ᵥ ·` is injective, `dualEntropy a b A y` is strictly concave
on `Set.univ`. -/
theorem strictConcaveOn_dualEntropy_of_injective_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ}
    (hinj : Function.Injective (Aᵀ *ᵥ ·)) (y : κ → ℝ) :
    StrictConcaveOn ℝ Set.univ (dualEntropy a b A y) := by
  have hmgf : StrictConvexOn ℝ Set.univ (fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam)) := by
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne u v hu hv huv ↦ ?_⟩
    have hTne : Aᵀ *ᵥ lam₁ ≠ Aᵀ *ᵥ lam₂ := hinj.ne hne
    have hsc := (strictConvexOn_mgf hab).2 (Set.mem_univ (Aᵀ *ᵥ lam₁))
      (Set.mem_univ (Aᵀ *ᵥ lam₂)) hTne hu hv huv
    have hlin : Aᵀ *ᵥ (u • lam₁ + v • lam₂) = u • (Aᵀ *ᵥ lam₁) + v • (Aᵀ *ᵥ lam₂) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simpa only [hlin, smul_eq_mul] using hsc
  have hlin : ConvexOn ℝ Set.univ (fun lam : κ → ℝ ↦ -dotProduct lam y) := by
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ u v _ _ _ ↦ ?_⟩
    change -(dotProduct (u • lam₁ + v • lam₂) y) ≤
      u • (-dotProduct lam₁ y) + v • (-dotProduct lam₂ y)
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    linarith
  have hpos : StrictConvexOn ℝ Set.univ
      (fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam) + -dotProduct lam y) := by
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne u v hu hv huv ↦ ?_⟩
    have h1 := hmgf.2 (Set.mem_univ lam₁) (Set.mem_univ lam₂) hne hu hv huv
    have h2 := hlin.2 (Set.mem_univ lam₁) (Set.mem_univ lam₂) hu.le hv.le huv
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith
  have hfun : -(fun lam : κ → ℝ ↦ mgf a b (Aᵀ *ᵥ lam) + -dotProduct lam y) =
      dualEntropy a b A y := by
    ext lam
    rw [Pi.neg_apply, dualEntropy_def]
    ring
  rw [← hfun]
  exact hpos.neg

/-- When `∀ j, a j < b j` and `Aᵀ *ᵥ ·` is injective, any two global maximizers of
`dualEntropy a b A y` on `Set.univ` coincide. -/
theorem eq_of_isMaxOn_dualEntropy_of_injective_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ}
    (hinj : Function.Injective (Aᵀ *ᵥ ·)) {y lam₁ lam₂ : κ → ℝ}
    (h₁ : IsMaxOn (dualEntropy a b A y) Set.univ lam₁)
    (h₂ : IsMaxOn (dualEntropy a b A y) Set.univ lam₂) :
    lam₁ = lam₂ := by
  by_contra hne
  have hsc := strictConcaveOn_dualEntropy_of_injective_transpose hab hinj y
  have hlt := hsc.2 (Set.mem_univ lam₁) (Set.mem_univ lam₂) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hEq : dualEntropy a b A y lam₁ = dualEntropy a b A y lam₂ :=
    le_antisymm (h₂ (Set.mem_univ lam₁)) (h₁ (Set.mem_univ lam₂))
  have hle : dualEntropy a b A y ((1 / 2 : ℝ) • lam₁ + (1 / 2 : ℝ) • lam₂) ≤
      dualEntropy a b A y lam₁ :=
    h₁ (Set.mem_univ _)
  simp only [smul_eq_mul] at hlt
  linarith

/-! ### Section 3.2: Extension to additive noise -/

/-- Block matrix `B = [A | 1]` augmenting `A : Matrix (Fin M) (Fin N) ℝ` with the `M × M`
identity matrix to absorb additive measurement noise. -/
def noisyBlockMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N ⊕ Fin M) ℝ :=
  Matrix.fromCols A 1

/-- Definitional unfolding of `noisyBlockMatrix`. -/
theorem noisyBlockMatrix_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    noisyBlockMatrix A = Matrix.fromCols A 1 :=
  rfl

/-- Entrywise evaluation of `noisyBlockMatrix`. -/
@[simp, grind =]
theorem noisyBlockMatrix_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (i : Fin M) (j : Fin N ⊕ Fin M) :
    noisyBlockMatrix A i j = Matrix.fromCols A 1 i j :=
  rfl

/-- Combined moment generating function `noisyMgf a b c d τ = mgf (Sum.elim a c) (Sum.elim b d) τ`
for the signal-and-noise product box. -/
def noisyMgf {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ) (τ : Fin N ⊕ Fin M → ℝ) : ℝ :=
  mgf (Sum.elim a c) (Sum.elim b d) τ

/-- Definitional unfolding of `noisyMgf`. -/
theorem noisyMgf_def {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ) (τ : Fin N ⊕ Fin M → ℝ) :
    noisyMgf a b c d τ = mgf (Sum.elim a c) (Sum.elim b d) τ :=
  rfl

/-- Evaluation of `noisyMgf`. -/
@[simp, grind =]
theorem noisyMgf_apply {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ) (τ : Fin N ⊕ Fin M → ℝ) :
    noisyMgf a b c d τ = mgf (Sum.elim a c) (Sum.elim b d) τ :=
  rfl

/-- Dual entropy `Σ(y, λ) = dotProduct λ y - (mgf a b (Aᵀ *ᵥ λ) + mgf c d λ)` for the additive-noise
box-constrained inverse problem. -/
def noisyDualEntropy {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y lam : Fin M → ℝ) : ℝ :=
  dotProduct lam y - (mgf a b (Aᵀ *ᵥ lam) + mgf c d lam)

/-- Definitional unfolding of `noisyDualEntropy`. -/
theorem noisyDualEntropy_def {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y lam : Fin M → ℝ) :
    noisyDualEntropy a b c d A y lam = dotProduct lam y - (mgf a b (Aᵀ *ᵥ lam) + mgf c d lam) :=
  rfl

/-- Evaluation of `noisyDualEntropy`. -/
@[simp, grind =]
theorem noisyDualEntropy_apply {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y lam : Fin M → ℝ) :
    noisyDualEntropy a b c d A y lam = dotProduct lam y - (mgf a b (Aᵀ *ᵥ lam) + mgf c d lam) :=
  rfl

/-- Augmented primal surface map `primalMap (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) λ`
for the signal and additive noise variables. -/
def noisyPrimalMap {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) : Fin N ⊕ Fin M → ℝ :=
  primalMap (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) lam

/-- Definitional unfolding of `noisyPrimalMap`. -/
theorem noisyPrimalMap_def {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) :
    noisyPrimalMap a b c d A lam =
      primalMap (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) lam :=
  rfl

/-- Coordinate evaluation of `noisyPrimalMap`. -/
@[simp, grind =]
theorem noisyPrimalMap_apply {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) (j : Fin N ⊕ Fin M) :
    noisyPrimalMap a b c d A lam j =
      primalMap (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) lam j :=
  rfl

/-- Feasible set `{(ξ, ε) | (∀ j, ξ j ∈ [a j, b j]) ∧ (∀ i, ε i ∈ [c i, d i]) ∧ A *ᵥ ξ + ε = y}`
for the additive-noise box-constrained linear inverse problem. -/
def noisyBoxFeasible {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) : Set ((Fin N → ℝ) × (Fin M → ℝ)) :=
  {p | (∀ j, p.1 j ∈ Set.Icc (a j) (b j)) ∧
    (∀ i, p.2 i ∈ Set.Icc (c i) (d i)) ∧ A *ᵥ p.1 + p.2 = y}

/-- Definitional unfolding of `noisyBoxFeasible`. -/
theorem noisyBoxFeasible_def {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) :
    noisyBoxFeasible a b c d A y =
      {p | (∀ j, p.1 j ∈ Set.Icc (a j) (b j)) ∧
        (∀ i, p.2 i ∈ Set.Icc (c i) (d i)) ∧ A *ᵥ p.1 + p.2 = y} :=
  rfl

/-- Membership characterization for `noisyBoxFeasible`. -/
@[simp, grind =]
theorem mem_noisyBoxFeasible_iff {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) (p : (Fin N → ℝ) × (Fin M → ℝ)) :
    p ∈ noisyBoxFeasible a b c d A y ↔
      (∀ j, p.1 j ∈ Set.Icc (a j) (b j)) ∧
        (∀ i, p.2 i ∈ Set.Icc (c i) (d i)) ∧ A *ᵥ p.1 + p.2 = y :=
  Iff.rfl

private lemma noisyBlockMatrix_transpose_mulVec {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) :
    (noisyBlockMatrix A)ᵀ *ᵥ lam = Sum.elim (Aᵀ *ᵥ lam) lam := by
  rw [noisyBlockMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
    Matrix.transpose_one, Matrix.one_mulVec]

/-- Identification of `noisyDualEntropy` with `dualEntropy` on the block matrix
`noisyBlockMatrix A`. -/
theorem noisyDualEntropy_eq_dualEntropy {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y lam : Fin M → ℝ) :
    noisyDualEntropy a b c d A y lam =
      dualEntropy (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) y lam := by
  rw [noisyDualEntropy_def, dualEntropy_def, noisyBlockMatrix_transpose_mulVec,
    mgf_def, mgf_def, mgf_def, Fintype.sum_sum_type]
  simp

/-- Signal block formula for `noisyPrimalMap`:
`noisyPrimalMap a b c d A λ (Sum.inl j) = mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ λ) j)`. -/
theorem noisyPrimalMap_inl {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) (j : Fin N) :
    noisyPrimalMap a b c d A lam (Sum.inl j) =
      mgfDeriv1D (a j) (b j) ((Aᵀ *ᵥ lam) j) := by
  rw [noisyPrimalMap_apply, primalMap_apply, noisyBlockMatrix_transpose_mulVec]
  rfl

/-- Noise block formula for `noisyPrimalMap`:
`noisyPrimalMap a b c d A λ (Sum.inr i) = mgfDeriv1D (c i) (d i) (λ i)`. -/
theorem noisyPrimalMap_inr {M N : ℕ} (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (lam : Fin M → ℝ) (i : Fin M) :
    noisyPrimalMap a b c d A lam (Sum.inr i) =
      mgfDeriv1D (c i) (d i) (lam i) := by
  rw [noisyPrimalMap_apply, primalMap_apply, noisyBlockMatrix_transpose_mulVec]
  rfl

/-- The transpose of `noisyBlockMatrix A = [A | 1]` has injective `mulVec` action for every
matrix `A`. -/
theorem injective_noisyBlockMatrix_transpose {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    Function.Injective ((noisyBlockMatrix A)ᵀ *ᵥ ·) := by
  intro lam₁ lam₂ hEq
  dsimp only at hEq
  rw [noisyBlockMatrix_transpose_mulVec, noisyBlockMatrix_transpose_mulVec] at hEq
  ext i
  exact congr_fun hEq (Sum.inr i)

/-- Primal-dual recovery for the additive-noise problem: if `∀ j, a j < b j`, `∀ i, c i < d i`,
and `λ*` maximizes `noisyDualEntropy a b c d A y` on `Set.univ`, then the signal-noise pair
`(ξ*, ε*)` extracted from `noisyPrimalMap a b c d A λ*` lies in the product open box, belongs to
`noisyBoxFeasible a b c d A y`, uniquely minimizes `boxEntropy a b p.1 + boxEntropy c d p.2` on
`noisyBoxFeasible a b c d A y`, and achieves strong duality. -/
theorem solve_noisyBoxInverse_of_isMaxOn {M N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ j, a j < b j) {c d : Fin M → ℝ} (hcd : ∀ i, c i < d i)
    {A : Matrix (Fin M) (Fin N) ℝ} {y lamStar : Fin M → ℝ}
    (hmax : IsMaxOn (noisyDualEntropy a b c d A y) Set.univ lamStar) :
    let ξStar : Fin N → ℝ := fun j ↦ noisyPrimalMap a b c d A lamStar (Sum.inl j)
    let εStar : Fin M → ℝ := fun i ↦ noisyPrimalMap a b c d A lamStar (Sum.inr i)
    (∀ j, ξStar j ∈ Set.Ioo (a j) (b j)) ∧
      (∀ i, εStar i ∈ Set.Ioo (c i) (d i)) ∧
      (ξStar, εStar) ∈ noisyBoxFeasible a b c d A y ∧
      IsMinOn (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ boxEntropy a b p.1 + boxEntropy c d p.2)
        (noisyBoxFeasible a b c d A y) (ξStar, εStar) ∧
      (∀ p ∈ noisyBoxFeasible a b c d A y,
        boxEntropy a b p.1 + boxEntropy c d p.2 =
          boxEntropy a b ξStar + boxEntropy c d εStar →
        p = (ξStar, εStar)) ∧
      boxEntropy a b ξStar + boxEntropy c d εStar =
        dotProduct lamStar y - (mgf a b (Aᵀ *ᵥ lamStar) + mgf c d lamStar) ∧
      boxEntropy a b ξStar + boxEntropy c d εStar = noisyDualEntropy a b c d A y lamStar := by
  intro ξStar εStar
  have habcd : ∀ k : Fin N ⊕ Fin M, Sum.elim a c k < Sum.elim b d k := by
    rintro (j | i)
    · exact hab j
    · exact hcd i
  have hmax' : IsMaxOn (dualEntropy (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) y)
      Set.univ lamStar := by
    rw [isMaxOn_iff]
    intro lam hlam
    rw [← noisyDualEntropy_eq_dualEntropy, ← noisyDualEntropy_eq_dualEntropy]
    exact hmax hlam
  obtain ⟨hint, hfeas, hmin, huniq, _, hstrong⟩ :=
    solve_boxInverse_of_isMaxOn_dualEntropy habcd hmax'
  set zStar := primalMap (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) lamStar
  have hz_eq : zStar = Sum.elim ξStar εStar := by
    ext (j | i) <;> rfl
  have hbox_sum : ∀ p : (Fin N → ℝ) × (Fin M → ℝ),
      boxEntropy (Sum.elim a c) (Sum.elim b d) (Sum.elim p.1 p.2) =
        boxEntropy a b p.1 + boxEntropy c d p.2 := by
    intro p
    rw [boxEntropy_def, boxEntropy_def, boxEntropy_def, Fintype.sum_sum_type]
    simp
  have hfeas_iff : ∀ p : (Fin N → ℝ) × (Fin M → ℝ),
      p ∈ noisyBoxFeasible a b c d A y ↔
        Sum.elim p.1 p.2 ∈ boxFeasible (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) y := by
    intro p
    rw [mem_noisyBoxFeasible_iff, mem_boxFeasible_iff, noisyBlockMatrix_def,
      Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    constructor
    · rintro ⟨hp1, hp2, heq⟩
      refine ⟨?_, heq⟩
      rintro (j | i)
      · exact hp1 j
      · exact hp2 i
    · rintro ⟨hp, heq⟩
      exact ⟨fun j ↦ hp (Sum.inl j), fun i ↦ hp (Sum.inr i), heq⟩
  have hint_ξ : ∀ j, ξStar j ∈ Set.Ioo (a j) (b j) := fun j ↦ hint (Sum.inl j)
  have hint_ε : ∀ i, εStar i ∈ Set.Ioo (c i) (d i) := fun i ↦ hint (Sum.inr i)
  have hfeas_pair : (ξStar, εStar) ∈ noisyBoxFeasible a b c d A y :=
    (hfeas_iff (ξStar, εStar)).mpr (hz_eq ▸ hfeas)
  have hstrong_pair :
      boxEntropy a b ξStar + boxEntropy c d εStar = noisyDualEntropy a b c d A y lamStar := by
    rw [← hbox_sum (ξStar, εStar), ← hz_eq, hstrong, noisyDualEntropy_eq_dualEntropy]
  have hmin_pair :
      IsMinOn (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ boxEntropy a b p.1 + boxEntropy c d p.2)
        (noisyBoxFeasible a b c d A y) (ξStar, εStar) := by
    rw [isMinOn_iff]
    intro p hp
    dsimp only
    rw [← hbox_sum p, ← hbox_sum (ξStar, εStar), ← hz_eq]
    exact hmin ((hfeas_iff p).mp hp)
  have huniq_pair : ∀ p ∈ noisyBoxFeasible a b c d A y,
      boxEntropy a b p.1 + boxEntropy c d p.2 =
        boxEntropy a b ξStar + boxEntropy c d εStar →
      p = (ξStar, εStar) := by
    intro p hp hEq
    rw [← hbox_sum p, ← hbox_sum (ξStar, εStar), ← hz_eq] at hEq
    have hsum_eq : Sum.elim p.1 p.2 = zStar := huniq (Sum.elim p.1 p.2) ((hfeas_iff p).mp hp) hEq
    rw [hz_eq] at hsum_eq
    ext j
    · exact congr_fun hsum_eq (Sum.inl j)
    · exact congr_fun hsum_eq (Sum.inr j)
  refine ⟨hint_ξ, hint_ε, hfeas_pair, hmin_pair, huniq_pair, ?_, hstrong_pair⟩
  rw [hstrong_pair, noisyDualEntropy_def]

/-- Unique existence of the dual maximizer in the additive-noise setting under Slater interiority:
if `∀ j, a j < b j`, `∀ i, c i < d i`, and there exists `(ξ₀, ε₀)` in the product open box
satisfying `A *ᵥ ξ₀ + ε₀ = y`, then `noisyDualEntropy a b c d A y` has a unique global maximizer
on `Set.univ`. -/
theorem existsUnique_isMaxOn_noisyDualEntropy_of_strictFeasible {M N : ℕ}
    {a b : Fin N → ℝ} (hab : ∀ j, a j < b j) {c d : Fin M → ℝ} (hcd : ∀ i, c i < d i)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ)
    (hfeas : ∃ p₀ : (Fin N → ℝ) × (Fin M → ℝ),
      (∀ j, p₀.1 j ∈ Set.Ioo (a j) (b j)) ∧
      (∀ i, p₀.2 i ∈ Set.Ioo (c i) (d i)) ∧
      A *ᵥ p₀.1 + p₀.2 = y) :
    ∃! lamStar, IsMaxOn (noisyDualEntropy a b c d A y) Set.univ lamStar := by
  have habcd : ∀ k : Fin N ⊕ Fin M, Sum.elim a c k < Sum.elim b d k := by
    rintro (j | i)
    · exact hab j
    · exact hcd i
  have hfeas' : ∃ z₀ : Fin N ⊕ Fin M → ℝ,
      (∀ k, z₀ k ∈ Set.Ioo (Sum.elim a c k) (Sum.elim b d k)) ∧
      noisyBlockMatrix A *ᵥ z₀ = y := by
    obtain ⟨p₀, hp1, hp2, heq⟩ := hfeas
    refine ⟨Sum.elim p₀.1 p₀.2, ?_, ?_⟩
    · rintro (j | i)
      · exact hp1 j
      · exact hp2 i
    · rw [noisyBlockMatrix_def, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, heq]
  obtain ⟨lamStar, hmaxStar⟩ := exists_isMaxOn_dualEntropy_of_strictFeasible habcd hfeas'
  refine ⟨lamStar, ?_, ?_⟩
  · dsimp only
    rw [isMaxOn_iff]
    intro lam hlam
    rw [noisyDualEntropy_eq_dualEntropy, noisyDualEntropy_eq_dualEntropy]
    exact hmaxStar hlam
  · intro lam hlam
    have hmax₁ : IsMaxOn (dualEntropy (Sum.elim a c) (Sum.elim b d) (noisyBlockMatrix A) y)
        Set.univ lam := by
      rw [isMaxOn_iff]
      intro u hu
      rw [← noisyDualEntropy_eq_dualEntropy, ← noisyDualEntropy_eq_dualEntropy]
      exact hlam hu
    exact eq_of_isMaxOn_dualEntropy_of_injective_transpose habcd
      (injective_noisyBlockMatrix_transpose A) hmax₁ hmaxStar

end Papers.arxiv_2307_03680

end

end
