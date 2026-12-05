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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2307_03680.BoxEntropy
public import Papers.arxiv_2307_03680.BregmanComparison
public import Papers.arxiv_2307_03680.InverseDuality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Sensitivity Analysis, Le Chatelier Principle, and Markov / Polyhedral Applications

This module formalizes Sections 4, 5, and 6 (sensitivity derivatives and the inverse-function
Jacobian of the dual multiplier, Bregman stability, the primal-dual and Lagrangian Le Chatelier
principles, the discrete Markov observable reconstruction problem, and reduction of polyhedral
constraints to box constraints) of Henryk Gzyl, *Ill-posed linear inverse problems with box
constraints: A new convex optimization approach* (`arXiv:2307.03680`), in Lean with standard
axioms.

## Main declarations

### Sensitivity derivatives, Jacobian, and Bregman stability
* `Papers.arxiv_2307_03680.weightEntry`, `Papers.arxiv_2307_03680.weightDiag`, and
  `Papers.arxiv_2307_03680.forwardMap`: the second derivative
  $C_j^2 = \bigl(\frac{b_j - a_j}{e^{(b_j - a_j)\tau_j / 2} + e^{-(b_j - a_j)\tau_j / 2}}\bigr)^2$
  of the 1D log-Laplace potential, the diagonal weight matrix $\mathbf{C}(\boldsymbol{\lambda})$,
  and the forward map
  $\boldsymbol{\lambda} \mapsto \mathbf{A} \boldsymbol{\eta}(\boldsymbol{\lambda})$.
* `Papers.arxiv_2307_03680.hasDerivAt_mgfDeriv1D`,
  `Papers.arxiv_2307_03680.hasFDerivAt_primalMap`,
  `Papers.arxiv_2307_03680.contDiff_primalMap`,
  `Papers.arxiv_2307_03680.hasFDerivAt_forwardMap`, and
  `Papers.arxiv_2307_03680.contDiff_forwardMap`: $C^\infty$ smoothness and Fréchet derivatives
  $D\boldsymbol{\eta}(\boldsymbol{\lambda}) =
  \mathbf{C}(\boldsymbol{\lambda})\mathbf{A}^\top$
  and $D(\mathbf{A}\boldsymbol{\eta})(\boldsymbol{\lambda}) =
  \mathbf{A}\mathbf{C}(\boldsymbol{\lambda})\mathbf{A}^\top$.
* `Papers.arxiv_2307_03680.posSemidef_mul_weightDiag_mul_transpose`,
  `Papers.arxiv_2307_03680.posDef_mul_weightDiag_mul_transpose_of_injective`, and
  `Papers.arxiv_2307_03680.isUnit_mul_weightDiag_mul_transpose_of_injective`: positive
  semidefiniteness, positive definiteness, and invertibility of
  $\mathbf{A}\mathbf{C}(\boldsymbol{\lambda})\mathbf{A}^\top$.
* `Papers.arxiv_2307_03680.sens_neg_sign_counterexample` and
  `Papers.arxiv_2307_03680.exists_hasFDerivAt_multiplier_of_isUnit`: local $C^\infty$ inverse
  dependence $\mathbf{y} \mapsto \boldsymbol{\lambda}(\mathbf{y})$ via the Inverse Function
  Theorem with Jacobian $+(\mathbf{A}\mathbf{C}\mathbf{A}^\top)^{-1}$, plus a counterexample
  refuting the printed negative sign.
* `Papers.arxiv_2307_03680.bregman_stability_of_isMaxOn`: quantitative quadratic lower bound
  and log-odds / multiplier-data upper bounds on $\delta_\Psi^2(\mathbf{x}_1, \mathbf{x}_2)$.

### Le Chatelier principle and Lagrangian saddle inequalities
* `Papers.arxiv_2307_03680.leChatelier_sign_counterexample`,
  `Papers.arxiv_2307_03680.leChatelier_symmetrized_bregman_eq`, and
  `Papers.arxiv_2307_03680.leChatelier_quadratic_lower_bound`: symmetrized Bregman identity
  $\langle \boldsymbol{\lambda}_1 - \boldsymbol{\lambda}_2, \mathbf{y}_1 - \mathbf{y}_2 \rangle =
  \delta_\Psi^2(\mathbf{x}_1, \mathbf{x}_2) + \delta_\Psi^2(\mathbf{x}_2, \mathbf{x}_1) \ge
  4 \sum_j \bigl(\frac{x_{1,j} - x_{2,j}}{b_j - a_j}\bigr)^2 \ge 0$ and sign counterexample.
* `Papers.arxiv_2307_03680.lagrangian` and
  `Papers.arxiv_2307_03680.lagrangian_saddle_inequalities`: Lagrangian
  $\mathcal{L}(\mathbf{x}, \boldsymbol{\mu}, \mathbf{y}) = \Psi(\mathbf{x}) +
  \langle \boldsymbol{\mu}, \mathbf{A}\mathbf{x} - \mathbf{y} \rangle$, saddle-point
  inequalities at $\boldsymbol{\mu}_i = -\boldsymbol{\lambda}_i$, and nonpositive monotonicity
  $\langle \boldsymbol{\mu}_1 - \boldsymbol{\mu}_2, \mathbf{y}_1 - \mathbf{y}_2 \rangle \le 0$.

### Markov transition matrix inverse problem and polyhedral box reduction
* `Papers.arxiv_2307_03680.IsRowStochastic`,
  `Papers.arxiv_2307_03680.markovPrimalSol`,
  `Papers.arxiv_2307_03680.markov_repsola_counterexample`, and
  `Papers.arxiv_2307_03680.solve_markovBoxInverse`: discrete Markov observable reconstruction on
  $[0, b]^N$ with logistic primal representation $f^*(j) = \frac{b}{1 + e^{-b(P^\top \lambda)_j}}$
  and a counterexample to the printed exponent/transpose sign.
* `Papers.arxiv_2307_03680.polyhedralBoxFeasible` and
  `Papers.arxiv_2307_03680.polyhedralBoxReduction`: reduction of polyhedral constraints
  $\mathbf{x} = \mathbf{V}\boldsymbol{\alpha}$, $\boldsymbol{\alpha} \in \prod_i [c_i, d_i]$
  to box constraints under $\mathbf{A}\mathbf{V}$.
* `Papers.arxiv_2307_03680.intended_domain_nonvacuity_witness`: explicit $2 \times 3$
  underdetermined row-stochastic Markov system demonstrating joint consistency of all hypotheses.

## Source correspondence

Formalizes Sections 4 (`\label{sens}`, `\eqref{interm1}`, `\eqref{interm2}`, `\eqref{jac}`,
and the Lagrangian Le Chatelier argument), 5 (`\eqref{prob2}`, `\eqref{repsola}`), and 6 of
`main.tex` (`arXiv:2307.03680`).

## Formalization Notes

Several typographical and sign slips in Sections 4–6 of `main.tex`
(`arXiv:2307.03680`) are corrected in the formal statements:
1. In Section 4 (`\eqref{interm1}`, `\eqref{interm2}`, and `\eqref{jac}`), the partial derivatives
   $\frac{\partial x_j}{\partial \lambda_m}$ and the Jacobian $\frac{\partial \boldsymbol{\lambda}}
   {\partial \mathbf{y}}$ are printed with a leading minus sign (and `\eqref{interm1}` also prints
   an extra summation over $m$ with index $A_{k,j}$). Because $M'_j(\tau_j)$ is strictly increasing
   when $a_j < b_j$ with positive derivative $C_j^2 > 0$, differentiating
   $\mathbf{A}\mathbf{x}(\boldsymbol{\lambda}) = \mathbf{y}$ yields
   $\frac{\partial x_j}{\partial \lambda_m} = C_j^2 A_{m,j}$,
   $\mathbf{A}\mathbf{C}\mathbf{A}^\top \frac{\partial \boldsymbol{\lambda}}{\partial \mathbf{y}}
   = \mathbf{I}$, and $\frac{\partial \boldsymbol{\lambda}}{\partial \mathbf{y}} =
   +(\mathbf{A}\mathbf{C}\mathbf{A}^\top)^{-1}$ (`sens_neg_sign_counterexample`,
   `exists_hasFDerivAt_multiplier_of_isUnit`).
2. In Section 4 (lines 390–407), the Le Chatelier inequality for the dual entropy maximizers
   $\boldsymbol{\lambda}_1^*, \boldsymbol{\lambda}_2^*$ is printed with
   $(\boldsymbol{\lambda}_1^* - \boldsymbol{\lambda}_2^*)^\top (\mathbf{y}_1 - \mathbf{y}_2) \le 0$.
   For the dual entropy maximizers of Section 3, one actually has
   $(\boldsymbol{\lambda}_1^* - \boldsymbol{\lambda}_2^*)^\top (\mathbf{y}_1 - \mathbf{y}_2) =
   \delta_\Psi^2(\mathbf{x}_1^*, \mathbf{x}_2^*) + \delta_\Psi^2(\mathbf{x}_2^*, \mathbf{x}_1^*)
   \ge 0$ (`leChatelier_sign_counterexample`, `leChatelier_symmetrized_bregman_eq`). For the
   Lagrangian $\mathcal{L}(\mathbf{x}, \boldsymbol{\mu}, \mathbf{y}) = \Psi(\mathbf{x}) +
   \boldsymbol{\mu}^\top (\mathbf{A}\mathbf{x} - \mathbf{y})$, stationarity
   $\nabla_{\mathbf{x}} \mathcal{L} = 0$ corresponds to $\boldsymbol{\mu}_i^* =
   -\boldsymbol{\lambda}_i^*$ and fixed-multiplier saddle inequalities
   $\mathcal{L}(\mathbf{x}_1^*, \boldsymbol{\mu}_1^*, \mathbf{y}_1) \le
   \mathcal{L}(\mathbf{x}_2^*, \boldsymbol{\mu}_1^*, \mathbf{y}_1)$ (rather than evaluating the
   right-hand side at $\boldsymbol{\mu}_2^*$), which yield
   $(\boldsymbol{\mu}_1^* - \boldsymbol{\mu}_2^*)^\top (\mathbf{y}_1 - \mathbf{y}_2) \le 0$
   (`lagrangian_saddle_inequalities`).
3. In Section 5 (`\eqref{repsola}`), the Markov observable formula prints
   $f^*(j) = \frac{b}{1 + e^{b(P\lambda)_j}}$ instead of
   $f^*(j) = \frac{b}{1 + e^{-b(P^\top \lambda)_j}}$ (`markov_repsola_counterexample`,
   `solve_markovBoxInverse`).
4. In Section 6, the polyhedral constraint set $\mathcal{K}$ is printed with a spurious `$= d$` in
   $\mathbf{x} = \sum_{i=1}^K a_i \mathbf{v}_i = d$; the intended parameterization is
   $\mathbf{x} = \mathbf{V}\boldsymbol{\alpha}$ with $\boldsymbol{\alpha} \in \prod_{i=1}^K
   [c_i, d_i]$ (`polyhedralBoxFeasible`, `polyhedralBoxReduction`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_03680

open Finset Matrix Set
open scoped Matrix Topology

/-! ### Sensitivity derivatives, Jacobian, and Bregman stability -/

/-- The second derivative `((b - a) / (exp ((b - a) * τ / 2) + exp (-((b - a) * τ / 2)))) ^ 2`
of the 1D log-Laplace moment generating function `mgf1D a b` at `τ`. -/
def weightEntry (a b τ : ℝ) : ℝ :=
  ((b - a) / (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2)))) ^ 2

/-- Definitional unfolding of `weightEntry`. -/
theorem weightEntry_def (a b τ : ℝ) :
    weightEntry a b τ =
      ((b - a) / (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2)))) ^ 2 :=
  rfl

/-- Evaluation of `weightEntry`. -/
@[simp, grind =]
theorem weightEntry_apply (a b τ : ℝ) :
    weightEntry a b τ =
      ((b - a) / (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2)))) ^ 2 :=
  rfl

/-- When `a < b`, `weightEntry a b τ` is strictly positive for every `τ : ℝ`. -/
theorem weightEntry_pos {a b : ℝ} (hab : a < b) (τ : ℝ) :
    0 < weightEntry a b τ := by
  rw [weightEntry_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2)) := by positivity
  positivity

/-- The diagonal sensitivity weight matrix `diag (j ↦ weightEntry (a j) (b j) ((Aᵀ *ᵥ lam) j))`. -/
def weightDiag {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ weightEntry (a j) (b j) ((Aᵀ *ᵥ lam) j)

/-- Definitional unfolding of `weightDiag`. -/
theorem weightDiag_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    weightDiag a b A lam =
      Matrix.diagonal fun j ↦ weightEntry (a j) (b j) ((Aᵀ *ᵥ lam) j) :=
  rfl

/-- Entrywise evaluation of `weightDiag`. -/
@[simp, grind =]
theorem weightDiag_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) (j k : ι) :
    weightDiag a b A lam j k =
      Matrix.diagonal (fun i ↦ weightEntry (a i) (b i) ((Aᵀ *ᵥ lam) i)) j k :=
  rfl

/-- The forward map `lam ↦ A *ᵥ primalMap a b A lam` mapping dual multipliers to data space. -/
def forwardMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) : κ → ℝ :=
  A *ᵥ primalMap a b A lam

/-- Definitional unfolding of `forwardMap`. -/
theorem forwardMap_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    forwardMap a b A lam = A *ᵥ primalMap a b A lam :=
  rfl

/-- Coordinate evaluation of `forwardMap`. -/
@[simp, grind =]
theorem forwardMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) (i : κ) :
    forwardMap a b A lam i = (A *ᵥ primalMap a b A lam) i :=
  rfl

/-- The 1D primal map `mgfDeriv1D a b` has derivative `weightEntry a b τ` at every `τ : ℝ`. -/
theorem hasDerivAt_mgfDeriv1D (a b τ : ℝ) :
    HasDerivAt (mgfDeriv1D a b) (weightEntry a b τ) τ := by
  have ha : HasDerivAt (fun t ↦ Real.exp (a * t)) (a * Real.exp (a * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul a).exp
  have hb : HasDerivAt (fun t ↦ Real.exp (b * t)) (b * Real.exp (b * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul b).exp
  have hnum : HasDerivAt (fun t ↦ a * Real.exp (a * t) + b * Real.exp (b * t))
      (a * (a * Real.exp (a * τ)) + b * (b * Real.exp (b * τ))) τ :=
    (ha.const_mul a).add (hb.const_mul b)
  have hden : HasDerivAt (fun t ↦ Real.exp (a * t) + Real.exp (b * t))
      (a * Real.exp (a * τ) + b * Real.exp (b * τ)) τ :=
    ha.add hb
  have hne1 : Real.exp (a * τ) + Real.exp (b * τ) ≠ 0 := by positivity
  have hdiv := hnum.div hden hne1
  change HasDerivAt (fun t ↦ (a * Real.exp (a * t) + b * Real.exp (b * t)) /
      (Real.exp (a * t) + Real.exp (b * t))) _ τ at hdiv
  have hfun : (fun t ↦ (a * Real.exp (a * t) + b * Real.exp (b * t)) /
      (Real.exp (a * t) + Real.exp (b * t))) = mgfDeriv1D a b := by
    ext t
    exact (mgfDeriv1D_def a b t).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  rw [weightEntry_def]
  have hne2 : Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2)) ≠ 0 := by positivity
  have hsq : (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2))) ^ 2 *
      Real.exp ((a + b) * τ) = (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2 := by
    have hexp1 : Real.exp ((b - a) * τ / 2) ^ 2 * Real.exp ((a + b) * τ) =
        Real.exp (b * τ) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have hexp2 : Real.exp (-((b - a) * τ / 2)) ^ 2 * Real.exp ((a + b) * τ) =
        Real.exp (a * τ) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have hexp3 : Real.exp ((b - a) * τ / 2) * Real.exp (-((b - a) * τ / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hexp4 : Real.exp ((a + b) * τ) = Real.exp (a * τ) * Real.exp (b * τ) := by
      rw [← Real.exp_add]
      ring_nf
    calc (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2))) ^ 2 *
          Real.exp ((a + b) * τ)
        = Real.exp ((b - a) * τ / 2) ^ 2 * Real.exp ((a + b) * τ) +
            2 * (Real.exp ((b - a) * τ / 2) * Real.exp (-((b - a) * τ / 2))) *
              Real.exp ((a + b) * τ) +
            Real.exp (-((b - a) * τ / 2)) ^ 2 * Real.exp ((a + b) * τ) := by ring
      _ = Real.exp (b * τ) ^ 2 + 2 * 1 * (Real.exp (a * τ) * Real.exp (b * τ)) +
            Real.exp (a * τ) ^ 2 := by rw [hexp1, hexp2, hexp3, hexp4]
      _ = (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2 := by ring
  have hexp4 : Real.exp ((a + b) * τ) = Real.exp (a * τ) * Real.exp (b * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne2),
    ← mul_left_inj' (Real.exp_ne_zero ((a + b) * τ))]
  calc ((a * (a * Real.exp (a * τ)) + b * (b * Real.exp (b * τ))) *
          (Real.exp (a * τ) + Real.exp (b * τ)) -
          (a * Real.exp (a * τ) + b * Real.exp (b * τ)) *
          (a * Real.exp (a * τ) + b * Real.exp (b * τ))) *
          (Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2))) ^ 2 *
          Real.exp ((a + b) * τ)
      = ((a * (a * Real.exp (a * τ)) + b * (b * Real.exp (b * τ))) *
          (Real.exp (a * τ) + Real.exp (b * τ)) -
          (a * Real.exp (a * τ) + b * Real.exp (b * τ)) *
          (a * Real.exp (a * τ) + b * Real.exp (b * τ))) *
          ((Real.exp ((b - a) * τ / 2) + Real.exp (-((b - a) * τ / 2))) ^ 2 *
          Real.exp ((a + b) * τ)) := by ring
    _ = ((a * (a * Real.exp (a * τ)) + b * (b * Real.exp (b * τ))) *
          (Real.exp (a * τ) + Real.exp (b * τ)) -
          (a * Real.exp (a * τ) + b * Real.exp (b * τ)) *
          (a * Real.exp (a * τ) + b * Real.exp (b * τ))) *
          (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2 := by rw [hsq]
    _ = (b - a) ^ 2 * (Real.exp (a * τ) * Real.exp (b * τ)) *
          (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2 := by ring
    _ = (b - a) ^ 2 * (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2 *
          Real.exp ((a + b) * τ) := by rw [← hexp4]; ring

/-- The derivative of `mgfDeriv1D a b` at `τ` equals `weightEntry a b τ`. -/
theorem deriv_mgfDeriv1D (a b τ : ℝ) :
    deriv (mgfDeriv1D a b) τ = weightEntry a b τ :=
  (hasDerivAt_mgfDeriv1D a b τ).deriv

/-- The primal map `primalMap a b A` has Fréchet derivative
`Matrix.toLin' (weightDiag a b A lam * Aᵀ)` at `lam`. -/
theorem hasFDerivAt_primalMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    HasFDerivAt (primalMap a b A)
      (Matrix.toLin' (weightDiag a b A lam * Aᵀ)).toContinuousLinearMap lam := by
  rw [hasFDerivAt_pi']
  intro j
  let rowCLM : (κ → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
      (Matrix.toLin' Aᵀ).toContinuousLinearMap
  have hrow : ∀ u : κ → ℝ, rowCLM u = (Aᵀ *ᵥ u) j := fun _ ↦ rfl
  have hfun : (fun u : κ → ℝ ↦ primalMap a b A u j) =
      fun u ↦ mgfDeriv1D (a j) (b j) (rowCLM u) := by
    ext u
    rw [primalMap_apply, hrow u]
  rw [hfun]
  have hd : HasFDerivAt (fun u ↦ mgfDeriv1D (a j) (b j) (rowCLM u))
      (weightEntry (a j) (b j) ((Aᵀ *ᵥ lam) j) • rowCLM) lam := by
    have h1 := hasDerivAt_mgfDeriv1D (a j) (b j) (rowCLM lam)
    rw [hrow lam] at h1
    exact h1.comp_hasFDerivAt lam rowCLM.hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, smul_apply, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec, weightDiag_def, Matrix.mulVec_diagonal]
  rfl

/-- The primal map `primalMap a b A` is smooth (`C^∞`). -/
theorem contDiff_primalMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) :
    ContDiff ℝ ⊤ (primalMap a b A) := by
  classical
  rw [contDiff_pi]
  intro j
  let rowCLM : (κ → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
      (Matrix.toLin' Aᵀ).toContinuousLinearMap
  have hfun : (fun u : κ → ℝ ↦ primalMap a b A u j) =
      fun u ↦ mgfDeriv1D (a j) (b j) (rowCLM u) := by
    ext u
    rw [primalMap_apply]
    rfl
  rw [hfun]
  exact (contDiff_mgfDeriv1D (a j) (b j)).comp rowCLM.contDiff

/-- The forward map `forwardMap a b A` has Fréchet derivative
`Matrix.toLin' (A * weightDiag a b A lam * Aᵀ)` at `lam`. -/
theorem hasFDerivAt_forwardMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    HasFDerivAt (forwardMap a b A)
      (Matrix.toLin' (A * weightDiag a b A lam * Aᵀ)).toContinuousLinearMap lam := by
  let LA : (ι → ℝ) →L[ℝ] (κ → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hcomp := LA.hasFDerivAt.comp lam (hasFDerivAt_primalMap a b A lam)
  have hfun : (LA ∘ primalMap a b A) = forwardMap a b A := by
    funext u
    rw [Function.comp_apply, forwardMap_def]
    exact Matrix.toLin'_apply A (primalMap a b A u)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, LA]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The forward map `forwardMap a b A` is smooth (`C^∞`). -/
theorem contDiff_forwardMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) :
    ContDiff ℝ ⊤ (forwardMap a b A) := by
  classical
  let LA : (ι → ℝ) →L[ℝ] (κ → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hfun : forwardMap a b A = LA ∘ primalMap a b A := by
    funext u
    rw [forwardMap_def, Function.comp_apply]
    exact (Matrix.toLin'_apply A (primalMap a b A u)).symm
  rw [hfun]
  exact LA.contDiff.comp (contDiff_primalMap a b A)

/-- For every `a, b : ι → ℝ`, `A : Matrix κ ι ℝ`, and `lam : κ → ℝ`, the sensitivity matrix
`A * weightDiag a b A lam * Aᵀ` is positive semidefinite. -/
theorem posSemidef_mul_weightDiag_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (a b : ι → ℝ) (A : Matrix κ ι ℝ) (lam : κ → ℝ) :
    Matrix.PosSemidef (A * weightDiag a b A lam * Aᵀ) := by
  have hD : (weightDiag a b A lam).PosSemidef := by
    rw [weightDiag_def]
    refine Matrix.PosSemidef.diagonal fun j ↦ ?_
    rw [Pi.zero_apply, weightEntry_def]
    positivity
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same A

/-- When `∀ j, a j < b j` and `Aᵀ *ᵥ ·` is injective, the sensitivity matrix
`A * weightDiag a b A lam * Aᵀ` is positive definite for every `lam : κ → ℝ`. -/
theorem posDef_mul_weightDiag_mul_transpose_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ}
    (hA : Function.Injective (Aᵀ *ᵥ ·)) (lam : κ → ℝ) :
    Matrix.PosDef (A * weightDiag a b A lam * Aᵀ) := by
  have hD : (weightDiag a b A lam).PosDef := by
    rw [weightDiag_def]
    exact Matrix.PosDef.diagonal fun j ↦ weightEntry_pos (hab j) ((Aᵀ *ᵥ lam) j)
  have hvec : Function.Injective A.vecMul := by
    intro u v huv
    dsimp only at huv
    apply hA
    change Aᵀ *ᵥ u = Aᵀ *ᵥ v
    rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hvec

/-- When `∀ j, a j < b j` and `Aᵀ *ᵥ ·` is injective, `A * weightDiag a b A lam * Aᵀ` is
invertible (`IsUnit`) for every `lam : κ → ℝ`. -/
theorem isUnit_mul_weightDiag_mul_transpose_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ}
    (hA : Function.Injective (Aᵀ *ᵥ ·)) (lam : κ → ℝ) :
    IsUnit (A * weightDiag a b A lam * Aᵀ) :=
  (posDef_mul_weightDiag_mul_transpose_of_injective hab hA lam).isUnit

/-- Counterexample refuting the negative sign in the printed Jacobian formula
`∂λ / ∂y = -(A C Aᵀ)⁻¹`: for `M = N = 1`, `A = 1`, `[a, b] = [0, 1]`, and `y₀ = 1 / 4`, the
exact multiplier map `lamMap y = fun _ ↦ log (y 0 / (1 - y 0))` has Jacobian entry `+16 / 3` at
`y₀`, whereas `-((A * weightDiag a b A lam₀ * Aᵀ)⁻¹ 0 0) = -16 / 3`. -/
theorem sens_neg_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let y₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let lamMap : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ Real.log (y 0 / (1 - y 0))
    let lam₀ : Fin 1 → ℝ := lamMap y₀
    forwardMap a b A lam₀ = y₀ ∧
      IsMaxOn (dualEntropy a b A y₀) Set.univ lam₀ ∧
      HasFDerivAt lamMap
        (Matrix.toLin' ((A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap y₀ ∧
      fderiv ℝ lamMap y₀ (fun _ ↦ 1) 0 = 16 / 3 ∧
      -((A * weightDiag a b A lam₀ * Aᵀ)⁻¹ 0 0) = -16 / 3 ∧
      fderiv ℝ lamMap y₀ ≠
        (Matrix.toLin' (-(A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap := by
  intro A a b y₀ lamMap lam₀
  have hlam₀ : lam₀ 0 = Real.log (1 / 3) := by
    dsimp [lam₀, lamMap, y₀]
    norm_num
  have hfwd : forwardMap a b A lam₀ = y₀ := by
    ext i
    fin_cases i
    rw [forwardMap_apply, Matrix.one_mulVec, primalMap_apply, mgfDeriv1D_def]
    have hT : (Aᵀ *ᵥ lam₀) 0 = Real.log (1 / 3) := by
      dsimp [A]
      rw [Matrix.transpose_one, Matrix.one_mulVec, hlam₀]
    dsimp [a, b, y₀]
    rw [hT]
    simp only [zero_mul, one_mul, Real.exp_zero, zero_add]
    rw [Real.exp_log (by norm_num)]
    norm_num
  have hmax : IsMaxOn (dualEntropy a b A y₀) Set.univ lam₀ := by
    rw [isMaxOn_dualEntropy_iff_forward_eq]
    simpa [forwardMap_def] using hfwd
  have hw0 : weightEntry 0 1 (lam₀ 0) = 3 / 16 := by
    rw [weightEntry_def]
    have hsq : (Real.exp ((1 - 0) * lam₀ 0 / 2) + Real.exp (-((1 - 0) * lam₀ 0 / 2))) ^ 2 =
        16 / 3 := by
      have hexp1 : Real.exp ((1 - 0) * lam₀ 0 / 2) ^ 2 = 1 / 3 := by
        rw [← Real.exp_nat_mul]
        have hmul : (2 : ℕ) * ((1 - 0) * lam₀ 0 / 2) = Real.log (1 / 3) := by
          rw [hlam₀]
          ring
        rw [hmul, Real.exp_log (by norm_num)]
      have hexp2 : Real.exp (-((1 - 0) * lam₀ 0 / 2)) ^ 2 = 3 := by
        rw [← Real.exp_nat_mul]
        have hmul : (2 : ℕ) * (-((1 - 0) * lam₀ 0 / 2)) = -Real.log (1 / 3) := by
          rw [hlam₀]
          ring
        rw [hmul, Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hexp3 : Real.exp ((1 - 0) * lam₀ 0 / 2) * Real.exp (-((1 - 0) * lam₀ 0 / 2)) = 1 := by
        rw [← Real.exp_add]
        simp
      calc (Real.exp ((1 - 0) * lam₀ 0 / 2) + Real.exp (-((1 - 0) * lam₀ 0 / 2))) ^ 2
          = Real.exp ((1 - 0) * lam₀ 0 / 2) ^ 2 +
              2 * (Real.exp ((1 - 0) * lam₀ 0 / 2) * Real.exp (-((1 - 0) * lam₀ 0 / 2))) +
              Real.exp (-((1 - 0) * lam₀ 0 / 2)) ^ 2 := by ring
        _ = 1 / 3 + 2 * 1 + 3 := by rw [hexp1, hexp2, hexp3]
        _ = 16 / 3 := by norm_num
    rw [div_pow, hsq]
    norm_num
  have hmat : A * weightDiag a b A lam₀ * Aᵀ = Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 16 : ℝ)) := by
    ext i j
    fin_cases i
    fin_cases j
    dsimp [A, a, b]
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, weightDiag_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.transpose_one, Matrix.one_mulVec]
    exact hw0
  have hinv : (A * weightDiag a b A lam₀ * Aᵀ)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (16 / 3 : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hmat, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hinv00 : (A * weightDiag a b A lam₀ * Aᵀ)⁻¹ 0 0 = 16 / 3 := by
    rw [hinv, Matrix.diagonal_apply_eq]
  have hfderiv : HasFDerivAt lamMap
      (Matrix.toLin' ((A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap y₀ := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hden_ne : (1 - y₀ 0 : ℝ) ≠ 0 := by
      dsimp [y₀]
      norm_num
    have hratio_ne : y₀ 0 / (1 - y₀ 0) ≠ 0 := by
      dsimp [y₀]
      norm_num
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t / (1 - t)))
        (((1 * (1 - y₀ 0) - y₀ 0 * (-1)) / (1 - y₀ 0) ^ 2) / (y₀ 0 / (1 - y₀ 0))) (y₀ 0) :=
      ((hasDerivAt_id (y₀ 0)).div ((hasDerivAt_id (y₀ 0)).const_sub 1) hden_ne).log hratio_ne
    have hcomp := hd1.comp_hasFDerivAt y₀ p0.hasFDerivAt
    have hfun : (fun y : Fin 1 → ℝ ↦ lamMap y 0) =
        (fun t : ℝ ↦ Real.log (t / (1 - t))) ∘ p0 := rfl
    rw [hfun]
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, smul_apply, smul_eq_mul, p0]
    have hmulVec : ((A * weightDiag a b A lam₀ * Aᵀ)⁻¹ *ᵥ v) ⟨0, by omega⟩ =
        (16 / 3) * v 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact congrArg (· * v 0) hinv00
    rw [hmulVec]
    dsimp [y₀]
    ring
  have hfval : fderiv ℝ lamMap y₀ (fun _ ↦ 1) 0 = 16 / 3 := by
    rw [hfderiv.fderiv, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv00, mul_one]
  have hneg : -((A * weightDiag a b A lam₀ * Aᵀ)⁻¹ 0 0) = -16 / 3 := by
    rw [hinv00]
    norm_num
  have hne : fderiv ℝ lamMap y₀ ≠
      (Matrix.toLin' (-(A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap := by
    intro hEq
    have h0 := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) ↦ L (fun _ ↦ 1) 0) hEq
    rw [hfval] at h0
    have hrhs : (Matrix.toLin' (-(A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap
        (fun _ ↦ 1) 0 = -16 / 3 := by
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.neg_apply, hinv00, mul_one]
      norm_num
    rw [hrhs] at h0
    norm_num at h0
  exact ⟨hfwd, hmax, hfderiv, hfval, hneg, hne⟩

/-- Smooth local dependence of the optimal dual multiplier `lamMap y` and primal solution
`primalMap a b A (lamMap y)` on data `y` near `y₀ = forwardMap a b A lam₀` when
`A * weightDiag a b A lam₀ * Aᵀ` is invertible, with Jacobian
`+(A * weightDiag a b A lam₀ * Aᵀ)⁻¹`. -/
theorem exists_hasFDerivAt_multiplier_of_isUnit {M N : ℕ}
    {a b : Fin N → ℝ} (A : Matrix (Fin M) (Fin N) ℝ) (lam₀ : Fin M → ℝ)
    (hunit : IsUnit (A * weightDiag a b A lam₀ * Aᵀ)) :
    let y₀ := forwardMap a b A lam₀
    ∃ U : Set (Fin M → ℝ), IsOpen U ∧ y₀ ∈ U ∧
      ∃ lamMap : (Fin M → ℝ) → (Fin M → ℝ),
        lamMap y₀ = lam₀ ∧
        (∀ y ∈ U, forwardMap a b A (lamMap y) = y ∧
          IsMaxOn (dualEntropy a b A y) Set.univ (lamMap y)) ∧
        ContDiffAt ℝ ⊤ lamMap y₀ ∧
        ContinuousAt lamMap y₀ ∧
        HasFDerivAt lamMap
          (Matrix.toLin' ((A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap y₀ ∧
        ContDiffAt ℝ ⊤ (fun y ↦ primalMap a b A (lamMap y)) y₀ ∧
        ContinuousAt (fun y ↦ primalMap a b A (lamMap y)) y₀ := by
  intro y₀
  let J : Matrix (Fin M) (Fin M) ℝ := A * weightDiag a b A lam₀ * Aᵀ
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hunit
  let e : (Fin M → ℝ) ≃L[ℝ] (Fin M → ℝ) :=
    { toFun := Matrix.toLin' J
      invFun := Matrix.toLin' J⁻¹
      left_inv := fun v ↦ by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.nonsing_inv_mul J hdet,
          Matrix.toLin'_one, LinearMap.id_apply]
      right_inv := fun v ↦ by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv J hdet,
          Matrix.toLin'_one, LinearMap.id_apply]
      map_add' := map_add _
      map_smul' := map_smul _
      continuous_toFun := (Matrix.toLin' J).continuous_of_finiteDimensional
      continuous_invFun := (Matrix.toLin' J⁻¹).continuous_of_finiteDimensional }
  have he_to : (e : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) =
      (Matrix.toLin' (A * weightDiag a b A lam₀ * Aᵀ)).toContinuousLinearMap := by
    ext v
    rfl
  have he_symm : (e.symm : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) =
      (Matrix.toLin' (A * weightDiag a b A lam₀ * Aᵀ)⁻¹).toContinuousLinearMap := by
    ext v
    rfl
  have hf : ContDiffAt ℝ ⊤ (forwardMap a b A) lam₀ :=
    (contDiff_forwardMap a b A).contDiffAt
  have hf' : HasFDerivAt (forwardMap a b A) (e : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) lam₀ := by
    rw [he_to]
    exact hasFDerivAt_forwardMap a b A lam₀
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hf.toOpenPartialHomeomorph (forwardMap a b A) hf' hn
  refine ⟨φ.target, φ.open_target, hf.image_mem_toOpenPartialHomeomorph_target hf' hn,
    hf.localInverse hf' hn, hf.localInverse_apply_image hf' hn, ?_, hf.to_localInverse hf' hn,
    (hf.hasStrictFDerivAt hf' hn).localInverse_continuousAt, ?_, ?_, ?_⟩
  · intro y hy
    have hfwd : forwardMap a b A (hf.localInverse hf' hn y) = y := φ.right_inv hy
    refine ⟨hfwd, ?_⟩
    rw [isMaxOn_dualEntropy_iff_forward_eq]
    simpa [forwardMap_def] using hfwd
  · rw [← he_symm]
    exact (hf.hasStrictFDerivAt hf' hn).to_localInverse.hasFDerivAt
  · exact (contDiff_primalMap a b A).contDiffAt.comp y₀ (hf.to_localInverse hf' hn)
  · exact (contDiff_primalMap a b A).continuous.continuousAt.comp
      (hf.hasStrictFDerivAt hf' hn).localInverse_continuousAt

/-- Smooth local dependence of the optimal dual multiplier `lamMap y` and primal solution
`primalMap a b A (lamMap y)` on data `y` near `y₀ = forwardMap a b A lam₀` when `∀ j, a j < b j`
and `Aᵀ *ᵥ ·` is injective. -/
theorem exists_hasFDerivAt_multiplier_of_injective {M N : ℕ}
    {a b : Fin N → ℝ} (hab : ∀ j, a j < b j) {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : Function.Injective (Aᵀ *ᵥ ·)) (lam₀ : Fin M → ℝ) :
    let y₀ := forwardMap a b A lam₀
    ∃ U : Set (Fin M → ℝ), IsOpen U ∧ y₀ ∈ U ∧
      ∃ lamMap : (Fin M → ℝ) → (Fin M → ℝ),
        lamMap y₀ = lam₀ ∧
        (∀ y ∈ U, forwardMap a b A (lamMap y) = y ∧
          IsMaxOn (dualEntropy a b A y) Set.univ (lamMap y)) ∧
        ContDiffAt ℝ ⊤ lamMap y₀ ∧
        ContinuousAt lamMap y₀ ∧
        HasFDerivAt lamMap
          (Matrix.toLin' ((A * weightDiag a b A lam₀ * Aᵀ)⁻¹)).toContinuousLinearMap y₀ ∧
        ContDiffAt ℝ ⊤ (fun y ↦ primalMap a b A (lamMap y)) y₀ ∧
        ContinuousAt (fun y ↦ primalMap a b A (lamMap y)) y₀ :=
  exists_hasFDerivAt_multiplier_of_isUnit A lam₀
    (isUnit_mul_weightDiag_mul_transpose_of_injective hab hA lam₀)

private lemma boxLogOdds_primalMap_eq {ι κ : Type*} [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (A : Matrix κ ι ℝ) (lam : κ → ℝ) (j : ι) :
    boxLogOdds (a j) (b j) (primalMap a b A lam j) = (b j - a j) * (Aᵀ *ᵥ lam) j := by
  rw [boxLogOdds_def, primalMap_apply, div_mgfDeriv1D_eq_exp (hab j), Real.log_exp]

private lemma sum_logOdds_primalMap_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) (A : Matrix κ ι ℝ) (lam₁ lam₂ : κ → ℝ) :
    (∑ j, ((primalMap a b A lam₁ j - primalMap a b A lam₂ j) / (b j - a j)) *
        (boxLogOdds (a j) (b j) (primalMap a b A lam₁ j) -
          boxLogOdds (a j) (b j) (primalMap a b A lam₂ j))) =
      dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (primalMap a b A lam₁ - primalMap a b A lam₂) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [boxLogOdds_primalMap_eq hab A lam₁ j, boxLogOdds_primalMap_eq hab A lam₂ j]
  have hba : b j - a j ≠ 0 := (sub_pos.mpr (hab j)).ne'
  simp only [Pi.sub_apply]
  field_simp [hba]

private lemma dotProduct_transpose_sub_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) {y₁ y₂ lam₁ lam₂ : κ → ℝ} {x₁ x₂ : ι → ℝ}
    (hx₁ : A *ᵥ x₁ = y₁) (hx₂ : A *ᵥ x₂ = y₂) :
    dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) = dotProduct (lam₁ - lam₂) (y₁ - y₂) := by
  rw [← Matrix.mulVec_sub, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_sub, hx₁, hx₂]

/-- Quantitative Bregman stability bounds relating the quadratic distance, box Bregman divergence,
and multiplier-data inner product between two primal-dual solutions. -/
theorem bregman_stability_of_isMaxOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y₁ y₂ lam₁ lam₂ : κ → ℝ}
    (h1 : IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁)
    (h2 : IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂) :
    let x₁ := primalMap a b A lam₁
    let x₂ := primalMap a b A lam₂
    2 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 ≤ boxBregman a b x₁ x₂ ∧
      boxBregman a b x₁ x₂ ≤
        ∑ j, ((x₁ j - x₂ j) / (b j - a j)) *
          (boxLogOdds (a j) (b j) (x₁ j) - boxLogOdds (a j) (b j) (x₂ j)) ∧
      boxBregman a b x₁ x₂ ≤ dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) ∧
      boxBregman a b x₁ x₂ ≤ dotProduct (lam₁ - lam₂) (y₁ - y₂) := by
  intro x₁ x₂
  have hx₁_int : ∀ j, x₁ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₁
  have hx₂_int : ∀ j, x₂ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₂
  have hx₁_box : ∀ j, x₁ j ∈ Set.Icc (a j) (b j) := primalMap_mem_box hab A lam₁
  have hlow : 2 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 ≤ boxBregman a b x₁ x₂ := by
    have h2 := two_mul_sum_sq_div_le_boxBregman hab hx₁_box hx₂_int
    have hsum_eq : (∑ j, ((x₂ j - x₁ j) / (b j - a j)) ^ 2) =
        ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hsum_eq] at h2
  have hupp_log : boxBregman a b x₁ x₂ ≤
      ∑ j, ((x₁ j - x₂ j) / (b j - a j)) *
        (boxLogOdds (a j) (b j) (x₁ j) - boxLogOdds (a j) (b j) (x₂ j)) := by
    have hle := boxBregman_le_sum_mul_sub_boxLogOdds hab hx₁_int hx₂_int
    have hsum_eq : (∑ j, ((x₂ j - x₁ j) / (b j - a j)) *
          (boxLogOdds (a j) (b j) (x₂ j) - boxLogOdds (a j) (b j) (x₁ j))) =
        ∑ j, ((x₁ j - x₂ j) / (b j - a j)) *
          (boxLogOdds (a j) (b j) (x₁ j) - boxLogOdds (a j) (b j) (x₂ j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hsum_eq] at hle
  have hupp_grad : boxBregman a b x₁ x₂ ≤ dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) := by
    rwa [sum_logOdds_primalMap_eq hab A lam₁ lam₂] at hupp_log
  have hfwd₁ : A *ᵥ x₁ = y₁ := (isMaxOn_dualEntropy_iff_forward_eq a b A y₁ lam₁).mp h1
  have hfwd₂ : A *ᵥ x₂ = y₂ := (isMaxOn_dualEntropy_iff_forward_eq a b A y₂ lam₂).mp h2
  have hupp_data : boxBregman a b x₁ x₂ ≤ dotProduct (lam₁ - lam₂) (y₁ - y₂) := by
    rwa [dotProduct_transpose_sub_eq A hfwd₁ hfwd₂] at hupp_grad
  exact ⟨hlow, hupp_log, hupp_grad, hupp_data⟩

/-! ### Le Chatelier principle and Lagrangian saddle inequalities -/

/-- Counterexample refuting `(lam₁ - lam₂) ⬝ᵥ (y₁ - y₂) ≤ 0` for dual entropy maximizers:
for `M = N = 1`, `A = 1`, `[a, b] = [0, 1]`, `y₁ = 1 / 4`, and `y₂ = 3 / 4`, the unique dual
maximizers `lam₁ = -log 3` and `lam₂ = log 3` satisfy
`(lam₁ - lam₂) ⬝ᵥ (y₁ - y₂) = log 3 > 0`. -/
theorem leChatelier_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let y₁ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let y₂ : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let lam₁ : Fin 1 → ℝ := fun _ ↦ -Real.log 3
    let lam₂ : Fin 1 → ℝ := fun _ ↦ Real.log 3
    IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁ ∧
      IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂ ∧
      dotProduct (lam₁ - lam₂) (y₁ - y₂) = Real.log 3 ∧
      0 < dotProduct (lam₁ - lam₂) (y₁ - y₂) ∧
      ¬ (dotProduct (lam₁ - lam₂) (y₁ - y₂) ≤ 0) := by
  intro A a b y₁ y₂ lam₁ lam₂
  have hmax₁ : IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁ := by
    rw [isMaxOn_dualEntropy_iff_forward_eq]
    ext i
    fin_cases i
    dsimp [A, a, b, y₁, lam₁]
    rw [Matrix.one_mulVec, primalMap_apply, mgfDeriv1D_def, Matrix.transpose_one,
      Matrix.one_mulVec]
    simp only [zero_mul, one_mul, Real.exp_zero, zero_add]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hmax₂ : IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂ := by
    rw [isMaxOn_dualEntropy_iff_forward_eq]
    ext i
    fin_cases i
    dsimp [A, a, b, y₂, lam₂]
    rw [Matrix.one_mulVec, primalMap_apply, mgfDeriv1D_def, Matrix.transpose_one,
      Matrix.one_mulVec]
    simp only [zero_mul, one_mul, Real.exp_zero, zero_add]
    rw [Real.exp_log (by norm_num)]
    norm_num
  have hdot : dotProduct (lam₁ - lam₂) (y₁ - y₂) = Real.log 3 := by
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply]
    dsimp [lam₁, lam₂, y₁, y₂]
    ring
  have hpos : 0 < dotProduct (lam₁ - lam₂) (y₁ - y₂) := by
    rw [hdot]
    exact Real.log_pos (by norm_num)
  exact ⟨hmax₁, hmax₂, hdot, hpos, not_le.mpr hpos⟩

/-- Symmetrized Bregman Le Chatelier identity: for two dual maximizers `lam₁` and `lam₂`
corresponding to observations `y₁` and `y₂`,
`(lam₁ - lam₂) ⬝ᵥ (y₁ - y₂) = (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) ⬝ᵥ (x₁ - x₂) =
boxBregman a b x₁ x₂ + boxBregman a b x₂ x₁`. -/
theorem leChatelier_symmetrized_bregman_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y₁ y₂ lam₁ lam₂ : κ → ℝ}
    (h1 : IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁)
    (h2 : IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂) :
    dotProduct (lam₁ - lam₂) (y₁ - y₂) =
        boxBregman a b (primalMap a b A lam₁) (primalMap a b A lam₂) +
          boxBregman a b (primalMap a b A lam₂) (primalMap a b A lam₁) ∧
      dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (primalMap a b A lam₁ - primalMap a b A lam₂) =
        boxBregman a b (primalMap a b A lam₁) (primalMap a b A lam₂) +
          boxBregman a b (primalMap a b A lam₂) (primalMap a b A lam₁) := by
  set x₁ := primalMap a b A lam₁
  set x₂ := primalMap a b A lam₂
  have hx₁ : ∀ j, x₁ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₁
  have hx₂ : ∀ j, x₂ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₂
  have hsymm := boxBregman_add_symm_eq hab hx₁ hx₂
  have hsum_eq : (∑ j, ((x₂ j - x₁ j) / (b j - a j)) *
        (boxLogOdds (a j) (b j) (x₂ j) - boxLogOdds (a j) (b j) (x₁ j))) =
      dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) := by
    rw [← sum_logOdds_primalMap_eq hab A lam₁ lam₂]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgrad_eq : dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) =
      boxBregman a b x₁ x₂ + boxBregman a b x₂ x₁ :=
    hsymm.trans hsum_eq |>.symm
  have hfwd₁ : A *ᵥ x₁ = y₁ := (isMaxOn_dualEntropy_iff_forward_eq a b A y₁ lam₁).mp h1
  have hfwd₂ : A *ᵥ x₂ = y₂ := (isMaxOn_dualEntropy_iff_forward_eq a b A y₂ lam₂).mp h2
  have hdata_eq : dotProduct (lam₁ - lam₂) (y₁ - y₂) =
      boxBregman a b x₁ x₂ + boxBregman a b x₂ x₁ := by
    rwa [dotProduct_transpose_sub_eq A hfwd₁ hfwd₂] at hgrad_eq
  exact ⟨hdata_eq, hgrad_eq⟩

/-- Quadratic Le Chatelier lower bound and monotonicity for dual entropy maximizers:
`4 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 ≤ (lam₁ - lam₂) ⬝ᵥ (y₁ - y₂)`, and both
`(lam₁ - lam₂) ⬝ᵥ (y₁ - y₂)` and `(Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) ⬝ᵥ (x₁ - x₂)` are nonnegative. -/
theorem leChatelier_quadratic_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y₁ y₂ lam₁ lam₂ : κ → ℝ}
    (h1 : IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁)
    (h2 : IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂) :
    4 * ∑ j, ((primalMap a b A lam₁ j - primalMap a b A lam₂ j) / (b j - a j)) ^ 2 ≤
        dotProduct (lam₁ - lam₂) (y₁ - y₂) ∧
      0 ≤ dotProduct (lam₁ - lam₂) (y₁ - y₂) ∧
      0 ≤ dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (primalMap a b A lam₁ - primalMap a b A lam₂) := by
  set x₁ := primalMap a b A lam₁
  set x₂ := primalMap a b A lam₂
  have hx₁_int : ∀ j, x₁ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₁
  have hx₂_int : ∀ j, x₂ j ∈ Set.Ioo (a j) (b j) := primalMap_mem_interior hab A lam₂
  have hx₁_box : ∀ j, x₁ j ∈ Set.Icc (a j) (b j) := primalMap_mem_box hab A lam₁
  have hx₂_box : ∀ j, x₂ j ∈ Set.Icc (a j) (b j) := primalMap_mem_box hab A lam₂
  have hlow₁ := two_mul_sum_sq_div_le_boxBregman hab hx₁_box hx₂_int
  have hlow₂ := two_mul_sum_sq_div_le_boxBregman hab hx₂_box hx₁_int
  have hsum_eq : (∑ j, ((x₂ j - x₁ j) / (b j - a j)) ^ 2) =
      ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq] at hlow₁
  obtain ⟨hdata_eq, hgrad_eq⟩ := leChatelier_symmetrized_bregman_eq hab h1 h2
  have hquad : 4 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 ≤
      dotProduct (lam₁ - lam₂) (y₁ - y₂) := by
    rw [hdata_eq]
    linarith
  have hnonneg_quad : 0 ≤ 4 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hnonneg_data : 0 ≤ dotProduct (lam₁ - lam₂) (y₁ - y₂) := hnonneg_quad.trans hquad
  have hnonneg_grad : 0 ≤ dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (x₁ - x₂) := by
    change 0 ≤ dotProduct (Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) (primalMap a b A lam₁ - primalMap a b A lam₂)
    rwa [hgrad_eq, ← hdata_eq]
  exact ⟨hquad, hnonneg_data, hnonneg_grad⟩

/-- The primal-dual Lagrangian `L(x, mu, y) = boxEntropy a b x + mu ⬝ᵥ (A *ᵥ x - y)`. -/
def lagrangian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (x : ι → ℝ) (mu y : κ → ℝ) : ℝ :=
  boxEntropy a b x + dotProduct mu (A *ᵥ x - y)

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (x : ι → ℝ) (mu y : κ → ℝ) :
    lagrangian a b A x mu y = boxEntropy a b x + dotProduct mu (A *ᵥ x - y) :=
  rfl

/-- Evaluation of `lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (A : Matrix κ ι ℝ) (x : ι → ℝ) (mu y : κ → ℝ) :
    lagrangian a b A x mu y = boxEntropy a b x + dotProduct mu (A *ᵥ x - y) :=
  rfl

private lemma lagrangian_le_of_isMaxOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y lam : κ → ℝ}
    (hmax : IsMaxOn (dualEntropy a b A y) Set.univ lam)
    {x : ι → ℝ} (hx : ∀ j, x j ∈ Set.Icc (a j) (b j)) :
    lagrangian a b A (primalMap a b A lam) (-lam) y ≤ lagrangian a b A x (-lam) y := by
  set xStar := primalMap a b A lam
  obtain ⟨_, _, _, _, _, hstrong⟩ := solve_boxInverse_of_isMaxOn_dualEntropy hab hmax
  have hfwd : A *ᵥ xStar = y := (isMaxOn_dualEntropy_iff_forward_eq a b A y lam).mp hmax
  have hlhs : lagrangian a b A xStar (-lam) y = dotProduct lam y - mgf a b (Aᵀ *ᵥ lam) := by
    rw [lagrangian_def, hfwd, sub_self, dotProduct_zero, add_zero, hstrong, dualEntropy_def]
  have hfy : dotProduct x (Aᵀ *ᵥ lam) - mgf a b (Aᵀ *ᵥ lam) ≤ boxEntropy a b x :=
    dotProduct_sub_mgf_le_boxEntropy hab hx (Aᵀ *ᵥ lam)
  have hmul : dotProduct lam (A *ᵥ x) = dotProduct x (Aᵀ *ᵥ lam) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]
  have hdot : dotProduct (-lam) (A *ᵥ x - y) = dotProduct lam y - dotProduct x (Aᵀ *ᵥ lam) := by
    rw [neg_dotProduct, dotProduct_sub, hmul]
    ring
  rw [hlhs, lagrangian_def, hdot]
  linarith

/-- Saddle-point inequalities and nonpositive Le Chatelier monotonicity for the Lagrangian
`L(x, mu, y) = boxEntropy a b x + mu ⬝ᵥ (A *ᵥ x - y)` at the negated dual maximizers
`mu₁ = -lam₁` and `mu₂ = -lam₂`. -/
theorem lagrangian_saddle_inequalities {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a b : ι → ℝ} (hab : ∀ j, a j < b j) {A : Matrix κ ι ℝ} {y₁ y₂ lam₁ lam₂ : κ → ℝ}
    (h1 : IsMaxOn (dualEntropy a b A y₁) Set.univ lam₁)
    (h2 : IsMaxOn (dualEntropy a b A y₂) Set.univ lam₂) :
    let x₁ := primalMap a b A lam₁
    let x₂ := primalMap a b A lam₂
    let mu₁ := -lam₁
    let mu₂ := -lam₂
    lagrangian a b A x₁ mu₁ y₁ ≤ lagrangian a b A x₂ mu₁ y₁ ∧
      lagrangian a b A x₂ mu₂ y₂ ≤ lagrangian a b A x₁ mu₂ y₂ ∧
      (∀ mu, lagrangian a b A x₁ mu y₁ ≤ lagrangian a b A x₁ mu₁ y₁) ∧
      dotProduct (mu₁ - mu₂) (y₁ - y₂) ≤ 0 ∧
      dotProduct (Aᵀ *ᵥ mu₁ - Aᵀ *ᵥ mu₂) (x₁ - x₂) ≤ 0 := by
  intro x₁ x₂ mu₁ mu₂
  have hsad₁ : lagrangian a b A x₁ mu₁ y₁ ≤ lagrangian a b A x₂ mu₁ y₁ :=
    lagrangian_le_of_isMaxOn hab h1 (primalMap_mem_box hab A lam₂)
  have hsad₂ : lagrangian a b A x₂ mu₂ y₂ ≤ lagrangian a b A x₁ mu₂ y₂ :=
    lagrangian_le_of_isMaxOn hab h2 (primalMap_mem_box hab A lam₁)
  have hfwd₁ : A *ᵥ x₁ = y₁ := (isMaxOn_dualEntropy_iff_forward_eq a b A y₁ lam₁).mp h1
  have hmu : ∀ mu, lagrangian a b A x₁ mu y₁ ≤ lagrangian a b A x₁ mu₁ y₁ := by
    intro mu
    rw [lagrangian_def, lagrangian_def, hfwd₁, sub_self, dotProduct_zero, dotProduct_zero]
  obtain ⟨_, hdata_nonneg, hgrad_nonneg⟩ := leChatelier_quadratic_lower_bound hab h1 h2
  have hmono_data : dotProduct (mu₁ - mu₂) (y₁ - y₂) ≤ 0 := by
    have hsub : mu₁ - mu₂ = -(lam₁ - lam₂) := by
      dsimp [mu₁, mu₂]
      abel
    rw [hsub, neg_dotProduct]
    linarith
  have hmono_grad : dotProduct (Aᵀ *ᵥ mu₁ - Aᵀ *ᵥ mu₂) (x₁ - x₂) ≤ 0 := by
    have hsub : Aᵀ *ᵥ mu₁ - Aᵀ *ᵥ mu₂ = -(Aᵀ *ᵥ lam₁ - Aᵀ *ᵥ lam₂) := by
      dsimp [mu₁, mu₂]
      rw [Matrix.mulVec_neg, Matrix.mulVec_neg]
      abel
    rw [hsub, neg_dotProduct]
    linarith
  exact ⟨hsad₁, hsad₂, hmu, hmono_data, hmono_grad⟩

/-! ### Section 5: Markov transition matrix inverse problem -/

/-- A matrix `P : Matrix (Fin M) (Fin N) ℝ` is row-stochastic if all entries are nonnegative
and each row sums to `1`. -/
def IsRowStochastic {M N : ℕ} (P : Matrix (Fin M) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1)

/-- Definitional unfolding of `IsRowStochastic`. -/
theorem isRowStochastic_def {M N : ℕ} (P : Matrix (Fin M) (Fin N) ℝ) :
    IsRowStochastic P ↔ (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) :=
  Iff.rfl

/-- Logistic primal solution formula
`markovPrimalSol b P lam j = b / (1 + exp (-(b * (Pᵀ *ᵥ lam) j)))`
for the box-constrained Markov observable inverse problem on `[0, b]^N`. -/
def markovPrimalSol {M N : ℕ} (b : ℝ) (P : Matrix (Fin M) (Fin N) ℝ)
    (lam : Fin M → ℝ) (j : Fin N) : ℝ :=
  b / (1 + Real.exp (-(b * (Pᵀ *ᵥ lam) j)))

/-- Definitional unfolding of `markovPrimalSol`. -/
theorem markovPrimalSol_def {M N : ℕ} (b : ℝ) (P : Matrix (Fin M) (Fin N) ℝ)
    (lam : Fin M → ℝ) (j : Fin N) :
    markovPrimalSol b P lam j = b / (1 + Real.exp (-(b * (Pᵀ *ᵥ lam) j))) :=
  rfl

/-- Evaluation of `markovPrimalSol`. -/
@[simp, grind =]
theorem markovPrimalSol_apply {M N : ℕ} (b : ℝ) (P : Matrix (Fin M) (Fin N) ℝ)
    (lam : Fin M → ℝ) (j : Fin N) :
    markovPrimalSol b P lam j = b / (1 + Real.exp (-(b * (Pᵀ *ᵥ lam) j))) :=
  rfl

/-- Counterexample refuting the printed exponent sign in Section 5's Markov representation:
for `M = N = 1`, `P = 1`, `b = 1`, and `lam = fun _ ↦ 1`, the actual primal solution is
`exp 1 / (1 + exp 1)`, which differs from `b / (1 + exp (b * (Pᵀ *ᵥ lam) 0))`. -/
theorem markov_repsola_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    IsRowStochastic P ∧
      primalMap (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) P lam 0 = Real.exp 1 / (1 + Real.exp 1) ∧
      primalMap (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) P lam 0 ≠
        b / (1 + Real.exp (b * (Pᵀ *ᵥ lam) 0)) := by
  intro P b lam
  have hstoch : IsRowStochastic P := by
    rw [isRowStochastic_def]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      fin_cases j
      dsimp [P]
      norm_num
    · fin_cases i
      dsimp [P]
      simp
  have hval : primalMap (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) P lam 0 =
      Real.exp 1 / (1 + Real.exp 1) := by
    rw [primalMap_apply, mgfDeriv1D_def]
    have hT : (Pᵀ *ᵥ lam) 0 = 1 := by
      dsimp [P, lam]
      rw [Matrix.transpose_one, Matrix.one_mulVec]
    dsimp [b]
    rw [hT]
    simp only [zero_mul, one_mul, Real.exp_zero, zero_add]
  have hne : primalMap (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) P lam 0 ≠
      b / (1 + Real.exp (b * (Pᵀ *ᵥ lam) 0)) := by
    rw [hval]
    have hT : (Pᵀ *ᵥ lam) 0 = 1 := by
      dsimp [P, lam]
      rw [Matrix.transpose_one, Matrix.one_mulVec]
    dsimp [b]
    rw [hT, one_mul]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hden : 0 < 1 + Real.exp 1 := by positivity
    intro hEq
    have hnum : Real.exp 1 = 1 := (div_left_inj₀ hden.ne').mp hEq
    linarith
  exact ⟨hstoch, hval, hne⟩

/-- Primal-dual recovery for the discrete Markov observable inverse problem on `[0, b]^N`:
if `0 < b` and `lamStar` maximizes `dualEntropy (fun _ ↦ 0) (fun _ ↦ b) P g` on `Set.univ`,
then `fStar := markovPrimalSol b P lamStar` lies in `(0, b)^N`, satisfies `P *ᵥ fStar = g`,
and uniquely minimizes `boxEntropy (fun _ ↦ 0) (fun _ ↦ b)` on
`boxFeasible (fun _ ↦ 0) (fun _ ↦ b) P g`. -/
theorem solve_markovBoxInverse {M N : ℕ} {b : ℝ} (hb : 0 < b)
    {P : Matrix (Fin M) (Fin N) ℝ} {g lamStar : Fin M → ℝ}
    (hmax : IsMaxOn (dualEntropy (fun _ ↦ 0) (fun _ ↦ b) P g) Set.univ lamStar) :
    primalMap (fun _ ↦ 0) (fun _ ↦ b) P lamStar = markovPrimalSol b P lamStar ∧
      (∀ j, markovPrimalSol b P lamStar j ∈ Set.Ioo 0 b) ∧
      P *ᵥ markovPrimalSol b P lamStar = g ∧
      IsMinOn (boxEntropy (fun _ ↦ 0) (fun _ ↦ b))
        (boxFeasible (fun _ ↦ 0) (fun _ ↦ b) P g) (markovPrimalSol b P lamStar) ∧
      (∀ f ∈ boxFeasible (fun _ ↦ 0) (fun _ ↦ b) P g,
        boxEntropy (fun _ ↦ 0) (fun _ ↦ b) f =
          boxEntropy (fun _ ↦ 0) (fun _ ↦ b) (markovPrimalSol b P lamStar) →
        f = markovPrimalSol b P lamStar) := by
  have hrep : primalMap (fun _ ↦ 0) (fun _ ↦ b) P lamStar = markovPrimalSol b P lamStar := by
    ext j
    rw [primalMap_apply, mgfDeriv1D_def, markovPrimalSol_apply]
    set t := (Pᵀ *ᵥ lamStar) j
    have hexp : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hden1 : Real.exp (0 * t) + Real.exp (b * t) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (-(b * t)) ≠ 0 := by positivity
    simp only [zero_mul, Real.exp_zero, zero_add]
    field_simp [hden1, hden2]
    calc Real.exp (b * t) * (1 + Real.exp (-(b * t)))
        = Real.exp (b * t) + Real.exp (b * t) * Real.exp (-(b * t)) := by ring
      _ = Real.exp (b * t) + 1 := by rw [hexp]
      _ = 1 + Real.exp (b * t) := by ring
  obtain ⟨hint, hfeas, hmin, huniq, _, _⟩ :=
    solve_boxInverse_of_isMaxOn_dualEntropy (fun _ : Fin N ↦ hb) hmax
  rw [hrep] at hint hfeas hmin huniq
  exact ⟨hrep, hint, hfeas.2, hmin, huniq⟩

/-! ### Section 6: Polyhedral box reduction and non-vacuity witness -/

/-- Feasible set for the polyhedral-constrained linear inverse problem:
`{x | (∃ alpha, (∀ i, alpha i ∈ Set.Icc (c i) (d i)) ∧ V *ᵥ alpha = x) ∧ A *ᵥ x = y}`. -/
def polyhedralBoxFeasible {M N K : ℕ} (c d : Fin K → ℝ) (V : Matrix (Fin N) (Fin K) ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) : Set (Fin N → ℝ) :=
  {x | (∃ alpha : Fin K → ℝ, (∀ i, alpha i ∈ Set.Icc (c i) (d i)) ∧ V *ᵥ alpha = x) ∧
    A *ᵥ x = y}

/-- Definitional unfolding of `polyhedralBoxFeasible`. -/
theorem polyhedralBoxFeasible_def {M N K : ℕ} (c d : Fin K → ℝ) (V : Matrix (Fin N) (Fin K) ℝ)
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) :
    polyhedralBoxFeasible c d V A y =
      {x | (∃ alpha : Fin K → ℝ, (∀ i, alpha i ∈ Set.Icc (c i) (d i)) ∧ V *ᵥ alpha = x) ∧
        A *ᵥ x = y} :=
  rfl

/-- Membership characterization for `polyhedralBoxFeasible`. -/
@[simp, grind =]
theorem mem_polyhedralBoxFeasible_iff {M N K : ℕ} (c d : Fin K → ℝ)
    (V : Matrix (Fin N) (Fin K) ℝ) (A : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (x : Fin N → ℝ) :
    x ∈ polyhedralBoxFeasible c d V A y ↔
      (∃ alpha : Fin K → ℝ, (∀ i, alpha i ∈ Set.Icc (c i) (d i)) ∧ V *ᵥ alpha = x) ∧
        A *ᵥ x = y :=
  Iff.rfl

/-- Feasibility equivalence between `polyhedralBoxFeasible c d V A y` and
`boxFeasible c d (A * V) y`: `x` lies in `polyhedralBoxFeasible c d V A y` if and only if
`x = V *ᵥ alpha` for some `alpha ∈ boxFeasible c d (A * V) y`. -/
theorem mem_polyhedralBoxFeasible_iff_exists {M N K : ℕ} (c d : Fin K → ℝ)
    (V : Matrix (Fin N) (Fin K) ℝ) (A : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (x : Fin N → ℝ) :
    x ∈ polyhedralBoxFeasible c d V A y ↔
      ∃ alpha ∈ boxFeasible c d (A * V) y, V *ᵥ alpha = x := by
  rw [mem_polyhedralBoxFeasible_iff]
  constructor
  · rintro ⟨⟨alpha, hbox, rfl⟩, hAx⟩
    refine ⟨alpha, ⟨hbox, ?_⟩, rfl⟩
    rwa [← Matrix.mulVec_mulVec]
  · rintro ⟨alpha, ⟨hbox, hAV⟩, rfl⟩
    refine ⟨⟨alpha, hbox, rfl⟩, ?_⟩
    rwa [Matrix.mulVec_mulVec]

/-- Reduction of polyhedral constraints `x = V *ᵥ alpha` (`alpha ∈ ∏ i, [c i, d i]`) and
`A *ᵥ x = y` to box constraints `alpha ∈ boxFeasible c d (A * V) y`: any dual maximizer
`lamStar` of `dualEntropy c d (A * V) y` yields an optimal interior coordinate vector
`alphaStar = primalMap c d (A * V) lamStar` and a feasible polyhedral point
`xStar = V *ᵥ alphaStar`. -/
theorem polyhedralBoxReduction {M N K : ℕ} {c d : Fin K → ℝ} (hcd : ∀ i, c i < d i)
    {V : Matrix (Fin N) (Fin K) ℝ} {A : Matrix (Fin M) (Fin N) ℝ} {y lamStar : Fin M → ℝ}
    (hmax : IsMaxOn (dualEntropy c d (A * V) y) Set.univ lamStar) :
    let alphaStar := primalMap c d (A * V) lamStar
    let xStar := V *ᵥ alphaStar
    (∀ i, alphaStar i ∈ Set.Ioo (c i) (d i)) ∧
      alphaStar ∈ boxFeasible c d (A * V) y ∧
      xStar ∈ polyhedralBoxFeasible c d V A y ∧
      IsMinOn (boxEntropy c d) (boxFeasible c d (A * V) y) alphaStar ∧
      (∀ alpha ∈ boxFeasible c d (A * V) y,
        boxEntropy c d alpha = boxEntropy c d alphaStar → alpha = alphaStar) ∧
      boxEntropy c d alphaStar = dualEntropy c d (A * V) y lamStar := by
  intro alphaStar xStar
  obtain ⟨hint, hfeas, hmin, huniq, _, hstrong⟩ :=
    solve_boxInverse_of_isMaxOn_dualEntropy hcd hmax
  have hxStar : xStar ∈ polyhedralBoxFeasible c d V A y := by
    rw [mem_polyhedralBoxFeasible_iff]
    refine ⟨⟨alphaStar, hfeas.1, rfl⟩, ?_⟩
    dsimp [xStar]
    rw [Matrix.mulVec_mulVec, hfeas.2]
  exact ⟨hint, hfeas, hxStar, hmin, huniq, hstrong⟩

/-- Concrete non-degenerate `2 × 3` underdetermined row-stochastic Markov system witnessing joint
consistency of all hypotheses across Sections 3–5: `P` is row-stochastic with injective transpose
action, `g₁ ≠ g₂` are strictly feasible observations for `[0, 2]^3`, both dual problems have
unique maximizers `lam₁, lam₂`, the sensitivity matrices `P * weightDiag ... * Pᵀ` are positive
definite, and strict Le Chatelier monotonicity holds between `(lam₁, g₁)` and `(lam₂, g₂)`. -/
theorem intended_domain_nonvacuity_witness :
    let P : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 2 then 0 else 1 / 2)
        else (if j = 0 then 0 else 1 / 2)
    let a : Fin 3 → ℝ := fun _ ↦ 0
    let b : Fin 3 → ℝ := fun _ ↦ 2
    let g₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let g₂ : Fin 2 → ℝ := fun _ ↦ 1
    IsRowStochastic P ∧
      Function.Injective (Pᵀ *ᵥ ·) ∧
      g₁ ≠ g₂ ∧
      (∃ f₁, (∀ j, f₁ j ∈ Set.Ioo (a j) (b j)) ∧ P *ᵥ f₁ = g₁) ∧
      (∃ f₂, (∀ j, f₂ j ∈ Set.Ioo (a j) (b j)) ∧ P *ᵥ f₂ = g₂) ∧
      (∃! lam₁, IsMaxOn (dualEntropy a b P g₁) Set.univ lam₁) ∧
      (∃! lam₂, IsMaxOn (dualEntropy a b P g₂) Set.univ lam₂) ∧
      (∀ lam₁ lam₂,
        IsMaxOn (dualEntropy a b P g₁) Set.univ lam₁ →
        IsMaxOn (dualEntropy a b P g₂) Set.univ lam₂ →
        Matrix.PosDef (P * weightDiag a b P lam₁ * Pᵀ) ∧
          Matrix.PosDef (P * weightDiag a b P lam₂ * Pᵀ) ∧
          0 < dotProduct (lam₁ - lam₂) (g₁ - g₂) ∧
          0 < dotProduct (Pᵀ *ᵥ lam₁ - Pᵀ *ᵥ lam₂)
            (primalMap a b P lam₁ - primalMap a b P lam₂) ∧
          dotProduct (-lam₁ - -lam₂) (g₁ - g₂) < 0) := by
  intro P a b g₁ g₂
  have hab : ∀ j, a j < b j := fun _ ↦ by
    dsimp [a, b]
    norm_num
  have hstoch : IsRowStochastic P := by
    rw [isRowStochastic_def]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P]
    · fin_cases i <;> simp [Fin.sum_univ_three, P] <;> norm_num
  have hinj : Function.Injective (Pᵀ *ᵥ ·) := by
    intro u v huv
    have h0 : u 0 = v 0 := by
      have h := congr_fun huv 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, P] at h
      norm_num at h
      exact h
    have h1 : u 1 = v 1 := by
      have h := congr_fun huv 2
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, P] at h
      norm_num at h
      exact h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hgne : g₁ ≠ g₂ := by
    intro hEq
    have h0 := congr_fun hEq 0
    dsimp [g₁, g₂] at h0
    norm_num at h0
  have hfeas₁ : ∃ f₁, (∀ j, f₁ j ∈ Set.Ioo (a j) (b j)) ∧ P *ᵥ f₁ = g₁ := by
    refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by dsimp [a, b]; norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, g₁] <;> norm_num
  have hfeas₂ : ∃ f₂, (∀ j, f₂ j ∈ Set.Ioo (a j) (b j)) ∧ P *ᵥ f₂ = g₂ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ by dsimp [a, b]; norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, g₂] <;> norm_num
  have huniq₁ : ∃! lam₁, IsMaxOn (dualEntropy a b P g₁) Set.univ lam₁ := by
    obtain ⟨lam₁, hmax₁⟩ := exists_isMaxOn_dualEntropy_of_strictFeasible hab hfeas₁
    exact ⟨lam₁, hmax₁, fun lam hmax ↦
      eq_of_isMaxOn_dualEntropy_of_injective_transpose hab hinj hmax hmax₁⟩
  have huniq₂ : ∃! lam₂, IsMaxOn (dualEntropy a b P g₂) Set.univ lam₂ := by
    obtain ⟨lam₂, hmax₂⟩ := exists_isMaxOn_dualEntropy_of_strictFeasible hab hfeas₂
    exact ⟨lam₂, hmax₂, fun lam hmax ↦
      eq_of_isMaxOn_dualEntropy_of_injective_transpose hab hinj hmax hmax₂⟩
  refine ⟨hstoch, hinj, hgne, hfeas₁, hfeas₂, huniq₁, huniq₂, fun lam₁ lam₂ h1 h2 ↦ ?_⟩
  have hpd₁ := posDef_mul_weightDiag_mul_transpose_of_injective hab hinj lam₁
  have hpd₂ := posDef_mul_weightDiag_mul_transpose_of_injective hab hinj lam₂
  set x₁ := primalMap a b P lam₁
  set x₂ := primalMap a b P lam₂
  have hfwd₁ : P *ᵥ x₁ = g₁ := (isMaxOn_dualEntropy_iff_forward_eq a b P g₁ lam₁).mp h1
  have hfwd₂ : P *ᵥ x₂ = g₂ := (isMaxOn_dualEntropy_iff_forward_eq a b P g₂ lam₂).mp h2
  have hxne : x₁ ≠ x₂ := by
    intro hEq
    apply hgne
    rw [← hfwd₁, ← hfwd₂, hEq]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxne
  have hj₀_pos : 0 < ((x₁ j₀ - x₂ j₀) / (b j₀ - a j₀)) ^ 2 := by
    have hsub_ne : x₁ j₀ - x₂ j₀ ≠ 0 := sub_ne_zero.mpr hj₀
    have hba_pos : 0 < b j₀ - a j₀ := sub_pos.mpr (hab j₀)
    positivity
  have hsum_pos : 0 < 4 * ∑ j, ((x₁ j - x₂ j) / (b j - a j)) ^ 2 := by
    have hle := Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ((x₁ j - x₂ j) / (b j - a j))) (Finset.mem_univ j₀)
    linarith
  obtain ⟨hquad, _, _⟩ := leChatelier_quadratic_lower_bound hab h1 h2
  have hdata_pos : 0 < dotProduct (lam₁ - lam₂) (g₁ - g₂) := hsum_pos.trans_le hquad
  have hgrad_pos : 0 < dotProduct (Pᵀ *ᵥ lam₁ - Pᵀ *ᵥ lam₂) (x₁ - x₂) := by
    rwa [dotProduct_transpose_sub_eq P hfwd₁ hfwd₂]
  have hneg_lt : dotProduct (-lam₁ - -lam₂) (g₁ - g₂) < 0 := by
    have hsub : -lam₁ - -lam₂ = -(lam₁ - lam₂) := by abel
    rw [hsub, neg_dotProduct]
    linarith
  exact ⟨hpd₁, hpd₂, hdata_pos, hgrad_pos, hneg_lt⟩

end Papers.arxiv_2307_03680

end

end
