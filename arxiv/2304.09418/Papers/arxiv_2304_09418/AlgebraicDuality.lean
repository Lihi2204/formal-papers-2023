module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Dimensional Algebraic Duality, Legendre Conjugation, and Discrete $L^2$ Projection

This module formalizes in Lean under standard Lean axioms the general finite-dimensional dual
variational framework, pointwise Legendre--Fenchel conjugate representation, constrained discrete
finite element $L^2$ projection, and spatial root-mean-square error measures for
`arXiv:2304.09418v1`:

1. **Finite-dimensional algebraic duality**: Pre-dual functional $\widehat{S}_H(x, z) =
   z \cdot A(x) + H(x)$ for $A : \mathbb{R}^n \to \mathbb{R}^N$, admissible DtP mapping $x_H$, dual
   objective $S_H(z) = \widehat{S}_H(x_H(z), z)$, chain rule $D S_H(z)(v) = v \cdot A(x_H(z))$,
   primal recovery and potential invariance, minimum-norm selection ($n = 2, N = 1$), spurious
   least-squares critical points, unconditional solvability of $M^{\mathsf{T}} M u =
   M^{\mathsf{T}} b$, quadratic dual concavity, $\mathrm{range}(M) =
   \mathrm{range}(M M^{\mathsf{T}})$, and solvability equivalence between $-M M^{\mathsf{T}} z = b$
   and $M x = b$.
2. **Pointwise Legendre--Fenchel conjugate identity**: Boundedness above and exact identity
   $\mathcal{L}_H(\mathcal{D}, U_H(P(\mathcal{D}), \mathcal{D})) = -M^*(P(\mathcal{D}),
   \mathcal{D})$ via `TauCeti.fenchelConjugate` for $\mathcal{L}_H(\mathcal{D}, U) =
   -P(\mathcal{D}) \cdot U + f(U, \mathcal{D}) + H(U)$ and $M = f + H$ under convexity and gradient
   matching.
3. **Constrained discrete $L^2$ projection and error metrics**: Equivalence between constrained
   discrete $L^2$ energy minimization, Galerkin variational identity, and unconstrained nodal
   mass-matrix equations with uniqueness under $\mu|_{\Omega}$-a.e.\ basis independence, plus
   pointwise and spatial $\mathrm{rms}$ percentage error measures and their monotonic reduction to
   $0$ as $\beta \to +\infty$.

## Main declarations

- `Papers.«arxiv-2304.09418».preDualObjective`, `Papers.«arxiv-2304.09418».IsAdmissibleDtPMap`,
  `Papers.«arxiv-2304.09418».dualObjective`,
  `Papers.«arxiv-2304.09418».isAdmissibleDtPMap_iff_partials`: finite-dimensional pre-dual
  functional, DtP stationarity predicate, coordinate partial equivalence, and dual objective.
- `Papers.«arxiv-2304.09418».hasFDerivAt_dualObjective`,
  `Papers.«arxiv-2304.09418».fderiv_dualObjective_apply`,
  `Papers.«arxiv-2304.09418».fderiv_dualObjective_single`,
  `Papers.«arxiv-2304.09418».dualObjective_critical_solves_primal`,
  `Papers.«arxiv-2304.09418».dualObjective_critical_eq_unique_primal`,
  `Papers.«arxiv-2304.09418».dualObjective_critical_potential_invariance`,
  `Papers.«arxiv-2304.09418».dualObjective_unique_critical_selects_primal`,
  `Papers.«arxiv-2304.09418».underdetermined_quad_selects_min_norm`: chain rule, primal recovery,
  potential invariance, and minimum-norm primal selection.
- `Papers.«arxiv-2304.09418».leastSquaresObjective`,
  `Papers.«arxiv-2304.09418».exists_leastSquares_critical_ne_zero`,
  `Papers.«arxiv-2304.09418».exists_normalEquations_solution`,
  `Papers.«arxiv-2304.09418».exists_inconsistent_normalEquations_solution`,
  `Papers.«arxiv-2304.09418».linearSystemMap`, `Papers.«arxiv-2304.09418».quadPotential`,
  `Papers.«arxiv-2304.09418».linearQuadDtP`,
  `Papers.«arxiv-2304.09418».dualObjective_linearQuad_eq`,
  `Papers.«arxiv-2304.09418».concaveOn_dualObjective_linearQuad`,
  `Papers.«arxiv-2304.09418».fderiv_dualObjective_linearQuad_eq_zero_iff`,
  `Papers.«arxiv-2304.09418».range_mulVecLin_eq_range_mul_transpose`,
  `Papers.«arxiv-2304.09418».exists_dual_linearQuad_iff_exists_primal`: LS comparison, normal
  equations, quadratic duality, and column-space solvability equivalence.
- `Papers.«arxiv-2304.09418».mixedLagrangian`, `Papers.«arxiv-2304.09418».combinedPotential`,
  `Papers.«arxiv-2304.09418».fenchelConjugate_eq_coe_of_convexOn`,
  `Papers.«arxiv-2304.09418».bddAbove_combinedPotential_conjugate`,
  `Papers.«arxiv-2304.09418».mixedLagrangian_eq_neg_fenchelConjugate`,
  `Papers.«arxiv-2304.09418».mixedLagrangian_eq_neg_toReal_fenchelConjugate`: pointwise
  Legendre--Fenchel conjugate representation of the dual Lagrangian density via
  `TauCeti.fenchelConjugate`.
- `Papers.«arxiv-2304.09418».feExpansion`, `Papers.«arxiv-2304.09418».feMassMatrix`,
  `Papers.«arxiv-2304.09418».feLoadVec`, `Papers.«arxiv-2304.09418».l2ProjEnergy`,
  `Papers.«arxiv-2304.09418».l2ProjEnergy_min_iff_variational`,
  `Papers.«arxiv-2304.09418».l2Proj_variational_iff_nodal`,
  `Papers.«arxiv-2304.09418».l2ProjEnergy_min_iff_nodal`,
  `Papers.«arxiv-2304.09418».l2Proj_unique_of_ae_linearIndependent`: constrained discrete $L^2$
  projection optimality, Galerkin variational system, and uniqueness.
- `Papers.«arxiv-2304.09418».pointwisePctError`, `Papers.«arxiv-2304.09418».spatialRms`,
  `Papers.«arxiv-2304.09418».localRmsPctError`, `Papers.«arxiv-2304.09418».globalRmsPctError`,
  `Papers.«arxiv-2304.09418».pointwisePctError_shift_strictAnti`,
  `Papers.«arxiv-2304.09418».localRmsPctError_shift_strictAnti`,
  `Papers.«arxiv-2304.09418».tendsto_localRmsPctError_shift_atTop`: error metrics, shift invariance
  of numerators, and artificial error reduction as $\beta \to +\infty$.

## Source correspondence

- `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`):
  - Appendix A.1 (`\label{app:rev_duality}`, `\label{sec:fin_dim}`, `\label{eq:alg_sys}`,
    `\label{eq:H_fin_dim}`, lines 1112--1162): finite-dimensional algebraic duality and LS
    comparison.
  - Appendix A.2 (lines 1190--1211): pointwise Legendre--Fenchel conjugate representation.
  - Section 5 preamble (`\label{result}`, `\label{eq:L2_project}`, lines 359--374 and 653--663):
    constrained discrete $L^2$ projection and pointwise/spatial $\mathrm{rms}$ error measures.

-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2304_09418

/-! ### Finite-Dimensional Algebraic Duality -/

/-- Continuous linear functional $v \mapsto v \cdot w$ on $\mathbb{R}^N$. -/
def dotProductCLM {N : ℕ} (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ α : Fin N, w α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def {N : ℕ} (w : Fin N → ℝ) :
    dotProductCLM w =
      ∑ α : Fin N, w α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α :=
  rfl

/-- Applying `dotProductCLM w` to $v$ computes the Euclidean dot product $v \cdot w$. -/
@[simp, grind =]
theorem dotProductCLM_apply {N : ℕ} (w v : Fin N → ℝ) :
    dotProductCLM w v = v ⬝ᵥ w := by
  simp [dotProductCLM, dotProduct, mul_comm]

/-- Evaluating `dotProductCLM w` on the $\beta$-th standard basis vector extracts $w_\beta$. -/
@[grind =]
theorem dotProductCLM_single {N : ℕ} (w : Fin N → ℝ) (β : Fin N) :
    dotProductCLM w (Pi.single (M := fun _ : Fin N ↦ ℝ) β 1) = w β := by
  simp [dotProductCLM_apply]

/-- The linear functional `dotProductCLM w` vanishes if and only if $w = 0$. -/
@[simp]
theorem dotProductCLM_eq_zero_iff {N : ℕ} {w : Fin N → ℝ} :
    dotProductCLM w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ funext fun β ↦ ?_, fun h ↦ by subst h; ext; simp⟩
  simpa using ContinuousLinearMap.ext_iff.mp h (Pi.single (M := fun _ : Fin N ↦ ℝ) β 1)

private theorem pi_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private theorem clm_eq_zero_iff_forall_single {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    L = 0 ↔ ∀ i : Fin n, L (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) = 0 := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ ?_⟩
  ext v; rw [pi_eq_sum_single v, map_sum]; simp [h]

private theorem hasFDerivAt_coord {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)} {x : Fin n → ℝ}
    (hA : DifferentiableAt ℝ A x) (α : Fin N) :
    HasFDerivAt (fun y ↦ A y α)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).comp (fderiv ℝ A x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).hasFDerivAt.comp x hA.hasFDerivAt

private theorem fderiv_coord_eq {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)} {x : Fin n → ℝ}
    (hA : DifferentiableAt ℝ A x) (α : Fin N) :
    fderiv ℝ (fun y ↦ A y α) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).comp (fderiv ℝ A x) :=
  (hasFDerivAt_coord hA α).fderiv

private theorem hasFDerivAt_const_dotProduct_comp {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {x : Fin n → ℝ} (z : Fin N → ℝ) (hA : DifferentiableAt ℝ A x) :
    HasFDerivAt (fun y ↦ z ⬝ᵥ A y) (∑ α : Fin N, z α • fderiv ℝ (fun y ↦ A y α) x) x := by
  change HasFDerivAt (fun y ↦ ∑ α : Fin N, z α * A y α) _ x
  exact HasFDerivAt.fun_sum fun α _ ↦ by
    simpa [← fderiv_coord_eq hA α] using (hasFDerivAt_coord hA α).const_mul (z α)

/-- Auxiliary pre-dual objective functional $\widehat{S}_H(x, z) = z \cdot A(x) + H(x)$ associated
with an algebraic system $A(x) = 0$ and scalar potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
def preDualObjective {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (z : Fin N → ℝ) : ℝ :=
  z ⬝ᵥ A x + H x

/-- Definitional unfolding of `preDualObjective`. -/
theorem preDualObjective_def {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (z : Fin N → ℝ) :
    preDualObjective A H x z = z ⬝ᵥ A x + H x := rfl

/-- Pointwise evaluation of `preDualObjective`. -/
@[simp, grind =]
theorem preDualObjective_apply {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (z : Fin N → ℝ) :
    preDualObjective A H x z = z ⬝ᵥ A x + H x := rfl

/-- A dual-to-primal (DtP) mapping $x_H : \mathbb{R}^N \to \mathbb{R}^n$ is admissible for $(A, H)$
if for every dual vector $z \in \mathbb{R}^N$, $x_H(z)$ is a critical point of
$x \mapsto \widehat{S}_H(x, z)$. -/
def IsAdmissibleDtPMap {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ z : Fin N → ℝ,
    HasFDerivAt (fun x ↦ preDualObjective A H x z) (0 : (Fin n → ℝ) →L[ℝ] ℝ) (xH z)

/-- Definitional unfolding of `IsAdmissibleDtPMap`. -/
theorem isAdmissibleDtPMap_def {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) :
    IsAdmissibleDtPMap A H xH =
      ∀ z : Fin N → ℝ,
        HasFDerivAt (fun x ↦ preDualObjective A H x z) (0 : (Fin n → ℝ) →L[ℝ] ℝ) (xH z) := rfl

/-- Unfolding equivalence for `IsAdmissibleDtPMap`. -/
@[simp, grind =]
theorem isAdmissibleDtPMap_iff {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) :
    IsAdmissibleDtPMap A H xH ↔
      ∀ z : Fin N → ℝ,
        HasFDerivAt (fun x ↦ preDualObjective A H x z) (0 : (Fin n → ℝ) →L[ℝ] ℝ) (xH z) :=
  Iff.rfl

/-- Under differentiability of $A$ and $H$ along $x_H$, admissibility of $x_H$ is equivalent to the
vanishing of all $n$ coordinate partial derivatives
$\sum_\alpha z_\alpha \partial_{x^i} A_\alpha(x_H(z)) + \partial_{x^i} H(x_H(z)) = 0$. -/
theorem isAdmissibleDtPMap_iff_partials {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)}
    (hA : ∀ z : Fin N → ℝ, DifferentiableAt ℝ A (xH z))
    (hH : ∀ z : Fin N → ℝ, DifferentiableAt ℝ H (xH z)) :
    IsAdmissibleDtPMap A H xH ↔
      ∀ (z : Fin N → ℝ) (i : Fin n),
        ∑ α : Fin N,
          z α * (fderiv ℝ (fun x ↦ A x α) (xH z)) (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) +
          (fderiv ℝ H (xH z)) (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) = 0 := by
  constructor
  · intro hadm z i
    have hpre : HasFDerivAt (fun x ↦ preDualObjective A H x z)
        ((∑ α : Fin N, z α • fderiv ℝ (fun x ↦ A x α) (xH z)) + fderiv ℝ H (xH z)) (xH z) :=
      (hasFDerivAt_const_dotProduct_comp z (hA z)).add (hH z).hasFDerivAt
    have hi := ContinuousLinearMap.ext_iff.mp (hpre.unique (hadm z))
      (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1)
    simpa [add_apply, sum_apply] using hi
  · intro hcoord z
    have hpre : HasFDerivAt (fun x ↦ preDualObjective A H x z)
        ((∑ α : Fin N, z α • fderiv ℝ (fun x ↦ A x α) (xH z)) + fderiv ℝ H (xH z)) (xH z) :=
      (hasFDerivAt_const_dotProduct_comp z (hA z)).add (hH z).hasFDerivAt
    have hzero : (∑ α : Fin N, z α • fderiv ℝ (fun x ↦ A x α) (xH z)) + fderiv ℝ H (xH z) = 0 := by
      rw [clm_eq_zero_iff_forall_single]
      intro i; simpa [add_apply, sum_apply] using hcoord z i
    rwa [hzero] at hpre

/-- Dual objective functional $S_H(z) = \widehat{S}_H(x_H(z), z) = z \cdot A(x_H(z)) + H(x_H(z))$
obtained by substituting the DtP mapping $x_H$ into $\widehat{S}_H$. -/
def dualObjective {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) (z : Fin N → ℝ) : ℝ :=
  preDualObjective A H (xH z) z

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) (z : Fin N → ℝ) :
    dualObjective A H xH z = preDualObjective A H (xH z) z := rfl

/-- Pointwise evaluation of `dualObjective`. -/
@[simp, grind =]
theorem dualObjective_apply {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ))
    (H : (Fin n → ℝ) → ℝ) (xH : (Fin N → ℝ) → (Fin n → ℝ)) (z : Fin N → ℝ) :
    dualObjective A H xH z = z ⬝ᵥ A (xH z) + H (xH z) := rfl

/-- Unreduced chain-rule Fréchet derivative of `dualObjective` before imposing DtP stationarity:
$D S_H(z) = (\cdot \cdot A(x_H(z))) + D_x \widehat{S}_H(x_H(z), z) \circ D x_H(z)$. -/
theorem hasFDerivAt_dualObjective_chain {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {z : Fin N → ℝ}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) :
    HasFDerivAt (dualObjective A H xH)
      (dotProductCLM (A (xH z)) +
        (fderiv ℝ (fun x ↦ preDualObjective A H x z) (xH z)).comp (fderiv ℝ xH z)) z := by
  have hsplit : dualObjective A H xH =
      fun w ↦ (∑ α : Fin N, (w α - z α) * A (xH w) α) + preDualObjective A H (xH w) z := by
    ext w; simp only [dualObjective_apply, preDualObjective_apply, dotProduct]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hdiff_sub : HasFDerivAt (fun w : Fin N → ℝ ↦ ∑ α : Fin N, (w α - z α) * A (xH w) α)
      (dotProductCLM (A (xH z))) z := by
    rw [dotProductCLM_def]
    refine HasFDerivAt.fun_sum fun α _ ↦ ?_
    have h1 : HasFDerivAt (fun w : Fin N → ℝ ↦ w α - z α)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α) z := by
      simpa using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).hasFDerivAt.sub_const (z α)
    have h2 : DifferentiableAt ℝ (fun w : Fin N → ℝ ↦ A (xH w) α) z :=
      ((hasFDerivAt_coord hA α).comp z hxH.hasFDerivAt).differentiableAt
    simpa [sub_self] using h1.fun_mul h2.hasFDerivAt
  have hpre_diff : DifferentiableAt ℝ (fun x ↦ preDualObjective A H x z) (xH z) :=
    ((hasFDerivAt_const_dotProduct_comp z hA).add hH.hasFDerivAt).differentiableAt
  rw [hsplit]
  exact hdiff_sub.add (hpre_diff.hasFDerivAt.comp z hxH.hasFDerivAt)

/-- Chain-rule Fréchet derivative of `dualObjective` under DtP admissibility: the derivative term
along $x_H$ vanishes identically, leaving $D S_H(z)(v) = v \cdot A(x_H(z))$. -/
theorem hasFDerivAt_dualObjective {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {z : Fin N → ℝ}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hadm : IsAdmissibleDtPMap A H xH) :
    HasFDerivAt (dualObjective A H xH) (dotProductCLM (A (xH z))) z := by
  have hchain := hasFDerivAt_dualObjective_chain hA hH hxH
  rwa [(hadm z).fderiv, ContinuousLinearMap.zero_comp, add_zero] at hchain

/-- Directional Fréchet derivative formula $(D S_H(z))(v) = v \cdot A(x_H(z))$ for an admissible
DtP mapping $x_H$. -/
theorem fderiv_dualObjective_apply {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {z : Fin N → ℝ}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hadm : IsAdmissibleDtPMap A H xH) (v : Fin N → ℝ) :
    (fderiv ℝ (dualObjective A H xH) z) v = v ⬝ᵥ A (xH z) := by
  rw [(hasFDerivAt_dualObjective hA hH hxH hadm).fderiv, dotProductCLM_apply]

/-- Coordinate partial derivative identity $\partial_{z^\beta} S_H(z) = A_\beta(x_H(z))$ for an
admissible DtP mapping $x_H$. -/
theorem fderiv_dualObjective_single {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {z : Fin N → ℝ}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hadm : IsAdmissibleDtPMap A H xH) (β : Fin N) :
    (fderiv ℝ (dualObjective A H xH) z) (Pi.single (M := fun _ : Fin N ↦ ℝ) β 1) =
      A (xH z) β := by
  rw [(hasFDerivAt_dualObjective hA hH hxH hadm).fderiv, dotProductCLM_single]

/-- Every critical point $z_0$ of the dual objective $S_H$ generates an exact primal solution
$x_H(z_0)$ of $A(x) = 0$. -/
theorem dualObjective_critical_solves_primal {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {z₀ : Fin N → ℝ}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hadm : IsAdmissibleDtPMap A H xH)
    (hcrit : fderiv ℝ (dualObjective A H xH) z₀ = 0) :
    A (xH z₀) = 0 := by
  ext β; rw [← fderiv_dualObjective_single hA hH hxH hadm β, hcrit]; rfl

/-- If $y$ is the unique primal solution of $A(x) = 0$, then for every admissible pair $(H, x_H)$
and every critical point $z_0$ of $S_H$, the DtP image $x_H(z_0)$ coincides with $y$. -/
theorem dualObjective_critical_eq_unique_primal {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ} {z₀ : Fin N → ℝ}
    (hy : A y = 0 ∧ ∀ x : Fin n → ℝ, A x = 0 → x = y)
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hadm : IsAdmissibleDtPMap A H xH)
    (hcrit : fderiv ℝ (dualObjective A H xH) z₀ = 0) :
    xH z₀ = y :=
  hy.2 (xH z₀) (dualObjective_critical_solves_primal hA hH hxH hadm hcrit)

/-- Potential invariance under primal uniqueness: when $A(x) = 0$ admits a unique solution, any two
admissible pairs $(H_1, x_{H_1})$ and $(H_2, x_{H_2})$ map their respective dual critical points
$z_1, z_2$ to the exact same primal state $x_{H_1}(z_1) = x_{H_2}(z_2)$. -/
theorem dualObjective_critical_potential_invariance {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H₁ H₂ : (Fin n → ℝ) → ℝ} {xH₁ xH₂ : (Fin N → ℝ) → (Fin n → ℝ)} {z₁ z₂ : Fin N → ℝ}
    (huniq : ∃! y : Fin n → ℝ, A y = 0)
    (hA₁ : DifferentiableAt ℝ A (xH₁ z₁)) (hH₁ : DifferentiableAt ℝ H₁ (xH₁ z₁))
    (hxH₁ : DifferentiableAt ℝ xH₁ z₁) (hadm₁ : IsAdmissibleDtPMap A H₁ xH₁)
    (hcrit₁ : fderiv ℝ (dualObjective A H₁ xH₁) z₁ = 0)
    (hA₂ : DifferentiableAt ℝ A (xH₂ z₂)) (hH₂ : DifferentiableAt ℝ H₂ (xH₂ z₂))
    (hxH₂ : DifferentiableAt ℝ xH₂ z₂) (hadm₂ : IsAdmissibleDtPMap A H₂ xH₂)
    (hcrit₂ : fderiv ℝ (dualObjective A H₂ xH₂) z₂ = 0) :
    xH₁ z₁ = xH₂ z₂ := by
  obtain ⟨y, hy₀, hy⟩ := huniq
  exact (dualObjective_critical_eq_unique_primal ⟨hy₀, hy⟩ hA₁ hH₁ hxH₁ hadm₁ hcrit₁).trans
    (dualObjective_critical_eq_unique_primal ⟨hy₀, hy⟩ hA₂ hH₂ hxH₂ hadm₂ hcrit₂).symm

/-- Primal selection criterion for possibly non-unique algebraic systems: if $S_H$ possesses a
unique critical point $z_0$, then $(H, x_H)$ singles out a uniquely determined primal solution
$x^* = x_H(z_0)$ of $A(x) = 0$ across all critical points of $S_H$. -/
theorem dualObjective_unique_critical_selects_primal {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {H : (Fin n → ℝ) → ℝ} {xH : (Fin N → ℝ) → (Fin n → ℝ)}
    (hA : Differentiable ℝ A) (hH : Differentiable ℝ H) (hxH : Differentiable ℝ xH)
    (hadm : IsAdmissibleDtPMap A H xH)
    (huniq : ∃! z₀ : Fin N → ℝ, fderiv ℝ (dualObjective A H xH) z₀ = 0) :
    ∃ x_sel : Fin n → ℝ, A x_sel = 0 ∧
      (∃! z₀ : Fin N → ℝ, fderiv ℝ (dualObjective A H xH) z₀ = 0 ∧ xH z₀ = x_sel) ∧
      ∀ z : Fin N → ℝ, fderiv ℝ (dualObjective A H xH) z = 0 → xH z = x_sel := by
  obtain ⟨z₀, hz₀, hzuniq⟩ := huniq
  exact ⟨xH z₀, dualObjective_critical_solves_primal (hA (xH z₀)) (hH (xH z₀)) (hxH z₀) hadm hz₀,
    ⟨z₀, ⟨hz₀, rfl⟩, fun z hz ↦ hzuniq z hz.1⟩, fun z hz ↦ by rw [hzuniq z hz]⟩

/-! ### Comparison with Least Squares and Linear Quadratic Duality -/

/-- Least-squares objective functional $L(x) = A(x) \cdot A(x) = \sum_\alpha A_\alpha(x)^2$ for an
algebraic system $A(x) = 0$. -/
def leastSquaresObjective {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) : ℝ :=
  A x ⬝ᵥ A x

/-- Definitional unfolding of `leastSquaresObjective`. -/
theorem leastSquaresObjective_def {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    leastSquaresObjective A x = A x ⬝ᵥ A x := rfl

/-- Pointwise evaluation of `leastSquaresObjective`. -/
@[simp, grind =]
theorem leastSquaresObjective_apply {n N : ℕ} (A : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    leastSquaresObjective A x = A x ⬝ᵥ A x := rfl

/-- Fréchet derivative of the least-squares objective $A(x) \cdot A(x)$ at a point $x$. -/
theorem hasFDerivAt_leastSquaresObjective {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {x : Fin n → ℝ} (hA : DifferentiableAt ℝ A x) :
    HasFDerivAt (leastSquaresObjective A)
      (∑ α : Fin N, (2 * A x α) • fderiv ℝ (fun y ↦ A y α) x) x := by
  change HasFDerivAt (fun y ↦ ∑ α : Fin N, A y α * A y α) _ x
  refine HasFDerivAt.fun_sum fun α _ ↦ ?_
  have hc : HasFDerivAt (fun y ↦ A y α) (fderiv ℝ (fun y ↦ A y α) x) x := by
    rw [fderiv_coord_eq hA α]; exact hasFDerivAt_coord hA α
  convert hc.fun_mul hc using 1
  ext v; simp; ring

/-- Directional Fréchet derivative $(D(A \cdot A)(x))(v) = 2 (A(x) \cdot D A(x)(v))$. -/
theorem fderiv_leastSquaresObjective_apply {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {x : Fin n → ℝ} (hA : DifferentiableAt ℝ A x) (v : Fin n → ℝ) :
    (fderiv ℝ (leastSquaresObjective A) x) v = 2 * (A x ⬝ᵥ (fderiv ℝ A x) v) := by
  rw [(hasFDerivAt_leastSquaresObjective hA).fderiv]
  simp only [sum_apply, smul_apply, fderiv_coord_eq hA,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Criticality of `leastSquaresObjective` is equivalent to the normal-type optimality equations
$\sum_\alpha A_\alpha(x) \partial_{x^i} A_\alpha(x) = 0$ for all $i$. -/
theorem fderiv_leastSquaresObjective_eq_zero_iff {n N : ℕ} {A : (Fin n → ℝ) → (Fin N → ℝ)}
    {x : Fin n → ℝ} (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (leastSquaresObjective A) x = 0 ↔
      ∀ i : Fin n, ∑ α : Fin N,
        A x α * (fderiv ℝ (fun y ↦ A y α) x) (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) = 0 := by
  rw [(hasFDerivAt_leastSquaresObjective hA).fderiv, clm_eq_zero_iff_forall_single]
  refine forall_congr' fun i ↦ ?_
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hfactor : (∑ α : Fin N,
      2 * A x α * (fderiv ℝ (fun y ↦ A y α) x) (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1)) =
      2 * ∑ α : Fin N,
        A x α * (fderiv ℝ (fun y ↦ A y α) x) (Pi.single (M := fun _ : Fin n ↦ ℝ) i 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hfactor]; simp

/-- Concrete smooth counterexample showing that least-squares criticality
$D(A \cdot A)(x_0) = 0$ does not imply $A(x_0) = 0$, even when the primal system $A(x) = 0$ is
solvable: for $A(x) = x_0^3 - 2 x_0^2 + 1$, $x = 1$ solves $A(x) = 0$, whereas $x_0 = 0$ satisfies
$D(A \cdot A)(0) = 0$ with $A(0) = 1 \neq 0$. -/
theorem exists_leastSquares_critical_ne_zero :
    ∃ (A : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (x₀ : Fin 1 → ℝ),
      Differentiable ℝ A ∧ (∃ x_sol : Fin 1 → ℝ, A x_sol = 0) ∧
        fderiv ℝ (leastSquaresObjective A) x₀ = 0 ∧ A x₀ ≠ 0 := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let A : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (p0 x) ^ 3 - 2 * (p0 x) ^ 2 + 1
  have hA_diff : Differentiable ℝ A := by
    rw [differentiable_pi]; intro _
    exact ((p0.differentiable.pow 3).sub ((p0.differentiable.pow 2).const_mul 2)).add_const 1
  refine ⟨A, 0, hA_diff, ⟨fun _ ↦ 1, by ext i; fin_cases i; simp [A, p0]; ring⟩, ?_, ?_⟩
  · have hA0 : DifferentiableAt ℝ A 0 := hA_diff 0
    have hp : HasFDerivAt p0 p0 0 := p0.hasFDerivAt
    have hp2 : HasFDerivAt (fun x ↦ (p0 x) ^ 2) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
      have hm := hp.fun_mul hp
      have hpow2 : (fun x ↦ p0 x * p0 x) = fun x ↦ (p0 x) ^ 2 := by ext x; ring
      rw [hpow2] at hm; simpa [p0] using hm
    have hp3 : HasFDerivAt (fun x ↦ (p0 x) ^ 3) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
      have hm := hp2.fun_mul hp
      have hpow3 : (fun x ↦ (p0 x) ^ 2 * p0 x) = fun x ↦ (p0 x) ^ 3 := by ext x; ring
      rw [hpow3] at hm; simpa [p0] using hm
    have hcoord0 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ A x 0) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [A] using (hp3.sub (hp2.const_mul 2)).add_const (1 : ℝ)
    rw [fderiv_leastSquaresObjective_eq_zero_iff hA0]
    intro i; fin_cases i; simp [hcoord0.fderiv]
  · intro hzero
    have h0 := congr_fun hzero 0
    norm_num [A, p0] at h0

/-- Affine map $x \mapsto M x - b$ encoding the linear algebraic system $M x = b$. -/
def linearSystemMap {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : Fin n → ℝ) : Fin N → ℝ :=
  M *ᵥ x - b

/-- Definitional unfolding of `linearSystemMap`. -/
theorem linearSystemMap_def {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : Fin n → ℝ) :
    linearSystemMap M b x = M *ᵥ x - b := rfl

/-- Pointwise evaluation of `linearSystemMap`. -/
@[simp, grind =]
theorem linearSystemMap_apply {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : Fin n → ℝ) :
    linearSystemMap M b x = M *ᵥ x - b := rfl

/-- Standard quadratic auxiliary potential $H(x) = \frac{1}{2} (x \cdot x)$. -/
def quadPotential {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ x)

/-- Definitional unfolding of `quadPotential`. -/
theorem quadPotential_def {n : ℕ} (x : Fin n → ℝ) :
    quadPotential x = (1 / 2 : ℝ) * (x ⬝ᵥ x) := rfl

/-- Pointwise evaluation of `quadPotential`. -/
@[simp, grind =]
theorem quadPotential_apply {n : ℕ} (x : Fin n → ℝ) :
    quadPotential x = (1 / 2 : ℝ) * (x ⬝ᵥ x) := rfl

private theorem hasFDerivAt_mulVec {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ M *ᵥ y) M.mulVecLin.toContinuousLinearMap x :=
  M.mulVecLin.toContinuousLinearMap.hasFDerivAt

private theorem hasFDerivAt_linearSystemMap {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (linearSystemMap M b) M.mulVecLin.toContinuousLinearMap x := by
  simpa [linearSystemMap_def] using (hasFDerivAt_mulVec M x).sub_const b

private theorem hasFDerivAt_quadPotential {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt quadPotential (dotProductCLM x) x := by
  have hls := hasFDerivAt_leastSquaresObjective
    (A := fun y : Fin n → ℝ ↦ y) (x := x) differentiableAt_id
  change HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * leastSquaresObjective (fun z ↦ z) y) _ x
  convert hls.const_mul (1 / 2 : ℝ) using 1
  ext v
  have hid : ∀ α : Fin n, fderiv ℝ (fun y : Fin n → ℝ ↦ y α) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α :=
    fun α ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).hasFDerivAt.fderiv
  simp only [dotProductCLM_apply, smul_apply, sum_apply, smul_eq_mul, hid,
    ContinuousLinearMap.proj_apply, dotProduct]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- For the linear system $M x = b$, criticality of the least-squares objective is equivalent to
the normal equations $M^{\mathsf{T}} M x = M^{\mathsf{T}} b$. -/
theorem fderiv_leastSquares_linearSystemMap_eq_zero_iff {n N : ℕ}
    (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (leastSquaresObjective (linearSystemMap M b)) x = 0 ↔
      (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ b := by
  have hdiff : DifferentiableAt ℝ (linearSystemMap M b) x :=
    (hasFDerivAt_linearSystemMap M b x).differentiableAt
  have hderiv : ∀ v : Fin n → ℝ,
      (fderiv ℝ (leastSquaresObjective (linearSystemMap M b)) x) v =
        2 * (v ⬝ᵥ ((Mᵀ * M) *ᵥ x - Mᵀ *ᵥ b)) := fun v ↦ by
    rw [fderiv_leastSquaresObjective_apply hdiff v, (hasFDerivAt_linearSystemMap M b x).fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, linearSystemMap_apply]
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  refine ⟨fun h0 ↦ sub_eq_zero.mp ?_, fun hnorm ↦ ?_⟩
  · rw [← dotProductCLM_eq_zero_iff]; ext v
    have hv := ContinuousLinearMap.ext_iff.mp h0 v
    simp only [zero_apply, hderiv v, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hv
    simpa using hv
  · ext v; rw [hderiv v, sub_eq_zero.mpr hnorm]; simp

/-- The least-squares normal equations $M^{\mathsf{T}} M u = M^{\mathsf{T}} b$ are unconditionally
solvable for every matrix $M \in \mathbb{R}^{N \times n}$ and every right-hand side
$b \in \mathbb{R}^N$, whether or not $M x = b$ is consistent. -/
theorem exists_normalEquations_solution {n N : ℕ}
    (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    ∃ u : Fin n → ℝ, (Mᵀ * M) *ᵥ u = Mᵀ *ᵥ b := by
  let toE : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range (toE.comp M.mulVecLin)
  let bE : EuclideanSpace ℝ (Fin N) := toE b
  rcases Submodule.starProjection_apply_mem K bE with ⟨u, hu⟩
  refine ⟨u, funext fun i ↦ ?_⟩
  let ei : Fin n → ℝ := Pi.single (M := fun _ : Fin n ↦ ℝ) i 1
  have horth : inner ℝ (bE - K.starProjection bE) (toE (M *ᵥ ei)) = 0 :=
    Submodule.starProjection_inner_eq_zero bE (toE (M *ᵥ ei)) ⟨ei, rfl⟩
  rw [← hu] at horth
  have hdot : (b - M *ᵥ u) ⬝ᵥ (M *ᵥ ei) = 0 := by
    have hinner : inner ℝ (toE (b - M *ᵥ u)) (toE (M *ᵥ ei)) = (M *ᵥ ei) ⬝ᵥ (b - M *ᵥ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [toE]
    rw [dotProduct_comm, ← hinner, map_sub]; exact horth
  have hcol : (Mᵀ *ᵥ (b - M *ᵥ u)) i = (b - M *ᵥ u) ⬝ᵥ (M *ᵥ ei) := by
    have hsingle : ei ⬝ᵥ (Mᵀ *ᵥ (b - M *ᵥ u)) = (Mᵀ *ᵥ (b - M *ᵥ u)) i := by simp [ei]
    rw [← hsingle, Matrix.dotProduct_transpose_mulVec]
  have hi : (Mᵀ *ᵥ (b - M *ᵥ u)) i = 0 := hcol.trans hdot
  rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at hi
  rw [← Matrix.mulVec_mulVec]; exact hi.symm

/-- Explicit inconsistent linear system ($n = 1, N = 2$) for which the least-squares normal
equations $M^{\mathsf{T}} M u = M^{\mathsf{T}} b$ admit a solution $u$ even though $M x = b$ has
no primal solution. -/
theorem exists_inconsistent_normalEquations_solution :
    ∃ (M : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      (Mᵀ * M) *ᵥ u = Mᵀ *ᵥ b ∧ ¬ ∃ x : Fin 1 → ℝ, M *ᵥ x = b := by
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun α _ ↦ if α = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun α ↦ if α = 0 then 0 else 1
  refine ⟨M, b, 0, by ext i; fin_cases i; simp [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun ⟨x, hx⟩ ↦ ?_⟩
  have h1 := congr_fun hx 1; simp [M, b, Matrix.mulVec, dotProduct] at h1

/-- Quadratic dual-to-primal mapping $x_H(z) = -M^{\mathsf{T}} z$ associated with the linear system
$M x = b$ and quadratic potential $H(x) = \frac{1}{2} (x \cdot x)$. -/
def linearQuadDtP {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (z : Fin N → ℝ) : Fin n → ℝ :=
  -(Mᵀ *ᵥ z)

/-- Definitional unfolding of `linearQuadDtP`. -/
theorem linearQuadDtP_def {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (z : Fin N → ℝ) :
    linearQuadDtP M z = -(Mᵀ *ᵥ z) := rfl

/-- Pointwise evaluation of `linearQuadDtP`. -/
@[simp, grind =]
theorem linearQuadDtP_apply {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (z : Fin N → ℝ) :
    linearQuadDtP M z = -(Mᵀ *ᵥ z) := rfl

/-- Admissibility of the DtP mapping $x_H(z) = -M^{\mathsf{T}} z$ for the linear system $M x = b$
and quadratic potential $H(x) = \frac{1}{2} (x \cdot x)$. -/
theorem isAdmissibleDtPMap_linearQuad {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    IsAdmissibleDtPMap (linearSystemMap M b) quadPotential (linearQuadDtP M) := by
  intro z
  have hlin : HasFDerivAt (fun x ↦ z ⬝ᵥ linearSystemMap M b x) (dotProductCLM (Mᵀ *ᵥ z))
      (linearQuadDtP M z) := by
    have heq : (fun x ↦ z ⬝ᵥ linearSystemMap M b x) =
        fun x ↦ dotProductCLM (Mᵀ *ᵥ z) x - z ⬝ᵥ b := by
      ext x; simp only [linearSystemMap_apply, dotProduct_sub, dotProductCLM_apply]
      rw [Matrix.dotProduct_transpose_mulVec]
    rw [heq]; simpa using (dotProductCLM (Mᵀ *ᵥ z)).hasFDerivAt.sub_const (z ⬝ᵥ b)
  have hsum := hlin.add (hasFDerivAt_quadPotential (linearQuadDtP M z))
  have hzero : dotProductCLM (Mᵀ *ᵥ z) + dotProductCLM (linearQuadDtP M z) = 0 := by ext v; simp
  rwa [hzero] at hsum

/-- Closed-form expression for the quadratic dual objective of $M x = b$:
$S_H(z) = -\frac{1}{2} z \cdot (M M^{\mathsf{T}} z) - z \cdot b$. -/
theorem dualObjective_linearQuad_eq {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) (b z : Fin N → ℝ) :
    dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M) z =
      -(1 / 2 : ℝ) * (z ⬝ᵥ ((M * Mᵀ) *ᵥ z)) - z ⬝ᵥ b := by
  have hgram : (Mᵀ *ᵥ z) ⬝ᵥ (Mᵀ *ᵥ z) = z ⬝ᵥ ((M * Mᵀ) *ᵥ z) := by
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  simp only [dualObjective_apply, linearSystemMap_apply, quadPotential_apply, linearQuadDtP_apply,
    Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_eq_add_neg, dotProduct_add,
    Matrix.mulVec_mulVec, hgram]
  ring

/-- Global concavity of the quadratic dual objective
$S_H(z) = -\frac{1}{2} z \cdot (M M^{\mathsf{T}} z) - z \cdot b$ on $\mathbb{R}^N$. -/
theorem concaveOn_dualObjective_linearQuad {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) :
    ConcaveOn ℝ Set.univ (dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a c ha hc hac ↦ ?_⟩
  simp only [dualObjective_linearQuad_eq]
  have hgram : ∀ w : Fin N → ℝ, w ⬝ᵥ ((M * Mᵀ) *ᵥ w) = (Mᵀ *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ w) := fun w ↦ by
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  rw [hgram z₁, hgram z₂, hgram (a • z₁ + c • z₂)]
  have hlin_b : (a • z₁ + c • z₂) ⬝ᵥ b = a * (z₁ ⬝ᵥ b) + c * (z₂ ⬝ᵥ b) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hquad_ineq : (Mᵀ *ᵥ (a • z₁ + c • z₂)) ⬝ᵥ (Mᵀ *ᵥ (a • z₁ + c • z₂)) ≤
      a * ((Mᵀ *ᵥ z₁) ⬝ᵥ (Mᵀ *ᵥ z₁)) + c * ((Mᵀ *ᵥ z₂) ⬝ᵥ (Mᵀ *ᵥ z₂)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc_eq : c = 1 - a := by linarith
    subst hc_eq
    nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg ((Mᵀ *ᵥ z₁) i - (Mᵀ *ᵥ z₂) i))]
  simp only [smul_eq_mul]; linarith

/-- Criticality of the quadratic dual objective $S_H$ at $z \in \mathbb{R}^N$ is equivalent to the
dual governing equation $-(M M^{\mathsf{T}}) z = b$. -/
theorem fderiv_dualObjective_linearQuad_eq_zero_iff {n N : ℕ}
    (M : Matrix (Fin N) (Fin n) ℝ) (b z : Fin N → ℝ) :
    fderiv ℝ (dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M)) z = 0 ↔
      -((M * Mᵀ) *ᵥ z) = b := by
  have hxH : DifferentiableAt ℝ (linearQuadDtP M) z :=
    (hasFDerivAt_mulVec Mᵀ z).fun_neg.differentiableAt
  rw [(hasFDerivAt_dualObjective (hasFDerivAt_linearSystemMap M b _).differentiableAt
    (hasFDerivAt_quadPotential _).differentiableAt hxH
    (isAdmissibleDtPMap_linearQuad M b)).fderiv, dotProductCLM_eq_zero_iff]
  simp only [linearSystemMap_apply, linearQuadDtP_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    sub_eq_zero]

/-- Exact column-space equality $\mathrm{range}(M) = \mathrm{range}(M M^{\mathsf{T}})$ for every
real matrix $M \in \mathbb{R}^{N \times n}$. -/
theorem range_mulVecLin_eq_range_mul_transpose {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    Set.range M.mulVecLin = Set.range (M * Mᵀ).mulVecLin := by
  ext b; simp only [Set.mem_range, Matrix.mulVecLin_apply]
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨Mᵀ *ᵥ z, by rw [Matrix.mulVec_mulVec, hz]⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := exists_normalEquations_solution Mᵀ x
  exact ⟨z, by simpa [Matrix.transpose_transpose] using hz⟩

/-- Every solution $z$ of the dual linear system $-(M M^{\mathsf{T}}) z = b$ yields a primal
solution $x = -M^{\mathsf{T}} z$ of $M x = b$. -/
theorem linearQuadDtP_solves_primal {n N : ℕ} {M : Matrix (Fin N) (Fin n) ℝ}
    {b z : Fin N → ℝ} (hz : -((M * Mᵀ) *ᵥ z) = b) :
    M *ᵥ linearQuadDtP M z = b := by
  simpa [linearQuadDtP_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec] using hz

/-- Exact solvability equivalence: the quadratic dual equation $-(M M^{\mathsf{T}}) z = b$ has a
solution $z \in \mathbb{R}^N$ if and only if the primal system $M x = b$ has a solution
$x \in \mathbb{R}^n$. -/
theorem exists_dual_linearQuad_iff_exists_primal {n N : ℕ}
    (M : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    (∃ z : Fin N → ℝ, -((M * Mᵀ) *ᵥ z) = b) ↔ ∃ x : Fin n → ℝ, M *ᵥ x = b := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨linearQuadDtP M z, linearQuadDtP_solves_primal hz⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  have hb : b ∈ Set.range M.mulVecLin := ⟨x, hx⟩
  rw [range_mulVecLin_eq_range_mul_transpose M] at hb
  rcases hb with ⟨w, hw⟩; rw [Matrix.mulVecLin_apply] at hw
  exact ⟨-w, by rw [Matrix.mulVec_neg, neg_neg, hw]⟩

/-- Concrete underdetermined linear system ($n = 2, N = 1$, $x_0 + x_1 = 2$) demonstrating the
primal selection principle: $A(x) = 0$ admits distinct primal solutions, whereas the quadratic dual
objective $S_H$ has a unique critical point $z_0$ whose DtP image $x_H(z_0) = (1, 1)$ is the unique
minimum-Euclidean-norm primal solution. -/
theorem underdetermined_quad_selects_min_norm :
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let A := linearSystemMap M b
    let xH := linearQuadDtP M
    (∃ x₁ x₂ : Fin 2 → ℝ, x₁ ≠ x₂ ∧ A x₁ = 0 ∧ A x₂ = 0) ∧
      (∃! z₀ : Fin 1 → ℝ, fderiv ℝ (dualObjective A quadPotential xH) z₀ = 0) ∧
      ∀ z₀ : Fin 1 → ℝ, fderiv ℝ (dualObjective A quadPotential xH) z₀ = 0 →
        A (xH z₀) = 0 ∧ ∀ x : Fin 2 → ℝ, A x = 0 →
          (xH z₀) ⬝ᵥ (xH z₀) ≤ x ⬝ᵥ x ∧ ((xH z₀) ⬝ᵥ (xH z₀) = x ⬝ᵥ x ↔ x = xH z₀) := by
  intro M b A xH
  refine ⟨⟨fun _ ↦ 1, fun i ↦ if i = 0 then 2 else 0,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    by ext α; fin_cases α; simp [A, M, b, Matrix.mulVec, dotProduct],
    by ext α; fin_cases α; simp [A, M, b, Matrix.mulVec, dotProduct]⟩, ?_, ?_⟩
  · refine ⟨fun _ ↦ -1, ?_, fun z hz ↦ ?_⟩
    · change fderiv ℝ (dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M))
        (fun _ ↦ -1) = 0
      rw [fderiv_dualObjective_linearQuad_eq_zero_iff]
      ext α; fin_cases α; simp [M, b, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    · change fderiv ℝ (dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M)) z = 0
        at hz
      rw [fderiv_dualObjective_linearQuad_eq_zero_iff] at hz
      have h0 := congr_fun hz 0
      simp [M, b, Matrix.mulVec, Matrix.mul_apply, dotProduct] at h0
      ext α; fin_cases α; change z 0 = -1; linarith
  · intro z₀ hz₀
    change fderiv ℝ (dualObjective (linearSystemMap M b) quadPotential (linearQuadDtP M)) z₀ = 0
      at hz₀
    rw [fderiv_dualObjective_linearQuad_eq_zero_iff] at hz₀
    have hz_val : z₀ 0 = -1 := by
      have h0 := congr_fun hz₀ 0
      simp [M, b, Matrix.mulVec, Matrix.mul_apply, dotProduct] at h0; linarith
    have hxH_val : xH z₀ = fun _ ↦ 1 := by
      ext i; fin_cases i <;> simp [xH, M, Matrix.mulVec, dotProduct, hz_val]
    refine ⟨sub_eq_zero.mpr (linearQuadDtP_solves_primal hz₀), fun x hx ↦ ?_⟩
    have hx_sum : x 0 + x 1 = 2 := by
      have h0 := congr_fun hx 0; simp [A, M, b, Matrix.mulVec, dotProduct] at h0; linarith
    rw [hxH_val]; simp only [dotProduct, Fin.sum_univ_two]
    have hsq : x 0 * x 0 + x 1 * x 1 - (1 * 1 + 1 * 1) = 2 * (x 0 - 1) ^ 2 := by
      have hx1 : x 1 = 2 - x 0 := by linarith
      rw [hx1]; ring
    refine ⟨by nlinarith [sq_nonneg (x 0 - 1)], ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    have hx0 : x 0 = 1 := by nlinarith
    ext i; fin_cases i
    · exact hx0
    · change x 1 = 1; linarith

/-! ### Pointwise Legendre--Fenchel Conjugate Representation -/

/-- Pointwise mixed Lagrangian density
$\mathcal{L}_H(\mathcal{D}, U) = -P(\mathcal{D}) \cdot U + f(U, \mathcal{D}) + H(U)$ of a
first-order PDE system coupled to dual jet variables $\mathcal{D} \in D$. -/
def mixedLagrangian {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ) (d : D) (U : Fin n → ℝ) : ℝ :=
  -(P d ⬝ᵥ U) + f U d + H U

/-- Definitional unfolding of `mixedLagrangian`. -/
theorem mixedLagrangian_def {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ) (d : D) (U : Fin n → ℝ) :
    mixedLagrangian P f H d U = -(P d ⬝ᵥ U) + f U d + H U := rfl

/-- Pointwise evaluation of `mixedLagrangian`. -/
@[simp, grind =]
theorem mixedLagrangian_apply {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ) (d : D) (U : Fin n → ℝ) :
    mixedLagrangian P f H d U = -(P d ⬝ᵥ U) + f U d + H U := rfl

/-- Combined primal potential $M(U, \mathcal{D}) = f(U, \mathcal{D}) + H(U)$ parametrizing the
nonlinear primal terms augmented by the auxiliary potential $H$. -/
def combinedPotential {n : ℕ} {D : Type*} (f : (Fin n → ℝ) → D → ℝ)
    (H : (Fin n → ℝ) → ℝ) (U : Fin n → ℝ) (d : D) : ℝ :=
  f U d + H U

/-- Definitional unfolding of `combinedPotential`. -/
theorem combinedPotential_def {n : ℕ} {D : Type*} (f : (Fin n → ℝ) → D → ℝ)
    (H : (Fin n → ℝ) → ℝ) (U : Fin n → ℝ) (d : D) :
    combinedPotential f H U d = f U d + H U := rfl

/-- Pointwise evaluation of `combinedPotential`. -/
@[simp, grind =]
theorem combinedPotential_apply {n : ℕ} {D : Type*} (f : (Fin n → ℝ) → D → ℝ)
    (H : (Fin n → ℝ) → ℝ) (U : Fin n → ℝ) (d : D) :
    combinedPotential f H U d = f U d + H U := rfl

/-- Decomposition $\mathcal{L}_H(\mathcal{D}, U) = -P(\mathcal{D}) \cdot U + M(U, \mathcal{D})$. -/
theorem mixedLagrangian_eq_combinedPotential {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ) (d : D) (U : Fin n → ℝ) :
    mixedLagrangian P f H d U = -(P d ⬝ᵥ U) + combinedPotential f H U d := by
  simp [mixedLagrangian_apply, combinedPotential_apply, add_assoc]

/-- Stationarity of $\mathcal{L}_H(\mathcal{D}, \cdot)$ at $U_0$ is equivalent to the gradient
matching condition $D_U M(U_0, \mathcal{D})(v) = P(\mathcal{D}) \cdot v$. -/
theorem hasFDerivAt_mixedLagrangian_zero_iff {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ) (d : D) (U₀ : Fin n → ℝ) :
    HasFDerivAt (mixedLagrangian P f H d) (0 : (Fin n → ℝ) →L[ℝ] ℝ) U₀ ↔
      HasFDerivAt (fun U ↦ combinedPotential f H U d) (dotProductCLM (P d)) U₀ := by
  have hlin : HasFDerivAt (fun U : Fin n → ℝ ↦ -(P d ⬝ᵥ U)) (-dotProductCLM (P d)) U₀ := by
    have heq : (fun U : Fin n → ℝ ↦ -(P d ⬝ᵥ U)) = fun U ↦ -(dotProductCLM (P d) U) := by
      ext U; simp [dotProduct_comm]
    rw [heq]; exact (dotProductCLM (P d)).hasFDerivAt.neg
  constructor
  · intro h0
    have hsub := h0.fun_sub hlin
    have hM : (fun U ↦ mixedLagrangian P f H d U - -(P d ⬝ᵥ U)) =
        fun U ↦ combinedPotential f H U d := by
      ext U; simp [mixedLagrangian_apply, combinedPotential_apply]; ring
    rwa [hM, sub_neg_eq_add, zero_add] at hsub
  · intro hM
    have hadd := hlin.fun_add hM
    have hL : (fun U ↦ -(P d ⬝ᵥ U) + combinedPotential f H U d) = mixedLagrangian P f H d := by
      ext U; exact (mixedLagrangian_eq_combinedPotential P f H d U).symm
    rwa [hL, neg_add_cancel] at hadd

/-- First-order supporting-hyperplane inequality $M(U_0) + f'(U - U_0) \le M(U)$ for any globally
convex function $M : \mathbb{R}^n \to \mathbb{R}$ differentiable at $U_0$. -/
theorem convexOn_add_fderiv_sub_le {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {U₀ : Fin n → ℝ}
    (hconv : ConvexOn ℝ Set.univ M) (hf' : HasFDerivAt M f' U₀) (U : Fin n → ℝ) :
    M U₀ + f' (U - U₀) ≤ M U := by
  let φ : ℝ → ℝ := fun t ↦ M (U₀ + t • (U - U₀))
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have hline : U₀ + (a * s + b * t) • (U - U₀) =
        a • (U₀ + s • (U - U₀)) + b • (U₀ + t • (U - U₀)) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc U₀ i + (a * s + b * t) * (U i - U₀ i)
        _ = (a + b) * U₀ i + (a * s + b * t) * (U i - U₀ i) := by rw [hab, one_mul]
        _ = a * (U₀ i + s * (U i - U₀ i)) + b * (U₀ i + t * (U i - U₀ i)) := by ring
    dsimp [φ]; rw [hline]; exact hconv.2 trivial trivial ha hb hab⟩
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ U₀ + t • (U - U₀)) (U - U₀) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t • (U - U₀)) (U - U₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (U - U₀)
    simpa using hid.const_add U₀
  have hslope := hφ_conv.le_slope_of_hasDerivAt (x := 0) (y := 1) trivial trivial zero_lt_one
    (HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf') hline_deriv)
  have hφ0 : φ 0 = M U₀ := by simp [φ]
  have hφ1 : φ 1 = M U := by simp [φ]
  rw [slope_def_field, hφ0, hφ1, sub_zero, div_one] at hslope; linarith

/-- If $M : \mathbb{R}^n \to \mathbb{R}$ is convex and its Fréchet derivative at $U_0$ represents
inner product with $p$, then $U \mapsto p \cdot U - M(U)$ is bounded above on $\mathbb{R}^n$ by its
value at $U_0$. -/
theorem bddAbove_dotProduct_sub_of_convexOn {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {p U₀ : Fin n → ℝ}
    (hconv : ConvexOn ℝ Set.univ M) (hf' : HasFDerivAt M f' U₀)
    (hgrad : ∀ v : Fin n → ℝ, f' v = p ⬝ᵥ v) :
    BddAbove ((fun U : Fin n → ℝ ↦ p ⬝ᵥ U - M U) '' Set.univ) := by
  refine ⟨p ⬝ᵥ U₀ - M U₀, ?_⟩
  rintro _ ⟨U, _, rfl⟩
  have hineq := convexOn_add_fderiv_sub_le hconv hf' U
  rw [hgrad (U - U₀), dotProduct_sub] at hineq; linarith

/-- Under convexity of $M$ and gradient matching $D M(U_0)(v) = p \cdot v$, the canonical
Legendre--Fenchel conjugate `TauCeti.fenchelConjugate` with respect to `dotProductBilin ℝ ℝ`
attains its finite supremum at $U_0$: $M^*(p) = p \cdot U_0 - M(U_0)$ in `EReal`. -/
theorem fenchelConjugate_eq_coe_of_convexOn {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {p U₀ : Fin n → ℝ}
    (hconv : ConvexOn ℝ Set.univ M) (hf' : HasFDerivAt M f' U₀)
    (hgrad : ∀ v : Fin n → ℝ, f' v = p ⬝ᵥ v) :
    TauCeti.fenchelConjugate
        (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (fun U ↦ (M U : EReal)) p =
      ((p ⬝ᵥ U₀ - M U₀ : ℝ) : EReal) := by
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le _ fun U ↦ ?_
    rw [dotProductBilin_apply_apply, dotProduct_comm U p, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hineq := convexOn_add_fderiv_sub_le hconv hf' U
    rw [hgrad (U - U₀), dotProduct_sub] at hineq; linarith
  · have hle := TauCeti.sub_le_fenchelConjugate
      (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (fun U ↦ (M U : EReal)) U₀ p
    rwa [dotProductBilin_apply_apply, dotProduct_comm U₀ p, ← EReal.coe_sub] at hle

/-- Boundedness above of the conjugate image $\{P(\mathcal{D}) \cdot U - M(U, \mathcal{D})\}$ when
$M(\cdot, \mathcal{D})$ is convex and $u_H(P(\mathcal{D}), \mathcal{D})$ satisfies the gradient
matching condition
$D_U M(u_H(P(\mathcal{D}), \mathcal{D}), \mathcal{D})(v) = P(\mathcal{D}) \cdot v$. -/
theorem bddAbove_combinedPotential_conjugate {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ)
    (uH : (Fin n → ℝ) → D → (Fin n → ℝ)) (d : D) {f' : (Fin n → ℝ) →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun U ↦ combinedPotential f H U d))
    (hf' : HasFDerivAt (fun U ↦ combinedPotential f H U d) f' (uH (P d) d))
    (hgrad : ∀ v : Fin n → ℝ, f' v = P d ⬝ᵥ v) :
    BddAbove ((fun U : Fin n → ℝ ↦ P d ⬝ᵥ U - combinedPotential f H U d) '' Set.univ) :=
  bddAbove_dotProduct_sub_of_convexOn hconv hf' hgrad

/-- Pointwise Legendre--Fenchel conjugate representation of the dual Lagrangian density in `EReal`
via `TauCeti.fenchelConjugate`: evaluating $\mathcal{L}_H(\mathcal{D}, U)$ at
$U = u_H(P(\mathcal{D}), \mathcal{D})$ yields $-M^*(P(\mathcal{D}), \mathcal{D})$. -/
theorem mixedLagrangian_eq_neg_fenchelConjugate {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ)
    (uH : (Fin n → ℝ) → D → (Fin n → ℝ)) (d : D) {f' : (Fin n → ℝ) →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun U ↦ combinedPotential f H U d))
    (hf' : HasFDerivAt (fun U ↦ combinedPotential f H U d) f' (uH (P d) d))
    (hgrad : ∀ v : Fin n → ℝ, f' v = P d ⬝ᵥ v) :
    (mixedLagrangian P f H d (uH (P d) d) : EReal) =
      -TauCeti.fenchelConjugate
        (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (fun U ↦ (combinedPotential f H U d : EReal)) (P d) := by
  rw [mixedLagrangian_eq_combinedPotential, fenchelConjugate_eq_coe_of_convexOn hconv hf' hgrad,
    ← EReal.coe_neg]
  exact congrArg (fun x : ℝ ↦ (x : EReal)) (by ring)

/-- Real-valued specialization of `mixedLagrangian_eq_neg_fenchelConjugate`, proving simultaneously
that `TauCeti.fenchelConjugate` is finite (`≠ ⊤` and `≠ ⊥`) and its negated `.toReal` equals
`mixedLagrangian`. -/
theorem mixedLagrangian_eq_neg_toReal_fenchelConjugate {n : ℕ} {D : Type*} (P : D → (Fin n → ℝ))
    (f : (Fin n → ℝ) → D → ℝ) (H : (Fin n → ℝ) → ℝ)
    (uH : (Fin n → ℝ) → D → (Fin n → ℝ)) (d : D) {f' : (Fin n → ℝ) →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun U ↦ combinedPotential f H U d))
    (hf' : HasFDerivAt (fun U ↦ combinedPotential f H U d) f' (uH (P d) d))
    (hgrad : ∀ v : Fin n → ℝ, f' v = P d ⬝ᵥ v) :
    let Mstar := TauCeti.fenchelConjugate
      (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (fun U ↦ (combinedPotential f H U d : EReal)) (P d)
    Mstar ≠ ⊤ ∧ Mstar ≠ ⊥ ∧ mixedLagrangian P f H d (uH (P d) d) = -Mstar.toReal := by
  dsimp only
  rw [fenchelConjugate_eq_coe_of_convexOn hconv hf' hgrad]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩
  rw [EReal.toReal_coe, mixedLagrangian_eq_combinedPotential]; ring

/-! ### Constrained Discrete $L^2$ Projection -/

/-- Finite element expansion $u_h(x) = \sum_{A=1}^m c_A N^A(x)$ associated with shape functions
$N^A$ and nodal coefficients $c$. -/
def feExpansion {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (coeff : Fin m → ℝ) (x : α) : ℝ :=
  ∑ A : Fin m, coeff A * N A x

/-- Definitional unfolding of `feExpansion`. -/
theorem feExpansion_def {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (coeff : Fin m → ℝ) (x : α) :
    feExpansion N coeff x = ∑ A : Fin m, coeff A * N A x := rfl

/-- Pointwise evaluation of `feExpansion`. -/
@[simp, grind =]
theorem feExpansion_apply {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (coeff : Fin m → ℝ) (x : α) :
    feExpansion N coeff x = ∑ A : Fin m, coeff A * N A x := rfl

/-- Linearity of `feExpansion` in the nodal coefficient vector under addition. -/
theorem feExpansion_add {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (c₁ c₂ : Fin m → ℝ) (x : α) :
    feExpansion N (c₁ + c₂) x = feExpansion N c₁ x + feExpansion N c₂ x := by
  simp only [feExpansion_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `feExpansion` in the nodal coefficient vector under subtraction. -/
theorem feExpansion_sub {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (c₁ c₂ : Fin m → ℝ) (x : α) :
    feExpansion N (c₁ - c₂) x = feExpansion N c₁ x - feExpansion N c₂ x := by
  simp only [feExpansion_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `feExpansion` in the nodal coefficient vector under scalar multiplication. -/
theorem feExpansion_smul {α : Type*} {m : ℕ} (N : Fin m → α → ℝ) (t : ℝ)
    (c : Fin m → ℝ) (x : α) :
    feExpansion N (t • c) x = t * feExpansion N c x := by
  simp only [feExpansion_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Finite element mass matrix $M_{AB} = \int_\Omega N^A(x) N^B(x) \, d\mu(x)$. -/
def feMassMatrix {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (Ω : Set α)
    {m : ℕ} (N : Fin m → α → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun A B ↦ ∫ x in Ω, N A x * N B x ∂μ

/-- Definitional unfolding of `feMassMatrix`. -/
theorem feMassMatrix_def {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Ω : Set α) {m : ℕ} (N : Fin m → α → ℝ) :
    feMassMatrix μ Ω N = Matrix.of fun A B ↦ ∫ x in Ω, N A x * N B x ∂μ := rfl

/-- Entrywise evaluation of `feMassMatrix`. -/
@[simp, grind =]
theorem feMassMatrix_apply {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Ω : Set α) {m : ℕ} (N : Fin m → α → ℝ) (A B : Fin m) :
    feMassMatrix μ Ω N A B = ∫ x in Ω, N A x * N B x ∂μ := rfl

/-- Symmetry of the finite element mass matrix: $M^{\mathsf{T}} = M$. -/
theorem feMassMatrix_transpose {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Ω : Set α) {m : ℕ} (N : Fin m → α → ℝ) :
    (feMassMatrix μ Ω N)ᵀ = feMassMatrix μ Ω N := by
  ext A B; simp [feMassMatrix_apply, mul_comm]

/-- Finite element $L^2$ load vector $F_A(u) = \int_\Omega N^A(x) u(x) \, d\mu(x)$. -/
def feLoadVec {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (Ω : Set α)
    {m : ℕ} (N : Fin m → α → ℝ) (u : α → ℝ) (A : Fin m) : ℝ :=
  ∫ x in Ω, N A x * u x ∂μ

/-- Definitional unfolding of `feLoadVec`. -/
theorem feLoadVec_def {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (Ω : Set α)
    {m : ℕ} (N : Fin m → α → ℝ) (u : α → ℝ) (A : Fin m) :
    feLoadVec μ Ω N u A = ∫ x in Ω, N A x * u x ∂μ := rfl

/-- Componentwise evaluation of `feLoadVec`. -/
@[simp, grind =]
theorem feLoadVec_apply {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (Ω : Set α)
    {m : ℕ} (N : Fin m → α → ℝ) (u : α → ℝ) (A : Fin m) :
    feLoadVec μ Ω N u A = ∫ x in Ω, N A x * u x ∂μ := rfl

/-- Continuum $L^2$ projection energy functional
$E(u, v) = \int_\Omega \frac{1}{2} (u(x) - v(x))^2 \, d\mu(x)$. -/
def l2ProjEnergy {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (Ω : Set α)
    (u v : α → ℝ) : ℝ :=
  ∫ x in Ω, (1 / 2 : ℝ) * (u x - v x) ^ 2 ∂μ

/-- Definitional unfolding of `l2ProjEnergy`. -/
theorem l2ProjEnergy_def {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Ω : Set α) (u v : α → ℝ) :
    l2ProjEnergy μ Ω u v = ∫ x in Ω, (1 / 2 : ℝ) * (u x - v x) ^ 2 ∂μ := rfl

/-- Evaluation of `l2ProjEnergy`. -/
@[simp, grind =]
theorem l2ProjEnergy_apply {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Ω : Set α) (u v : α → ℝ) :
    l2ProjEnergy μ Ω u v = ∫ x in Ω, (1 / 2 : ℝ) * (u x - v x) ^ 2 ∂μ := rfl

private theorem memLp_two_integrable_mul {α : Type*} [MeasurableSpace α]
    {ν : MeasureTheory.Measure α} {f g : α → ℝ}
    (hf : MeasureTheory.MemLp f 2 ν) (hg : MeasureTheory.MemLp g 2 ν) :
    MeasureTheory.Integrable (fun x ↦ f x * g x) ν := by
  have hpol : (fun x ↦ f x * g x) =
      fun x ↦ (1 / 2 : ℝ) * (((f + g) x) ^ 2 - f x ^ 2 - g x ^ 2) := by
    ext x; simp only [Pi.add_apply]; ring
  rw [hpol]
  exact (((hf.add hg).integrable_sq.sub hf.integrable_sq).sub hg.integrable_sq).const_mul (1 / 2)

private theorem memLp_feExpansion {α : Type*} [MeasurableSpace α]
    {ν : MeasureTheory.Measure α} {m : ℕ} {N : Fin m → α → ℝ}
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 ν) (c : Fin m → ℝ) :
    MeasureTheory.MemLp (feExpansion N c) 2 ν :=
  MeasureTheory.memLp_finsetSum Finset.univ fun A _ ↦ (hN A).const_mul (c A)

/-- Quadratic expansion of `l2ProjEnergy` along a finite element perturbation $u_h + \delta u$. -/
theorem l2ProjEnergy_feExpansion_add {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} {N : Fin m → α → ℝ} {u : α → ℝ}
    (hu : MeasureTheory.MemLp u 2 (μ.restrict Ω))
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 (μ.restrict Ω)) (uh δu : Fin m → ℝ) :
    l2ProjEnergy μ Ω u (feExpansion N (uh + δu)) =
      l2ProjEnergy μ Ω u (feExpansion N uh) +
        ((∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh B) -
          ∑ A : Fin m, δu A * feLoadVec μ Ω N u A) +
        ∫ x in Ω, (1 / 2 : ℝ) * (feExpansion N δu x) ^ 2 ∂μ := by
  let ν := μ.restrict Ω
  have huh : MeasureTheory.MemLp (feExpansion N uh) 2 ν := memLp_feExpansion hN uh
  have hδ : MeasureTheory.MemLp (feExpansion N δu) 2 ν := memLp_feExpansion hN δu
  have hint1 : MeasureTheory.Integrable
      (fun x ↦ (1 / 2 : ℝ) * (u x - feExpansion N uh x) ^ 2) ν :=
    (hu.sub huh).integrable_sq.const_mul (1 / 2)
  have hint2 : MeasureTheory.Integrable
      (fun x ↦ feExpansion N δu x * (feExpansion N uh x - u x)) ν :=
    memLp_two_integrable_mul hδ (huh.sub hu)
  have hint3 : MeasureTheory.Integrable (fun x ↦ (1 / 2 : ℝ) * (feExpansion N δu x) ^ 2) ν :=
    hδ.integrable_sq.const_mul (1 / 2)
  have hpt : (fun x ↦ (1 / 2 : ℝ) * (u x - feExpansion N (uh + δu) x) ^ 2) =
      fun x ↦ ((1 / 2 : ℝ) * (u x - feExpansion N uh x) ^ 2 +
        feExpansion N δu x * (feExpansion N uh x - u x)) +
        (1 / 2 : ℝ) * (feExpansion N δu x) ^ 2 := by ext x; rw [feExpansion_add]; ring
  rw [l2ProjEnergy_apply, l2ProjEnergy_apply, hpt,
    MeasureTheory.integral_add (hint1.fun_add hint2) hint3, MeasureTheory.integral_add hint1 hint2]
  congr 1; congr 1
  have hlin_pt : (fun x ↦ feExpansion N δu x * (feExpansion N uh x - u x)) =
      fun x ↦ (∑ A : Fin m, ∑ B : Fin m, δu A * (N A x * N B x) * uh B) -
        ∑ A : Fin m, δu A * (N A x * u x) := by
    ext x; simp only [feExpansion_apply, mul_sub]; congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by ring
  have hAB : ∀ A B : Fin m,
      MeasureTheory.Integrable (fun x ↦ δu A * (N A x * N B x) * uh B) ν := fun A B ↦
    ((memLp_two_integrable_mul (hN A) (hN B)).const_mul (δu A)).mul_const (uh B)
  have hAu : ∀ A : Fin m, MeasureTheory.Integrable (fun x ↦ δu A * (N A x * u x)) ν := fun A ↦
    (memLp_two_integrable_mul (hN A) hu).const_mul (δu A)
  rw [hlin_pt, MeasureTheory.integral_sub
      (MeasureTheory.integrable_finsetSum Finset.univ fun A _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun B _ ↦ hAB A B)
      (MeasureTheory.integrable_finsetSum Finset.univ fun A _ ↦ hAu A),
    MeasureTheory.integral_finsetSum Finset.univ fun A _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun B _ ↦ hAB A B,
    MeasureTheory.integral_finsetSum Finset.univ fun A _ ↦ hAu A]
  congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun B _ ↦ hAB A B]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; rfl
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; rfl

/-- Bilinear mass-form identity $\sum_{A,B} c_A M_{AB} c_B = \int_\Omega (u_h(x))^2 \, d\mu(x)$. -/
theorem feMassMatrix_quadForm_eq_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} {N : Fin m → α → ℝ}
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 (μ.restrict Ω)) (c : Fin m → ℝ) :
    (∑ A : Fin m, ∑ B : Fin m, c A * feMassMatrix μ Ω N A B * c B) =
      ∫ x in Ω, (feExpansion N c x) ^ 2 ∂μ := by
  have hAB : ∀ A B : Fin m,
      MeasureTheory.Integrable (fun x ↦ c A * (N A x * N B x) * c B) (μ.restrict Ω) := fun A B ↦
    ((memLp_two_integrable_mul (hN A) (hN B)).const_mul (c A)).mul_const (c B)
  have hsq : (fun x ↦ (feExpansion N c x) ^ 2) =
      fun x ↦ ∑ A : Fin m, ∑ B : Fin m, c A * (N A x * N B x) * c B := by
    ext x; simp only [sq, feExpansion_apply]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
  rw [hsq, MeasureTheory.integral_finsetSum Finset.univ fun A _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun B _ ↦ hAB A B]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun B _ ↦ hAB A B]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; rfl

/-- Equivalence between constrained discrete $L^2$ projection optimality and the discrete Galerkin
variational equation over test vectors vanishing on constrained nodes $C$. -/
theorem l2ProjEnergy_min_iff_variational {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} {N : Fin m → α → ℝ} {u : α → ℝ}
    (hu : MeasureTheory.MemLp u 2 (μ.restrict Ω))
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 (μ.restrict Ω))
    (C : Set (Fin m)) (g uh : Fin m → ℝ) (huh : ∀ A ∈ C, uh A = g A) :
    (∀ v : Fin m → ℝ, (∀ A ∈ C, v A = g A) →
        l2ProjEnergy μ Ω u (feExpansion N uh) ≤ l2ProjEnergy μ Ω u (feExpansion N v)) ↔
      ∀ δu : Fin m → ℝ, (∀ A ∈ C, δu A = 0) →
        ∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh B =
          ∑ A : Fin m, δu A * feLoadVec μ Ω N u A := by
  constructor
  · intro hmin δu hδ
    let R : ℝ := (∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh B) -
      ∑ A : Fin m, δu A * feLoadVec μ Ω N u A
    let Q : ℝ := ∫ x in Ω, (1 / 2 : ℝ) * (feExpansion N δu x) ^ 2 ∂μ
    have hQ_nonneg : 0 ≤ Q :=
      MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hpoly : ∀ t : ℝ, 0 ≤ t * R + t ^ 2 * Q := fun t ↦ by
      have hineq := hmin (uh + t • δu) fun A hA ↦ by simp [huh A hA, hδ A hA]
      rw [l2ProjEnergy_feExpansion_add μ Ω hu hN uh (t • δu)] at hineq
      have hR_t : (∑ A : Fin m, ∑ B : Fin m, (t • δu) A * feMassMatrix μ Ω N A B * uh B) -
          (∑ A : Fin m, (t • δu) A * feLoadVec μ Ω N u A) = t * R := by
        simp only [R, Pi.smul_apply, smul_eq_mul, mul_sub]; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
      have hQ_t : (∫ x in Ω, (1 / 2 : ℝ) * (feExpansion N (t • δu) x) ^ 2 ∂μ) = t ^ 2 * Q := by
        have hpt : (fun x ↦ (1 / 2 : ℝ) * (feExpansion N (t • δu) x) ^ 2) =
            fun x ↦ t ^ 2 * ((1 / 2 : ℝ) * (feExpansion N δu x) ^ 2) := by
          ext x; rw [feExpansion_smul]; ring
        rw [hpt, MeasureTheory.integral_const_mul]
      rw [hR_t, hQ_t] at hineq; linarith
    have hpos : 0 < 2 * (Q + 1) := by linarith
    have hmul : 0 ≤ 4 * (Q + 1) ^ 2 *
        ((-R / (2 * (Q + 1))) * R + (-R / (2 * (Q + 1))) ^ 2 * Q) :=
      mul_nonneg (by positivity) (hpoly (-R / (2 * (Q + 1))))
    have hsimp : 4 * (Q + 1) ^ 2 *
        ((-R / (2 * (Q + 1))) * R + (-R / (2 * (Q + 1))) ^ 2 * Q) = -(Q + 2) * R ^ 2 := by
      field_simp [hpos.ne']; ring
    rw [hsimp] at hmul; exact sub_eq_zero.mp (by nlinarith)
  · intro hvar v hv
    let δu : Fin m → ℝ := v - uh
    have hδ : ∀ A ∈ C, δu A = 0 := fun A hA ↦ by simp [δu, hv A hA, huh A hA]
    rw [← add_sub_cancel uh v, l2ProjEnergy_feExpansion_add μ Ω hu hN uh δu,
      hvar δu hδ, sub_self, add_zero]
    linarith [MeasureTheory.integral_nonneg (μ := μ.restrict Ω)
      fun x ↦ mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (feExpansion N δu x))]

/-- Equivalence between the discrete Galerkin variational equation for test vectors vanishing on
$C$ and the unconstrained nodal linear equations $(M u_h)_A = F_A(u)$ for every $A \notin C$. -/
theorem l2Proj_variational_iff_nodal {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} (N : Fin m → α → ℝ) (u : α → ℝ)
    (C : Set (Fin m)) (uh : Fin m → ℝ) :
    (∀ δu : Fin m → ℝ, (∀ A ∈ C, δu A = 0) →
        ∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh B =
          ∑ A : Fin m, δu A * feLoadVec μ Ω N u A) ↔
      ∀ A ∉ C, (feMassMatrix μ Ω N *ᵥ uh) A = feLoadVec μ Ω N u A := by
  have hlhs : ∀ δu : Fin m → ℝ,
      (∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh B) =
        ∑ A : Fin m, δu A * (feMassMatrix μ Ω N *ᵥ uh) A := fun δu ↦
    Finset.sum_congr rfl fun A _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ ↦ by ring
  constructor
  · intro hvar A hA
    let eA : Fin m → ℝ := Pi.single (M := fun _ : Fin m ↦ ℝ) A 1
    have hspec := hvar eA fun B hB ↦
      Pi.single_eq_of_ne (M := fun _ : Fin m ↦ ℝ) (fun hBA : B = A ↦ hA (hBA ▸ hB)) 1
    rw [hlhs] at hspec; simpa [eA, Pi.single_apply] using hspec
  · intro hnodal δu hδ
    rw [hlhs]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A ∈ C
    · simp [hδ A hA]
    · rw [hnodal A hA]

/-- Combined equivalence between constrained discrete $L^2$ projection optimality and the
unconstrained nodal mass-matrix system $(M u_h)_A = F_A(u)$ for all $A \notin C$. -/
theorem l2ProjEnergy_min_iff_nodal {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} {N : Fin m → α → ℝ} {u : α → ℝ}
    (hu : MeasureTheory.MemLp u 2 (μ.restrict Ω))
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 (μ.restrict Ω))
    (C : Set (Fin m)) (g uh : Fin m → ℝ) (huh : ∀ A ∈ C, uh A = g A) :
    (∀ v : Fin m → ℝ, (∀ A ∈ C, v A = g A) →
        l2ProjEnergy μ Ω u (feExpansion N uh) ≤ l2ProjEnergy μ Ω u (feExpansion N v)) ↔
      ∀ A ∉ C, (feMassMatrix μ Ω N *ᵥ uh) A = feLoadVec μ Ω N u A :=
  (l2ProjEnergy_min_iff_variational μ Ω hu hN C g uh huh).trans
    (l2Proj_variational_iff_nodal μ Ω N u C uh)

/-- Uniqueness of the constrained discrete $L^2$ projection nodal vector $u_h$ whenever the
unconstrained finite element basis functions are $\mu|_{\Omega}$-almost-everywhere linearly
independent on $\Omega$. -/
theorem l2Proj_unique_of_ae_linearIndependent {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) {m : ℕ} {N : Fin m → α → ℝ} {u : α → ℝ}
    (hN : ∀ A : Fin m, MeasureTheory.MemLp (N A) 2 (μ.restrict Ω))
    (C : Set (Fin m)) (g : Fin m → ℝ)
    (hlin : ∀ δu : Fin m → ℝ, (∀ A ∈ C, δu A = 0) →
      (∀ᵐ x ∂μ.restrict Ω, feExpansion N δu x = 0) → δu = 0)
    {uh₁ uh₂ : Fin m → ℝ}
    (hc₁ : ∀ A ∈ C, uh₁ A = g A) (hc₂ : ∀ A ∈ C, uh₂ A = g A)
    (hn₁ : ∀ A ∉ C, (feMassMatrix μ Ω N *ᵥ uh₁) A = feLoadVec μ Ω N u A)
    (hn₂ : ∀ A ∉ C, (feMassMatrix μ Ω N *ᵥ uh₂) A = feLoadVec μ Ω N u A) :
    uh₁ = uh₂ := by
  let δu : Fin m → ℝ := uh₁ - uh₂
  have hδC : ∀ A ∈ C, δu A = 0 := fun A hA ↦ by simp [δu, hc₁ A hA, hc₂ A hA]
  have hv₁ := (l2Proj_variational_iff_nodal μ Ω N u C uh₁).mpr hn₁ δu hδC
  have hv₂ := (l2Proj_variational_iff_nodal μ Ω N u C uh₂).mpr hn₂ δu hδC
  have hquad_zero : ∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * δu B = 0 := by
    have hdiff : (∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * δu B) =
        (∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh₁ B) -
          ∑ A : Fin m, ∑ B : Fin m, δu A * feMassMatrix μ Ω N A B * uh₂ B := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun B _ ↦ by simp only [δu, Pi.sub_apply]; ring
    rw [hdiff, hv₁, hv₂, sub_self]
  rw [feMassMatrix_quadForm_eq_integral_sq μ Ω hN δu] at hquad_zero
  have hae_sq : (fun x ↦ (feExpansion N δu x) ^ 2) =ᵐ[μ.restrict Ω] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (memLp_feExpansion hN δu).integrable_sq).mp hquad_zero
  exact sub_eq_zero.mp (hlin δu hδC (hae_sq.mono fun _ hx ↦ sq_eq_zero_iff.mp hx))

/-! ### Pointwise and Spatial RMS Percentage Error Measures -/

/-- Pointwise relative percentage error $|(u(x, t) - u^e(x, t)) / u^e(x, t)| \times 100$ of an
approximate field $u$ against a reference solution $u^e$. -/
def pointwisePctError (u ue : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  |(u x t - ue x t) / ue x t| * 100

/-- Definitional unfolding of `pointwisePctError`. -/
theorem pointwisePctError_def (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    pointwisePctError u ue x t = |(u x t - ue x t) / ue x t| * 100 := rfl

/-- Pointwise evaluation of `pointwisePctError`. -/
@[simp, grind =]
theorem pointwisePctError_apply (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    pointwisePctError u ue x t = |(u x t - ue x t) / ue x t| * 100 := rfl

/-- Spatial root-mean-square profile
$\mathrm{rms}(u, t) = \sqrt{\frac{1}{L} \int_0^L u(x, t)^2 \, dx}$ over $[0, L]$. -/
def spatialRms (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 / L) * ∫ x in (0 : ℝ)..L, (u x t) ^ 2)

/-- Definitional unfolding of `spatialRms`. -/
theorem spatialRms_def (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialRms L u t = Real.sqrt ((1 / L) * ∫ x in (0 : ℝ)..L, (u x t) ^ 2) := rfl

/-- Evaluation of `spatialRms`. -/
@[simp, grind =]
theorem spatialRms_apply (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialRms L u t = Real.sqrt ((1 / L) * ∫ x in (0 : ℝ)..L, (u x t) ^ 2) := rfl

/-- Local $\mathrm{rms}$-normalized percentage error
$\frac{|u(x, t) - u^e(x, t)|}{\mathrm{rms}(u^e, t)} \times 100$. -/
def localRmsPctError (L : ℝ) (u ue : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (|u x t - ue x t| / spatialRms L ue t) * 100

/-- Definitional unfolding of `localRmsPctError`. -/
theorem localRmsPctError_def (L : ℝ) (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    localRmsPctError L u ue x t = (|u x t - ue x t| / spatialRms L ue t) * 100 := rfl

/-- Evaluation of `localRmsPctError`. -/
@[simp, grind =]
theorem localRmsPctError_apply (L : ℝ) (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    localRmsPctError L u ue x t = (|u x t - ue x t| / spatialRms L ue t) * 100 := rfl

/-- Global spatial $\mathrm{rms}$ percentage error
$\frac{\mathrm{rms}(u - u^e, t)}{\mathrm{rms}(u^e, t)} \times 100$. -/
def globalRmsPctError (L : ℝ) (u ue : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (spatialRms L (fun x s ↦ u x s - ue x s) t / spatialRms L ue t) * 100

/-- Definitional unfolding of `globalRmsPctError`. -/
theorem globalRmsPctError_def (L : ℝ) (u ue : ℝ → ℝ → ℝ) (t : ℝ) :
    globalRmsPctError L u ue t =
      (spatialRms L (fun x s ↦ u x s - ue x s) t / spatialRms L ue t) * 100 := rfl

/-- Evaluation of `globalRmsPctError`. -/
@[simp, grind =]
theorem globalRmsPctError_apply (L : ℝ) (u ue : ℝ → ℝ → ℝ) (t : ℝ) :
    globalRmsPctError L u ue t =
      (spatialRms L (fun x s ↦ u x s - ue x s) t / spatialRms L ue t) * 100 := rfl

/-- Nonnegativity of `pointwisePctError`. -/
theorem pointwisePctError_nonneg (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    0 ≤ pointwisePctError u ue x t :=
  mul_nonneg (abs_nonneg _) (by positivity)

/-- Nonnegativity of `spatialRms`. -/
theorem spatialRms_nonneg (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ spatialRms L u t :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `localRmsPctError`. -/
theorem localRmsPctError_nonneg (L : ℝ) (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    0 ≤ localRmsPctError L u ue x t :=
  mul_nonneg (div_nonneg (abs_nonneg _) (spatialRms_nonneg L ue t)) (by positivity)

/-- Nonnegativity of `globalRmsPctError`. -/
theorem globalRmsPctError_nonneg (L : ℝ) (u ue : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ globalRmsPctError L u ue t :=
  mul_nonneg
    (div_nonneg (spatialRms_nonneg L (fun x s ↦ u x s - ue x s) t) (spatialRms_nonneg L ue t))
    (by positivity)

/-- Exact translation invariance of the pointwise error numerator
$|(u + \beta) - (u^e + \beta)|$. -/
theorem abs_shift_sub_shift_eq (u ue : ℝ → ℝ → ℝ) (β x t : ℝ) :
    |(u x t + β) - (ue x t + β)| = |u x t - ue x t| := by ring_nf

/-- Exact translation invariance of the global $\mathrm{rms}$ error numerator
$\mathrm{rms}((u + \beta) - (u^e + \beta), t) = \mathrm{rms}(u - u^e, t)$. -/
theorem spatialRms_shift_sub_shift_eq (L : ℝ) (u ue : ℝ → ℝ → ℝ) (β t : ℝ) :
    spatialRms L (fun x s ↦ (u x s + β) - (ue x s + β)) t =
      spatialRms L (fun x s ↦ u x s - ue x s) t := by
  have hsub : (fun x s ↦ (u x s + β) - (ue x s + β)) = fun x s ↦ u x s - ue x s := by ext x s; ring
  rw [hsub]

/-- Strict monotonic decrease of `pointwisePctError` under increasing constant shifts
$\beta_1 < \beta_2$ above $-u^e(x, t)$ whenever $u(x, t) \neq u^e(x, t)$. -/
theorem pointwisePctError_shift_strictAnti {u ue : ℝ → ℝ → ℝ} {x t β₁ β₂ : ℝ}
    (hne : u x t ≠ ue x t) (hβ₁ : -ue x t < β₁) (hβ : β₁ < β₂) :
    pointwisePctError (fun x s ↦ u x s + β₂) (fun x s ↦ ue x s + β₂) x t <
      pointwisePctError (fun x s ↦ u x s + β₁) (fun x s ↦ ue x s + β₁) x t := by
  have hpos_num : 0 < |u x t - ue x t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hd₁ : 0 < ue x t + β₁ := by linarith
  have hd₂ : 0 < ue x t + β₂ := by linarith
  simp only [pointwisePctError_apply, abs_div, abs_shift_sub_shift_eq, abs_of_pos hd₁,
    abs_of_pos hd₂]
  linarith [div_lt_div_of_pos_left hpos_num hd₁ (by linarith : ue x t + β₁ < ue x t + β₂)]

/-- Adding a constant shift $\beta \to +\infty$ drives `pointwisePctError` artificially to $0$. -/
theorem tendsto_pointwisePctError_shift_atTop (u ue : ℝ → ℝ → ℝ) (x t : ℝ) :
    Filter.Tendsto
      (fun β : ℝ ↦ pointwisePctError (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) x t)
      Filter.atTop (nhds 0) := by
  have hrew : (fun β : ℝ ↦ pointwisePctError (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) x t) =
      fun β : ℝ ↦ |u x t - ue x t| * 100 * (|ue x t + β|)⁻¹ := by
    ext β; rw [pointwisePctError_apply, abs_div, abs_shift_sub_shift_eq, div_eq_mul_inv]; ring
  rw [hrew]
  have h_abs : Filter.Tendsto (fun β : ℝ ↦ |ue x t + β|) Filter.atTop Filter.atTop :=
    Filter.tendsto_abs_atTop_atTop.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (ue x t) Filter.tendsto_id)
  simpa using (tendsto_inv_atTop_zero.comp h_abs).const_mul (|u x t - ue x t| * 100)

private theorem spatialRms_shift_sq_decomp {L : ℝ} {ue : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 < L)
    (hue : MeasureTheory.MemLp (fun x ↦ ue x t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
    (β : ℝ) :
    (1 / L) * (∫ x in (0 : ℝ)..L, (ue x t + β) ^ 2) =
      (1 / L) * (∫ x in (0 : ℝ)..L,
        (ue x t - (1 / L) * ∫ y in (0 : ℝ)..L, ue y t) ^ 2) +
        ((1 / L) * (∫ y in (0 : ℝ)..L, ue y t) + β) ^ 2 := by
  let ν := MeasureTheory.volume.restrict (Set.Ioc 0 L)
  have hfin : MeasureTheory.IsFiniteMeasure ν := ⟨by
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have h1_int : IntervalIntegrable (fun x ↦ ue x t) MeasureTheory.volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    simpa [MeasureTheory.IntegrableOn] using
      memLp_two_integrable_mul hue (MeasureTheory.memLp_const (1 : ℝ))
  have h2_int : IntervalIntegrable (fun x ↦ (ue x t) ^ 2) MeasureTheory.volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hue.integrable_sq
  let m : ℝ := (1 / L) * ∫ y in (0 : ℝ)..L, ue y t
  have hexp_lhs : (fun x ↦ (ue x t + β) ^ 2) =
      fun x ↦ ((ue x t) ^ 2 + 2 * β * ue x t) + β ^ 2 := by ext x; ring
  have hexp_var : (fun x ↦ (ue x t - m) ^ 2) =
      fun x ↦ ((ue x t) ^ 2 - 2 * m * ue x t) + m ^ 2 := by ext x; ring
  have hlhs : (∫ x in (0 : ℝ)..L, (ue x t + β) ^ 2) =
      (∫ x in (0 : ℝ)..L, (ue x t) ^ 2) + 2 * β * (∫ x in (0 : ℝ)..L, ue x t) + L * β ^ 2 := by
    rw [hexp_lhs, intervalIntegral.integral_add (h2_int.add (h1_int.const_mul (2 * β)))
      intervalIntegrable_const, intervalIntegral.integral_add h2_int (h1_int.const_mul (2 * β)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hvar : (∫ x in (0 : ℝ)..L, (ue x t - m) ^ 2) =
      (∫ x in (0 : ℝ)..L, (ue x t) ^ 2) - 2 * m * (∫ x in (0 : ℝ)..L, ue x t) + L * m ^ 2 := by
    rw [hexp_var, intervalIntegral.integral_add (h2_int.sub (h1_int.const_mul (2 * m)))
      intervalIntegrable_const, intervalIntegral.integral_sub h2_int (h1_int.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmL : ∫ y in (0 : ℝ)..L, ue y t = L * m := by dsimp [m]; field_simp [hL.ne']
  rw [hlhs, hvar, hmL]; field_simp [hL.ne']; ring

/-- Strict monotonic increase of the denominator $\mathrm{rms}(u^e + \beta, t)$ for shifts
$\beta_1 < \beta_2$ above the negative spatial mean $-\frac{1}{L} \int_0^L u^e(y, t) \, dy$. -/
theorem spatialRms_shift_strictMono {L : ℝ} {ue : ℝ → ℝ → ℝ} {t β₁ β₂ : ℝ}
    (hL : 0 < L)
    (hue : MeasureTheory.MemLp (fun x ↦ ue x t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
    (hβ₁ : -((1 / L) * ∫ y in (0 : ℝ)..L, ue y t) < β₁) (hβ : β₁ < β₂) :
    0 < spatialRms L (fun x s ↦ ue x s + β₁) t ∧
      spatialRms L (fun x s ↦ ue x s + β₁) t < spatialRms L (fun x s ↦ ue x s + β₂) t := by
  let m : ℝ := (1 / L) * ∫ y in (0 : ℝ)..L, ue y t
  let V : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, (ue x t - m) ^ 2
  have hV_nonneg : 0 ≤ V :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall hL.le fun x ↦ sq_nonneg _)
  have hm₁ : 0 < m + β₁ := by dsimp [m]; linarith
  have hm_lt : (m + β₁) ^ 2 < (m + β₂) ^ 2 := by nlinarith
  have hpos₁ : 0 < V + (m + β₁) ^ 2 := by positivity
  simp only [spatialRms_apply, spatialRms_shift_sq_decomp hL hue β₁,
    spatialRms_shift_sq_decomp hL hue β₂]
  exact ⟨Real.sqrt_pos.mpr hpos₁, Real.sqrt_lt_sqrt hpos₁.le (by linarith)⟩

/-- Strict monotonic decrease of `localRmsPctError` under increasing constant shifts
$\beta_1 < \beta_2$ above the negative spatial mean whenever $u(x, t) \neq u^e(x, t)$. -/
theorem localRmsPctError_shift_strictAnti {L : ℝ} {u ue : ℝ → ℝ → ℝ} {x t β₁ β₂ : ℝ}
    (hL : 0 < L)
    (hue : MeasureTheory.MemLp (fun y ↦ ue y t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
    (hne : u x t ≠ ue x t)
    (hβ₁ : -((1 / L) * ∫ y in (0 : ℝ)..L, ue y t) < β₁) (hβ : β₁ < β₂) :
    localRmsPctError L (fun y s ↦ u y s + β₂) (fun y s ↦ ue y s + β₂) x t <
      localRmsPctError L (fun y s ↦ u y s + β₁) (fun y s ↦ ue y s + β₁) x t := by
  obtain ⟨hr₁, hlt⟩ := spatialRms_shift_strictMono hL hue hβ₁ hβ
  simp only [localRmsPctError_apply, abs_shift_sub_shift_eq]
  linarith [div_lt_div_of_pos_left (abs_pos.mpr (sub_ne_zero.mpr hne)) hr₁ hlt]

/-- Strict monotonic decrease of `globalRmsPctError` under increasing constant shifts
$\beta_1 < \beta_2$ above the negative spatial mean whenever $\mathrm{rms}(u - u^e, t) > 0$. -/
theorem globalRmsPctError_shift_strictAnti {L : ℝ} {u ue : ℝ → ℝ → ℝ} {t β₁ β₂ : ℝ}
    (hL : 0 < L)
    (hue : MeasureTheory.MemLp (fun y ↦ ue y t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
    (herr : 0 < spatialRms L (fun y s ↦ u y s - ue y s) t)
    (hβ₁ : -((1 / L) * ∫ y in (0 : ℝ)..L, ue y t) < β₁) (hβ : β₁ < β₂) :
    globalRmsPctError L (fun y s ↦ u y s + β₂) (fun y s ↦ ue y s + β₂) t <
      globalRmsPctError L (fun y s ↦ u y s + β₁) (fun y s ↦ ue y s + β₁) t := by
  obtain ⟨hr₁, hlt⟩ := spatialRms_shift_strictMono hL hue hβ₁ hβ
  simp only [globalRmsPctError_apply, spatialRms_shift_sub_shift_eq]
  linarith [div_lt_div_of_pos_left herr hr₁ hlt]

private theorem tendsto_spatialRms_shift_atTop {L : ℝ} {ue : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 < L)
    (hue : MeasureTheory.MemLp (fun y ↦ ue y t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
    Filter.Tendsto (fun β : ℝ ↦ spatialRms L (fun y s ↦ ue y s + β) t)
      Filter.atTop Filter.atTop := by
  let m : ℝ := (1 / L) * ∫ y in (0 : ℝ)..L, ue y t
  let V : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, (ue x t - m) ^ 2
  have hV_nonneg : 0 ≤ V :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall hL.le fun x ↦ sq_nonneg _)
  refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun β : ℝ ↦ m + β) ?_
    (Filter.tendsto_atTop_add_const_left Filter.atTop m Filter.tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop (-m)] with β hβ
  have hmβ : 0 ≤ m + β := by linarith
  have hd : (1 / L) * (∫ x in (0 : ℝ)..L, (ue x t + β) ^ 2) = V + (m + β) ^ 2 :=
    spatialRms_shift_sq_decomp hL hue β
  rw [spatialRms_apply, hd]
  calc m + β = Real.sqrt ((m + β) ^ 2) := (Real.sqrt_sq hmβ).symm
    _ ≤ Real.sqrt (V + (m + β) ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Increasing a constant shift $\beta \to +\infty$ artificially drives
`localRmsPctError` to $0$. -/
theorem tendsto_localRmsPctError_shift_atTop {L : ℝ} {u ue : ℝ → ℝ → ℝ}
    (hL : 0 < L) (x t : ℝ)
    (hue : MeasureTheory.MemLp (fun y ↦ ue y t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
    Filter.Tendsto
      (fun β : ℝ ↦ localRmsPctError L (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) x t)
      Filter.atTop (nhds 0) := by
  have hrew : (fun β : ℝ ↦ localRmsPctError L (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) x t) =
      fun β : ℝ ↦ |u x t - ue x t| * 100 * (spatialRms L (fun y s ↦ ue y s + β) t)⁻¹ := by
    ext β; simp only [localRmsPctError_apply, abs_shift_sub_shift_eq, div_eq_mul_inv]; ring
  rw [hrew]
  simpa using
    (tendsto_inv_atTop_zero.comp (tendsto_spatialRms_shift_atTop hL hue)).const_mul
      (|u x t - ue x t| * 100)

/-- Increasing a constant shift $\beta \to +\infty$ artificially drives
`globalRmsPctError` to $0$. -/
theorem tendsto_globalRmsPctError_shift_atTop {L : ℝ} {u ue : ℝ → ℝ → ℝ}
    (hL : 0 < L) (t : ℝ)
    (hue : MeasureTheory.MemLp (fun y ↦ ue y t) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
    Filter.Tendsto
      (fun β : ℝ ↦ globalRmsPctError L (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) t)
      Filter.atTop (nhds 0) := by
  have hrew : (fun β : ℝ ↦ globalRmsPctError L (fun y s ↦ u y s + β) (fun y s ↦ ue y s + β) t) =
      fun β : ℝ ↦ spatialRms L (fun y s ↦ u y s - ue y s) t * 100 *
        (spatialRms L (fun y s ↦ ue y s + β) t)⁻¹ := by
    ext β; simp only [globalRmsPctError_apply, spatialRms_shift_sub_shift_eq, div_eq_mul_inv]; ring
  rw [hrew]
  simpa using
    (tendsto_inv_atTop_zero.comp (tendsto_spatialRms_shift_atTop hL hue)).const_mul
      (spatialRms L (fun y s ↦ u y s - ue y s) t * 100)

end Papers.arxiv_2304_09418
