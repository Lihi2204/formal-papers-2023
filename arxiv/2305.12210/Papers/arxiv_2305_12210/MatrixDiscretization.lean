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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Function.Iterate
public import Papers.arxiv_2305_12210.BoundaryIntegral
public import Papers.arxiv_2305_12210.ModelEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Pi

/-!
# Matrix Discretization, Predictor-Corrector Iteration, and Discrete Error Norms

This module formalizes under standard Lean axioms the matrix dual reciprocity boundary element
method (DRBEM) discretization, the radial basis collocation spatial differentiation operator, the
semi-implicit predictor-corrector time-stepping scheme, and the discrete $L_\infty$ and
$\mathrm{RMS}$ error norms from Sections 2 and 3 of Peyman Alipour, *"The dual reciprocity boundary
elements method for one-dimensional nonlinear parabolic partial differential equations"*
(`arXiv:2305.12210v1`).

## Main declarations

* `Papers.arxiv_2305_12210.rbfMatrix`, `Papers.arxiv_2305_12210.rbfInterpCoeffs`,
  `Papers.arxiv_2305_12210.rbfMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2305_12210.isUnit_det_rbfMatrix_of_strictMono`,
  `Papers.arxiv_2305_12210.isUnit_rbfMatrix_of_strictMono`: linear radial basis interpolation
  matrix $\boldsymbol{\Phi}$ ($\Phi_{ij} = 1 + |x_i - x_j|$), unconditional invertibility on every
  strictly increasing node sequence, and exact reproduction of constant functions on any
  `IsInteriorBoundaryGrid`.
* `Papers.arxiv_2305_12210.rbfDerivMatrix`, `Papers.arxiv_2305_12210.collocationDiffMatrix`:
  radial basis spatial derivative matrix $\boldsymbol{\Phi}_x$ and collocation differentiation
  operator $\boldsymbol{\Phi}_x \boldsymbol{\Phi}^{-1}$.
* `Papers.arxiv_2305_12210.greenSingleLayerMatrix`,
  `Papers.arxiv_2305_12210.greenDoubleLayerMatrix`,
  `Papers.arxiv_2305_12210.particularDerivBoundaryMatrix`,
  `Papers.arxiv_2305_12210.particularBoundaryMatrix`,
  `Papers.arxiv_2305_12210.particularJumpMatrix`,
  `Papers.arxiv_2305_12210.drbemMatrixD`, `Papers.arxiv_2305_12210.assembleNodal`,
  `Papers.arxiv_2305_12210.drbemMatrixSystem_iff_boundaryIntegralEq`,
  `Papers.arxiv_2305_12210.IsClassicalParabolicSolutionOn.drbemMatrixEq`: DRBEM matrices
  $\mathbf{L}, \mathbf{H}, \boldsymbol{\Psi}_x, \boldsymbol{\Psi}, \widetilde{\boldsymbol{\Psi}},
  \mathbf{D}$, interior-boundary nodal assembly, matrix-to-integral equivalence, and exact
  continuous-to-matrix bridge (instantiated with zero spatial error on quadratic heat profiles via
  `drbemMatrixEq_quadratic_exact`).
* `Papers.arxiv_2305_12210.discreteSourceVec`,
  `Papers.arxiv_2305_12210.IsPredictorCorrectorLinearStep`,
  `Papers.arxiv_2305_12210.IsDRBEMTimeStepSolution`: semi-implicit finite-difference source
  vector, frozen-nonlinearity predictor-corrector step, nonlinear fixed-point time-step system, and
  non-vacuous $m$-node solutions (`isDRBEMTimeStepSolution_allenCahn_steady_one`,
  `isDRBEMTimeStepSolution_quadraticHeat`).
* `Papers.arxiv_2305_12210.supVecNorm`, `Papers.arxiv_2305_12210.SatisfiesStoppingCriterion`,
  `Papers.arxiv_2305_12210.existsUnique_fixedPoint_of_supVecNorm_contraction`,
  `Papers.arxiv_2305_12210.supVecNorm_iterate_sub_fixedPoint_le`,
  `Papers.arxiv_2305_12210.exists_stoppingCriterion_of_supVecNorm_contraction`: discrete
  $\ell_\infty$ norm, stopping criterion, contraction convergence, and finite-step termination.
* `Papers.arxiv_2305_12210.linfError`, `Papers.arxiv_2305_12210.rmsError`: discrete $L_\infty$
  and $\mathrm{RMS}$ error norms, norm-comparison bounds, and interior-node reductions.

## Source correspondence

* Section 2, Equations (15)–(16) (lines 204–311): `boundaryPair`,
  `greenSingleLayerMatrix`, `greenDoubleLayerMatrix`, `particularDerivBoundaryMatrix`,
  `particularBoundaryMatrix`, `particularJumpMatrix`, `drbemMatrixD`, `weightedNodalVec`,
  `assembleNodal`, `drbemLHS_apply`, `drbemMatrixSystem_iff_boundaryIntegralEq`,
  `IsClassicalParabolicSolutionOn.drbemMatrixEq`.
* Section 2, Equation (17) (lines 312–316): `rbfMatrix`, `rbfInterpCoeffs`,
  `rbfMatrix_mulVec_eq_zero_iff`, `isUnit_rbfMatrix_of_strictMono`.
* Section 2, Equations (18)–(21) (lines 318–358):
  `discreteSourceVec`, `IsPredictorCorrectorLinearStep`, `IsDRBEMTimeStepSolution`.
* Section 2, Equations (22)–(24) (lines 359–370):
  `rbfDerivMatrix`, `collocationDiffMatrix`, `collocationDiffMatrix_mulVec_rbfMatrix_mulVec`.
* Section 2.1, Equations (25)–(29) (lines 374–400): `supVecNorm`, `SatisfiesStoppingCriterion`,
  `existsUnique_fixedPoint_of_supVecNorm_contraction`, `supVecNorm_iterate_sub_fixedPoint_le`,
  `exists_stoppingCriterion_of_supVecNorm_contraction`.
* Section 3, Equation (30) (lines 408–422): `linfError`, `rmsError`,
  `rmsError_le_linfError`, `linfError_le_sqrt_mul_rmsError`, `linfError_eq_interior_of_boundary_eq`,
  `rmsError_eq_interior_sum_of_boundary_eq`.

## Formalization Notes

* In `arXiv:2305.12210v1`, Section 2, Equation (19) (lines 328–331) writes the nodal source term as
  $b(x_j, t) = \frac{1}{\mu(t)} u_t(x_j, t) + \frac{\nu(t)}{\mu(t)} u_x(x_j, t) -
  \frac{\eta(t)}{\mu(t)}(u(x_j, t)\{F(u(x_j, t))\}$, inserting an extra factor $u(x_j, t)$ relative
  to Equation (6) (line 152). On the logistic Fisher solution $u(x, t) = (1 + e^{-t})^{-1}$ at
  $t = 0$, $u_{xx}(x, 0) = 0$ agrees with `inhomogeneousSource`, whereas `literalPaperNodalSource`
  evaluates to $1 / 8 \neq 0$ (`literalPaperNodalSource_logisticFisher_ne_spaceLaplacian`).
* In `arXiv:2305.12210v1`, Section 2, Equation (21) (line 356) prints the split
  reaction term as $F_l(\mathbf{u}^n) + F_l(\widetilde{\mathbf{u}})$ instead of
  $F_l(\mathbf{u}^n) + F_n(\widetilde{\mathbf{u}})$. On the Allen–Cahn steady state $u \equiv 1$
  ($F_l(u) = u$, $F_n(u) = -u^3$) over `uniformGrid (-1) 1 m`, `discreteSourceVec` vanishes
  identically while `literalPaperDiscreteSourceVec` equals the nonzero constant vector $-2$
  (`literalPaperDiscreteSourceVec_allenCahn_const_one_ne_zero`).
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2305_12210

/-! ## 1. Radial Basis Interpolation Matrix and Unconditional Invertibility -/

/-- Linear radial basis interpolation matrix $\boldsymbol{\Phi}$ with entries
$\Phi_{ij} = \phi_j(x_i) = 1 + |x_i - x_j|$. -/
noncomputable def rbfMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ linearRBF (x j) (x i)

/-- Definitional unfolding of `rbfMatrix`. -/
theorem rbfMatrix_def {N : ℕ} (x : Fin N → ℝ) :
    rbfMatrix x = Matrix.of fun i j ↦ linearRBF (x j) (x i) := by rfl

/-- Entrywise evaluation of `rbfMatrix`. -/
@[simp, grind =]
theorem rbfMatrix_apply {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    rbfMatrix x i j = linearRBF (x j) (x i) := by rfl

/-- Symmetry $\boldsymbol{\Phi}^T = \boldsymbol{\Phi}$ of `rbfMatrix`. -/
theorem isSymm_rbfMatrix {N : ℕ} (x : Fin N → ℝ) : (rbfMatrix x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, rbfMatrix_apply]; exact linearRBF_comm (x i) (x j)

/-- Unit diagonal $\Phi_{ii} = 1$ of `rbfMatrix`. -/
theorem rbfMatrix_diag {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : rbfMatrix x i i = 1 := by
  rw [rbfMatrix_apply, linearRBF_self]

/-- Strict entrywise positivity $0 < \Phi_{ij}$ of `rbfMatrix`. -/
theorem rbfMatrix_pos {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) : 0 < rbfMatrix x i j := by
  rw [rbfMatrix_apply]; exact linearRBF_pos (x j) (x i)

/-- Evaluating `(rbfMatrix x).mulVec α` at node `i` gives `rbfExpansion x α (x i)`. -/
theorem rbfMatrix_mulVec_apply {N : ℕ} (x α : Fin N → ℝ) (i : Fin N) :
    (rbfMatrix x).mulVec α i = rbfExpansion x α (x i) := by
  rw [Matrix.mulVec, dotProduct, rbfExpansion_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rbfMatrix_apply, mul_comm]

private def adjacentSignSum {m : ℕ} (α : Fin (m + 2) → ℝ) (k : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (m + 2), α j * if j ≤ k.castSucc then (1 : ℝ) else -1

private theorem linearRBF_succ_sub_castSucc {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (k : Fin (m + 1)) (j : Fin (m + 2)) :
    linearRBF (x j) (x k.succ) - linearRBF (x j) (x k.castSucc) =
      (x k.succ - x k.castSucc) * if j ≤ k.castSucc then (1 : ℝ) else -1 := by
  split_ifs with hjk
  · have h1 : x j ≤ x k.castSucc := hx.monotone hjk
    have h2 : x j ≤ x k.succ := h1.trans (hx Fin.castSucc_lt_succ).le
    rw [linearRBF_apply, linearRBF_apply, abs_of_nonneg (sub_nonneg.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr h1)]; ring
  · have hsucc_le : k.succ ≤ j := by
      rw [Fin.le_def, Fin.val_succ]; exact Nat.succ_le_of_lt (not_le.mp hjk)
    have h1 : x k.succ ≤ x j := hx.monotone hsucc_le
    have h2 : x k.castSucc ≤ x j := (hx Fin.castSucc_lt_succ).le.trans h1
    rw [linearRBF_apply, linearRBF_apply, abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonpos (sub_nonpos.mpr h2)]; ring

private theorem rbfExpansion_succ_sub_castSucc {m : ℕ} {x α : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (k : Fin (m + 1)) :
    rbfExpansion x α (x k.succ) - rbfExpansion x α (x k.castSucc) =
      (x k.succ - x k.castSucc) * adjacentSignSum α k := by
  rw [rbfExpansion_apply, rbfExpansion_apply, ← Finset.sum_sub_distrib, adjacentSignSum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, linearRBF_succ_sub_castSucc hx k j]; ring

private theorem adjacentSignSum_succ_sub_castSucc {m : ℕ} (α : Fin (m + 2) → ℝ) (r : Fin m) :
    adjacentSignSum α r.succ - adjacentSignSum α r.castSucc =
      2 * α (Fin.succ (Fin.castSucc r)) := by
  have hconv : r.succ.castSucc = r.castSucc.succ := by ext; simp [Fin.val_castSucc]
  rw [adjacentSignSum, adjacentSignSum, hconv, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (m + 2),
      α j * (if j ≤ r.castSucc.succ then (1 : ℝ) else -1) -
          α j * (if j ≤ r.castSucc.castSucc then (1 : ℝ) else -1) =
        if j = r.castSucc.succ then 2 * α j else 0 := by
    intro j
    by_cases hj : j = r.castSucc.succ
    · subst hj
      have hle1 : r.castSucc.succ ≤ r.castSucc.succ := le_rfl
      have hle2 : ¬ r.castSucc.succ ≤ r.castSucc.castSucc := not_le.mpr Fin.castSucc_lt_succ
      simp only [hle1, hle2, ↓reduceIte]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      by_cases hle2 : j ≤ r.castSucc.castSucc
      · have hle1 : j ≤ r.castSucc.succ := hle2.trans Fin.castSucc_lt_succ.le
        simp only [hle1, hle2, ↓reduceIte]; ring
      · have hgt : r.castSucc.succ ≤ j := by
          rw [Fin.le_def, Fin.val_succ]; exact Nat.succ_le_of_lt (not_le.mp hle2)
        have hle1 : ¬ j ≤ r.castSucc.succ := not_le.mpr (lt_of_le_of_ne hgt (Ne.symm hj))
        simp only [hle1, hle2, ↓reduceIte]; ring
  simp_rw [hterm]; simp

private theorem sum_fin_succ_succ_of_interior_zero {m : ℕ} {g : Fin (m + 2) → ℝ}
    (hint : ∀ r : Fin m, g (Fin.succ (Fin.castSucc r)) = 0) :
    (∑ j : Fin (m + 2), g j) = g 0 + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have hmid : (∑ r : Fin m, g r.succ.castSucc) = 0 := Finset.sum_eq_zero fun r _ ↦ by
    have heq : r.succ.castSucc = Fin.succ (Fin.castSucc r) := by ext; simp [Fin.val_castSucc]
    rw [heq]; exact hint r
  rw [hcast0, hmid, add_zero]

private theorem rbfMatrix_mulVec_eq_zero_imp {N : ℕ} {x α : Fin N → ℝ}
    (hx : StrictMono x) (hα : (rbfMatrix x).mulVec α = 0) : α = 0 := by
  have heval : ∀ i : Fin N, rbfExpansion x α (x i) = 0 := fun i ↦ by
    rw [← rbfMatrix_mulVec_apply, hα, Pi.zero_apply]
  match N with
  | 0 => exact Subsingleton.elim α 0
  | 1 =>
    ext i; fin_cases i
    have h0 := heval 0
    rw [rbfExpansion_apply, Fin.sum_univ_one, linearRBF_self, mul_one] at h0; exact h0
  | m + 2 =>
    have hS : ∀ k : Fin (m + 1), adjacentSignSum α k = 0 := fun k ↦ by
      have hdiff : rbfExpansion x α (x k.succ) - rbfExpansion x α (x k.castSucc) = 0 := by
        rw [heval k.succ, heval k.castSucc, sub_self]
      rw [rbfExpansion_succ_sub_castSucc hx k] at hdiff
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hx Fin.castSucc_lt_succ).ne')
    have hint : ∀ r : Fin m, α (Fin.succ (Fin.castSucc r)) = 0 := fun r ↦ by
      have h2 := adjacentSignSum_succ_sub_castSucc α r
      rw [hS r.succ, hS r.castSucc, sub_self] at h2; linarith
    have hlast_eq : α (Fin.last (m + 1)) = α 0 := by
      have h0 := hS 0
      rw [adjacentSignSum, sum_fin_succ_succ_of_interior_zero (fun r ↦ by simp [hint r])] at h0
      have hle0 : (0 : Fin (m + 2)) ≤ (0 : Fin (m + 1)).castSucc := le_rfl
      have hle_last : ¬ Fin.last (m + 1) ≤ (0 : Fin (m + 1)).castSucc := by simp
      simp only [hle0, hle_last, ↓reduceIte] at h0; linarith
    have hf0 : α 0 = 0 := by
      have h0 := heval 0
      rw [rbfExpansion_apply, sum_fin_succ_succ_of_interior_zero (fun r ↦ by simp [hint r]),
        linearRBF_self, hlast_eq, linearRBF_apply] at h0
      have hfactor : α 0 * (2 + |x 0 - x (Fin.last (m + 1))|) = 0 := by linarith
      have hpos : (0 : ℝ) < 2 + |x 0 - x (Fin.last (m + 1))| := by positivity
      exact (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
    ext j
    refine Fin.lastCases (by simp [hlast_eq, hf0]) (fun k ↦ ?_) j
    refine Fin.cases hf0 (fun r ↦ ?_) k
    have heq : r.succ.castSucc = Fin.succ (Fin.castSucc r) := by ext; simp [Fin.val_castSucc]
    rw [heq, hint r]; rfl

/-- For any strictly increasing node sequence $x_0 < x_1 < \dots < x_{N-1}$, `rbfMatrix x` has
trivial kernel: $\boldsymbol{\Phi}\boldsymbol{\alpha} = \mathbf{0} \iff \boldsymbol{\alpha} =
\mathbf{0}$. -/
theorem rbfMatrix_mulVec_eq_zero_iff {N : ℕ} {x α : Fin N → ℝ} (hx : StrictMono x) :
    (rbfMatrix x).mulVec α = 0 ↔ α = 0 := by
  refine ⟨rbfMatrix_mulVec_eq_zero_imp hx, ?_⟩
  rintro rfl; exact Matrix.mulVec_zero _

/-- Injectivity of `Matrix.mulVec (rbfMatrix x)` for strictly increasing nodes `x`. -/
theorem mulVec_rbfMatrix_injective_of_strictMono {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    Function.Injective (rbfMatrix x).mulVec :=
  LinearMap.ker_eq_bot.mp <|
    Matrix.ker_mulVecLin_eq_bot_iff.mpr fun _ hα ↦ (rbfMatrix_mulVec_eq_zero_iff hx).mp hα

/-- For any strictly increasing node sequence $x$, `(rbfMatrix x).det` is a unit in $\mathbb{R}$. -/
theorem isUnit_det_rbfMatrix_of_strictMono {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    IsUnit (rbfMatrix x).det := by
  have hinj : Function.Injective (Matrix.mulVecLin (rbfMatrix x)) :=
    mulVec_rbfMatrix_injective_of_strictMono hx
  have hsurj : Function.Surjective (Matrix.mulVecLin (rbfMatrix x)) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin (rbfMatrix x)) ⟨hinj, hsurj⟩
  let B : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hright : rbfMatrix x * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply v
  exact Matrix.isUnit_det_of_right_inverse hright

/-- Nonvanishing determinant $\det(\boldsymbol{\Phi}) \neq 0$ for strictly increasing nodes `x`. -/
theorem det_rbfMatrix_ne_zero_of_strictMono {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    (rbfMatrix x).det ≠ 0 :=
  (isUnit_det_rbfMatrix_of_strictMono hx).ne_zero

/-- Unconditional invertibility of `rbfMatrix x` for any strictly increasing node sequence `x`. -/
theorem isUnit_rbfMatrix_of_strictMono {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    IsUnit (rbfMatrix x) :=
  (Matrix.isUnit_iff_isUnit_det (rbfMatrix x)).mpr (isUnit_det_rbfMatrix_of_strictMono hx)

/-- Sharpness of distinct collocation nodes: if $i \neq j$ and $x_i = x_j$, then `rbfMatrix x` is
not invertible. -/
theorem not_isUnit_rbfMatrix_of_eq {N : ℕ} {x : Fin N → ℝ} {i j : Fin N}
    (hij : i ≠ j) (hxij : x i = x j) : ¬ IsUnit (rbfMatrix x) := by
  intro hu
  let v : Fin N → ℝ := Pi.single i 1 - Pi.single j 1
  have hv_mul : (rbfMatrix x).mulVec v = 0 := by
    ext k
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rbfMatrix_apply]
    rw [hxij, sub_self]
  have hinj := Matrix.mulVec_injective_of_isUnit hu
  rw [← Matrix.mulVec_zero (rbfMatrix x)] at hv_mul
  have hi : v i = 0 := congr_fun (hinj hv_mul) i
  simp [v, hij] at hi

/-- Radial basis interpolation coefficient vector $\boldsymbol{\alpha} = \boldsymbol{\Phi}^{-1}
\mathbf{b}$. -/
noncomputable def rbfInterpCoeffs {N : ℕ} (x bVec : Fin N → ℝ) : Fin N → ℝ :=
  (rbfMatrix x)⁻¹.mulVec bVec

/-- Definitional unfolding of `rbfInterpCoeffs`. -/
theorem rbfInterpCoeffs_def {N : ℕ} (x bVec : Fin N → ℝ) :
    rbfInterpCoeffs x bVec = (rbfMatrix x)⁻¹.mulVec bVec := by rfl

/-- Pointwise evaluation of `rbfInterpCoeffs`. -/
@[simp, grind =]
theorem rbfInterpCoeffs_apply {N : ℕ} (x bVec : Fin N → ℝ) (j : Fin N) :
    rbfInterpCoeffs x bVec j = ((rbfMatrix x)⁻¹.mulVec bVec) j := by rfl

/-- Right-inverse identity $\boldsymbol{\Phi}(\boldsymbol{\Phi}^{-1}\mathbf{b}) = \mathbf{b}$ on
strictly increasing nodes. -/
@[simp]
theorem rbfMatrix_mulVec_rbfInterpCoeffs {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (bVec : Fin N → ℝ) : (rbfMatrix x).mulVec (rbfInterpCoeffs x bVec) = bVec := by
  rw [rbfInterpCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_rbfMatrix_of_strictMono hx), Matrix.one_mulVec]

/-- Left-inverse identity $\boldsymbol{\Phi}^{-1}(\boldsymbol{\Phi}\boldsymbol{\alpha}) =
\boldsymbol{\alpha}$ on strictly increasing nodes. -/
@[simp]
theorem rbfInterpCoeffs_rbfMatrix_mulVec {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (α : Fin N → ℝ) : rbfInterpCoeffs x ((rbfMatrix x).mulVec α) = α := by
  rw [rbfInterpCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_rbfMatrix_of_strictMono hx), Matrix.one_mulVec]

/-- Nodal interpolation identity `rbfExpansion x (rbfInterpCoeffs x bVec) (x i) = bVec i`. -/
theorem rbfExpansion_rbfInterpCoeffs_node {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (bVec : Fin N → ℝ) (i : Fin N) :
    rbfExpansion x (rbfInterpCoeffs x bVec) (x i) = bVec i := by
  rw [← rbfMatrix_mulVec_apply, rbfMatrix_mulVec_rbfInterpCoeffs hx]

/-- Unique solvability $\boldsymbol{\Phi}\boldsymbol{\alpha} = \mathbf{b} \iff \boldsymbol{\alpha} =
\boldsymbol{\Phi}^{-1}\mathbf{b}$ on strictly increasing nodes. -/
theorem rbfMatrix_mulVec_eq_iff {N : ℕ} {x α bVec : Fin N → ℝ} (hx : StrictMono x) :
    (rbfMatrix x).mulVec α = bVec ↔ α = rbfInterpCoeffs x bVec :=
  ⟨fun h ↦ by rw [← h, rbfInterpCoeffs_rbfMatrix_mulVec hx],
    fun h ↦ by rw [h, rbfMatrix_mulVec_rbfInterpCoeffs hx]⟩

/-- Boundary-supported coefficient vector reproducing a constant $c \in \mathbb{R}$ across $[a, b]$
in the linear radial basis span. -/
noncomputable def constRbfCoeffs (a b c : ℝ) (m : ℕ) : Fin (m + 2) → ℝ :=
  fun j ↦ if j = 0 ∨ j = Fin.last (m + 1) then c / (2 + b - a) else 0

/-- Definitional unfolding of `constRbfCoeffs`. -/
theorem constRbfCoeffs_def (a b c : ℝ) (m : ℕ) :
    constRbfCoeffs a b c m =
      fun j ↦ if j = 0 ∨ j = Fin.last (m + 1) then c / (2 + b - a) else 0 := by rfl

/-- Exact constant reproduction on $[a, b]$: `rbfExpansion x (constRbfCoeffs a b c m) y = c` for
every $y \in [a, b]$ on any `IsInteriorBoundaryGrid a b x`. -/
theorem rbfExpansion_constRbfCoeffs_eq {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (c : ℝ) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    rbfExpansion x (constRbfCoeffs a b c m) y = c := by
  have hint : ∀ r : Fin m,
      constRbfCoeffs a b c m (Fin.succ (Fin.castSucc r)) *
        linearRBF (x (Fin.succ (Fin.castSucc r))) y = 0 := fun r ↦ by
    have hne0 : Fin.succ (Fin.castSucc r) ≠ 0 := Fin.succ_ne_zero _
    have hnelast : Fin.succ (Fin.castSucc r) ≠ Fin.last (m + 1) := by
      intro h; have hval := congr_arg Fin.val h; simp [Fin.val_castSucc] at hval; omega
    simp [constRbfCoeffs_def, hne0, hnelast]
  rw [rbfExpansion_apply, sum_fin_succ_succ_of_interior_zero hint]
  simp only [constRbfCoeffs_def, true_or, or_true, ↓reduceIte, hx.zero_eq, hx.last_eq,
    linearRBF_apply, abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonpos (sub_nonpos.mpr hy.2)]
  have hdenom : 2 + b - a ≠ 0 := by linarith [hx.lt]
  field_simp [hdenom]; ring

/-- `rbfInterpCoeffs x (fun _ ↦ c)` coincides with `constRbfCoeffs a b c m` on any
`IsInteriorBoundaryGrid a b x`. -/
theorem rbfInterpCoeffs_const_eq {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (c : ℝ) :
    rbfInterpCoeffs x (fun _ ↦ c) = constRbfCoeffs a b c m := by
  symm; rw [← rbfMatrix_mulVec_eq_iff hx.strictMono]; ext i; rw [rbfMatrix_mulVec_apply]
  exact rbfExpansion_constRbfCoeffs_eq hx c (hx.mem_Icc i)

/-- Every constant function on $[a, b]$ is reproduced identically by the linear radial basis
interpolant on any `IsInteriorBoundaryGrid a b x`. -/
theorem rbfExpansion_rbfInterpCoeffs_const {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (c : ℝ) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    rbfExpansion x (rbfInterpCoeffs x (fun _ ↦ c)) y = c := by
  rw [rbfInterpCoeffs_const_eq hx c]; exact rbfExpansion_constRbfCoeffs_eq hx c hy

/-! ## 2. Radial Basis Collocation Spatial Differentiation Matrix -/

/-- Off the center $x \neq x_j$, `linearRBF xj` has spatial derivative `Real.sign (x - xj)`. -/
theorem hasDerivAt_linearRBF {xj x : ℝ} (h : x ≠ xj) :
    HasDerivAt (linearRBF xj) (Real.sign (x - xj)) x := by
  have hfun : linearRBF xj = fun y ↦ 1 + 2 * laplaceFundamental xj y := by
    ext y; rw [linearRBF_apply, laplaceFundamental_apply]; ring
  have hd := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_laplaceFundamental h).const_mul 2)
  rw [hfun]; convert hd using 1; rw [laplaceFundamentalDeriv_apply]; ring

/-- Off the center $x \neq x_j$, `deriv (linearRBF xj) x = Real.sign (x - xj)`. -/
theorem deriv_linearRBF_of_ne {xj x : ℝ} (h : x ≠ xj) :
    deriv (linearRBF xj) x = Real.sign (x - xj) :=
  (hasDerivAt_linearRBF h).deriv

/-- Radial basis spatial derivative matrix $\boldsymbol{\Phi}_x$ with entries
$(\boldsymbol{\Phi}_x)_{ij} = \mathrm{sgn}(x_i - x_j)$. -/
noncomputable def rbfDerivMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.sign (x i - x j)

/-- Definitional unfolding of `rbfDerivMatrix`. -/
theorem rbfDerivMatrix_def {N : ℕ} (x : Fin N → ℝ) :
    rbfDerivMatrix x = Matrix.of fun i j ↦ Real.sign (x i - x j) := by rfl

/-- Entrywise evaluation of `rbfDerivMatrix`. -/
@[simp, grind =]
theorem rbfDerivMatrix_apply {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    rbfDerivMatrix x i j = Real.sign (x i - x j) := by rfl

/-- Zero diagonal $(\boldsymbol{\Phi}_x)_{ii} = 0$ of `rbfDerivMatrix`. -/
theorem rbfDerivMatrix_diag {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    rbfDerivMatrix x i i = 0 := by simp [rbfDerivMatrix_apply]

/-- Skew-symmetry $\boldsymbol{\Phi}_x^T = -\boldsymbol{\Phi}_x$ of `rbfDerivMatrix`. -/
theorem rbfDerivMatrix_transpose {N : ℕ} (x : Fin N → ℝ) :
    (rbfDerivMatrix x)ᵀ = -rbfDerivMatrix x := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, rbfDerivMatrix_apply]
  have hneg : x j - x i = -(x i - x j) := by ring
  rw [hneg, Real.sign_neg]

/-- Above the diagonal ($x_i < x_j$), `rbfDerivMatrix x i j = -1`. -/
theorem rbfDerivMatrix_of_lt {N : ℕ} {x : Fin N → ℝ} {i j : Fin N} (h : x i < x j) :
    rbfDerivMatrix x i j = -1 := by
  rw [rbfDerivMatrix_apply, Real.sign_of_neg (sub_neg.mpr h)]

/-- Below the diagonal ($x_j < x_i$), `rbfDerivMatrix x i j = 1`. -/
theorem rbfDerivMatrix_of_gt {N : ℕ} {x : Fin N → ℝ} {i j : Fin N} (h : x j < x i) :
    rbfDerivMatrix x i j = 1 := by
  rw [rbfDerivMatrix_apply, Real.sign_of_pos (sub_pos.mpr h)]

/-- Off-diagonal entries of `rbfDerivMatrix` equal `deriv (linearRBF (x j)) (x i)`. -/
theorem deriv_linearRBF_eq_rbfDerivMatrix {N : ℕ} {x : Fin N → ℝ} {i j : Fin N}
    (h : x i ≠ x j) : deriv (linearRBF (x j)) (x i) = rbfDerivMatrix x i j := by
  rw [deriv_linearRBF_of_ne h, rbfDerivMatrix_apply]

/-- Radial basis collocation spatial differentiation matrix
$\mathbf{D}_x = \boldsymbol{\Phi}_x \boldsymbol{\Phi}^{-1}$. -/
noncomputable def collocationDiffMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rbfDerivMatrix x * (rbfMatrix x)⁻¹

/-- Definitional unfolding of `collocationDiffMatrix`. -/
theorem collocationDiffMatrix_def {N : ℕ} (x : Fin N → ℝ) :
    collocationDiffMatrix x = rbfDerivMatrix x * (rbfMatrix x)⁻¹ := by rfl

/-- Right-multiplying `collocationDiffMatrix x` by `rbfMatrix x` recovers `rbfDerivMatrix x` on
strictly increasing grids. -/
@[simp]
theorem collocationDiffMatrix_mul_rbfMatrix {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    collocationDiffMatrix x * rbfMatrix x = rbfDerivMatrix x := by
  rw [collocationDiffMatrix_def,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_det_rbfMatrix_of_strictMono hx)]

/-- Collocation derivative identity $(\boldsymbol{\Phi}_x \boldsymbol{\Phi}^{-1})
(\boldsymbol{\Phi}\boldsymbol{\beta}) = \boldsymbol{\Phi}_x \boldsymbol{\beta}$ on strictly
increasing nodes. -/
theorem collocationDiffMatrix_mulVec_rbfMatrix_mulVec {N : ℕ} {x : Fin N → ℝ}
    (hx : StrictMono x) (β : Fin N → ℝ) :
    (collocationDiffMatrix x).mulVec ((rbfMatrix x).mulVec β) =
      (rbfDerivMatrix x).mulVec β := by
  rw [Matrix.mulVec_mulVec, collocationDiffMatrix_mul_rbfMatrix hx]

/-- Expresses `(collocationDiffMatrix x).mulVec uVec` via `rbfInterpCoeffs x uVec`. -/
theorem collocationDiffMatrix_mulVec_eq_rbfDerivMatrix_mulVec_rbfInterpCoeffs {N : ℕ}
    (x uVec : Fin N → ℝ) :
    (collocationDiffMatrix x).mulVec uVec =
      (rbfDerivMatrix x).mulVec (rbfInterpCoeffs x uVec) := by
  rw [collocationDiffMatrix_def, rbfInterpCoeffs_def, Matrix.mulVec_mulVec]

/-! ## 3. DRBEM Matrices and Continuous-to-Matrix Boundary Integral Equivalence -/

/-- Two-element boundary trace vector $[v_0, v_1]^T \in \mathbb{R}^2$ at endpoints $a$ and $b$. -/
def boundaryPair (v₀ v₁ : ℝ) : Fin 2 → ℝ := fun k ↦ if k = 0 then v₀ else v₁
/-- Definitional unfolding of `boundaryPair`. -/
theorem boundaryPair_def (v₀ v₁ : ℝ) :
    boundaryPair v₀ v₁ = fun k ↦ if k = 0 then v₀ else v₁ := by rfl
/-- Left-endpoint component `boundaryPair v₀ v₁ 0 = v₀`. -/
@[simp, grind =] theorem boundaryPair_zero (v₀ v₁ : ℝ) : boundaryPair v₀ v₁ 0 = v₀ := by rfl
/-- Right-endpoint component `boundaryPair v₀ v₁ 1 = v₁`. -/
@[simp, grind =] theorem boundaryPair_one (v₀ v₁ : ℝ) : boundaryPair v₀ v₁ 1 = v₁ := by rfl

/-- Single-layer boundary trace matrix $\mathbf{L}$ with rows $[-G(a, x_i),\, G(b, x_i)]$. -/
noncomputable def greenSingleLayerMatrix {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i k ↦ if k = 0 then -laplaceFundamental (x i) a else laplaceFundamental (x i) b
/-- Definitional unfolding of `greenSingleLayerMatrix`. -/
theorem greenSingleLayerMatrix_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    greenSingleLayerMatrix a b x = Matrix.of fun i k ↦
      if k = 0 then -laplaceFundamental (x i) a else laplaceFundamental (x i) b := by rfl
/-- First column `greenSingleLayerMatrix a b x i 0 = -G(a, x_i)`. -/
@[simp, grind =] theorem greenSingleLayerMatrix_zero {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    greenSingleLayerMatrix a b x i 0 = -laplaceFundamental (x i) a := by rfl
/-- Second column `greenSingleLayerMatrix a b x i 1 = G(b, x_i)`. -/
@[simp, grind =] theorem greenSingleLayerMatrix_one {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    greenSingleLayerMatrix a b x i 1 = laplaceFundamental (x i) b := by rfl

/-- Double-layer boundary trace matrix $\mathbf{H}$ with rows $[-G'(a, x_i),\, G'(b, x_i)]$. -/
noncomputable def greenDoubleLayerMatrix {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if k = 0 then -laplaceFundamentalDeriv (x i) a else laplaceFundamentalDeriv (x i) b
/-- Definitional unfolding of `greenDoubleLayerMatrix`. -/
theorem greenDoubleLayerMatrix_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    greenDoubleLayerMatrix a b x = Matrix.of fun i k ↦
      if k = 0 then -laplaceFundamentalDeriv (x i) a
      else laplaceFundamentalDeriv (x i) b := by rfl
/-- First column `greenDoubleLayerMatrix a b x i 0 = -G'(a, x_i)`. -/
@[simp, grind =] theorem greenDoubleLayerMatrix_zero {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    greenDoubleLayerMatrix a b x i 0 = -laplaceFundamentalDeriv (x i) a := by rfl
/-- Second column `greenDoubleLayerMatrix a b x i 1 = G'(b, x_i)`. -/
@[simp, grind =] theorem greenDoubleLayerMatrix_one {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    greenDoubleLayerMatrix a b x i 1 = laplaceFundamentalDeriv (x i) b := by rfl

/-- Particular-solution derivative boundary matrix $\boldsymbol{\Psi}_x$ with columns
$[\psi_j'(a),\, \psi_j'(b)]^T$. -/
noncomputable def particularDerivBoundaryMatrix {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun k j ↦ if k = 0 then rbfParticularDeriv (x j) a else rbfParticularDeriv (x j) b
/-- Definitional unfolding of `particularDerivBoundaryMatrix`. -/
theorem particularDerivBoundaryMatrix_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    particularDerivBoundaryMatrix a b x = Matrix.of fun k j ↦
      if k = 0 then rbfParticularDeriv (x j) a else rbfParticularDeriv (x j) b := by rfl
/-- First row `particularDerivBoundaryMatrix a b x 0 j = ψ_j'(a)`. -/
@[simp, grind =]
theorem particularDerivBoundaryMatrix_zero {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    particularDerivBoundaryMatrix a b x 0 j = rbfParticularDeriv (x j) a := by rfl
/-- Second row `particularDerivBoundaryMatrix a b x 1 j = ψ_j'(b)`. -/
@[simp, grind =]
theorem particularDerivBoundaryMatrix_one {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    particularDerivBoundaryMatrix a b x 1 j = rbfParticularDeriv (x j) b := by rfl

/-- Particular-solution boundary matrix $\boldsymbol{\Psi}$ with columns
$[\psi_j(a),\, \psi_j(b)]^T$. -/
noncomputable def particularBoundaryMatrix {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun k j ↦ if k = 0 then rbfParticular (x j) a else rbfParticular (x j) b
/-- Definitional unfolding of `particularBoundaryMatrix`. -/
theorem particularBoundaryMatrix_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    particularBoundaryMatrix a b x = Matrix.of fun k j ↦
      if k = 0 then rbfParticular (x j) a else rbfParticular (x j) b := by rfl
/-- First row `particularBoundaryMatrix a b x 0 j = ψ_j(a)`. -/
@[simp, grind =]
theorem particularBoundaryMatrix_zero {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    particularBoundaryMatrix a b x 0 j = rbfParticular (x j) a := by rfl
/-- Second row `particularBoundaryMatrix a b x 1 j = ψ_j(b)`. -/
@[simp, grind =]
theorem particularBoundaryMatrix_one {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    particularBoundaryMatrix a b x 1 j = rbfParticular (x j) b := by rfl

/-- Jump-weighted nodal particular-solution matrix $\widetilde{\boldsymbol{\Psi}}$ with entries
$c(x_i)\,\psi_j(x_i)$. -/
noncomputable def particularJumpMatrix {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ boundaryJumpFactor a b (x i) * rbfParticular (x j) (x i)
/-- Definitional unfolding of `particularJumpMatrix`. -/
theorem particularJumpMatrix_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    particularJumpMatrix a b x =
      Matrix.of fun i j ↦ boundaryJumpFactor a b (x i) * rbfParticular (x j) (x i) := by rfl
/-- Entrywise evaluation of `particularJumpMatrix`. -/
@[simp, grind =]
theorem particularJumpMatrix_apply {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    particularJumpMatrix a b x i j =
      boundaryJumpFactor a b (x i) * rbfParticular (x j) (x i) := by rfl

/-- Combined dual reciprocity matrix
$\mathbf{D} = \mathbf{L}\boldsymbol{\Psi}_x - \mathbf{H}\boldsymbol{\Psi} +
\widetilde{\boldsymbol{\Psi}}$. -/
noncomputable def drbemMatrixD {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  greenSingleLayerMatrix a b x * particularDerivBoundaryMatrix a b x -
    greenDoubleLayerMatrix a b x * particularBoundaryMatrix a b x +
    particularJumpMatrix a b x
/-- Definitional unfolding of `drbemMatrixD`. -/
theorem drbemMatrixD_def {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    drbemMatrixD a b x =
      greenSingleLayerMatrix a b x * particularDerivBoundaryMatrix a b x -
        greenDoubleLayerMatrix a b x * particularBoundaryMatrix a b x +
        particularJumpMatrix a b x := by rfl

/-- Every entry $D_{ij}$ of `drbemMatrixD a b x` equals
`boundaryIntegralLHS a b (x i) (rbfParticular (x j))`. -/
@[simp, grind =]
theorem drbemMatrixD_apply {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    drbemMatrixD a b x i j = boundaryIntegralLHS a b (x i) (rbfParticular (x j)) := by
  rw [drbemMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, boundaryIntegralLHS_rbfParticular]
  simp only [greenSingleLayerMatrix_zero, greenSingleLayerMatrix_one,
    particularDerivBoundaryMatrix_zero, particularDerivBoundaryMatrix_one,
    greenDoubleLayerMatrix_zero, greenDoubleLayerMatrix_one,
    particularBoundaryMatrix_zero, particularBoundaryMatrix_one, particularJumpMatrix_apply]
  ring

/-- Jump-weighted nodal vector $i \mapsto c(x_i) u_i$. -/
noncomputable def weightedNodalVec {N : ℕ} (a b : ℝ) (x uVec : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ boundaryJumpFactor a b (x i) * uVec i
/-- Definitional unfolding of `weightedNodalVec`. -/
theorem weightedNodalVec_def {N : ℕ} (a b : ℝ) (x uVec : Fin N → ℝ) :
    weightedNodalVec a b x uVec = fun i ↦ boundaryJumpFactor a b (x i) * uVec i := by rfl
/-- Entrywise evaluation of `weightedNodalVec`. -/
@[simp, grind =]
theorem weightedNodalVec_apply {N : ℕ} (a b : ℝ) (x uVec : Fin N → ℝ) (i : Fin N) :
    weightedNodalVec a b x uVec i = boundaryJumpFactor a b (x i) * uVec i := by rfl

/-- Row `i` of $\mathbf{L}[u'(a), u'(b)]^T - \mathbf{H}[u(a), u(b)]^T + \mathbf{c} \odot
\mathbf{u}$ equals `boundaryIntegralLHS a b (x i) u`. -/
theorem drbemLHS_apply {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (u : ℝ → ℝ) (i : Fin N) :
    ((greenSingleLayerMatrix a b x).mulVec (boundaryPair (deriv u a) (deriv u b)) -
        (greenDoubleLayerMatrix a b x).mulVec (boundaryPair (u a) (u b)) +
        weightedNodalVec a b x (fun k ↦ u (x k))) i =
      boundaryIntegralLHS a b (x i) u := by
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    greenSingleLayerMatrix_zero, greenSingleLayerMatrix_one, greenDoubleLayerMatrix_zero,
    greenDoubleLayerMatrix_one, boundaryPair_zero, boundaryPair_one, weightedNodalVec_apply,
    boundaryIntegralLHS_apply]
  ring

/-- Exact equivalence between the matrix DRBEM system and the collocated boundary integral
equations at all nodes $x_i$. -/
theorem drbemMatrixSystem_iff_boundaryIntegralEq {N : ℕ} (a b : ℝ) (x α : Fin N → ℝ) (u : ℝ → ℝ) :
    (greenSingleLayerMatrix a b x).mulVec (boundaryPair (deriv u a) (deriv u b)) -
        (greenDoubleLayerMatrix a b x).mulVec (boundaryPair (u a) (u b)) +
        weightedNodalVec a b x (fun k ↦ u (x k)) =
      (drbemMatrixD a b x).mulVec α ↔
      ∀ i : Fin N,
        boundaryIntegralLHS a b (x i) u =
          ∑ j : Fin N, boundaryIntegralLHS a b (x i) (rbfParticular (x j)) * α j := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [drbemLHS_apply, Matrix.mulVec, dotProduct]; simp only [drbemMatrixD_apply]

/-- Assembles boundary values `ua`, `ub` and interior nodal values `uIn : Fin m → ℝ` into
$[u_a, \mathbf{u}_{\mathrm{in}}, u_b]^T \in \mathbb{R}^{m + 2}$. -/
def assembleNodal {m : ℕ} (ua ub : ℝ) (uIn : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.lastCases ub (Fin.cases ua uIn)

/-- Definitional unfolding of `assembleNodal`. -/
theorem assembleNodal_def {m : ℕ} (ua ub : ℝ) (uIn : Fin m → ℝ) :
    assembleNodal ua ub uIn = Fin.lastCases ub (Fin.cases ua uIn) := by rfl

/-- Left-boundary evaluation `assembleNodal ua ub uIn 0 = ua`. -/
@[simp, grind =]
theorem assembleNodal_zero {m : ℕ} (ua ub : ℝ) (uIn : Fin m → ℝ) :
    assembleNodal ua ub uIn 0 = ua := by
  rw [assembleNodal_def]
  change Fin.lastCases ub (Fin.cases ua uIn) (0 : Fin (m + 1)).castSucc = ua
  rw [Fin.lastCases_castSucc, Fin.cases_zero]

/-- Interior-node evaluation `assembleNodal ua ub uIn (Fin.succ (Fin.castSucc k)) = uIn k`. -/
@[simp, grind =]
theorem assembleNodal_interior {m : ℕ} (ua ub : ℝ) (uIn : Fin m → ℝ) (k : Fin m) :
    assembleNodal ua ub uIn (Fin.succ (Fin.castSucc k)) = uIn k := by
  have heq : Fin.succ (Fin.castSucc k) = (Fin.succ k).castSucc := by ext; simp [Fin.val_castSucc]
  rw [heq, assembleNodal_def]
  change Fin.lastCases ub (Fin.cases ua uIn) k.succ.castSucc = uIn k
  rw [Fin.lastCases_castSucc, Fin.cases_succ]

/-- Right-boundary evaluation `assembleNodal ua ub uIn (Fin.last (m + 1)) = ub`. -/
@[simp, grind =]
theorem assembleNodal_last {m : ℕ} (ua ub : ℝ) (uIn : Fin m → ℝ) :
    assembleNodal ua ub uIn (Fin.last (m + 1)) = ub := by
  rw [assembleNodal_def]
  change Fin.lastCases ub (Fin.cases ua uIn) (Fin.last (m + 1)) = ub
  rw [Fin.lastCases_last]

/-- Reassembling the boundary and interior entries of `v : Fin (m + 2) → ℝ` recovers `v`. -/
theorem assembleNodal_eta {m : ℕ} (v : Fin (m + 2) → ℝ) :
    assembleNodal (v 0) (v (Fin.last (m + 1))) (fun k ↦ v (Fin.succ (Fin.castSucc k))) = v := by
  ext i
  refine Fin.lastCases (assembleNodal_last _ _ _) (fun j ↦ ?_) i
  refine Fin.cases (assembleNodal_zero _ _ _) (fun k ↦ ?_) j
  have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
  rw [heq, assembleNodal_interior]

/-- On an `IsInteriorBoundaryGrid`, `weightedNodalVec` evaluates to $\frac{1}{2} u_a$ at `0`. -/
theorem weightedNodalVec_assembleNodal_zero {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (ua ub : ℝ) (uIn : Fin m → ℝ) :
    weightedNodalVec a b x (assembleNodal ua ub uIn) 0 = (1 / 2 : ℝ) * ua := by
  rw [weightedNodalVec_apply, hx.boundaryJumpFactor_zero, assembleNodal_zero]

/-- On an `IsInteriorBoundaryGrid`, `weightedNodalVec` evaluates to `uIn k` at interior nodes. -/
theorem weightedNodalVec_assembleNodal_interior {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (ua ub : ℝ) (uIn : Fin m → ℝ) (k : Fin m) :
    weightedNodalVec a b x (assembleNodal ua ub uIn) (Fin.succ (Fin.castSucc k)) = uIn k := by
  rw [weightedNodalVec_apply, hx.boundaryJumpFactor_interior k, assembleNodal_interior, one_mul]

/-- On an `IsInteriorBoundaryGrid`, `weightedNodalVec` evaluates to $\frac{1}{2} u_b$ at
`Fin.last (m + 1)`. -/
theorem weightedNodalVec_assembleNodal_last {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (ua ub : ℝ) (uIn : Fin m → ℝ) :
    weightedNodalVec a b x (assembleNodal ua ub uIn) (Fin.last (m + 1)) = (1 / 2 : ℝ) * ub := by
  rw [weightedNodalVec_apply, hx.boundaryJumpFactor_last, assembleNodal_last]

/-- On an `IsInteriorBoundaryGrid`, `weightedNodalVec a b x (assembleNodal ua ub uIn)` equals
$[\frac{1}{2}u_a,\, \mathbf{u}_{\mathrm{in}},\, \frac{1}{2}u_b]^T$. -/
theorem weightedNodalVec_assembleNodal_eq {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (ua ub : ℝ) (uIn : Fin m → ℝ) :
    weightedNodalVec a b x (assembleNodal ua ub uIn) =
      assembleNodal ((1 / 2 : ℝ) * ua) ((1 / 2 : ℝ) * ub) uIn := by
  rw [← assembleNodal_eta (weightedNodalVec a b x (assembleNodal ua ub uIn)),
    weightedNodalVec_assembleNodal_zero hx, weightedNodalVec_assembleNodal_last hx]
  congr 1; ext k; exact weightedNodalVec_assembleNodal_interior hx ua ub uIn k

/-- Continuous-to-matrix DRBEM bridge: any classical parabolic solution whose Poisson source
$y \mapsto b(y, t)$ lies in the linear radial basis interpolant span on $[a, b]$ at interior time
$t \in (0, T)$ satisfies the exact matrix boundary element system with
$\mathbf{D}\boldsymbol{\Phi}^{-1}\mathbf{b}(t)$. -/
theorem IsClassicalParabolicSolutionOn.drbemMatrixEq {m : ℕ} {a b T t : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x : Fin (m + 2) → ℝ}
    (hsol : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    (hx : IsInteriorBoundaryGrid a b x) (ht : t ∈ Set.Ioo 0 T) (hμ : μ t ≠ 0)
    (hb : ∀ y ∈ Set.Icc a b,
      inhomogeneousSource ν μ η F u y t =
        rbfExpansion x (rbfInterpCoeffs x (fun j ↦ inhomogeneousSource ν μ η F u (x j) t)) y) :
    (greenSingleLayerMatrix a b x).mulVec (boundaryPair (spaceDeriv u a t) (spaceDeriv u b t)) -
        (greenDoubleLayerMatrix a b x).mulVec (boundaryPair (g₁ t) (g₂ t)) +
        weightedNodalVec a b x (fun i ↦ u (x i) t) =
      (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
        (fun j ↦ inhomogeneousSource ν μ η F u (x j) t) := by
  have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  rw [← Matrix.mulVec_mulVec, ← rbfInterpCoeffs_def,
    ← hsol.left_bc_eq ht_icc, ← hsol.right_bc_eq ht_icc, spaceDeriv_apply, spaceDeriv_apply,
    drbemMatrixSystem_iff_boundaryIntegralEq (u := fun z ↦ u z t)]
  intro i
  have hIoo : Set.EqOn (deriv (deriv fun z ↦ u z t))
      (rbfExpansion x (rbfInterpCoeffs x (fun j ↦ inhomogeneousSource ν μ η F u (x j) t)))
      (Set.Ioo a b) := fun y hy ↦ by
    rw [← spaceLaplacian_apply, hsol.spaceLaplacian_eq_inhomogeneousSource hy ht hμ,
      hb y (Set.Ioo_subset_Icc_self hy)]
  have hIcc : Set.EqOn (deriv (deriv fun z ↦ u z t))
      (rbfExpansion x (rbfInterpCoeffs x (fun j ↦ inhomogeneousSource ν μ η F u (x j) t)))
      (Set.Icc a b) :=
    hIoo.of_subset_closure (hsol.continuousOn_spaceLaplacian ht)
      (continuous_rbfExpansion _ _).continuousOn Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hx.lt.ne])
  refine drbemBoundaryIntegralEq hx.lt (hx.mem_Icc i)
    (hsol.continuousOn_space ht_icc) (hsol.continuousOn_spaceDeriv ht)
    (hsol.continuousOn_spaceLaplacian ht)
    (fun y hy ↦ ⟨hsol.differentiableAt_space hy ht,
      hsol.differentiableAt_spaceDeriv hy ht⟩)
    (fun y hy ↦ hIcc hy)

/-- Unconditional spatial exactness of DRBEM for quadratic diffusion: because constant sources lie
in the exact span of linear radial basis functions on $[a, b]$, the evolving quadratic heat
solution $u(y, t) = y^2 + 2\kappa t$ ($\kappa \neq 0$) satisfies the discrete matrix DRBEM equation
with zero spatial discretization error on every `IsInteriorBoundaryGrid a b x`. -/
theorem drbemMatrixEq_quadratic_exact {m : ℕ} {a b T t κ : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (_ht : t ∈ Set.Icc 0 T) (_hκ : κ ≠ 0) (_F : ℝ → ℝ) :
    (greenSingleLayerMatrix a b x).mulVec (boundaryPair (2 * a) (2 * b)) -
        (greenDoubleLayerMatrix a b x).mulVec
          (boundaryPair (a ^ 2 + 2 * κ * t) (b ^ 2 + 2 * κ * t)) +
        weightedNodalVec a b x (fun i ↦ (x i) ^ 2 + 2 * κ * t) =
      (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec (fun _ ↦ 2) := by
  rw [← Matrix.mulVec_mulVec, ← rbfInterpCoeffs_def]
  let g : ℝ → ℝ := fun y ↦ y ^ 2 + 2 * κ * t
  have hg_diff : ∀ y, HasDerivAt g (2 * y) y := fun y ↦ by
    simpa [g] using (hasDerivAt_pow 2 y).fun_add (hasDerivAt_const y (2 * κ * t))
  have hdg : deriv g = fun y ↦ 2 * y := funext fun y ↦ (hg_diff y).deriv
  have hdg_diff : ∀ y, HasDerivAt (deriv g) 2 y := fun y ↦ by
    rw [hdg]; simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hddg : deriv (deriv g) = fun _ ↦ 2 := funext fun y ↦ (hdg_diff y).deriv
  have hlhs_eq :
      (greenSingleLayerMatrix a b x).mulVec (boundaryPair (2 * a) (2 * b)) -
          (greenDoubleLayerMatrix a b x).mulVec
            (boundaryPair (a ^ 2 + 2 * κ * t) (b ^ 2 + 2 * κ * t)) +
          weightedNodalVec a b x (fun i ↦ (x i) ^ 2 + 2 * κ * t) =
        (greenSingleLayerMatrix a b x).mulVec (boundaryPair (deriv g a) (deriv g b)) -
          (greenDoubleLayerMatrix a b x).mulVec (boundaryPair (g a) (g b)) +
          weightedNodalVec a b x (fun i ↦ g (x i)) := by rw [hdg]
  rw [hlhs_eq, drbemMatrixSystem_iff_boundaryIntegralEq]
  intro i
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    change ContinuousOn (fun y : ℝ ↦ y ^ 2 + 2 * κ * t) (Set.Icc a b); fun_prop
  have hdg_cont : ContinuousOn (deriv g) (Set.Icc a b) := by rw [hdg]; fun_prop
  have hddg_cont : ContinuousOn (deriv (deriv g)) (Set.Icc a b) := by
    rw [hddg]; exact continuousOn_const
  refine drbemBoundaryIntegralEq hx.lt (hx.mem_Icc i) hg_cont hdg_cont hddg_cont
    (fun y _ ↦ ⟨(hg_diff y).differentiableAt, (hdg_diff y).differentiableAt⟩) (fun y hy ↦ ?_)
  rw [hddg]; exact (rbfExpansion_rbfInterpCoeffs_const hx 2 hy).symm

/-! ## 4. Semi-Implicit Time-Stepping, Predictor-Corrector Scheme, and Source Discrepancies -/

/-- Literal nodal source expression carrying the extra multiplicative factor `u x t` before
`F (u x t)` printed in the matrix-form source display. -/
noncomputable def literalPaperNodalSource (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t - (η t / μ t) * (u x t * F (u x t))

/-- Curried unfolding equation for `literalPaperNodalSource`. -/
theorem literalPaperNodalSource_def (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    literalPaperNodalSource ν μ η F u = fun x t ↦
      timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t -
        (η t / μ t) * (u x t * F (u x t)) := by rfl

/-- Pointwise evaluation of `literalPaperNodalSource`. -/
@[simp, grind =]
theorem literalPaperNodalSource_apply (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    literalPaperNodalSource ν μ η F u x t =
      timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t -
        (η t / μ t) * (u x t * F (u x t)) := by rfl

/-- Necessary and sufficient condition for `literalPaperNodalSource` to agree with
`inhomogeneousSource`. -/
theorem literalPaperNodalSource_eq_inhomogeneousSource_iff (ν μ η F : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    literalPaperNodalSource ν μ η F u x t = inhomogeneousSource ν μ η F u x t ↔
      μ t = 0 ∨ η t = 0 ∨ u x t = 1 ∨ F (u x t) = 0 := by
  rw [literalPaperNodalSource_apply, inhomogeneousSource_apply]
  have hdiff :
      (timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t -
          (η t / μ t) * (u x t * F (u x t)) =
        timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t -
          (η t / μ t) * F (u x t)) ↔
        (η t / μ t) * ((u x t - 1) * F (u x t)) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiff, mul_eq_zero, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]; tauto

/-- Whenever $\mu(t) \neq 0$, $\eta(t) \neq 0$, $u(x, t) \neq 1$, and $F(u(x, t)) \neq 0$,
`literalPaperNodalSource` disagrees with `inhomogeneousSource`. -/
theorem literalPaperNodalSource_ne_inhomogeneousSource {ν μ η F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hμ : μ t ≠ 0) (hη : η t ≠ 0) (hu1 : u x t ≠ 1) (hFu : F (u x t) ≠ 0) :
    literalPaperNodalSource ν μ η F u x t ≠ inhomogeneousSource ν μ η F u x t := by
  rw [ne_eq, literalPaperNodalSource_eq_inhomogeneousSource_iff]; tauto

/-- Smooth classical-solution counterexample: on the classic Fisher logistic solution
$u(x, t) = (1 + e^{-t})^{-1}$ at $t = 0$, $u_{xx}(x, 0) = 0$ equals `inhomogeneousSource`, whereas
`literalPaperNodalSource` evaluates to $1 / 8 \neq u_{xx}(x, 0)$. -/
theorem literalPaperNodalSource_logisticFisher_ne_spaceLaplacian (x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun _ t ↦ (1 + Real.exp (-t))⁻¹
    inhomogeneousSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 =
        spaceLaplacian u x 0 ∧
      literalPaperNodalSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 = 1 / 8 ∧
      literalPaperNodalSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 ≠
        spaceLaplacian u x 0 := by
  let u : ℝ → ℝ → ℝ := fun _ t ↦ (1 + Real.exp (-t))⁻¹
  have hpos : (1 : ℝ) + Real.exp (-0) ≠ 0 := by positivity
  have hdt : HasDerivAt (fun s ↦ u x s) (1 / 4) 0 := by
    have hexp : HasDerivAt (fun s ↦ 1 + Real.exp (-s)) (-Real.exp (-0)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (((hasDerivAt_id' (0 : ℝ)).fun_neg).exp)
    convert hexp.fun_inv hpos using 1
    norm_num
  have hlap0 : spaceLaplacian u x 0 = 0 :=
    spaceLaplacian_const (fun t ↦ (1 + Real.exp (-t))⁻¹) x 0
  have hu0 : u x 0 = 1 / 2 := by change (1 + Real.exp (-0))⁻¹ = 1 / 2; norm_num
  have hsrc : inhomogeneousSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 = 0 := by
    rw [inhomogeneousSource_apply, HasDerivAt.timeDeriv_eq hdt, hu0, fisherReaction_apply]
    norm_num
  have hlit :
      literalPaperNodalSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 = 1 / 8 := by
    have hdiff :
        literalPaperNodalSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 -
          inhomogeneousSource (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x 0 =
          (1 - u x 0) * fisherReaction (u x 0) := by
      rw [literalPaperNodalSource_apply, inhomogeneousSource_apply]; ring
    rw [hsrc, hu0, fisherReaction_apply] at hdiff; linarith
  refine ⟨by rw [hsrc, hlap0], hlit, ?_⟩
  rw [hlit, hlap0]; norm_num

/-- Repaired semi-implicit discrete source vector combining backward-Euler time differencing,
radial basis collocation differentiation, and reaction splitting $F = F_l + F_n$. -/
noncomputable def discreteSourceVec {N : ℕ} (τ νn μn ηn : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ (uCurr j - uPrev j) / (τ * μn) +
    (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
    (ηn / μn) * (Fl (uCurr j) + Fn (uTilde j))

/-- Definitional unfolding of `discreteSourceVec`. -/
theorem discreteSourceVec_def {N : ℕ} (τ νn μn ηn : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) :
    discreteSourceVec τ νn μn ηn Fl Fn x uPrev uCurr uTilde =
      fun j ↦ (uCurr j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
        (ηn / μn) * (Fl (uCurr j) + Fn (uTilde j)) := by rfl

/-- Entrywise evaluation of `discreteSourceVec`. -/
@[simp, grind =]
theorem discreteSourceVec_apply {N : ℕ} (τ νn μn ηn : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) (j : Fin N) :
    discreteSourceVec τ νn μn ηn Fl Fn x uPrev uCurr uTilde j =
      (uCurr j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
        (ηn / μn) * (Fl (uCurr j) + Fn (uTilde j)) := by rfl

/-- Fixed-point consistency of `discreteSourceVec` under `IsReactionSplitting F Fl Fn`. -/
theorem IsReactionSplitting.discreteSourceVec_fixedPoint {N : ℕ} {F Fl Fn : ℝ → ℝ}
    (hsplit : IsReactionSplitting F Fl Fn) (τ νn μn ηn : ℝ)
    (x uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    discreteSourceVec τ νn μn ηn Fl Fn x uPrev uCurr uCurr j =
      (uCurr j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
        (ηn / μn) * F (uCurr j) := by
  rw [discreteSourceVec_apply, hsplit.apply_eq]

/-- Literal discrete source vector printed with repeated linear reaction term
$F_l(\mathbf{u}^n) + F_l(\widetilde{\mathbf{u}})$ in place of
$F_l(\mathbf{u}^n) + F_n(\widetilde{\mathbf{u}})$. -/
noncomputable def literalPaperDiscreteSourceVec {N : ℕ} (τ νn μn ηn : ℝ) (Fl : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ (uCurr j - uPrev j) / (τ * μn) +
    (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
    (ηn / μn) * (Fl (uCurr j) + Fl (uTilde j))

/-- Definitional unfolding of `literalPaperDiscreteSourceVec`. -/
theorem literalPaperDiscreteSourceVec_def {N : ℕ} (τ νn μn ηn : ℝ) (Fl : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) :
    literalPaperDiscreteSourceVec τ νn μn ηn Fl x uPrev uCurr uTilde =
      fun j ↦ (uCurr j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
        (ηn / μn) * (Fl (uCurr j) + Fl (uTilde j)) := by rfl

/-- Entrywise evaluation of `literalPaperDiscreteSourceVec`. -/
@[simp, grind =]
theorem literalPaperDiscreteSourceVec_apply {N : ℕ} (τ νn μn ηn : ℝ) (Fl : ℝ → ℝ)
    (x uPrev uCurr uTilde : Fin N → ℝ) (j : Fin N) :
    literalPaperDiscreteSourceVec τ νn μn ηn Fl x uPrev uCurr uTilde j =
      (uCurr j - uPrev j) / (τ * μn) +
        (νn / μn) * (collocationDiffMatrix x).mulVec uCurr j -
        (ηn / μn) * (Fl (uCurr j) + Fl (uTilde j)) := by rfl

/-- Entrywise discrepancy between `literalPaperDiscreteSourceVec` and `discreteSourceVec`. -/
theorem literalPaperDiscreteSourceVec_sub_discreteSourceVec {N : ℕ} (τ νn μn ηn : ℝ)
    (Fl Fn : ℝ → ℝ) (x uPrev uCurr uTilde : Fin N → ℝ) (j : Fin N) :
    literalPaperDiscreteSourceVec τ νn μn ηn Fl x uPrev uCurr uTilde j -
      discreteSourceVec τ νn μn ηn Fl Fn x uPrev uCurr uTilde j =
      (ηn / μn) * (Fn (uTilde j) - Fl (uTilde j)) := by
  rw [literalPaperDiscreteSourceVec_apply, discreteSourceVec_apply]; ring

/-- On `uniformGrid (-1) 1 m`, the repaired `discreteSourceVec` for the Allen–Cahn splitting
$F_l(u) = u$, $F_n(u) = -u^3$ vanishes identically at $\mathbf{u} \equiv 1$. -/
theorem discreteSourceVec_allenCahn_const_one_eq_zero (m : ℕ) (τ : ℝ) :
    discreteSourceVec τ 0 1 1 (fun u ↦ u) (fun u ↦ -u ^ 3)
      (uniformGrid (-1) 1 m) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  ext j; rw [discreteSourceVec_apply, Pi.zero_apply]; norm_num

/-- On the Allen–Cahn equilibrium $\mathbf{u} \equiv 1$ over `uniformGrid (-1) 1 m`,
`literalPaperDiscreteSourceVec` evaluates to the constant vector $-2$. -/
theorem literalPaperDiscreteSourceVec_allenCahn_const_one (m : ℕ) (τ : ℝ) :
    literalPaperDiscreteSourceVec τ 0 1 1 (fun u ↦ u)
      (uniformGrid (-1) 1 m) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = fun _ ↦ -2 := by
  ext j; rw [literalPaperDiscreteSourceVec_apply]; norm_num

/-- Counterexample on `uniformGrid (-1) 1 m` showing that repeating $F_l$ in place of $F_n$ fails
to preserve the exact steady state $\mathbf{u} \equiv 1$ of the Allen–Cahn equation. -/
theorem literalPaperDiscreteSourceVec_allenCahn_const_one_ne_zero (m : ℕ) (τ : ℝ) :
    literalPaperDiscreteSourceVec τ 0 1 1 (fun u ↦ u)
      (uniformGrid (-1) 1 m) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ≠ 0 := by
  rw [literalPaperDiscreteSourceVec_allenCahn_const_one]
  intro h; have h0 := congr_fun h 0; norm_num at h0

/-- Single linearized predictor-corrector step at frozen iterate `uTilde`. -/
def IsPredictorCorrectorLinearStep {m : ℕ} (a b τ νn μn ηn ua ub : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev uTilde : Fin (m + 2) → ℝ) (uxa uxb : ℝ) (uIn : Fin m → ℝ) : Prop :=
  let uCurr := assembleNodal ua ub uIn
  (greenSingleLayerMatrix a b x).mulVec (boundaryPair uxa uxb) -
      (greenDoubleLayerMatrix a b x).mulVec (boundaryPair ua ub) +
      weightedNodalVec a b x uCurr =
    (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
      (discreteSourceVec τ νn μn ηn Fl Fn x uPrev uCurr uTilde)

/-- Definitional unfolding of `IsPredictorCorrectorLinearStep`. -/
theorem isPredictorCorrectorLinearStep_def {m : ℕ} (a b τ νn μn ηn ua ub : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev uTilde : Fin (m + 2) → ℝ) (uxa uxb : ℝ) (uIn : Fin m → ℝ) :
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn =
      ((greenSingleLayerMatrix a b x).mulVec (boundaryPair uxa uxb) -
          (greenDoubleLayerMatrix a b x).mulVec (boundaryPair ua ub) +
          weightedNodalVec a b x (assembleNodal ua ub uIn) =
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
          (discreteSourceVec τ νn μn ηn Fl Fn x uPrev (assembleNodal ua ub uIn) uTilde)) := by rfl

/-- Logical characterization of `IsPredictorCorrectorLinearStep`. -/
@[simp, grind =]
theorem isPredictorCorrectorLinearStep_iff {m : ℕ} {a b τ νn μn ηn ua ub : ℝ} {Fl Fn : ℝ → ℝ}
    {x uPrev uTilde : Fin (m + 2) → ℝ} {uxa uxb : ℝ} {uIn : Fin m → ℝ} :
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn ↔
      (greenSingleLayerMatrix a b x).mulVec (boundaryPair uxa uxb) -
          (greenDoubleLayerMatrix a b x).mulVec (boundaryPair ua ub) +
          weightedNodalVec a b x (assembleNodal ua ub uIn) =
        (drbemMatrixD a b x * (rbfMatrix x)⁻¹).mulVec
          (discreteSourceVec τ νn μn ηn Fl Fn x uPrev (assembleNodal ua ub uIn) uTilde) := by rfl

/-- Full nonlinear semi-implicit DRBEM time-step equation (`uTilde = assembleNodal ua ub uIn`). -/
def IsDRBEMTimeStepSolution {m : ℕ} (a b τ νn μn ηn ua ub : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev : Fin (m + 2) → ℝ) (uxa uxb : ℝ) (uIn : Fin m → ℝ) : Prop :=
  IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev
    (assembleNodal ua ub uIn) uxa uxb uIn

/-- Definitional unfolding of `IsDRBEMTimeStepSolution`. -/
theorem isDRBEMTimeStepSolution_def {m : ℕ} (a b τ νn μn ηn ua ub : ℝ) (Fl Fn : ℝ → ℝ)
    (x uPrev : Fin (m + 2) → ℝ) (uxa uxb : ℝ) (uIn : Fin m → ℝ) :
    IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev uxa uxb uIn =
      IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev
        (assembleNodal ua ub uIn) uxa uxb uIn := by rfl

/-- Logical characterization of `IsDRBEMTimeStepSolution`. -/
@[simp, grind =]
theorem isDRBEMTimeStepSolution_iff {m : ℕ} {a b τ νn μn ηn ua ub : ℝ} {Fl Fn : ℝ → ℝ}
    {x uPrev : Fin (m + 2) → ℝ} {uxa uxb : ℝ} {uIn : Fin m → ℝ} :
    IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev uxa uxb uIn ↔
      IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev
        (assembleNodal ua ub uIn) uxa uxb uIn := by rfl

/-- Equivalence between `IsPredictorCorrectorLinearStep` and `IsDRBEMTimeStepSolution` at fixed
points `uTilde = assembleNodal ua ub uIn`. -/
theorem isPredictorCorrectorLinearStep_iff_isDRBEMTimeStepSolution_of_eq {m : ℕ}
    {a b τ νn μn ηn ua ub : ℝ} {Fl Fn : ℝ → ℝ} {x uPrev uTilde : Fin (m + 2) → ℝ}
    {uxa uxb : ℝ} {uIn : Fin m → ℝ} (hfp : uTilde = assembleNodal ua ub uIn) :
    IsPredictorCorrectorLinearStep a b τ νn μn ηn ua ub Fl Fn x uPrev uTilde uxa uxb uIn ↔
      IsDRBEMTimeStepSolution a b τ νn μn ηn ua ub Fl Fn x uPrev uxa uxb uIn := by
  rw [hfp, isDRBEMTimeStepSolution_iff]

/-- Non-vacuous $m$-node nonlinear reaction witness: for every $m \in \mathbb{N}$ and $\tau \in
\mathbb{R}$, the equilibrium $u \equiv 1$ with zero boundary flux satisfies
`IsDRBEMTimeStepSolution` for the Allen–Cahn splitting on `uniformGrid (-1) 1 m`. -/
theorem isDRBEMTimeStepSolution_allenCahn_steady_one (m : ℕ) (τ : ℝ) :
    IsDRBEMTimeStepSolution (-1) 1 τ 0 1 1 1 1 (fun u ↦ u) (fun u ↦ -u ^ 3)
      (uniformGrid (-1) 1 m) (fun _ ↦ 1) 0 0 (fun _ ↦ 1) := by
  rw [isDRBEMTimeStepSolution_iff, isPredictorCorrectorLinearStep_iff]
  have heta : assembleNodal (1 : ℝ) 1 (fun _ : Fin m ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    assembleNodal_eta (fun _ ↦ 1)
  rw [heta, discreteSourceVec_allenCahn_const_one_eq_zero, Matrix.mulVec_zero]
  have hgrid : IsInteriorBoundaryGrid (-1) 1 (uniformGrid (-1) 1 m) :=
    isInteriorBoundaryGrid_uniformGrid m (by norm_num)
  ext i; rw [Pi.zero_apply]
  have hlhs := drbemLHS_apply (-1) 1 (uniformGrid (-1) 1 m) (fun _ : ℝ ↦ (1 : ℝ)) i
  simp only [deriv_const] at hlhs
  rw [hlhs, boundaryIntegralLHS_eq_integral_of_contDiff hgrid.lt (hgrid.mem_Icc i) contDiff_const]
  have hd2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := by ext y; simp
  rw [hd2]; simp

/-- Non-vacuous spatially curved, temporally evolving $m$-node witness: for every $m \in
\mathbb{N}$, grid `IsInteriorBoundaryGrid a b x`, $\kappa \neq 0$, and $\tau \neq 0$, the exact
quadratic diffusion solution $u(y, t) = y^2 + 2\kappa t$ satisfies `IsDRBEMTimeStepSolution`
between $t$ and $t + \tau$ without spatial or temporal truncation error. -/
theorem isDRBEMTimeStepSolution_quadraticHeat {m : ℕ} {a b t τ κ : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (hτ : τ ≠ 0) (hκ : κ ≠ 0) (Fl Fn : ℝ → ℝ) :
    IsDRBEMTimeStepSolution a b τ 0 κ 0
      (a ^ 2 + 2 * κ * (t + τ)) (b ^ 2 + 2 * κ * (t + τ)) Fl Fn x
      (fun j ↦ (x j) ^ 2 + 2 * κ * t) (2 * a) (2 * b)
      (fun k ↦ (x (Fin.succ (Fin.castSucc k))) ^ 2 + 2 * κ * (t + τ)) := by
  rw [isDRBEMTimeStepSolution_iff, isPredictorCorrectorLinearStep_iff]
  let uNext : Fin (m + 2) → ℝ := fun j ↦ (x j) ^ 2 + 2 * κ * (t + τ)
  have heta : assembleNodal (a ^ 2 + 2 * κ * (t + τ)) (b ^ 2 + 2 * κ * (t + τ))
      (fun k ↦ (x (Fin.succ (Fin.castSucc k))) ^ 2 + 2 * κ * (t + τ)) = uNext := by
    simpa only [uNext, hx.zero_eq, hx.last_eq] using assembleNodal_eta uNext
  rw [heta]
  have hsrc : discreteSourceVec τ 0 κ 0 Fl Fn x
      (fun j ↦ (x j) ^ 2 + 2 * κ * t) uNext uNext = fun _ ↦ 2 := by
    ext j; rw [discreteSourceVec_apply]; dsimp only [uNext]
    have hτκ : τ * κ ≠ 0 := mul_ne_zero hτ hκ
    field_simp [hκ, hτκ]; ring
  rw [hsrc, ← Matrix.mulVec_mulVec, ← rbfInterpCoeffs_def]
  let g : ℝ → ℝ := fun y ↦ y ^ 2 + 2 * κ * (t + τ)
  have hg_diff : ∀ y, HasDerivAt g (2 * y) y := fun y ↦ by
    simpa [g] using (hasDerivAt_pow 2 y).fun_add (hasDerivAt_const y (2 * κ * (t + τ)))
  have hdg : deriv g = fun y ↦ 2 * y := funext fun y ↦ (hg_diff y).deriv
  have hdg_diff : ∀ y, HasDerivAt (deriv g) 2 y := fun y ↦ by
    rw [hdg]; simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hddg : deriv (deriv g) = fun _ ↦ 2 := funext fun y ↦ (hdg_diff y).deriv
  have hlhs_eq :
      (greenSingleLayerMatrix a b x).mulVec (boundaryPair (2 * a) (2 * b)) -
          (greenDoubleLayerMatrix a b x).mulVec
            (boundaryPair (a ^ 2 + 2 * κ * (t + τ)) (b ^ 2 + 2 * κ * (t + τ))) +
          weightedNodalVec a b x uNext =
        (greenSingleLayerMatrix a b x).mulVec (boundaryPair (deriv g a) (deriv g b)) -
          (greenDoubleLayerMatrix a b x).mulVec (boundaryPair (g a) (g b)) +
          weightedNodalVec a b x (fun k ↦ g (x k)) := by rw [hdg]
  rw [hlhs_eq, drbemMatrixSystem_iff_boundaryIntegralEq]
  intro i
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    change ContinuousOn (fun y : ℝ ↦ y ^ 2 + 2 * κ * (t + τ)) (Set.Icc a b); fun_prop
  have hdg_cont : ContinuousOn (deriv g) (Set.Icc a b) := by rw [hdg]; fun_prop
  have hddg_cont : ContinuousOn (deriv (deriv g)) (Set.Icc a b) := by
    rw [hddg]; exact continuousOn_const
  refine drbemBoundaryIntegralEq hx.lt (hx.mem_Icc i) hg_cont hdg_cont hddg_cont
    (fun y _ ↦ ⟨(hg_diff y).differentiableAt, (hdg_diff y).differentiableAt⟩) (fun y hy ↦ ?_)
  rw [hddg]; exact (rbfExpansion_rbfInterpCoeffs_const hx 2 hy).symm

/-! ### Predictor-Corrector Contraction Convergence and Stopping Criterion -/

/-- Discrete $\ell_\infty$ supremum norm $\max_{0 \le j < N} |v_j|$ on $\mathbb{R}^N$ ($N \ge 1$).
-/
noncomputable def supVecNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j|

/-- Definitional unfolding of `supVecNorm`. -/
theorem supVecNorm_def {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    supVecNorm v = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by rfl

/-- Coordinatewise bound $|v_j| \le \|\mathbf{v}\|_\infty$. -/
theorem abs_le_supVecNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) (j : Fin N) :
    |v j| ≤ supVecNorm v :=
  Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)

/-- Universal property $\|\mathbf{v}\|_\infty \le C \iff \forall j,\, |v_j| \le C$. -/
theorem supVecNorm_le_iff {N : ℕ} [NeZero N] {v : Fin N → ℝ} {C : ℝ} :
    supVecNorm v ≤ C ↔ ∀ j : Fin N, |v j| ≤ C := by simp [supVecNorm_def]

/-- Nonnegativity $0 \le \|\mathbf{v}\|_\infty$. -/
theorem supVecNorm_nonneg {N : ℕ} [NeZero N] (v : Fin N → ℝ) : 0 ≤ supVecNorm v :=
  (abs_nonneg (v 0)).trans (abs_le_supVecNorm v 0)

/-- Zero vector norm $\|\mathbf{0}\|_\infty = 0$. -/
@[simp]
theorem supVecNorm_zero {N : ℕ} [NeZero N] : supVecNorm (0 : Fin N → ℝ) = 0 :=
  le_antisymm (supVecNorm_le_iff.mpr fun _ ↦ by simp) (supVecNorm_nonneg 0)

/-- Definite vanishing $\|\mathbf{v}\|_\infty = 0 \iff \mathbf{v} = \mathbf{0}$. -/
theorem supVecNorm_eq_zero_iff {N : ℕ} [NeZero N] {v : Fin N → ℝ} :
    supVecNorm v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun j ↦ abs_eq_zero.mp (le_antisymm (h ▸ abs_le_supVecNorm v j) (abs_nonneg _)),
    fun h ↦ h ▸ supVecNorm_zero⟩

/-- Symmetry $\|\mathbf{u} - \mathbf{v}\|_\infty = \|\mathbf{v} - \mathbf{u}\|_\infty$. -/
theorem supVecNorm_sub_comm {N : ℕ} [NeZero N] (u v : Fin N → ℝ) :
    supVecNorm (u - v) = supVecNorm (v - u) := by
  simp only [supVecNorm_def, Pi.sub_apply, abs_sub_comm]

/-- Subadditivity $\|\mathbf{u} + \mathbf{v}\|_\infty \le \|\mathbf{u}\|_\infty +
\|\mathbf{v}\|_\infty$. -/
theorem supVecNorm_add_le {N : ℕ} [NeZero N] (u v : Fin N → ℝ) :
    supVecNorm (u + v) ≤ supVecNorm u + supVecNorm v :=
  supVecNorm_le_iff.mpr fun j ↦
    (abs_add_le (u j) (v j)).trans (add_le_add (abs_le_supVecNorm u j) (abs_le_supVecNorm v j))

/-- Triangle inequality $\|\mathbf{u} - \mathbf{w}\|_\infty \le \|\mathbf{u} - \mathbf{v}\|_\infty +
\|\mathbf{v} - \mathbf{w}\|_\infty$. -/
theorem supVecNorm_sub_le {N : ℕ} [NeZero N] (u v w : Fin N → ℝ) :
    supVecNorm (u - w) ≤ supVecNorm (u - v) + supVecNorm (v - w) := by
  have h : u - w = (u - v) + (v - w) := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [h]; exact supVecNorm_add_le (u - v) (v - w)

private theorem supVecNorm_sub_eq_dist {N : ℕ} [NeZero N] (u v : Fin N → ℝ) :
    supVecNorm (u - v) = dist u v :=
  le_antisymm
    (supVecNorm_le_iff.mpr fun j ↦ by simpa [Real.dist_eq] using dist_le_pi_dist u v j)
    ((dist_pi_le_iff (supVecNorm_nonneg (u - v))).mpr fun j ↦ by
      simpa [Real.dist_eq] using abs_le_supVecNorm (u - v) j)

/-- Stopping criterion $\|\mathbf{u}^{n,l} - \mathbf{u}^{n,l-1}\|_\infty \le \varepsilon$ for the
inner predictor-corrector loop at time level $n$. -/
def SatisfiesStoppingCriterion {N : ℕ} [NeZero N] (ε : ℝ) (uCurr uPrevIter : Fin N → ℝ) : Prop :=
  supVecNorm (uCurr - uPrevIter) ≤ ε

/-- Definitional unfolding of `SatisfiesStoppingCriterion`. -/
theorem satisfiesStoppingCriterion_def {N : ℕ} [NeZero N] (ε : ℝ) (uCurr uPrevIter : Fin N → ℝ) :
    SatisfiesStoppingCriterion ε uCurr uPrevIter = (supVecNorm (uCurr - uPrevIter) ≤ ε) := by rfl

/-- Logical characterization of `SatisfiesStoppingCriterion`. -/
@[simp, grind =]
theorem satisfiesStoppingCriterion_iff {N : ℕ} [NeZero N] {ε : ℝ} {uCurr uPrevIter : Fin N → ℝ} :
    SatisfiesStoppingCriterion ε uCurr uPrevIter ↔ supVecNorm (uCurr - uPrevIter) ≤ ε := by rfl

/-- Coordinatewise reformulation of `SatisfiesStoppingCriterion`. -/
theorem satisfiesStoppingCriterion_iff_forall {N : ℕ} [NeZero N] {ε : ℝ}
    {uCurr uPrevIter : Fin N → ℝ} :
    SatisfiesStoppingCriterion ε uCurr uPrevIter ↔
      ∀ j : Fin N, |uCurr j - uPrevIter j| ≤ ε :=
  supVecNorm_le_iff

/-- Successive predictor-corrector difference bound
$\|\mathbf{u}^{n,l} - \mathbf{u}^{n,l-1}\|_\infty \le q^l \|\mathbf{u}^{n,0} -
\mathbf{u}^{n-1}\|_\infty$. -/
theorem supVecNorm_iterate_succ_sub_le {N : ℕ} [NeZero N] {q : ℝ}
    {stepMap : (Fin N → ℝ) → (Fin N → ℝ)} (hq0 : 0 ≤ q)
    (hcontract : ∀ u v : Fin N → ℝ, supVecNorm (stepMap u - stepMap v) ≤ q * supVecNorm (u - v))
    (uPrev : Fin N → ℝ) (l : ℕ) :
    supVecNorm (Nat.iterate stepMap (l + 1) uPrev - Nat.iterate stepMap l uPrev) ≤
      q ^ l * supVecNorm (stepMap uPrev - uPrev) := by
  induction l generalizing uPrev with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    calc
      supVecNorm (stepMap^[l + 1] (stepMap uPrev) - stepMap^[l] (stepMap uPrev))
          ≤ q ^ l * supVecNorm (stepMap (stepMap uPrev) - stepMap uPrev) := ih (stepMap uPrev)
      _ ≤ q ^ l * (q * supVecNorm (stepMap uPrev - uPrev)) :=
          mul_le_mul_of_nonneg_left (hcontract _ _) (pow_nonneg hq0 l)
      _ = q ^ (l + 1) * supVecNorm (stepMap uPrev - uPrev) := by ring

/-- Unique fixed point of a `q`-contractive predictor-corrector iteration operator `stepMap` in
`supVecNorm` ($0 \le q < 1$). -/
theorem existsUnique_fixedPoint_of_supVecNorm_contraction {N : ℕ} [NeZero N] {q : ℝ}
    {stepMap : (Fin N → ℝ) → (Fin N → ℝ)} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ u v : Fin N → ℝ, supVecNorm (stepMap u - stepMap v) ≤ q * supVecNorm (u - v)) :
    ∃! uStar : Fin N → ℝ, stepMap uStar = uStar := by
  let seq : ℕ → Fin N → ℝ := fun n ↦ stepMap^[n] 0
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric q (supVecNorm (stepMap 0 - 0)) hq1 fun n ↦ ?_
    rw [← supVecNorm_sub_eq_dist, supVecNorm_sub_comm]
    have hstep := supVecNorm_iterate_succ_sub_le hq0 hcontract 0 n
    linarith
  obtain ⟨uStar, huStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfp : stepMap uStar = uStar := by
    have htend_succ : Filter.Tendsto (fun n ↦ seq (n + 1)) Filter.atTop (𝓝 uStar) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr huStar
    have htend_dist : Filter.Tendsto (fun n ↦ dist (seq (n + 1)) (stepMap uStar))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp huStar).const_mul q)
      rw [← supVecNorm_sub_eq_dist, ← supVecNorm_sub_eq_dist]
      change supVecNorm (stepMap^[n + 1] 0 - stepMap uStar) ≤ q * supVecNorm (seq n - uStar)
      rw [Function.iterate_succ_apply']
      exact hcontract (seq n) uStar
    exact (tendsto_nhds_unique htend_succ (tendsto_iff_dist_tendsto_zero.mpr htend_dist)).symm
  refine ⟨uStar, hfp, fun u hu ↦ ?_⟩
  have hle : supVecNorm (u - uStar) ≤ q * supVecNorm (u - uStar) := by
    calc
      supVecNorm (u - uStar) = supVecNorm (stepMap u - stepMap uStar) := by rw [hu, hfp]
      _ ≤ q * supVecNorm (u - uStar) := hcontract u uStar
  have hzero : supVecNorm (u - uStar) = 0 :=
    le_antisymm (by nlinarith [supVecNorm_nonneg (u - uStar)]) (supVecNorm_nonneg (u - uStar))
  exact sub_eq_zero.mp (supVecNorm_eq_zero_iff.mp hzero)

/-- A priori geometric convergence rate of the predictor-corrector iterates
`Nat.iterate stepMap l uPrev` to the fixed point `uStar`:
$\|\mathbf{u}^{(l)} - \mathbf{u}^*\|_\infty \le \frac{q^l}{1 - q}\|\mathrm{stepMap}(\mathbf{u}_0) -
\mathbf{u}_0\|_\infty$. -/
theorem supVecNorm_iterate_sub_fixedPoint_le {N : ℕ} [NeZero N] {q : ℝ}
    {stepMap : (Fin N → ℝ) → (Fin N → ℝ)} {uStar : Fin N → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ u v : Fin N → ℝ, supVecNorm (stepMap u - stepMap v) ≤ q * supVecNorm (u - v))
    (hfp : stepMap uStar = uStar) (uPrev : Fin N → ℝ) (l : ℕ) :
    supVecNorm (Nat.iterate stepMap l uPrev - uStar) ≤
      q ^ l / (1 - q) * supVecNorm (stepMap uPrev - uPrev) := by
  let ul := Nat.iterate stepMap l uPrev
  have htri :
      supVecNorm (ul - uStar) ≤ supVecNorm (stepMap ul - ul) + q * supVecNorm (ul - uStar) :=
    calc
      supVecNorm (ul - uStar) ≤ supVecNorm (ul - stepMap ul) + supVecNorm (stepMap ul - uStar) :=
        supVecNorm_sub_le ul (stepMap ul) uStar
      _ = supVecNorm (stepMap ul - ul) + supVecNorm (stepMap ul - stepMap uStar) := by
        rw [supVecNorm_sub_comm ul (stepMap ul), hfp]
      _ ≤ supVecNorm (stepMap ul - ul) + q * supVecNorm (ul - uStar) :=
        add_le_add_right (hcontract ul uStar) _
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpost : supVecNorm (ul - uStar) ≤ supVecNorm (stepMap ul - ul) / (1 - q) :=
    (le_div_iff₀ h1q).mpr (by linarith)
  have hstep : supVecNorm (stepMap ul - ul) ≤ q ^ l * supVecNorm (stepMap uPrev - uPrev) := by
    simpa only [ul, Function.iterate_succ_apply'] using
      supVecNorm_iterate_succ_sub_le hq0 hcontract uPrev l
  calc
    supVecNorm (ul - uStar) ≤ supVecNorm (stepMap ul - ul) / (1 - q) := hpost
    _ ≤ (q ^ l * supVecNorm (stepMap uPrev - uPrev)) / (1 - q) :=
        div_le_div_of_nonneg_right hstep h1q.le
    _ = q ^ l / (1 - q) * supVecNorm (stepMap uPrev - uPrev) := by ring

/-- A posteriori error certificate from `SatisfiesStoppingCriterion`: whenever
$\|\mathbf{u}^{n,l} - \mathbf{u}^{n,l-1}\|_\infty \le \varepsilon$, the accepted iterate
$\mathrm{stepMap}(\mathbf{u}^{n,l-1})$ lies within $\frac{q}{1 - q}\varepsilon$ of $\mathbf{u}^*$.
-/
theorem supVecNorm_fixedPoint_le_of_stoppingCriterion {N : ℕ} [NeZero N] {q ε : ℝ}
    {stepMap : (Fin N → ℝ) → (Fin N → ℝ)} {uStar uPrevIter : Fin N → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ u v : Fin N → ℝ, supVecNorm (stepMap u - stepMap v) ≤ q * supVecNorm (u - v))
    (hfp : stepMap uStar = uStar)
    (hstop : SatisfiesStoppingCriterion ε (stepMap uPrevIter) uPrevIter) :
    supVecNorm (stepMap uPrevIter - uStar) ≤ q / (1 - q) * ε := by
  have h1 := supVecNorm_iterate_sub_fixedPoint_le hq0 hq1 hcontract hfp uPrevIter 1
  simp only [Function.iterate_one, pow_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hstop (div_nonneg hq0 (sub_nonneg.mpr hq1.le)))

/-- Finite-step termination of the predictor-corrector loop: for every contractive `stepMap`
($0 \le q < 1$), initial predictor `uPrev`, and tolerance $\varepsilon > 0$, there exists $L \in
\mathbb{N}$ beyond which every iterate satisfies `SatisfiesStoppingCriterion ε`. -/
theorem exists_stoppingCriterion_of_supVecNorm_contraction {N : ℕ} [NeZero N] {q ε : ℝ}
    {stepMap : (Fin N → ℝ) → (Fin N → ℝ)} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ u v : Fin N → ℝ, supVecNorm (stepMap u - stepMap v) ≤ q * supVecNorm (u - v))
    (hε : 0 < ε) (uPrev : Fin N → ℝ) :
    ∃ L : ℕ, ∀ l ≥ L,
      SatisfiesStoppingCriterion ε
        (Nat.iterate stepMap (l + 1) uPrev) (Nat.iterate stepMap l uPrev) := by
  have htend : Filter.Tendsto
      (fun l : ℕ ↦ q ^ l * supVecNorm (stepMap uPrev - uPrev))
      Filter.atTop (𝓝 (0 * supVecNorm (stepMap uPrev - uPrev))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  rw [zero_mul] at htend
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  exact ⟨L, fun l hl ↦
    (supVecNorm_iterate_succ_sub_le hq0 hcontract uPrev l).trans (hL l hl).le⟩

/-! ## 5. Discrete $L_\infty$ and $\mathrm{RMS}$ Error Norms -/

/-- Discrete $L_\infty$ error $\max_{0 \le j < N} |u_{\mathrm{exact}, j} - u_{\mathrm{approx}, j}|$
($N \ge 1$). -/
noncomputable def linfError {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) : ℝ :=
  supVecNorm (uExact - uApprox)

/-- Definitional unfolding of `linfError`. -/
theorem linfError_def {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    linfError uExact uApprox = supVecNorm (uExact - uApprox) := by rfl

/-- Evaluation of `linfError` as `supVecNorm (uExact - uApprox)`. -/
@[simp, grind =]
theorem linfError_apply {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    linfError uExact uApprox = supVecNorm (uExact - uApprox) := by rfl

/-- Nonnegativity of `linfError`. -/
theorem linfError_nonneg {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    0 ≤ linfError uExact uApprox :=
  supVecNorm_nonneg (uExact - uApprox)

/-- Zero self-error `linfError u u = 0`. -/
theorem linfError_self {N : ℕ} [NeZero N] (u : Fin N → ℝ) : linfError u u = 0 := by simp

/-- Symmetry of `linfError`. -/
theorem linfError_comm {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    linfError uExact uApprox = linfError uApprox uExact :=
  supVecNorm_sub_comm uExact uApprox

/-- Definite vanishing `linfError uExact uApprox = 0 ↔ uExact = uApprox`. -/
theorem linfError_eq_zero_iff {N : ℕ} [NeZero N] {uExact uApprox : Fin N → ℝ} :
    linfError uExact uApprox = 0 ↔ uExact = uApprox := by
  rw [linfError_def, supVecNorm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `linfError`. -/
theorem linfError_triangle {N : ℕ} [NeZero N] (u v w : Fin N → ℝ) :
    linfError u w ≤ linfError u v + linfError v w :=
  supVecNorm_sub_le u v w

/-- Discrete root-mean-square ($\mathrm{RMS}$) error
$\sqrt{\frac{1}{N} \sum_{j=0}^{N-1} |u_{\mathrm{exact}, j} - u_{\mathrm{approx}, j}|^2}$
on a collocation vector of length $N$. -/
noncomputable def rmsError {N : ℕ} (uExact uApprox : Fin N → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ j : Fin N, |uExact j - uApprox j| ^ 2)

/-- Definitional unfolding of `rmsError`. -/
theorem rmsError_def {N : ℕ} (uExact uApprox : Fin N → ℝ) :
    rmsError uExact uApprox =
      Real.sqrt ((1 / (N : ℝ)) * ∑ j : Fin N, |uExact j - uApprox j| ^ 2) := by rfl

/-- Formula unfolding of `rmsError`. -/
@[simp, grind =]
theorem rmsError_apply {N : ℕ} (uExact uApprox : Fin N → ℝ) :
    rmsError uExact uApprox =
      Real.sqrt ((1 / (N : ℝ)) * ∑ j : Fin N, |uExact j - uApprox j| ^ 2) := by rfl

/-- Nonnegativity of `rmsError`. -/
theorem rmsError_nonneg {N : ℕ} (uExact uApprox : Fin N → ℝ) :
    0 ≤ rmsError uExact uApprox :=
  Real.sqrt_nonneg _

/-- Zero self-error `rmsError u u = 0`. -/
theorem rmsError_self {N : ℕ} (u : Fin N → ℝ) : rmsError u u = 0 := by simp

/-- Symmetry of `rmsError`. -/
theorem rmsError_comm {N : ℕ} (uExact uApprox : Fin N → ℝ) :
    rmsError uExact uApprox = rmsError uApprox uExact := by
  simp only [rmsError_def, abs_sub_comm]

/-- Definite vanishing `rmsError uExact uApprox = 0 ↔ uExact = uApprox`. -/
theorem rmsError_eq_zero_iff {N : ℕ} [NeZero N] {uExact uApprox : Fin N → ℝ} :
    rmsError uExact uApprox = 0 ↔ uExact = uApprox := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hprod_nonneg : 0 ≤ (1 / (N : ℝ)) * ∑ j : Fin N, |uExact j - uApprox j| ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [rmsError_def, Real.sqrt_eq_zero hprod_nonneg, mul_eq_zero]
  have hinv_ne : (1 : ℝ) / (N : ℝ) ≠ 0 := one_div_ne_zero hNpos.ne'
  simp only [hinv_ne, false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg |uExact j - uApprox j|),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, abs_eq_zero, sub_eq_zero, funext_iff]

/-- Sharp upper bound $\mathrm{RMS}(\mathbf{u}, \mathbf{v}) \le L_\infty(\mathbf{u}, \mathbf{v})$.
-/
theorem rmsError_le_linfError {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    rmsError uExact uApprox ≤ linfError uExact uApprox := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_nonneg : 0 ≤ linfError uExact uApprox := linfError_nonneg uExact uApprox
  have hsum : (∑ j : Fin N, |uExact j - uApprox j| ^ 2) ≤
      (N : ℝ) * linfError uExact uApprox ^ 2 := by
    calc
      (∑ j : Fin N, |uExact j - uApprox j| ^ 2)
          ≤ ∑ _j : Fin N, linfError uExact uApprox ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_le_supVecNorm (uExact - uApprox) j) 2
      _ = (N : ℝ) * linfError uExact uApprox ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (1 / (N : ℝ)) * (∑ j : Fin N, |uExact j - uApprox j| ^ 2) ≤
      linfError uExact uApprox ^ 2 := by
    calc
      (1 / (N : ℝ)) * (∑ j : Fin N, |uExact j - uApprox j| ^ 2)
          ≤ (1 / (N : ℝ)) * ((N : ℝ) * linfError uExact uApprox ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = linfError uExact uApprox ^ 2 := by field_simp [hNpos.ne']
  rw [rmsError_def, ← Real.sqrt_sq hM_nonneg]
  exact Real.sqrt_le_sqrt hdiv

/-- Sharp reverse norm inequality $L_\infty(\mathbf{u}, \mathbf{v}) \le \sqrt{N}\,\mathrm{RMS}
(\mathbf{u}, \mathbf{v})$. -/
theorem linfError_le_sqrt_mul_rmsError {N : ℕ} [NeZero N] (uExact uApprox : Fin N → ℝ) :
    linfError uExact uApprox ≤ Real.sqrt (N : ℝ) * rmsError uExact uApprox := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [rmsError_def, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  have hcancel : (N : ℝ) * ((1 / (N : ℝ)) * ∑ j : Fin N, |uExact j - uApprox j| ^ 2) =
      ∑ j : Fin N, |uExact j - uApprox j| ^ 2 := by field_simp [hNpos.ne']
  rw [hcancel, linfError_def, supVecNorm_le_iff]
  intro i; simp only [Pi.sub_apply]; rw [← Real.sqrt_sq (abs_nonneg (uExact i - uApprox i))]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg |uExact j - uApprox j|) (Finset.mem_univ i))

/-- When exact and approximate solutions share the same Dirichlet boundary values on a grid with
$m \ge 1$ interior nodes, the full-grid `linfError` coincides with the interior-node `linfError`. -/
theorem linfError_eq_interior_of_boundary_eq {m : ℕ} [NeZero m]
    {uExact uApprox : Fin (m + 2) → ℝ}
    (h0 : uExact 0 = uApprox 0)
    (hlast : uExact (Fin.last (m + 1)) = uApprox (Fin.last (m + 1))) :
    linfError uExact uApprox =
      linfError (fun k : Fin m ↦ uExact (Fin.succ (Fin.castSucc k)))
        (fun k : Fin m ↦ uApprox (Fin.succ (Fin.castSucc k))) := by
  let uInE : Fin m → ℝ := fun k ↦ uExact (Fin.succ (Fin.castSucc k))
  let uInA : Fin m → ℝ := fun k ↦ uApprox (Fin.succ (Fin.castSucc k))
  refine le_antisymm ?_ ?_
  · rw [linfError_def, supVecNorm_le_iff]; intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Pi.sub_apply, hlast, sub_self, abs_zero]; exact linfError_nonneg uInE uInA
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        rw [hcast0]; simp only [Pi.sub_apply, h0, sub_self, abs_zero]
        exact linfError_nonneg uInE uInA
      · have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
        rw [heq]; exact abs_le_supVecNorm (uInE - uInA) k
  · rw [linfError_def, supVecNorm_le_iff]; intro k
    exact abs_le_supVecNorm (uExact - uApprox) (Fin.succ (Fin.castSucc k))

/-- When exact and approximate solutions share the same Dirichlet boundary values at `0` and
`Fin.last (m + 1)`, only the $m$ interior nodes contribute to `rmsError`. -/
theorem rmsError_eq_interior_sum_of_boundary_eq {m : ℕ} {uExact uApprox : Fin (m + 2) → ℝ}
    (h0 : uExact 0 = uApprox 0)
    (hlast : uExact (Fin.last (m + 1)) = uApprox (Fin.last (m + 1))) :
    rmsError uExact uApprox =
      Real.sqrt ((1 / ((m + 2 : ℕ) : ℝ)) *
        ∑ k : Fin m,
          |uExact (Fin.succ (Fin.castSucc k)) - uApprox (Fin.succ (Fin.castSucc k))| ^ 2) := by
  rw [rmsError_def]; congr 2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  rw [hcast0, h0, hlast]
  simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : k.succ.castSucc = Fin.succ (Fin.castSucc k) := by ext; simp [Fin.val_castSucc]
  rw [heq]

/-- Relationship between full-grid `rmsError` on `Fin (m + 2)` and interior-only `rmsError` on
`Fin m` ($m \ge 1$) when boundary values agree. -/
theorem rmsError_eq_sqrt_mul_interior_of_boundary_eq {m : ℕ} [NeZero m]
    {uExact uApprox : Fin (m + 2) → ℝ}
    (h0 : uExact 0 = uApprox 0)
    (hlast : uExact (Fin.last (m + 1)) = uApprox (Fin.last (m + 1))) :
    rmsError uExact uApprox =
      Real.sqrt ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) *
        rmsError (fun k : Fin m ↦ uExact (Fin.succ (Fin.castSucc k)))
          (fun k : Fin m ↦ uApprox (Fin.succ (Fin.castSucc k))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [rmsError_eq_interior_sum_of_boundary_eq h0 hlast, rmsError_def,
    ← Real.sqrt_mul (div_nonneg hm_pos.le hm2_pos.le)]
  congr 1; field_simp [hm_pos.ne', hm2_pos.ne']

end Papers.arxiv_2305_12210
