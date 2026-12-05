module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Dwivedi, Nitu Kumari, Ranjit
   Kumar Upadhyay, "Chaos synchronization: Using prey abundance to synchronize two chaotic GLV
   models", arXiv:2301.03557 (v1), https://arxiv.org/abs/2301.03557. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiouvilleVolumeExt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2301_03557.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Slow Manifold Equation, Invariance Property, and Phase-Space Dissipation for the 3D GLV Model

This module formalizes Sections 3.2, 3.3 (Theorem 1), and 3.4 (Theorem 2) of Dwivedi, Kumari, and
Upadhyay (`arXiv:2301.03557v1`): the left-eigenvector slow manifold equation, coordinate-plane and
positive-octant invariance, a repaired LaSalle invariance principle, and Liouville phase-space
dissipation with benchmark witnesses and errata counterexamples.

## Main declarations

* **Section 3.2 (Slow manifold equation)**: `slowManifoldLeftEigenvector`,
  `glvJacobian_transpose_mulVec_slowManifoldLeftEigenvector`,
  `dotProduct_glvField_slowManifoldLeftEigenvector`,
  `dotProduct_glvField_slowManifoldLeftEigenvector_zero`,
  `dotProduct_glvField_slowManifoldLeftEigenvector_bench`, `printedSlowManifoldLHS`,
  `erratum_printed_slowManifold_eq_mismatch`.
* **Section 3.3 (Invariance property, Theorem 1)**: `dotProduct_stdBasis_glvField_eq_zero`,
  `glv_sol_coord_zero_eq_mul_exp`, `glv_sol_coord_one_eq_mul_exp`,
  `glv_sol_coord_two_eq_mul_exp`, `glv_coordPlane_invariant`, `glv_posOctant_invariant`,
  `glv_nonnegOctant_invariant`, `glvLyapunovEnergy`, `grad_glvLyapunovEnergy`,
  `glv_lasalle_omegaLimit_subset`, `erratum_invariance_largest_set_not_zero_set`.
* **Section 3.4 (Dissipation, Theorem 2)**: `glvDissipativeRegion`, `divergence_glvField_neg_iff`,
  `glv_localFlow_volume_deriv_zero`, `glv_localFlow_volume_deriv_zero_neg_of_subset`,
  `glv_bench_dissipative_ball_witness`.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`):
  - Section `\label{sec:leve22}` (Eqs. (5)–(8), L226–267): `slowManifoldLeftEigenvector`,
    `glvJacobian_transpose_mulVec_slowManifoldLeftEigenvector`,
    `dotProduct_glvField_slowManifoldLeftEigenvector`,
    `dotProduct_glvField_slowManifoldLeftEigenvector_bench`, `printedSlowManifoldLHS`,
    `erratum_printed_slowManifold_eq_mismatch`.
  - Section `\label{sec3.3}` (Theorem 1, Eqs. (9)–(11), L268–311):
    `dotProduct_stdBasis_glvField_eq_zero`, `glv_sol_coord_zero_eq_mul_exp`,
    `glv_sol_coord_one_eq_mul_exp`, `glv_sol_coord_two_eq_mul_exp`, `glv_coordPlane_invariant`,
    `glv_posOctant_invariant`, `glv_nonnegOctant_invariant`, `glvLyapunovEnergy`,
    `glv_lasalle_omegaLimit_subset`, `erratum_invariance_largest_set_not_zero_set`.
  - Section `\label{sec3.4}` (Theorem 2, Eqs. (12)–(25), L312–390): `glvDissipativeRegion`,
    `divergence_glvField_neg_iff`, `glv_localFlow_volume_deriv_zero`,
    `glv_localFlow_volume_deriv_zero_neg_of_subset`, `glv_bench_dissipative_ball_witness`.

## Formalization Notes

In `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`):
1. Section `\label{sec:leve22}` (L248–265): the second entry of $Z_{\lambda_1}^T$ (L250) prints
   $x_1(-3 + 2.9851 x_1)^2$ instead of the left-eigenvector cofactor
   $x_1(-3 + 2.9851 x_1^2 - \lambda_1)$, and Eq. (8) (L260–263) contains sign/coefficient
   discrepancies in the $\lambda_1^1$ and $\lambda_1^0$ terms (including spurious $x_1^k x_3$ terms
   in $\lambda_1^0$ that cancel identically). Verified by
   `erratum_printed_slowManifold_eq_mismatch`.
2. Section `\label{sec3.3}`, Theorem 1 (L286–291): the codomain of $L$ is printed as
   $\mathbb{R}^3$ rather than $\mathbb{R}$ (cf. Eq. (9), L293), and the conclusion identifies the
   largest invariant subset of $D$ with $\{x \in D \mid \nabla L(x) \cdot H(x) = 0\}$, rather than
   the largest invariant subset inside $\{x \in D \mid \nabla L(x) \cdot H(x) = 0\}$ approached by
   bounded orbits (LaSalle's invariance principle). Verified by
   `erratum_invariance_largest_set_not_zero_set` and repaired in `glv_lasalle_omegaLimit_subset`.
-/

public section

namespace Papers.arxiv_2301_03557

open Filter MeasureTheory Metric PaperLib Set Topology intervalIntegral
open scoped Matrix NNReal ENNReal

/-! ### 1. Section 3.2: Slow Manifold Left Eigenvector and Algebraic Equation -/

section SlowManifold

/-- Cofactor left eigenvector $Z_\lambda^T$ of `glvJacobian p q r x` associated to eigenvalue
$\lambda$: $((-1 + x_1 - \lambda)(-q + p x_1^2 - \lambda),\; x_1(-q + p x_1^2 - \lambda),\;
p x_1^2(-1 + x_1 - \lambda))$. -/
def slowManifoldLeftEigenvector (p q _r lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(-1 + x 0 - lam) * (-q + p * (x 0) ^ 2 - lam),
    x 0 * (-q + p * (x 0) ^ 2 - lam),
    p * (x 0) ^ 2 * (-1 + x 0 - lam)]

/-- Unfolded functional form of `slowManifoldLeftEigenvector`. -/
lemma slowManifoldLeftEigenvector_def (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    slowManifoldLeftEigenvector p q r lam x =
      ![(-1 + x 0 - lam) * (-q + p * (x 0) ^ 2 - lam),
        x 0 * (-q + p * (x 0) ^ 2 - lam),
        p * (x 0) ^ 2 * (-1 + x 0 - lam)] := by rfl

@[simp] lemma slowManifoldLeftEigenvector_zero (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    slowManifoldLeftEigenvector p q r lam x 0 =
      (-1 + x 0 - lam) * (-q + p * (x 0) ^ 2 - lam) := by rfl

@[simp] lemma slowManifoldLeftEigenvector_one (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    slowManifoldLeftEigenvector p q r lam x 1 = x 0 * (-q + p * (x 0) ^ 2 - lam) := by rfl

@[simp] lemma slowManifoldLeftEigenvector_two (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    slowManifoldLeftEigenvector p q r lam x 2 = p * (x 0) ^ 2 * (-1 + x 0 - lam) := by rfl

private lemma eval_charpoly_glvJacobian (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    Polynomial.eval lam (glvJacobian p q r x).charpoly =
      (lam - (1 - x 1 + 2 * r * x 0 - 2 * p * x 0 * x 2)) * (lam - (-1 + x 0)) *
        (lam - (-q + p * (x 0) ^ 2)) +
      x 0 * x 1 * (lam - (-q + p * (x 0) ^ 2)) +
      2 * p ^ 2 * (x 0) ^ 3 * x 2 * (lam - (-1 + x 0)) := by
  have hev : Polynomial.eval lam (glvJacobian p q r x).charpoly =
      ((Polynomial.evalRingHom lam).mapMatrix (glvJacobian p q r x).charmatrix).det := by
    rw [Matrix.charpoly, ← RingHom.map_det]; rfl
  rw [hev, Matrix.det_fin_three]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    glvJacobian_00, glvJacobian_01, glvJacobian_02, glvJacobian_10, glvJacobian_11,
    glvJacobian_12, glvJacobian_20, glvJacobian_21, glvJacobian_22]
  ring

/-- **Left eigenvector identity for `glvJacobian`.** Whenever $\lambda$ is a real root of the
characteristic polynomial of `glvJacobian p q r x`, the cofactor vector
`slowManifoldLeftEigenvector p q r lam x` satisfies $J^T Z_\lambda^T = \lambda Z_\lambda^T$. -/
theorem glvJacobian_transpose_mulVec_slowManifoldLeftEigenvector
    (p q r lam : ℝ) (x : Fin 3 → ℝ)
    (hlam : Polynomial.eval lam (glvJacobian p q r x).charpoly = 0) :
    (glvJacobian p q r x)ᵀ *ᵥ slowManifoldLeftEigenvector p q r lam x =
      lam • slowManifoldLeftEigenvector p q r lam x := by
  rw [eval_charpoly_glvJacobian] at hlam
  ext i
  match i with
  | 0 =>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, glvJacobian_00, glvJacobian_10, glvJacobian_20,
      slowManifoldLeftEigenvector_zero, slowManifoldLeftEigenvector_one,
      slowManifoldLeftEigenvector_two]
    linear_combination -hlam
  | 1 =>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, glvJacobian_01, glvJacobian_11, glvJacobian_21,
      slowManifoldLeftEigenvector_zero, slowManifoldLeftEigenvector_one,
      slowManifoldLeftEigenvector_two]
    ring
  | 2 =>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, glvJacobian_02, glvJacobian_12, glvJacobian_22,
      slowManifoldLeftEigenvector_zero, slowManifoldLeftEigenvector_one,
      slowManifoldLeftEigenvector_two]
    ring

/-- **Exact slow manifold orthogonality expansion.** Expanding $\dot{x} \cdot Z_\lambda^T$ as a
quadratic polynomial in $\lambda$ eliminates both $x_2$ and $x_3$ identically from the
$\lambda^0$ term. -/
theorem dotProduct_glvField_slowManifoldLeftEigenvector (p q r lam : ℝ) (x : Fin 3 → ℝ) :
    dotProduct (glvField p q r x) (slowManifoldLeftEigenvector p q r lam x) =
      lam ^ 2 * (x 0 - x 0 * x 1 + r * x 0 ^ 2 - p * x 0 ^ 2 * x 2) +
      lam * ((1 + q) * x 0 + (r * (1 + q) - 1) * x 0 ^ 2 - (p + r) * x 0 ^ 3 - q * x 0 * x 1 +
        p * x 0 ^ 3 * x 1 - p * r * x 0 ^ 4 - p * x 0 ^ 2 * x 2 + p * x 0 ^ 3 * x 2) +
      (q * x 0 + (q * r - q) * x 0 ^ 2 - (p + q * r) * x 0 ^ 3 + (p - p * r) * x 0 ^ 4 +
        p * r * x 0 ^ 5) := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, glvField_zero, glvField_one,
    glvField_two, slowManifoldLeftEigenvector_zero, slowManifoldLeftEigenvector_one,
    slowManifoldLeftEigenvector_two]
  ring

/-- At $\lambda = 0$, the slow manifold pairing factors completely in $x_1$ alone (independent of
$x_2$ and $x_3$). -/
theorem dotProduct_glvField_slowManifoldLeftEigenvector_zero (p q r : ℝ) (x : Fin 3 → ℝ) :
    dotProduct (glvField p q r x) (slowManifoldLeftEigenvector p q r 0 x) =
      x 0 * (1 + r * x 0) * (-1 + x 0) * (-q + p * x 0 ^ 2) := by
  rw [dotProduct_glvField_slowManifoldLeftEigenvector]; ring

/-- Exact slow manifold polynomial at the benchmark parameters $(p, q, r) = (2.9851, 3, 2)$,
showing exact cancellation of $x_2$ and $x_3$ in the $\lambda^0$ coefficient. -/
theorem dotProduct_glvField_slowManifoldLeftEigenvector_bench (lam : ℝ) (x : Fin 3 → ℝ) :
    dotProduct (glvField glvBenchP glvBenchQ glvBenchR x)
        (slowManifoldLeftEigenvector glvBenchP glvBenchQ glvBenchR lam x) =
      lam ^ 2 * (x 0 - x 0 * x 1 + 2 * x 0 ^ 2 - 29851 / 10000 * x 0 ^ 2 * x 2) +
      lam * (4 * x 0 + 7 * x 0 ^ 2 - 49851 / 10000 * x 0 ^ 3 - 3 * x 0 * x 1 +
        29851 / 10000 * x 0 ^ 3 * x 1 - 59702 / 10000 * x 0 ^ 4 -
        29851 / 10000 * x 0 ^ 2 * x 2 + 29851 / 10000 * x 0 ^ 3 * x 2) +
      (3 * x 0 + 3 * x 0 ^ 2 - 89851 / 10000 * x 0 ^ 3 - 29851 / 10000 * x 0 ^ 4 +
        59702 / 10000 * x 0 ^ 5) := by
  rw [dotProduct_glvField_slowManifoldLeftEigenvector, glvBenchP_def, glvBenchQ_def, glvBenchR_def]
  ring

/-- The literal left-hand side printed in Eq. (8) of `arXiv:2301.03557v1` (L260–263). -/
noncomputable def printedSlowManifoldLHS (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lam ^ 2 * (x 0 - x 0 * x 1 + 2 * x 0 ^ 2 - 29851 / 10000 * x 0 ^ 2 * x 2) +
  lam * (-4 * x 0 + 7 * x 0 ^ 2 - 49851 / 10000 * x 0 ^ 3 - 3 * x 0 * x 1 +
    29851 / 10000 * x 0 ^ 3 * x 1 - 59702 / 10000 * x 0 ^ 4 -
    29851 / 10000 * x 0 ^ 2 * x 2 + 29851 / 10000 * x 0 ^ 3 * x 2) +
  (3 * x 0 + x 0 ^ 2 - 89851 / 10000 * x 0 ^ 3 - 29851 / 10000 * x 0 ^ 4 +
    59702 / 10000 * x 0 ^ 5 + 89553 / 10000 * x 0 * x 2 - 179106 / 10000 * x 0 ^ 2 * x 2 -
    44478 / 1000000 * x 0 ^ 3 * x 2 + 17821644 / 1000000 * x 0 ^ 4 * x 2 -
    891082 / 100000 * x 0 ^ 3 * x 2)

/-- Unfolded formula for `printedSlowManifoldLHS`. -/
lemma printedSlowManifoldLHS_def (lam : ℝ) (x : Fin 3 → ℝ) :
    printedSlowManifoldLHS lam x =
      lam ^ 2 * (x 0 - x 0 * x 1 + 2 * x 0 ^ 2 - 29851 / 10000 * x 0 ^ 2 * x 2) +
      lam * (-4 * x 0 + 7 * x 0 ^ 2 - 49851 / 10000 * x 0 ^ 3 - 3 * x 0 * x 1 +
        29851 / 10000 * x 0 ^ 3 * x 1 - 59702 / 10000 * x 0 ^ 4 -
        29851 / 10000 * x 0 ^ 2 * x 2 + 29851 / 10000 * x 0 ^ 3 * x 2) +
      (3 * x 0 + x 0 ^ 2 - 89851 / 10000 * x 0 ^ 3 - 29851 / 10000 * x 0 ^ 4 +
        59702 / 10000 * x 0 ^ 5 + 89553 / 10000 * x 0 * x 2 - 179106 / 10000 * x 0 ^ 2 * x 2 -
        44478 / 1000000 * x 0 ^ 3 * x 2 + 17821644 / 1000000 * x 0 ^ 4 * x 2 -
        891082 / 100000 * x 0 ^ 3 * x 2) := by rfl

/-- **Erratum counterexample for printed Eq. (8) (`arXiv:2301.03557v1`, L260–263).** At the
ecologically feasible point $x = (1, 0, 1) \in \mathbb{R}_+^3$ with actual real Jacobian eigenvalue
$\lambda = 0$ and nonzero left eigenvector $Z_0^T = (0, -0.0149, 0)^T$, the exact pairing
$\dot{x} \cdot Z_0^T$ vanishes while printed Eq. (8) evaluates to $-1044477/500000 \neq 0$. -/
theorem erratum_printed_slowManifold_eq_mismatch :
    let x : Fin 3 → ℝ := ![1, 0, 1]
    x ∈ nonnegOctant ∧
    Polynomial.eval 0 (glvJacobian glvBenchP glvBenchQ glvBenchR x).charpoly = 0 ∧
    slowManifoldLeftEigenvector glvBenchP glvBenchQ glvBenchR 0 x ≠ 0 ∧
    dotProduct (glvField glvBenchP glvBenchQ glvBenchR x)
      (slowManifoldLeftEigenvector glvBenchP glvBenchQ glvBenchR 0 x) = 0 ∧
    printedSlowManifoldLHS 0 x ≠
      dotProduct (glvField glvBenchP glvBenchQ glvBenchR x)
        (slowManifoldLeftEigenvector glvBenchP glvBenchQ glvBenchR 0 x) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_nonnegOctant_iff]; intro i; match i with | 0 | 1 | 2 => norm_num
  · rw [eval_charpoly_glvJacobian, glvBenchP_def, glvBenchQ_def, glvBenchR_def]; norm_num
  · intro h0
    have h1 := congrFun h0 1
    simp only [slowManifoldLeftEigenvector_one, Pi.zero_apply, Matrix.cons_val_zero,
      glvBenchP_def, glvBenchQ_def] at h1
    norm_num at h1
  · rw [dotProduct_glvField_slowManifoldLeftEigenvector_zero]; norm_num
  · rw [dotProduct_glvField_slowManifoldLeftEigenvector_zero, printedSlowManifoldLHS_def]; norm_num

end SlowManifold

/-! ### 2. Section 3.3: Coordinate-Plane, Positive-Octant, and LaSalle Invariance (Theorem 1) -/

section Invariance

/-- **Normal-vector orthogonality on coordinate planes (Section 3.3, L302–310).** Whenever
$x_i = 0$, the GLV vector field is orthogonal to the coordinate-plane normal $e_i$. -/
theorem dotProduct_stdBasis_glvField_eq_zero (p q r : ℝ) {x : Fin 3 → ℝ} {i : Fin 3}
    (hi : x i = 0) :
    dotProduct (Pi.single i (1 : ℝ)) (glvField p q r x) = 0 := by
  match i with
  | 0 => simp [dotProduct, Fin.sum_univ_three, hi]
  | 1 => simp [dotProduct, Fin.sum_univ_three, hi]
  | 2 => simp [dotProduct, Fin.sum_univ_three, hi]

private lemma hasDerivWithinAt_glv_coord {p q r : ℝ} {I : Set ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) (i : Fin 3) {u : ℝ}
    (hu : u ∈ I) :
    HasDerivWithinAt (fun s ↦ x s i) (glvField p q r (x u) i) I u := by
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      u (hx u hu)

private lemma continuousOn_glv_coord {p q r : ℝ} {I : Set ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) (i : Fin 3) :
    ContinuousOn (fun s ↦ x s i) I :=
  fun _ hu ↦ (hasDerivWithinAt_glv_coord hx i hu).continuousWithinAt

/-- Exact exponential representation of the prey coordinate $x_1(t)$ along any GLV trajectory on
an order-connected interval $I$ containing $0$. -/
theorem glv_sol_coord_zero_eq_mul_exp {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) {t : ℝ} (ht : t ∈ I) :
    x t 0 = x 0 0 * Real.exp (∫ s in (0 : ℝ)..t, 1 - x s 1 + r * x s 0 - p * x s 2 * x s 0) := by
  let g : ℝ → ℝ := fun s ↦ 1 - x s 1 + r * x s 0 - p * x s 2 * x s 0
  have hg : ContinuousOn g I :=
    (((continuousOn_const.sub (continuousOn_glv_coord hx 1)).add
      (continuousOn_const.mul (continuousOn_glv_coord hx 0))).sub
      ((continuousOn_const.mul (continuousOn_glv_coord hx 2)).mul (continuousOn_glv_coord hx 0)))
  have hP : ∀ u ∈ I, HasDerivWithinAt (fun s ↦ x s 0) (g u • x u 0) I u := fun u hu ↦ by
    have h := hasDerivWithinAt_glv_coord hx 0 hu
    rw [glvField_zero, mul_comm, ← smul_eq_mul] at h; exact h
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hI hg hP h0 ht
  rw [smul_eq_mul, mul_comm] at h; exact h

/-- Exact exponential representation of the middle-predator coordinate $x_2(t)$ along any GLV
trajectory on an order-connected interval $I$ containing $0$. -/
theorem glv_sol_coord_one_eq_mul_exp {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) {t : ℝ} (ht : t ∈ I) :
    x t 1 = x 0 1 * Real.exp (∫ s in (0 : ℝ)..t, -1 + x s 0) := by
  let g : ℝ → ℝ := fun s ↦ -1 + x s 0
  have hg : ContinuousOn g I := continuousOn_const.add (continuousOn_glv_coord hx 0)
  have hP : ∀ u ∈ I, HasDerivWithinAt (fun s ↦ x s 1) (g u • x u 1) I u := fun u hu ↦ by
    have h := hasDerivWithinAt_glv_coord hx 1 hu
    rw [glvField_one, mul_comm, ← smul_eq_mul] at h; exact h
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hI hg hP h0 ht
  rw [smul_eq_mul, mul_comm] at h; exact h

/-- Exact exponential representation of the top-predator coordinate $x_3(t)$ along any GLV
trajectory on an order-connected interval $I$ containing $0$. -/
theorem glv_sol_coord_two_eq_mul_exp {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) {t : ℝ} (ht : t ∈ I) :
    x t 2 = x 0 2 * Real.exp (∫ s in (0 : ℝ)..t, -q + p * (x s 0) ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ -q + p * (x s 0) ^ 2
  have hg : ContinuousOn g I :=
    continuousOn_const.add (continuousOn_const.mul ((continuousOn_glv_coord hx 0).pow 2))
  have hP : ∀ u ∈ I, HasDerivWithinAt (fun s ↦ x s 2) (g u • x u 2) I u := fun u hu ↦ by
    have h := hasDerivWithinAt_glv_coord hx 2 hu
    rw [glvField_two, mul_comm, ← smul_eq_mul] at h; exact h
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hI hg hP h0 ht
  rw [smul_eq_mul, mul_comm] at h; exact h

/-- **Coordinate-plane invariance (Section 3.3, L306–310).** Along any GLV solution on an
order-connected interval $I \ni 0$, each coordinate plane $\{x_i = 0\}$ is invariant. -/
theorem glv_coordPlane_invariant {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t) {t : ℝ} (ht : t ∈ I)
    (i : Fin 3) :
    x t i = 0 ↔ x 0 i = 0 := by
  match i with
  | 0 =>
    rw [glv_sol_coord_zero_eq_mul_exp hI h0 hx ht, mul_eq_zero]
    exact or_iff_left (Real.exp_ne_zero _)
  | 1 =>
    rw [glv_sol_coord_one_eq_mul_exp hI h0 hx ht, mul_eq_zero]
    exact or_iff_left (Real.exp_ne_zero _)
  | 2 =>
    rw [glv_sol_coord_two_eq_mul_exp hI h0 hx ht, mul_eq_zero]
    exact or_iff_left (Real.exp_ne_zero _)

/-- **Positive-octant invariance (Section 3.3, L310).** Every GLV trajectory starting in
`posOctant` remains in `posOctant` throughout its order-connected interval of existence. -/
theorem glv_posOctant_invariant {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t)
    (hx0 : x 0 ∈ posOctant) :
    ∀ t ∈ I, x t ∈ posOctant := fun t ht ↦ by
  rw [mem_posOctant_iff] at hx0 ⊢
  intro i
  match i with
  | 0 => rw [glv_sol_coord_zero_eq_mul_exp hI h0 hx ht]; exact mul_pos (hx0 0) (Real.exp_pos _)
  | 1 => rw [glv_sol_coord_one_eq_mul_exp hI h0 hx ht]; exact mul_pos (hx0 1) (Real.exp_pos _)
  | 2 => rw [glv_sol_coord_two_eq_mul_exp hI h0 hx ht]; exact mul_pos (hx0 2) (Real.exp_pos _)

/-- **Nonnegative-octant invariance (Section 3.3, L310).** Every GLV trajectory starting in
`nonnegOctant` remains in `nonnegOctant` throughout its order-connected interval of existence. -/
theorem glv_nonnegOctant_invariant {p q r : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivWithinAt x (glvField p q r (x t)) I t)
    (hx0 : x 0 ∈ nonnegOctant) :
    ∀ t ∈ I, x t ∈ nonnegOctant := fun t ht ↦ by
  rw [mem_nonnegOctant_iff] at hx0 ⊢
  intro i
  match i with
  | 0 =>
    rw [glv_sol_coord_zero_eq_mul_exp hI h0 hx ht]
    exact mul_nonneg (hx0 0) (Real.exp_pos _).le
  | 1 =>
    rw [glv_sol_coord_one_eq_mul_exp hI h0 hx ht]
    exact mul_nonneg (hx0 1) (Real.exp_pos _).le
  | 2 =>
    rw [glv_sol_coord_two_eq_mul_exp hI h0 hx ht]
    exact mul_nonneg (hx0 2) (Real.exp_pos _).le

/-- The quadratic Lyapunov energy function $L(x) = \frac{1}{2}(x_1^2 + x_2^2 + x_3^2)$ from Eq. (9)
of `arXiv:2301.03557v1` (L293). -/
noncomputable def glvLyapunovEnergy (x : Fin 3 → ℝ) : ℝ :=
  ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2

/-- Unfolded formula for `glvLyapunovEnergy`. -/
lemma glvLyapunovEnergy_def :
    glvLyapunovEnergy = fun x : Fin 3 → ℝ ↦ ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2 := by rfl

@[simp] lemma glvLyapunovEnergy_apply (x : Fin 3 → ℝ) :
    glvLyapunovEnergy x = ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2 := by rfl

/-- The coordinate gradient of `glvLyapunovEnergy` at $x$ equals $x$ (matching Eq. (10), L297). -/
theorem grad_glvLyapunovEnergy (x : Fin 3 → ℝ) : Dynamics.grad glvLyapunovEnergy x = x := by
  have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ (y i) ^ 2) x :=
    fun i ↦ (hp i).pow 2
  have hsq : ∀ i j : Fin 3,
      Dynamics.partialDeriv j (fun y : Fin 3 → ℝ ↦ (y i) ^ 2) x =
        if j = i then 2 * x i else 0 := fun i j ↦ by
    have hpow := Dynamics.partialDeriv_mul j (hp i) (hp i)
    rw [show (fun y : Fin 3 → ℝ ↦ (y i) ^ 2) = fun y ↦ y i * y i from funext fun _ ↦ sq _, hpow]
    by_cases hji : j = i
    · subst hji; simp only [ite_true, Dynamics.partialDeriv_coord_self]; ring
    · simp only [hji, ite_false, Dynamics.partialDeriv_coord_of_ne hji]; ring
  have hfun : glvLyapunovEnergy = fun y : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) :=
    funext fun y ↦ by rw [glvLyapunovEnergy_apply]; ring
  have hstep : ∀ j : Fin 3, Dynamics.grad glvLyapunovEnergy x j =
      (1 / 2 : ℝ) * ((if j = 0 then 2 * x 0 else 0) + (if j = 1 then 2 * x 1 else 0) +
        (if j = 2 then 2 * x 2 else 0)) := fun j ↦ by
    rw [Dynamics.grad_apply, hfun, Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_add j ((hdiff 0).fun_add (hdiff 1)) (hdiff 2),
      Dynamics.partialDeriv_add j (hdiff 0) (hdiff 1), hsq 0 j, hsq 1 j, hsq 2 j]
  ext j
  rw [hstep]
  match j with
  | 0 | 1 | 2 => simp

/-- **Repaired LaSalle invariance principle (Section 3.3, Theorem 1).** For a continuous vector
field $H$ and a $C^1$ Lyapunov function $L : \mathbb{R}^3 \to \mathbb{R}$ with compact sublevel set
$K = \{y \mid L(y) \le L(x(0))\}$ on which $\nabla L \cdot H \le 0$, every forward trajectory
$x$ remaining in $K$ admits an $\omega$-limit forward orbit $z$ lying inside
$\{y \in K \mid \nabla L(y) \cdot H(y) = 0\}$ on which $L$ is constant. -/
theorem glv_lasalle_omegaLimit_subset {H : (Fin 3 → ℝ) → Fin 3 → ℝ} {L : (Fin 3 → ℝ) → ℝ}
    {x : ℝ → Fin 3 → ℝ} (hH : Continuous H) (hL : ContDiff ℝ 1 L)
    (hx : ∀ t ≥ 0, HasDerivAt x (H (x t)) t)
    (hK : IsCompact {y : Fin 3 → ℝ | L y ≤ L (x 0)})
    (hx_sub : ∀ t ≥ 0, L (x t) ≤ L (x 0))
    (hLdot : ∀ y : Fin 3 → ℝ, L y ≤ L (x 0) → dotProduct (Dynamics.grad L y) (H y) ≤ 0) :
    ∃ z : ℝ → Fin 3 → ℝ,
      (∀ t ≥ 0, HasDerivAt z (H (z t)) t) ∧
      (∀ t ≥ 0, L (z t) ≤ L (x 0) ∧ dotProduct (Dynamics.grad L (z t)) (H (z t)) = 0) ∧
      (∀ t ≥ 0, L (z t) = L (z 0)) := by
  let W : (Fin 3 → ℝ) → ℝ := fun y ↦ max (-dotProduct (Dynamics.grad L y) (H y)) 0
  have hgrad_cont : Continuous (Dynamics.grad L) := continuous_pi fun i ↦
    ((hL.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))).congr fun _ ↦ rfl
  have hdot_cont : Continuous fun y ↦ dotProduct (Dynamics.grad L y) (H y) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  have hW_cont : Continuous W := hdot_cont.neg.max continuous_const
  have hW_eq : ∀ y : Fin 3 → ℝ, L y ≤ L (x 0) →
      W y = -dotProduct (Dynamics.grad L y) (H y) := fun y hy ↦
    max_eq_left (neg_nonneg.mpr (hLdot y hy))
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (L ∘ x) (dotProduct (Dynamics.grad L (x t)) (H (x t)))
      (Ici t) t := fun t ht ↦ by
    have hcomp := (hL.differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivAt t (hx t ht)
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad] at hcomp; exact hcomp.hasDerivWithinAt
  obtain ⟨z, hz_deriv, hz_mem, hz_const⟩ := ODE.exists_omegaLimit_hasDerivAt_of_lasalle
    hH hx hL.continuous hK hW_cont (fun _ ↦ le_max_right _ _) hVd
    (fun t ht ↦ by rw [hW_eq (x t) (hx_sub t ht), neg_neg])
  refine ⟨z, hz_deriv, fun t ht ↦ ?_, hz_const⟩
  obtain ⟨hzK, hzW⟩ := hz_mem t ht
  rw [hW_eq (z t) hzK, neg_eq_zero] at hzW
  exact ⟨hzK, hzW⟩

/-- **Erratum counterexample for literal printed Theorem 1 (`arXiv:2301.03557v1`, L286–288).** On
the globally invariant coordinate plane $D = \{x \in \mathbb{R}^3 \mid x_1 = 0\}$ for `glvField`
with $q > 0$, the exact global flow $\varphi_t(x) = (0, x_2 e^{-t}, x_3 e^{-qt})$ keeps $D$
invariant and the paper's energy $L(x) = (x_1^2 + x_2^2 + x_3^2)/2$ satisfies
$\nabla L \cdot H \le 0$ on $D$; yet $(0, 1, 0) \in D$ has $\nabla L \cdot H = -1 \neq 0$,
refuting the claim that the largest invariant subset of $D$ equals
$\{x \in D \mid \nabla L \cdot H = 0\}$. -/
theorem erratum_invariance_largest_set_not_zero_set {p q r : ℝ} (hq : 0 < q) :
    let D : Set (Fin 3 → ℝ) := {x | x 0 = 0}
    let φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun t x ↦ ![0, x 1 * Real.exp (-t), x 2 * Real.exp (-q * t)]
    (∀ x ∈ D, φ 0 x = x) ∧
    (∀ x ∈ D, ∀ t : ℝ, φ t x ∈ D) ∧
    (∀ x ∈ D, ∀ t : ℝ, HasDerivAt (fun s ↦ φ s x) (glvField p q r (φ t x)) t) ∧
    (∀ x ∈ D, dotProduct (Dynamics.grad glvLyapunovEnergy x) (glvField p q r x) ≤ 0) ∧
    ∃ x₀ ∈ D, dotProduct (Dynamics.grad glvLyapunovEnergy x₀) (glvField p q r x₀) ≠ 0 := by
  dsimp only
  refine ⟨?_, fun _ _ _ ↦ rfl, ?_, ?_, ![0, 1, 0], rfl, ?_⟩
  · intro x hx; ext i
    match i with
    | 0 => exact hx.symm
    | 1 | 2 => simp
  · intro x _ t
    rw [hasDerivAt_pi]
    intro i
    match i with
    | 0 =>
      simpa only [Fin.isValue, Matrix.cons_val_zero, glvField_zero, zero_mul] using
        hasDerivAt_const t (0 : ℝ)
    | 1 =>
      refine (((hasDerivAt_id t).neg.exp).const_mul (x 1)).congr_deriv ?_
      simp [glvField_one]
    | 2 =>
      refine ((((hasDerivAt_id t).const_mul (-q)).exp).const_mul (x 2)).congr_deriv ?_
      simp [glvField_two]; ring
  · intro x hx
    rw [grad_glvLyapunovEnergy]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, glvField_zero, glvField_one,
      glvField_two, show x 0 = 0 from hx]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · rw [grad_glvLyapunovEnergy]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, glvField_zero, glvField_one,
      glvField_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

end Invariance

/-! ### 3. Section 3.4: Phase-Space Dissipation and Liouville Volume Contraction (Theorem 2) -/

section Dissipation

/-- The dissipative phase-space region Eq. (25) of `arXiv:2301.03557v1` (L388):
$\{x \in \mathbb{R}^3 \mid (2r + 1 + p x_1 - 2p x_3) x_1 < q + x_2\}$. -/
def glvDissipativeRegion (p q r : ℝ) : Set (Fin 3 → ℝ) :=
  {x | (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0 < q + x 1}

/-- Unfolded set definition of `glvDissipativeRegion`. -/
lemma glvDissipativeRegion_def (p q r : ℝ) :
    glvDissipativeRegion p q r = {x | (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0 < q + x 1} := by
  rfl

@[simp] lemma mem_glvDissipativeRegion_iff {p q r : ℝ} {x : Fin 3 → ℝ} :
    x ∈ glvDissipativeRegion p q r ↔ (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0 < q + x 1 := by
  exact Iff.rfl

/-- Characterization of negative divergence of `glvField p q r` via `glvDissipativeRegion`
(Section 3.4, Eqs. (24)–(25), L383–388). -/
theorem divergence_glvField_neg_iff (p q r : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.divergence (glvField p q r) x < 0 ↔ x ∈ glvDissipativeRegion p q r := by
  rw [divergence_glvField, mem_glvDissipativeRegion_iff]
  constructor <;> intro h <;> linarith

/-- **Theorem 2 (`arXiv:2301.03557v1`, Section 3.4, L313–390).** For any bounded measurable region
$D_0 \subseteq \mathbb{R}^3$, there exists a $C^1$ local flow $\varphi_t$ of `glvField p q r` on
$(-\varepsilon, \varepsilon) \times D_0$ whose phase-space volume satisfies
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{vol}(\varphi_t(D_0)) =
\int_{D_0} \bigl(-q - x_2 + (2r + 1 + p x_1 - 2p x_3) x_1\bigr)\,dx$. -/
theorem glv_localFlow_volume_deriv_zero (p q r : ℝ)
    {D₀ : Set (Fin 3 → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) :
    ∃ (K : ℝ≥0) (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (hw : LipschitzWith K w),
      ContDiff ℝ 1 w ∧
      ∃ ε > 0,
        (∀ x ∈ D₀, ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz w hw s x)
            (glvField p q r (TauCeti.flowOfLipschitz w hw t x)) t) ∧
        HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz w hw t '' D₀))
          (∫ x in D₀, (-q - x 1 + (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0)) 0 := by
  obtain ⟨K, w, hw, hw_cd, ε, hε, horb, hvol⟩ :=
    ODE.exists_localFlow_hasDerivAt_volume_real_zero (contDiff_glvField p q r (k := 1))
      hD₀_meas hD₀_bdd
  exact ⟨K, w, hw, hw_cd, ε, hε, horb,
    hvol.congr_deriv (setIntegral_congr_fun hD₀_meas fun x _ ↦ divergence_glvField p q r x)⟩

/-- **Local volume contraction in the dissipative region (Section 3.4, Theorem 2).** If $D_0$ is a
bounded measurable subset of `glvDissipativeRegion p q r` with strictly positive Lebesgue volume,
then the local GLV flow has strictly negative initial volume derivative and strictly contracts the
volume of $D_0$ for all sufficiently small $t > 0$. -/
theorem glv_localFlow_volume_deriv_zero_neg_of_subset (p q r : ℝ)
    {D₀ : Set (Fin 3 → ℝ)} (hD₀_meas : MeasurableSet D₀)
    (hD₀_bdd : Bornology.IsBounded D₀) (hD₀_pos : 0 < volume.real D₀)
    (hD₀_sub : D₀ ⊆ glvDissipativeRegion p q r) :
    ∃ (K : ℝ≥0) (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (hw : LipschitzWith K w),
      ContDiff ℝ 1 w ∧
      ∃ ε > 0,
        (∀ x ∈ D₀, ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz w hw s x)
            (glvField p q r (TauCeti.flowOfLipschitz w hw t x)) t) ∧
        (∃ d < 0,
          HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz w hw t '' D₀)) d 0) ∧
        (∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
          volume.real (TauCeti.flowOfLipschitz w hw t '' D₀) < volume.real D₀) := by
  obtain ⟨K, w, hw, hw_cd, ε, hε, horb, hvol⟩ :=
    glv_localFlow_volume_deriv_zero p q r hD₀_meas hD₀_bdd
  let g : (Fin 3 → ℝ) → ℝ := fun x ↦ -q - x 1 + (2 * r + 1 + p * x 0 - 2 * p * x 2) * x 0
  have hg_cont : Continuous fun x ↦ -g x := by dsimp only [g]; fun_prop
  have hg_int : IntegrableOn (fun x ↦ -g x) D₀ volume :=
    (hg_cont.continuousOn.integrableOn_compact hD₀_bdd.isCompact_closure).mono_set subset_closure
  have hpos_on : ∀ x ∈ D₀, 0 < -g x := fun x hx ↦ by
    have hlt := mem_glvDissipativeRegion_iff.mp (hD₀_sub hx); dsimp only [g]; linarith
  have hvol_ne : volume D₀ ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hD₀_pos; exact lt_irrefl 0 hD₀_pos
  have hd_neg : ∫ x in D₀, g x < 0 := by
    have hpos_neg : 0 < ∫ x in D₀, -g x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hD₀_meas).mono fun x hx ↦ (hpos_on x hx).le) hg_int]
      calc (0 : ℝ≥0∞) < volume D₀ := pos_iff_ne_zero.mpr hvol_ne
        _ = volume (D₀ ∩ D₀) := by rw [inter_self]
        _ ≤ volume (Function.support (fun x ↦ -g x) ∩ D₀) :=
            measure_mono (inter_subset_inter_left D₀ fun x hx ↦ (hpos_on x hx).ne')
    rw [MeasureTheory.integral_neg] at hpos_neg; linarith
  have hcontract : ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      volume.real (TauCeti.flowOfLipschitz w hw t '' D₀) < volume.real D₀ := by
    have hev := hvol.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have ht_ball : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have hlt : t⁻¹ * (volume.real (TauCeti.flowOfLipschitz w hw t '' D₀) -
        volume.real (TauCeti.flowOfLipschitz w hw 0 '' D₀)) < 0 := by
      simpa only [smul_eq_mul, zero_add] using hδ ht_ball ht.1
    have h0_img : TauCeti.flowOfLipschitz w hw 0 '' D₀ = D₀ := by
      ext y; simp only [mem_image, Flow.map_zero_apply, exists_eq_right]
    rw [h0_img] at hlt
    have hsub : volume.real (TauCeti.flowOfLipschitz w hw t '' D₀) - volume.real D₀ < 0 :=
      (mul_neg_iff.mp hlt).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (inv_pos.mpr ht.1).le))
    linarith
  exact ⟨K, w, hw, hw_cd, ε, hε, horb, ⟨∫ x in D₀, g x, hd_neg, hvol⟩, hcontract⟩

/-- **Benchmark intended-domain dissipation witness.** At the chaotic benchmark parameters
$(p, q, r) = (2.9851, 3, 2)$, the closed ball $D_0 = \overline{B}((1, 3, 2), 1/10)$ lies inside
`posOctant ∩ glvDissipativeRegion`, has positive Lebesgue volume, and experiences strictly negative
initial volume rate of change and small-time volume contraction under the local GLV flow. -/
theorem glv_bench_dissipative_ball_witness :
    let D₀ : Set (Fin 3 → ℝ) := Metric.closedBall (![1, 3, 2] : Fin 3 → ℝ) (1 / 10)
    D₀ ⊆ posOctant ∧
    D₀ ⊆ glvDissipativeRegion glvBenchP glvBenchQ glvBenchR ∧
    0 < volume.real D₀ ∧
    ∃ (K : ℝ≥0) (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (hw : LipschitzWith K w),
      ContDiff ℝ 1 w ∧
      ∃ ε > 0,
        (∀ x ∈ D₀, ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz w hw s x)
            (glvField glvBenchP glvBenchQ glvBenchR (TauCeti.flowOfLipschitz w hw t x)) t) ∧
        (∃ d < 0,
          HasDerivAt (fun t ↦ volume.real (TauCeti.flowOfLipschitz w hw t '' D₀)) d 0) ∧
        (∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
          volume.real (TauCeti.flowOfLipschitz w hw t '' D₀) < volume.real D₀) := by
  let c : Fin 3 → ℝ := ![1, 3, 2]
  let D₀ : Set (Fin 3 → ℝ) := Metric.closedBall c (1 / 10)
  have hcoords : ∀ x ∈ D₀,
      |x 0 - 1| ≤ 1 / 10 ∧ |x 1 - 3| ≤ 1 / 10 ∧ |x 2 - 2| ≤ 1 / 10 := fun x hx ↦ by
    have hnorm : ‖x - c‖ ≤ 1 / 10 := by simpa [D₀, Metric.mem_closedBall, dist_eq_norm] using hx
    have hi : ∀ i : Fin 3, |x i - c i| ≤ 1 / 10 := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - c) i).trans hnorm
    exact ⟨hi 0, hi 1, hi 2⟩
  have hpos : D₀ ⊆ posOctant := fun x hx ↦ by
    obtain ⟨h0, h1, h2⟩ := hcoords x hx
    rw [mem_posOctant_iff]
    intro i
    match i with
    | 0 => linarith [(abs_le.mp h0).1]
    | 1 => linarith [(abs_le.mp h1).1]
    | 2 => linarith [(abs_le.mp h2).1]
  have hdiss : D₀ ⊆ glvDissipativeRegion glvBenchP glvBenchQ glvBenchR := fun x hx ↦ by
    obtain ⟨h0, h1, h2⟩ := hcoords x hx
    rw [mem_glvDissipativeRegion_iff, glvBenchP_def, glvBenchQ_def, glvBenchR_def]
    have hx0_lo : 9 / 10 ≤ x 0 := by linarith [(abs_le.mp h0).1]
    have hx0_hi : x 0 ≤ 11 / 10 := by linarith [(abs_le.mp h0).2]
    have hx1_lo : 29 / 10 ≤ x 1 := by linarith [(abs_le.mp h1).1]
    have hx2_lo : 19 / 10 ≤ x 2 := by linarith [(abs_le.mp h2).1]
    nlinarith
  have hvol_pos : 0 < volume.real D₀ := by
    rw [Measure.real]
    refine ENNReal.toReal_pos ?_ (isCompact_closedBall c (1 / 10)).measure_lt_top.ne
    exact ne_of_gt ((Metric.measure_ball_pos volume c (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall))
  exact ⟨hpos, hdiss, hvol_pos,
    glv_localFlow_volume_deriv_zero_neg_of_subset glvBenchP glvBenchQ glvBenchR
      measurableSet_closedBall isBounded_closedBall hvol_pos hdiss⟩

end Dissipation

end Papers.arxiv_2301_03557
