module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2302_10573.Multiobjective
public import Papers.arxiv_2302_10573.MvskModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# MVSK Gradient, Hessian Calculus, KKT Necessity, and Second-Derivative Convexity

Formalization of Corollary 5 and the differential calculus of Section 3.1
(`MVSK.tex:492-522,580-598`) of Andries Steenkamp, *Convex scalarizations of the
mean-variance-skewness-kurtosis problem in portfolio selection*, `arXiv:2302.10573v1`.

## Main declarations

- **Hessian scalar polynomials**: `Papers.arxiv_2302_10573.phiScalar` (`\Phi_\lambda`) and
  `Papers.arxiv_2302_10573.psiPoly` (`\Psi_\lambda`, `MVSK.tex:515-522`).
- **Gradient and Hessian**: `Papers.arxiv_2302_10573.mvskGradient`,
  `Papers.arxiv_2302_10573.mvskHessian`, `hasGradientAt_scalarizedMvsk`,
  `dotProduct_mvskHessian_mulVec` (`MVSK.tex:503-513`).
- **Corollary 5 (`MVSK.tex:492-494`)**:
  `Papers.arxiv_2302_10573.simplexConstraints`, `Papers.arxiv_2302_10573.mvsk_kkt_necessary`,
  `Papers.arxiv_2302_10573.mvsk_kkt_globalMin_of_convex`.
- **Line calculus and second-derivative convexity criteria**:
  `hasDerivAt_scalarizedMvsk_line`, `hasDerivAt_grad_scalarizedMvsk_line`,
  `convexOn_of_mvskHessian_dir_nonneg`, `convexOn_of_mvskHessian_posSemidef`,
  `strictConvexOn_of_mvskHessian_dir_pos`, `strictConvexOn_of_mvskHessian_posDef`.

## Source correspondence

- `MVSK.tex:492-494`: `mvsk_kkt_necessary`, `mvsk_kkt_globalMin_of_convex`.
- `MVSK.tex:503-522`: `phiScalar`, `psiPoly`,
  `mvskGradient`, `mvskHessian`, `hasGradientAt_scalarizedMvsk`, `dotProduct_mvskHessian_mulVec`.
- `MVSK.tex:580-598`: `convexOn_of_mvskHessian_posSemidef`,
  `strictConvexOn_of_mvskHessian_posDef`.

## Formalization Notes

None in this module (uses the consistent `g ≥ 0` KKT convention from `Multiobjective.lean`).
-/

public section

namespace Papers.arxiv_2302_10573

open Filter MeasureTheory Set
open scoped BigOperators Gradient Matrix RealInnerProductSpace Topology

/-! ### 1. Hessian Polynomials, MVSK Gradient, and MVSK Hessian -/

section GradientAndHessianDefs

/-- Scalar weight polynomial `\Phi_\lambda(r, w) = 6 \lambda_4 \langle r, w \rangle^2 -
3 \lambda_3 \langle r, w \rangle + \lambda_2` (Eq. (20), `MVSK.tex:515`), using
0-indexed `lam 1 = \lambda_2`, `lam 2 = \lambda_3`, `lam 3 = \lambda_4`. -/
@[expose] noncomputable def phiScalar {n : ℕ} (lam : Fin 4 → ℝ)
    (r w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  6 * lam 3 * ⟪r, w⟫ ^ 2 - 3 * lam 2 * ⟪r, w⟫ + lam 1

/-- Definitional equality for `phiScalar`. -/
theorem phiScalar_def {n : ℕ} (lam : Fin 4 → ℝ) (r w : EuclideanSpace ℝ (Fin n)) :
    phiScalar lam r w = 6 * lam 3 * ⟪r, w⟫ ^ 2 - 3 * lam 2 * ⟪r, w⟫ + lam 1 := rfl

/-- Univariate quadratic polynomial `\Psi_\lambda(y) = 6 \lambda_4 y^2 - 3 \lambda_3 y +
\lambda_2` (Eq. (21), `MVSK.tex:520`). -/
@[expose] def psiPoly (lam : Fin 4 → ℝ) (y : ℝ) : ℝ :=
  6 * lam 3 * y ^ 2 - 3 * lam 2 * y + lam 1

/-- Definitional equality for `psiPoly`. -/
theorem psiPoly_def (lam : Fin 4 → ℝ) (y : ℝ) :
    psiPoly lam y = 6 * lam 3 * y ^ 2 - 3 * lam 2 * y + lam 1 := rfl

/-- Change-of-variables identity `\Psi_\lambda(\langle r, w \rangle) = \Phi_\lambda(r, w)`
(`MVSK.tex:522`). -/
@[simp]
theorem psiPoly_inner_eq_phiScalar {n : ℕ} (lam : Fin 4 → ℝ) (r w : EuclideanSpace ℝ (Fin n)) :
    psiPoly lam ⟪r, w⟫ = phiScalar lam r w := rfl

/-- Gradient vector `\nabla F_\lambda(w)` (`MVSK.tex:503`):
`-\lambda_1 M + 2 \lambda_2 E[R \langle R, w \rangle] - 3 \lambda_3 E[R \langle R, w \rangle^2]
+ 4 \lambda_4 E[R \langle R, w \rangle^3]`. -/
@[expose] noncomputable def mvskGradient {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    -(lam 0 * M i) +
      2 * lam 1 * ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ -
      3 * lam 2 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ +
      4 * lam 3 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ

/-- Definitional equality for `mvskGradient`. -/
theorem mvskGradient_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    mvskGradient M R μ lam w = WithLp.toLp 2 fun i ↦
      -(lam 0 * M i) +
        2 * lam 1 * ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ -
        3 * lam 2 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ +
        4 * lam 3 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ := rfl

/-- Coordinate evaluation of `mvskGradient`. -/
@[simp]
theorem mvskGradient_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mvskGradient M R μ lam w i =
      -(lam 0 * M i) +
        2 * lam 1 * ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ -
        3 * lam 2 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ +
        4 * lam 3 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ := rfl

/-- Hessian matrix `H(F_\lambda)(w) = E[2 \Phi_\lambda(R, w) R R^T]` (Eq. (19),
`MVSK.tex:509-511`). -/
@[expose] noncomputable def mvskHessian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, 2 * phiScalar lam (R ω) w * (R ω i * R ω j) ∂μ

/-- Definitional equality for `mvskHessian`. -/
theorem mvskHessian_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    mvskHessian R μ lam w =
      Matrix.of fun i j ↦ ∫ ω, 2 * phiScalar lam (R ω) w * (R ω i * R ω j) ∂μ := rfl

/-- Entry evaluation of `mvskHessian`. -/
@[simp]
theorem mvskHessian_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mvskHessian R μ lam w i j = ∫ ω, 2 * phiScalar lam (R ω) w * (R ω i * R ω j) ∂μ := rfl

private lemma inner_eq_sum {n : ℕ} (r w : EuclideanSpace ℝ (Fin n)) :
    ⟪r, w⟫ = ∑ i : Fin n, r i * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma integrable_norm_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ) :
    Integrable (fun ω ↦ ‖R ω‖ ^ k) μ :=
  hR.integrable_norm_pow (by omega)

private lemma aestronglyMeasurable_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {k : ENNReal} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ)
    (w : EuclideanSpace ℝ (Fin n)) : AEStronglyMeasurable (fun ω ↦ ⟪R ω, w⟫) μ := by
  have h0 := hR.continuousLinearMap_comp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) w)
  change MemLp (fun ω ↦ ⟪w, R ω⟫) k μ at h0
  have h1 : MemLp (fun ω ↦ ⟪R ω, w⟫) k μ := by simpa only [real_inner_comm] using h0
  exact h1.aestronglyMeasurable

private lemma aestronglyMeasurable_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {k : ENNReal} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ)
    (i : Fin n) : AEStronglyMeasurable (fun ω ↦ R ω i) μ :=
  (hR.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable

private lemma integrable_coord_mul_inner_pow {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {m : ℕ} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : MemLp R ((m + 1 : ℕ) : ENNReal) μ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Integrable (fun ω ↦ R ω i * ⟪R ω, w⟫ ^ m) μ := by
  have hdom : Integrable (fun ω ↦ ‖w‖ ^ m * ‖R ω‖ ^ (m + 1)) μ :=
    (integrable_norm_pow_of_memLp (by omega) hR).const_mul (‖w‖ ^ m)
  have hm : AEStronglyMeasurable (fun ω ↦ R ω i * ⟪R ω, w⟫ ^ m) μ :=
    (aestronglyMeasurable_coord hR i).mul ((aestronglyMeasurable_inner hR w).pow m)
  refine hdom.mono hm (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hin : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
  calc ‖R ω i * ⟪R ω, w⟫ ^ m‖ = |R ω i| * |⟪R ω, w⟫| ^ m := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    _ ≤ ‖R ω‖ * (‖R ω‖ * ‖w‖) ^ m := by gcongr
    _ = ‖w‖ ^ m * ‖R ω‖ ^ (m + 1) := by ring
    _ ≤ ‖‖w‖ ^ m * ‖R ω‖ ^ (m + 1)‖ := le_abs_self _

private lemma integrable_coord2_mul_inner_pow {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {m : ℕ} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : MemLp R ((m + 2 : ℕ) : ENNReal) μ) (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Integrable (fun ω ↦ R ω i * R ω j * ⟪R ω, w⟫ ^ m) μ := by
  have hdom : Integrable (fun ω ↦ ‖w‖ ^ m * ‖R ω‖ ^ (m + 2)) μ :=
    (integrable_norm_pow_of_memLp (by omega) hR).const_mul (‖w‖ ^ m)
  have hm : AEStronglyMeasurable (fun ω ↦ R ω i * R ω j * ⟪R ω, w⟫ ^ m) μ :=
    ((aestronglyMeasurable_coord hR i).mul (aestronglyMeasurable_coord hR j)).mul
      ((aestronglyMeasurable_inner hR w).pow m)
  refine hdom.mono hm (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hj : |R ω j| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) j
  have hin : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
  calc ‖R ω i * R ω j * ⟪R ω, w⟫ ^ m‖ = |R ω i| * |R ω j| * |⟪R ω, w⟫| ^ m := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    _ ≤ ‖R ω‖ * ‖R ω‖ * (‖R ω‖ * ‖w‖) ^ m := by gcongr
    _ = ‖w‖ ^ m * ‖R ω‖ ^ (m + 2) := by ring
    _ ≤ ‖‖w‖ ^ m * ‖R ω‖ ^ (m + 2)‖ := le_abs_self _

private lemma integrable_inner_pow_mul_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {m : ℕ} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : MemLp R ((m + 1 : ℕ) : ENNReal) μ) (w v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫) μ := by
  have hdom : Integrable (fun ω ↦ (‖w‖ ^ m * ‖v‖) * ‖R ω‖ ^ (m + 1)) μ :=
    (integrable_norm_pow_of_memLp (by omega) hR).const_mul _
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫) μ :=
    ((aestronglyMeasurable_inner hR w).pow m).mul (aestronglyMeasurable_inner hR v)
  refine hdom.mono hm (ae_of_all μ fun ω ↦ ?_)
  have hw : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
  have hv : |⟪R ω, v⟫| ≤ ‖R ω‖ * ‖v‖ := abs_real_inner_le_norm (R ω) v
  calc ‖⟪R ω, w⟫ ^ m * ⟪R ω, v⟫‖ = |⟪R ω, w⟫| ^ m * |⟪R ω, v⟫| := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    _ ≤ (‖R ω‖ * ‖w‖) ^ m * (‖R ω‖ * ‖v‖) := by gcongr
    _ = (‖w‖ ^ m * ‖v‖) * ‖R ω‖ ^ (m + 1) := by ring
    _ ≤ ‖(‖w‖ ^ m * ‖v‖) * ‖R ω‖ ^ (m + 1)‖ := le_abs_self _

private lemma integrable_inner_pow_mul_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {m : ℕ} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : MemLp R ((m + 2 : ℕ) : ENNReal) μ) (w v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫ ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ (‖w‖ ^ m * ‖v‖ ^ 2) * ‖R ω‖ ^ (m + 2)) μ :=
    (integrable_norm_pow_of_memLp (by omega) hR).const_mul _
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫ ^ 2) μ :=
    ((aestronglyMeasurable_inner hR w).pow m).mul ((aestronglyMeasurable_inner hR v).pow 2)
  refine hdom.mono hm (ae_of_all μ fun ω ↦ ?_)
  have hw : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
  have hv : |⟪R ω, v⟫| ≤ ‖R ω‖ * ‖v‖ := abs_real_inner_le_norm (R ω) v
  calc ‖⟪R ω, w⟫ ^ m * ⟪R ω, v⟫ ^ 2‖ = |⟪R ω, w⟫| ^ m * |⟪R ω, v⟫| ^ 2 := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    _ ≤ (‖R ω‖ * ‖w‖) ^ m * (‖R ω‖ * ‖v‖) ^ 2 := by gcongr
    _ = (‖w‖ ^ m * ‖v‖ ^ 2) * ‖R ω‖ ^ (m + 2) := by ring
    _ ≤ ‖(‖w‖ ^ m * ‖v‖ ^ 2) * ‖R ω‖ ^ (m + 2)‖ := le_abs_self _

private lemma inner_integral_coord_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {m : ℕ} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R ((m + 1 : ℕ) : ENNReal) μ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (fun i ↦ ∫ ω, R ω i * ⟪R ω, w⟫ ^ m ∂μ), v⟫ =
      ∫ ω, ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫ ∂μ := by
  rw [inner_eq_sum]
  have hid : ∀ ω : Ω, ⟪R ω, w⟫ ^ m * ⟪R ω, v⟫ =
      ∑ i : Fin n, (R ω i * ⟪R ω, w⟫ ^ m) * v i := fun ω ↦ by
    rw [inner_eq_sum (R ω) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hid]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_mul_inner_pow hR w i).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const]

/-- Directional evaluation `⟪mvskGradient M R μ lam w, v⟫` as an expectation (`MVSK.tex:503`). -/
theorem inner_mvskGradient_eq_integral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    ⟪mvskGradient M R μ lam w, v⟫ =
      -(lam 0 * ⟪M, v⟫) +
        2 * lam 1 * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ∂μ -
        3 * lam 2 * ∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ∂μ +
        4 * lam 3 * ∫ ω, ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ ∂μ := by
  rw [inner_eq_sum]
  have hid : (∑ i : Fin n, mvskGradient M R μ lam w i * v i) =
      -(lam 0 * ∑ i : Fin n, M i * v i) +
        2 * lam 1 * ∑ i : Fin n, (∫ ω, R ω i * ⟪R ω, w⟫ ∂μ) * v i -
        3 * lam 2 * ∑ i : Fin n, (∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ) * v i +
        4 * lam 3 * ∑ i : Fin n, (∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ) * v i := by
    simp only [mvskGradient_apply, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
  rw [hid, ← inner_eq_sum]
  have h1 := inner_integral_coord_mul (m := 1) hR2 w v
  have h2 := inner_integral_coord_mul (m := 2) hR3 w v
  have h3 := inner_integral_coord_mul (m := 3) hR4 w v
  rw [inner_eq_sum] at h1 h2 h3
  simp only [pow_one] at h1
  rw [← h1, ← h2, ← h3]

/-- Linear-combination expansion of `mvskHessian` (`MVSK.tex:509`). -/
theorem mvskHessian_eq_linComb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mvskHessian R μ lam w i j =
      2 * lam 1 * covMatrix R μ i j -
        6 * lam 2 * ∫ ω, R ω i * R ω j * ⟪R ω, w⟫ ∂μ +
        12 * lam 3 * ∫ ω, R ω i * R ω j * ⟪R ω, w⟫ ^ 2 ∂μ := by
  have hint2 : Integrable (fun ω ↦ 2 * lam 1 * (R ω i * R ω j)) μ := by
    simpa only [pow_zero, mul_one] using
      (integrable_coord2_mul_inner_pow (m := 0) hR2 w i j).const_mul (2 * lam 1)
  have hint3 : Integrable (fun ω ↦ 6 * lam 2 * (R ω i * R ω j * ⟪R ω, w⟫)) μ := by
    simpa only [pow_one] using
      (integrable_coord2_mul_inner_pow (m := 1) hR3 w i j).const_mul (6 * lam 2)
  have hint4 : Integrable (fun ω ↦ 12 * lam 3 * (R ω i * R ω j * ⟪R ω, w⟫ ^ 2)) μ :=
    (integrable_coord2_mul_inner_pow (m := 2) hR4 w i j).const_mul (12 * lam 3)
  have hint43 : Integrable (fun ω ↦ 12 * lam 3 * (R ω i * R ω j * ⟪R ω, w⟫ ^ 2) -
      6 * lam 2 * (R ω i * R ω j * ⟪R ω, w⟫)) μ := hint4.sub hint3
  have hfun : (fun ω ↦ 2 * phiScalar lam (R ω) w * (R ω i * R ω j)) =
      fun ω ↦ 12 * lam 3 * (R ω i * R ω j * ⟪R ω, w⟫ ^ 2) -
        6 * lam 2 * (R ω i * R ω j * ⟪R ω, w⟫) +
        2 * lam 1 * (R ω i * R ω j) := by
    ext ω; simp only [phiScalar_def]; ring
  rw [mvskHessian_apply, hfun, integral_add hint43 hint2, integral_sub hint4 hint3,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [covMatrix_apply]; ring

/-- `mvskHessian R μ lam w` is Hermitian (symmetric over `ℝ`). -/
theorem mvskHessian_isHermitian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : (mvskHessian R μ lam w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, mvskHessian_apply]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ by ring)

/-- Quadratic form identity `v^T H(F_\lambda)(w) v = E[2 \Phi_\lambda(R, w) \langle R, v \rangle^2]`
(`MVSK.tex:511`). -/
theorem dotProduct_mvskHessian_mulVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (lam : Fin 4 → ℝ) (w v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (mvskHessian R μ lam w *ᵥ v.ofLp) =
      ∫ ω, 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2 ∂μ := by
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun ω ↦ 2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j)) μ := by
    intro i j
    have hfun : (fun ω ↦ 2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j)) =
        fun ω ↦ (12 * lam 3 * (R ω i * R ω j * ⟪R ω, w⟫ ^ 2) -
          6 * lam 2 * (R ω i * R ω j * ⟪R ω, w⟫) +
          2 * lam 1 * (R ω i * R ω j)) * (v i * v j) := by
      ext ω; simp only [phiScalar_def]; ring
    rw [hfun]
    have h0 := (integrable_coord2_mul_inner_pow (m := 0) hR2 w i j).const_mul (2 * lam 1)
    have h1 := (integrable_coord2_mul_inner_pow (m := 1) hR3 w i j).const_mul (6 * lam 2)
    have h2 := (integrable_coord2_mul_inner_pow (m := 2) hR4 w i j).const_mul (12 * lam 3)
    simp only [pow_zero, mul_one] at h0
    simp only [pow_one] at h1
    exact ((h2.sub h1).add h0).mul_const _
  have hexp : ∀ ω : Ω, 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j) := fun ω ↦ by
    rw [sq, inner_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show (∫ ω, 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2 ∂μ) =
      ∫ ω, ∑ i : Fin n, ∑ j : Fin n,
        2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j) ∂μ by
    simp_rw [hexp]]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint_ij i j]
  have hinter : ∀ i : Fin n,
      ∫ ω, (∑ j : Fin n, 2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j)) ∂μ =
      ∑ j : Fin n, ∫ ω, 2 * phiScalar lam (R ω) w * (R ω i * R ω j) * (v i * v j) ∂μ :=
    fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  simp_rw [hinter, integral_mul_const]
  simp only [dotProduct, Matrix.mulVec, mvskHessian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end GradientAndHessianDefs

/-! ### 2. Fréchet Derivatives, Gradients, and Corollary 5 (KKT Necessity) -/

section GradientsAndKKT

private lemma isLittleO_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    (C : ℝ) (f : E → ℝ) (hf : ∀ h : E, ‖h‖ ≤ 1 → ‖f h‖ ≤ C * ‖h‖ ^ 2) :
    f =o[𝓝 (0 : E)] fun h ↦ h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min 1 (c / (max C 0 + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ c / (max C 0 + 1) := (hh.trans_le (min_le_right _ _)).le
  have hC : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  have hpos : 0 < max C 0 + 1 := by positivity
  have hmul : C * ‖h‖ ≤ c := by
    calc C * ‖h‖ ≤ (max C 0 + 1) * ‖h‖ := by gcongr
      _ ≤ (max C 0 + 1) * (c / (max C 0 + 1)) := by gcongr
      _ = c := mul_div_cancel₀ c hpos.ne'
  calc ‖f h‖ ≤ C * ‖h‖ ^ 2 := hf h hh1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by gcongr

/-- `HasGradientAt` for `meanObj M`. -/
theorem hasGradientAt_meanObj {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (meanObj M) M w :=
  hasGradientAt_iff_hasFDerivAt.mpr
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) M).hasFDerivAt)

private lemma integrable_inner_pow_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ)
    (w : EuclideanSpace ℝ (Fin n)) : Integrable (fun ω ↦ ⟪R ω, w⟫ ^ k) μ := by
  have hdom : Integrable (fun ω ↦ ‖w‖ ^ k * ‖R ω‖ ^ k) μ :=
    (integrable_norm_pow_of_memLp hk hR).const_mul _
  refine hdom.mono ((aestronglyMeasurable_inner hR w).pow k) (ae_of_all μ fun ω ↦ ?_)
  have hin : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
  calc ‖⟪R ω, w⟫ ^ k‖ = |⟪R ω, w⟫| ^ k := by simp [Real.norm_eq_abs]
    _ ≤ (‖R ω‖ * ‖w‖) ^ k := by gcongr
    _ = ‖w‖ ^ k * ‖R ω‖ ^ k := by ring
    _ ≤ ‖‖w‖ ^ k * ‖R ω‖ ^ k‖ := le_abs_self _

/-- `HasGradientAt` for variance `momentObj R μ 2`. -/
theorem hasGradientAt_momentObj_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 2 μ) (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (momentObj R μ 2)
      (WithLp.toLp 2 fun i ↦ 2 * ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ) w := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let g₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ 2 * ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ
  have hg₂ : g₂ = (2 : ℝ) • WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * ⟪R ω, w⟫ ∂μ := by ext i; rfl
  have hint_inner : ∀ h : EuclideanSpace ℝ (Fin n),
      ⟪g₂, h⟫ = 2 * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, h⟫ ∂μ := fun h ↦ by
    rw [hg₂, inner_smul_left, conj_trivial]
    congr 1
    simpa only [pow_one] using inner_integral_coord_mul (m := 1) hR w h
  refine isLittleO_const_mul_norm_sq (∫ ω, ‖R ω‖ ^ 2 ∂μ)
    (fun h ↦ momentObj R μ 2 (w + h) - momentObj R μ 2 w - ⟪g₂, h⟫) fun h _ ↦ ?_
  have h1 := integrable_inner_pow_memLp (by decide) hR (w + h)
  have h2 := integrable_inner_pow_memLp (by decide) hR w
  have h3 : Integrable (fun ω ↦ 2 * (⟪R ω, w⟫ * ⟪R ω, h⟫)) μ :=
    Integrable.const_mul
      (by simpa only [pow_one] using integrable_inner_pow_mul_inner (m := 1) hR w h) 2
  have h12 : Integrable (fun ω ↦ ⟪R ω, w + h⟫ ^ 2 - ⟪R ω, w⟫ ^ 2) μ := h1.sub h2
  have hrem : momentObj R μ 2 (w + h) - momentObj R μ 2 w - ⟪g₂, h⟫ =
      ∫ ω, ⟪R ω, h⟫ ^ 2 ∂μ := by
    rw [momentObj_eq_integral, momentObj_eq_integral, hint_inner, ← integral_const_mul,
      ← integral_sub h1 h2, ← integral_sub h12 h3]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only; rw [inner_add_right]; ring
  rw [hrem]
  calc ‖∫ ω, ⟪R ω, h⟫ ^ 2 ∂μ‖ ≤ ∫ ω, ‖⟪R ω, h⟫ ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖R ω‖ ^ 2 * ‖h‖ ^ 2 ∂μ := by
        refine integral_mono ((integrable_inner_pow_memLp (by decide) hR h).norm)
          ((integrable_norm_pow_of_memLp (by decide) hR).mul_const _) fun ω ↦ ?_
        have hin : |⟪R ω, h⟫| ≤ ‖R ω‖ * ‖h‖ := abs_real_inner_le_norm (R ω) h
        calc ‖⟪R ω, h⟫ ^ 2‖ = |⟪R ω, h⟫| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ (‖R ω‖ * ‖h‖) ^ 2 := by gcongr
          _ = ‖R ω‖ ^ 2 * ‖h‖ ^ 2 := by ring
    _ = (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖h‖ ^ 2 := integral_mul_const _ _

/-- `HasGradientAt` for skewness `momentObj R μ 3`. -/
theorem hasGradientAt_momentObj_three {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 3 μ) (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (momentObj R μ 3)
      (WithLp.toLp 2 fun i ↦ 3 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ) w := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let g₃ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ 3 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ
  have hg₃ : g₃ = (3 : ℝ) • WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * ⟪R ω, w⟫ ^ 2 ∂μ := by ext i; rfl
  have hint_inner : ∀ h : EuclideanSpace ℝ (Fin n),
      ⟪g₃, h⟫ = 3 * ∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ∂μ := fun h ↦ by
    rw [hg₃, inner_smul_left, conj_trivial]
    congr 1
    exact inner_integral_coord_mul (m := 2) hR w h
  refine isLittleO_const_mul_norm_sq ((3 * ‖w‖ + 1) * ∫ ω, ‖R ω‖ ^ 3 ∂μ)
    (fun h ↦ momentObj R μ 3 (w + h) - momentObj R μ 3 w - ⟪g₃, h⟫) fun h hh1 ↦ ?_
  have h1 := integrable_inner_pow_memLp (by decide) hR (w + h)
  have h2 := integrable_inner_pow_memLp (by decide) hR w
  have h3 : Integrable (fun ω ↦ 3 * (⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫)) μ :=
    (integrable_inner_pow_mul_inner (m := 2) hR w h).const_mul 3
  have h12 : Integrable (fun ω ↦ ⟪R ω, w + h⟫ ^ 3 - ⟪R ω, w⟫ ^ 3) μ := h1.sub h2
  have hrem : momentObj R μ 3 (w + h) - momentObj R μ 3 w - ⟪g₃, h⟫ =
      ∫ ω, (3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3) ∂μ := by
    rw [momentObj_eq_integral, momentObj_eq_integral, hint_inner, ← integral_const_mul,
      ← integral_sub h1 h2, ← integral_sub h12 h3]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only; rw [inner_add_right]; ring
  rw [hrem]
  have hint_diff : Integrable (fun ω ↦ 3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3) μ := by
    have heq : (fun ω ↦ 3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3) =
        fun ω ↦ ⟪R ω, w + h⟫ ^ 3 - ⟪R ω, w⟫ ^ 3 - 3 * (⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫) := by
      ext ω; rw [inner_add_right]; ring
    rw [heq]; exact h12.sub h3
  calc ‖∫ ω, (3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3) ∂μ‖
        ≤ ∫ ω, ‖3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ((3 * ‖w‖ + 1) * ‖R ω‖ ^ 3) * ‖h‖ ^ 2 ∂μ := by
        refine integral_mono hint_diff.norm
          (((integrable_norm_pow_of_memLp (by decide) hR).const_mul _).mul_const _) fun ω ↦ ?_
        have hw : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
        have hh : |⟪R ω, h⟫| ≤ ‖R ω‖ * ‖h‖ := abs_real_inner_le_norm (R ω) h
        calc ‖3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2 + ⟪R ω, h⟫ ^ 3‖
              ≤ ‖3 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 2‖ + ‖⟪R ω, h⟫ ^ 3‖ := norm_add_le _ _
          _ = 3 * |⟪R ω, w⟫| * |⟪R ω, h⟫| ^ 2 + |⟪R ω, h⟫| ^ 3 := by
              simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_ofNat, mul_assoc]
          _ ≤ 3 * (‖R ω‖ * ‖w‖) * (‖R ω‖ * ‖h‖) ^ 2 + (‖R ω‖ * ‖h‖) ^ 3 := by gcongr
          _ = 3 * ‖w‖ * ‖R ω‖ ^ 3 * ‖h‖ ^ 2 + ‖R ω‖ ^ 3 * (‖h‖ * ‖h‖ ^ 2) := by ring
          _ ≤ 3 * ‖w‖ * ‖R ω‖ ^ 3 * ‖h‖ ^ 2 + ‖R ω‖ ^ 3 * (1 * ‖h‖ ^ 2) := by gcongr
          _ = ((3 * ‖w‖ + 1) * ‖R ω‖ ^ 3) * ‖h‖ ^ 2 := by ring
    _ = ((3 * ‖w‖ + 1) * ∫ ω, ‖R ω‖ ^ 3 ∂μ) * ‖h‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul, mul_assoc]

/-- `HasGradientAt` for kurtosis `momentObj R μ 4`. -/
theorem hasGradientAt_momentObj_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 4 μ) (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (momentObj R μ 4)
      (WithLp.toLp 2 fun i ↦ 4 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ) w := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let g₄ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ 4 * ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ
  have hg₄ : g₄ = (4 : ℝ) • WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * ⟪R ω, w⟫ ^ 3 ∂μ := by ext i; rfl
  have hint_inner : ∀ h : EuclideanSpace ℝ (Fin n),
      ⟪g₄, h⟫ = 4 * ∫ ω, ⟪R ω, w⟫ ^ 3 * ⟪R ω, h⟫ ∂μ := fun h ↦ by
    rw [hg₄, inner_smul_left, conj_trivial]
    congr 1
    exact inner_integral_coord_mul (m := 3) hR w h
  refine isLittleO_const_mul_norm_sq ((6 * ‖w‖ ^ 2 + 4 * ‖w‖ + 1) * ∫ ω, ‖R ω‖ ^ 4 ∂μ)
    (fun h ↦ momentObj R μ 4 (w + h) - momentObj R μ 4 w - ⟪g₄, h⟫) fun h hh1 ↦ ?_
  have h1 := integrable_inner_pow_memLp (by decide) hR (w + h)
  have h2 := integrable_inner_pow_memLp (by decide) hR w
  have h3 : Integrable (fun ω ↦ 4 * (⟪R ω, w⟫ ^ 3 * ⟪R ω, h⟫)) μ :=
    (integrable_inner_pow_mul_inner (m := 3) hR w h).const_mul 4
  have h12 : Integrable (fun ω ↦ ⟪R ω, w + h⟫ ^ 4 - ⟪R ω, w⟫ ^ 4) μ := h1.sub h2
  have hrem : momentObj R μ 4 (w + h) - momentObj R μ 4 w - ⟪g₄, h⟫ =
      ∫ ω, (6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 +
        ⟪R ω, h⟫ ^ 4) ∂μ := by
    rw [momentObj_eq_integral, momentObj_eq_integral, hint_inner, ← integral_const_mul,
      ← integral_sub h1 h2, ← integral_sub h12 h3]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only; rw [inner_add_right]; ring
  rw [hrem]
  have hint_diff : Integrable (fun ω ↦
      6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 + ⟪R ω, h⟫ ^ 4) μ := by
    have heq : (fun ω ↦ 6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 +
        ⟪R ω, h⟫ ^ 4) =
        fun ω ↦ ⟪R ω, w + h⟫ ^ 4 - ⟪R ω, w⟫ ^ 4 - 4 * (⟪R ω, w⟫ ^ 3 * ⟪R ω, h⟫) := by
      ext ω; rw [inner_add_right]; ring
    rw [heq]; exact h12.sub h3
  calc ‖∫ ω, (6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 +
        ⟪R ω, h⟫ ^ 4) ∂μ‖
        ≤ ∫ ω, ‖6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 +
            ⟪R ω, h⟫ ^ 4‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ((6 * ‖w‖ ^ 2 + 4 * ‖w‖ + 1) * ‖R ω‖ ^ 4) * ‖h‖ ^ 2 ∂μ := by
        refine integral_mono hint_diff.norm
          (((integrable_norm_pow_of_memLp (by decide) hR).const_mul _).mul_const _) fun ω ↦ ?_
        have hw : |⟪R ω, w⟫| ≤ ‖R ω‖ * ‖w‖ := abs_real_inner_le_norm (R ω) w
        have hh : |⟪R ω, h⟫| ≤ ‖R ω‖ * ‖h‖ := abs_real_inner_le_norm (R ω) h
        have hna := norm_add_le (6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2) (4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3)
        calc ‖6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3 + ⟪R ω, h⟫ ^ 4‖
              ≤ ‖6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2 + 4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3‖ +
                  ‖⟪R ω, h⟫ ^ 4‖ := norm_add_le _ _
          _ ≤ ‖6 * ⟪R ω, w⟫ ^ 2 * ⟪R ω, h⟫ ^ 2‖ + ‖4 * ⟪R ω, w⟫ * ⟪R ω, h⟫ ^ 3‖ +
                  ‖⟪R ω, h⟫ ^ 4‖ := by linarith
          _ = 6 * |⟪R ω, w⟫| ^ 2 * |⟪R ω, h⟫| ^ 2 + 4 * |⟪R ω, w⟫| * |⟪R ω, h⟫| ^ 3 +
                  |⟪R ω, h⟫| ^ 4 := by
              simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_ofNat, mul_assoc]
          _ ≤ 6 * (‖R ω‖ * ‖w‖) ^ 2 * (‖R ω‖ * ‖h‖) ^ 2 +
                  4 * (‖R ω‖ * ‖w‖) * (‖R ω‖ * ‖h‖) ^ 3 + (‖R ω‖ * ‖h‖) ^ 4 := by gcongr
          _ = 6 * ‖w‖ ^ 2 * ‖R ω‖ ^ 4 * ‖h‖ ^ 2 +
                  4 * ‖w‖ * ‖R ω‖ ^ 4 * (‖h‖ * ‖h‖ ^ 2) +
                  ‖R ω‖ ^ 4 * (‖h‖ ^ 2 * ‖h‖ ^ 2) := by ring
          _ ≤ 6 * ‖w‖ ^ 2 * ‖R ω‖ ^ 4 * ‖h‖ ^ 2 +
                  4 * ‖w‖ * ‖R ω‖ ^ 4 * (1 * ‖h‖ ^ 2) +
                  ‖R ω‖ ^ 4 * (1 ^ 2 * ‖h‖ ^ 2) := by gcongr
          _ = ((6 * ‖w‖ ^ 2 + 4 * ‖w‖ + 1) * ‖R ω‖ ^ 4) * ‖h‖ ^ 2 := by ring
    _ = ((6 * ‖w‖ ^ 2 + 4 * ‖w‖ + 1) * ∫ ω, ‖R ω‖ ^ 4 ∂μ) * ‖h‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul, mul_assoc]

/-- Exact gradient theorem for `scalarizedMvsk` (`MVSK.tex:503`):
`HasGradientAt (scalarizedMvsk M R μ lam) (mvskGradient M R μ lam w) w`. -/
theorem hasGradientAt_scalarizedMvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (scalarizedMvsk M R μ lam) (mvskGradient M R μ lam w) w := by
  have hf1 := ((hasGradientAt_meanObj M w).hasFDerivAt.const_mul (lam 0)).neg
  have hf2 := (hasGradientAt_momentObj_two hR2 w).hasFDerivAt.const_mul (lam 1)
  have hf3 := (hasGradientAt_momentObj_three hR3 w).hasFDerivAt.const_mul (lam 2)
  have hf4 := (hasGradientAt_momentObj_four hR4 w).hasFDerivAt.const_mul (lam 3)
  have hcomb := ((hf1.add hf2).sub hf3).add hf4
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomb using 1
  · ext y; simp [scalarizedMvsk_apply]
  · ext v
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, add_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, mvskGradient_apply, inner_eq_sum,
      add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
    ring

/-- Each coordinate of `mvskMinObj M R μ` is differentiable on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiableAt_mvskMinObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ mvskMinObj M R μ y i) w := by
  fin_cases i
  · exact (hasGradientAt_meanObj M w).differentiableAt.neg
  · exact (hasGradientAt_momentObj_two hR2 w).differentiableAt
  · exact (hasGradientAt_momentObj_three hR3 w).differentiableAt.neg
  · exact (hasGradientAt_momentObj_four hR4 w).differentiableAt

/-- Linear inequality/equality representation of `portfolioSimplex n` in the `g ≥ 0` convention:
`g j w = w j` for `j < n`, `∑ i, w i - 1` at `n`, and `1 - ∑ i, w i` at `n + 1`. -/
@[expose] def simplexConstraints (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) : ℝ :=
  if h : j.1 < n then w ⟨j.1, h⟩
  else if j.1 = n then (∑ i : Fin n, w i) - 1
  else 1 - ∑ i : Fin n, w i

/-- `geFeasibleSet (simplexConstraints n) = portfolioSimplex n`. -/
theorem geFeasibleSet_simplexConstraints (n : ℕ) :
    geFeasibleSet (simplexConstraints n) = portfolioSimplex n := by
  ext w
  simp only [mem_geFeasibleSet_iff, mem_portfolioSimplex_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hnn, hsum⟩ j ↦ ?_⟩
  · simpa [simplexConstraints, i.2] using h ⟨i.1, by omega⟩
  · have hge := h ⟨n, by omega⟩
    have hle := h ⟨n + 1, by omega⟩
    simp only [simplexConstraints, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hge
    have h1 : ¬ n + 1 < n := by omega
    have h2 : ¬ n + 1 = n := by omega
    simp only [simplexConstraints, h1, ↓reduceDIte, h2, ↓reduceIte] at hle
    linarith
  · dsimp only [simplexConstraints]
    split_ifs with h1 h2
    · exact hnn _
    · linarith
    · linarith

/-- Every component of `simplexConstraints n` is everywhere differentiable. -/
theorem differentiableAt_simplexConstraints (n : ℕ) (w : EuclideanSpace ℝ (Fin n))
    (j : Fin (n + 2)) :
    DifferentiableAt ℝ (fun y ↦ simplexConstraints n y j) w := by
  dsimp only [simplexConstraints]
  split_ifs with h1 h2
  · exact (EuclideanSpace.proj (⟨j.1, h1⟩ : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt
  · exact (DifferentiableAt.fun_sum fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt).sub_const 1
  · exact (DifferentiableAt.const_sub (DifferentiableAt.fun_sum fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt) 1)

/-- **Corollary 5 (`MVSK.tex:492-494`)**: for every Pareto optimal point `wStar`
of `MVSK` on `portfolioSimplex n` satisfying the Kuhn-Tucker qualification condition
`NoImprovingKTDirGe (mvskMinObj M R μ) (simplexConstraints n) wStar`, there exist
`lam ∈ stdSimplexSet 4` with `∀ i, 0 < lam i` and `eta ≥ 0` making `wStar` a positive KKT point
of the scalarized problem. -/
theorem mvsk_kkt_necessary {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) {M wStar : EuclideanSpace ℝ (Fin n)}
    (hpareto : MvskParetoOptimal (portfolioSimplex n) M R μ wStar)
    (hkt : NoImprovingKTDirGe (mvskMinObj M R μ) (simplexConstraints n) wStar) :
    ∃ (lam : Fin 4 → ℝ) (eta : Fin (n + 2) → ℝ),
      IsPositiveKKTGe (mvskMinObj M R μ) (simplexConstraints n) wStar lam eta := by
  have hpareto' : Multiobjective.IsEfficient (geFeasibleSet (simplexConstraints n))
      (mvskMinObj M R μ) wStar := by
    rwa [geFeasibleSet_simplexConstraints]
  exact ehrgott_kkt_ge (differentiableAt_mvskMinObj hR2 hR3 hR4 M wStar)
    (differentiableAt_simplexConstraints n wStar) hpareto' hkt

/-- **Convex global optimality specialization (`MVSK.tex:324-327,485`)**: if `(wStar, lam, eta)`
satisfies `IsPositiveKKTGe` for `MVSK` and `scalarizedMvsk M R μ lam` is convex on
`portfolioSimplex n`, then `wStar` globally minimizes `scalarizedMvsk M R μ lam` on
`portfolioSimplex n`. -/
theorem mvsk_kkt_globalMin_of_convex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) {M wStar : EuclideanSpace ℝ (Fin n)} {lam : Fin 4 → ℝ}
    {eta : Fin (n + 2) → ℝ}
    (hconv : ConvexOn ℝ (portfolioSimplex n) (scalarizedMvsk M R μ lam))
    (hkkt : IsPositiveKKTGe (mvskMinObj M R μ) (simplexConstraints n) wStar lam eta) :
    IsMinOn (scalarizedMvsk M R μ lam) (portfolioSimplex n) wStar := by
  rw [← geFeasibleSet_simplexConstraints] at hconv ⊢
  exact globalMin_of_isPositiveKKTGe_of_convex
    (by rw [geFeasibleSet_simplexConstraints]; exact convex_portfolioSimplex n)
    hconv
    (differentiableAt_mvskMinObj hR2 hR3 hR4 M wStar)
    (differentiableAt_simplexConstraints n wStar)
    hkkt

end GradientsAndKKT

/-! ### 3. Line Calculus and Second-Derivative Convexity Criteria -/

section LineCalculusAndConvexity

/-- First derivative along any line `t ↦ w + t • v`:
`d/dt F_λ(w + t v) = ⟨∇ F_λ(w + t v), v⟩`. -/
theorem hasDerivAt_scalarizedMvsk_line {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ scalarizedMvsk M R μ lam (w + s • v))
      ⟪mvskGradient M R μ lam (w + t • v), v⟫ t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add w
    convert h1 using 1
    · ext s; simp [id_eq]
    · simp
  have hgrad := (hasGradientAt_scalarizedMvsk hR2 hR3 hR4 M lam (w + t • v)).hasFDerivAt
  convert hgrad.comp_hasDerivAt t hγ using 1
  · ext s; simp [scalarizedMvsk_apply]
  · simp [InnerProductSpace.toDual_apply_apply]

/-- Second derivative along any line `t ↦ w + t • v` (`MVSK.tex:509-511`):
`d/dt ⟨∇ F_λ(w + t v), v⟩ = v^T H(F_λ)(w + t v) v`. -/
theorem hasDerivAt_grad_scalarizedMvsk_line {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪mvskGradient M R μ lam (w + s • v), v⟫)
      (v.ofLp ⬝ᵥ (mvskHessian R μ lam (w + t • v) *ᵥ v.ofLp)) t := by
  have hi20 : Integrable (fun ω ↦ ⟪R ω, v⟫ ^ 2) μ := by
    simpa only [pow_zero, one_mul] using
      integrable_inner_pow_mul_inner_sq (m := 0) (by norm_num; exact hR2) w v
  have hi21 : Integrable (fun ω ↦ ⟪R ω, w⟫ * ⟪R ω, v⟫) μ := by
    simpa only [pow_one] using integrable_inner_pow_mul_inner (m := 1) (by norm_num; exact hR2) w v
  have hi30 : Integrable (fun ω ↦ ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫) μ :=
    integrable_inner_pow_mul_inner (m := 2) (by norm_num; exact hR3) w v
  have hi31 : Integrable (fun ω ↦ ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) μ := by
    simpa only [pow_one] using
      integrable_inner_pow_mul_inner_sq (m := 1) (by norm_num; exact hR3) w v
  have hi32 : Integrable (fun ω ↦ ⟪R ω, v⟫ ^ 3) μ := by
    simpa only [← pow_succ] using
      integrable_inner_pow_mul_inner (m := 2) (by norm_num; exact hR3) v v
  have hi40 : Integrable (fun ω ↦ ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫) μ :=
    integrable_inner_pow_mul_inner (m := 3) (by norm_num; exact hR4) w v
  have hi41 : Integrable (fun ω ↦ ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2) μ :=
    integrable_inner_pow_mul_inner_sq (m := 2) (by norm_num; exact hR4) w v
  have hi42 : Integrable (fun ω ↦ ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3) μ := by
    simpa only [mul_comm (⟪R _ , w⟫)] using
      integrable_inner_pow_mul_inner (m := 3) (by norm_num; exact hR4) v w
  have hi43 : Integrable (fun ω ↦ ⟪R ω, v⟫ ^ 4) μ :=
    integrable_inner_pow_memLp (by decide) hR4 v
  let A₀ : ℝ := -(lam 0 * ⟪M, v⟫) + 2 * lam 1 * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ∂μ -
      3 * lam 2 * ∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ∂μ + 4 * lam 3 * ∫ ω, ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ ∂μ
  let A₁ : ℝ := 2 * lam 1 * ∫ ω, ⟪R ω, v⟫ ^ 2 ∂μ -
      6 * lam 2 * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2 ∂μ +
      12 * lam 3 * ∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2 ∂μ
  let A₂ : ℝ := -3 * lam 2 * ∫ ω, ⟪R ω, v⟫ ^ 3 ∂μ +
      12 * lam 3 * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3 ∂μ
  let A₃ : ℝ := 4 * lam 3 * ∫ ω, ⟪R ω, v⟫ ^ 4 ∂μ
  have hpoly : ∀ s : ℝ, ⟪mvskGradient M R μ lam (w + s • v), v⟫ =
      A₀ + A₁ * s + A₂ * s ^ 2 + A₃ * s ^ 3 := fun s ↦ by
    rw [inner_mvskGradient_eq_integral hR2 hR3 hR4 M lam (w + s • v) v]
    have h_l2 : ∫ ω, ⟪R ω, w + s • v⟫ * ⟪R ω, v⟫ ∂μ =
        (∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ∂μ) + s * ∫ ω, ⟪R ω, v⟫ ^ 2 ∂μ := by
      have hid : (fun ω ↦ ⟪R ω, w + s • v⟫ * ⟪R ω, v⟫) =
          fun ω ↦ ⟪R ω, w⟫ * ⟪R ω, v⟫ + s * ⟪R ω, v⟫ ^ 2 := by
        ext ω; rw [inner_add_right, inner_smul_right]; ring
      rw [hid, integral_add hi21 (hi20.const_mul s), integral_const_mul]
    have h_l3 : ∫ ω, ⟪R ω, w + s • v⟫ ^ 2 * ⟪R ω, v⟫ ∂μ =
        (∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ∂μ) + (2 * s) * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2 ∂μ +
        s ^ 2 * ∫ ω, ⟪R ω, v⟫ ^ 3 ∂μ := by
      have hid : (fun ω ↦ ⟪R ω, w + s • v⟫ ^ 2 * ⟪R ω, v⟫) =
          fun ω ↦ ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ + (2 * s) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) +
            s ^ 2 * ⟪R ω, v⟫ ^ 3 := by
        ext ω; rw [inner_add_right, inner_smul_right]; ring
      have ha3 : Integrable (fun ω ↦
          ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ + (2 * s) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2)) μ :=
        hi30.add (hi31.const_mul _)
      rw [hid, integral_add ha3 (hi32.const_mul _), integral_add hi30 (hi31.const_mul _),
        integral_const_mul, integral_const_mul]
    have h_l4 : ∫ ω, ⟪R ω, w + s • v⟫ ^ 3 * ⟪R ω, v⟫ ∂μ =
        (∫ ω, ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ ∂μ) + (3 * s) * ∫ ω, ⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2 ∂μ +
        (3 * s ^ 2) * ∫ ω, ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3 ∂μ + s ^ 3 * ∫ ω, ⟪R ω, v⟫ ^ 4 ∂μ := by
      have hid : (fun ω ↦ ⟪R ω, w + s • v⟫ ^ 3 * ⟪R ω, v⟫) =
          fun ω ↦ ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ + (3 * s) * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2) +
            (3 * s ^ 2) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3) + s ^ 3 * ⟪R ω, v⟫ ^ 4 := by
        ext ω; rw [inner_add_right, inner_smul_right]; ring
      have ha1 : Integrable (fun ω ↦
          ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ + (3 * s) * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2)) μ :=
        hi40.add (hi41.const_mul _)
      have ha2 : Integrable (fun ω ↦
          ⟪R ω, w⟫ ^ 3 * ⟪R ω, v⟫ + (3 * s) * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2) +
            (3 * s ^ 2) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3)) μ := ha1.add (hi42.const_mul _)
      rw [hid, integral_add ha2 (hi43.const_mul _), integral_add ha1 (hi42.const_mul _),
        integral_add hi40 (hi41.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [h_l2, h_l3, h_l4]
    dsimp only [A₀, A₁, A₂, A₃]; ring
  have hderiv : HasDerivAt (fun s : ℝ ↦ A₀ + A₁ * s + A₂ * s ^ 2 + A₃ * s ^ 3)
      (A₁ + 2 * A₂ * t + 3 * A₃ * t ^ 2) t := by
    have hd1 := ((hasDerivAt_id t).const_mul A₁).const_add A₀
    have hd2 := (hasDerivAt_pow 2 t).const_mul A₂
    have hd3 := (hasDerivAt_pow 3 t).const_mul A₃
    convert (hd1.add hd2).add hd3 using 1
    · ext s; simp [id_eq]
    · ring
  have heq_fun : (fun s : ℝ ↦ ⟪mvskGradient M R μ lam (w + s • v), v⟫) =
      fun s : ℝ ↦ A₀ + A₁ * s + A₂ * s ^ 2 + A₃ * s ^ 3 := funext hpoly
  rw [heq_fun]
  have hrhs : A₁ + 2 * A₂ * t + 3 * A₃ * t ^ 2 =
      v.ofLp ⬝ᵥ (mvskHessian R μ lam (w + t • v) *ᵥ v.ofLp) := by
    rw [dotProduct_mvskHessian_mulVec hR2 hR3 hR4 lam (w + t • v) v]
    have hid : (fun ω ↦ 2 * phiScalar lam (R ω) (w + t • v) * ⟪R ω, v⟫ ^ 2) =
        fun ω ↦ 2 * lam 1 * ⟪R ω, v⟫ ^ 2 - 6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) -
          (6 * lam 2 * t) * ⟪R ω, v⟫ ^ 3 + 12 * lam 3 * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2) +
          (24 * lam 3 * t) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3) + (12 * lam 3 * t ^ 2) * ⟪R ω, v⟫ ^ 4 := by
      ext ω; simp only [phiScalar_def, inner_add_right, inner_smul_right]; ring
    have k1 : Integrable (fun ω ↦
        2 * lam 1 * ⟪R ω, v⟫ ^ 2 - 6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2)) μ :=
      (hi20.const_mul _).sub (hi31.const_mul _)
    have k2 : Integrable (fun ω ↦
        2 * lam 1 * ⟪R ω, v⟫ ^ 2 - 6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) -
          (6 * lam 2 * t) * ⟪R ω, v⟫ ^ 3) μ := k1.sub (hi32.const_mul _)
    have k3 : Integrable (fun ω ↦
        2 * lam 1 * ⟪R ω, v⟫ ^ 2 - 6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) -
          (6 * lam 2 * t) * ⟪R ω, v⟫ ^ 3 +
          12 * lam 3 * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2)) μ := k2.add (hi41.const_mul _)
    have k4 : Integrable (fun ω ↦
        2 * lam 1 * ⟪R ω, v⟫ ^ 2 - 6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) -
          (6 * lam 2 * t) * ⟪R ω, v⟫ ^ 3 +
          12 * lam 3 * (⟪R ω, w⟫ ^ 2 * ⟪R ω, v⟫ ^ 2) +
          (24 * lam 3 * t) * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 3)) μ := k3.add (hi42.const_mul _)
    rw [hid, integral_add k4 (hi43.const_mul _), integral_add k3 (hi42.const_mul _),
      integral_add k2 (hi41.const_mul _), integral_sub k1 (hi32.const_mul _),
      integral_sub (hi20.const_mul _) (hi31.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    dsimp only [A₁, A₂, A₃]; ring
  rwa [← hrhs]

/-- Second-derivative convexity criterion on a convex set `S`: if `H(F_λ)(w)` is nonnegative along
every secant direction `y - x` (`w, x, y ∈ S`), then `scalarizedMvsk M R μ lam` is convex on `S`.
-/
theorem convexOn_of_mvskHessian_dir_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hH : ∀ w ∈ S, ∀ x ∈ S, ∀ y ∈ S,
      0 ≤ (y - x).ofLp ⬝ᵥ (mvskHessian R μ lam w *ᵥ (y - x).ofLp)) :
    ConvexOn ℝ S (scalarizedMvsk M R μ lam) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ scalarizedMvsk M R μ lam (γ t)
  let g' : ℝ → ℝ := fun t ↦ ⟪mvskGradient M R μ lam (γ t), v⟫
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    hasDerivAt_scalarizedMvsk_line hR2 hR3 hR4 M lam x v
  have hg'' : ∀ t : ℝ, HasDerivAt g' (v.ofLp ⬝ᵥ (mvskHessian R μ lam (γ t) *ᵥ v.ofLp)) t :=
    hasDerivAt_grad_scalarizedMvsk_line hR2 hR3 hR4 M lam x v
  have hderiv_eq : deriv g = g' := funext fun t ↦ (hg' t).deriv
  have hg_diff : DifferentiableOn ℝ g (Set.Icc 0 1) :=
    fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt
  have hg'_diff : DifferentiableOn ℝ (deriv g) (Set.Icc 0 1) := by
    rw [hderiv_eq]
    exact fun t _ ↦ (hg'' t).differentiableAt.differentiableWithinAt
  have h2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (deriv^[2] g) t := fun t ht ↦ by
    change 0 ≤ deriv (deriv g) t
    rw [hderiv_eq, (hg'' t).deriv]
    have hγ_mem : γ t ∈ S := by
      have heq : γ t = (1 - t) • x + t • y := by
        dsimp only [γ, v]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    exact hH (γ t) hγ_mem x hx y hy
  have hconv := convexOn_of_deriv2_nonneg' (convex_Icc 0 1) hg_diff hg'_diff h2_nonneg
  have h01 := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by
    dsimp only [γ, v]
    rw [mul_zero, zero_add, mul_one, smul_sub]
    calc x + (b • y - b • x) = (1 - b) • x + b • y := by rw [sub_smul, one_smul]; abel
      _ = a • x + b • y := by rw [show (1 - b : ℝ) = a by linarith]
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  dsimp only [g] at h01
  simp only [smul_eq_mul, hγ0, hγ1] at h01
  rwa [hγb] at h01

/-- Hessian PSD implies convexity (`MVSK.tex:580-583`): if `mvskHessian R μ lam w` is positive
semidefinite for all `w ∈ S` on a convex set `S`, then `scalarizedMvsk M R μ lam` is convex on
`S`. -/
theorem convexOn_of_mvskHessian_posSemidef {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hpsd : ∀ w ∈ S, (mvskHessian R μ lam w).PosSemidef) :
    ConvexOn ℝ S (scalarizedMvsk M R μ lam) :=
  convexOn_of_mvskHessian_dir_nonneg hR2 hR3 hR4 M lam hS fun w hw x _ y _ ↦ by
    simpa only [star_trivial] using (hpsd w hw).dotProduct_mulVec_nonneg (y - x).ofLp

/-- Second-derivative strict convexity criterion on a convex set `S`: if `H(F_λ)(w)` is strictly
positive along every nonzero secant direction `y - x` (`w, x, y ∈ S`, `x ≠ y`), then
`scalarizedMvsk M R μ lam` is strictly convex on `S`. -/
theorem strictConvexOn_of_mvskHessian_dir_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hH : ∀ w ∈ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      0 < (y - x).ofLp ⬝ᵥ (mvskHessian R μ lam w *ᵥ (y - x).ofLp)) :
    StrictConvexOn ℝ S (scalarizedMvsk M R μ lam) := by
  refine ⟨hS, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let v := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ scalarizedMvsk M R μ lam (γ t)
  let g' : ℝ → ℝ := fun t ↦ ⟪mvskGradient M R μ lam (γ t), v⟫
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    hasDerivAt_scalarizedMvsk_line hR2 hR3 hR4 M lam x v
  have hg'' : ∀ t : ℝ, HasDerivAt g' (v.ofLp ⬝ᵥ (mvskHessian R μ lam (γ t) *ᵥ v.ofLp)) t :=
    hasDerivAt_grad_scalarizedMvsk_line hR2 hR3 hR4 M lam x v
  have hderiv_eq : deriv g = g' := funext fun t ↦ (hg' t).deriv
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t _ ↦ (hg' t).continuousAt.continuousWithinAt
  have h2_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (deriv^[2] g) t := fun t ht ↦ by
    change 0 < deriv (deriv g) t
    rw [hderiv_eq, (hg'' t).deriv]
    have hγ_mem : γ t ∈ S := by
      have heq : γ t = (1 - t) • x + t • y := by
        dsimp only [γ, v]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    exact hH (γ t) hγ_mem x hx y hy hxy
  have hsconv := strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hg_cont h2_pos
  have h01 := hsconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by
    dsimp only [γ, v]
    rw [mul_zero, zero_add, mul_one, smul_sub]
    calc x + (b • y - b • x) = (1 - b) • x + b • y := by rw [sub_smul, one_smul]; abel
      _ = a • x + b • y := by rw [show (1 - b : ℝ) = a by linarith]
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  dsimp only [g] at h01
  simp only [smul_eq_mul, hγ0, hγ1] at h01
  rwa [hγb] at h01

/-- Hessian PD implies strict convexity (`MVSK.tex:589-598`): if `mvskHessian R μ lam w` is
positive definite for all `w ∈ S` on a convex set `S`, then `scalarizedMvsk M R μ lam` is
strictly convex on `S`. -/
theorem strictConvexOn_of_mvskHessian_posDef {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hpd : ∀ w ∈ S, (mvskHessian R μ lam w).PosDef) :
    StrictConvexOn ℝ S (scalarizedMvsk M R μ lam) :=
  strictConvexOn_of_mvskHessian_dir_pos hR2 hR3 hR4 M lam hS fun w hw x _ y _ hxy ↦ by
    have hne : (y - x).ofLp ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)).symm
    simpa only [star_trivial] using (hpd w hw).dotProduct_mulVec_pos hne

end LineCalculusAndConvexity

end Papers.arxiv_2302_10573

end
