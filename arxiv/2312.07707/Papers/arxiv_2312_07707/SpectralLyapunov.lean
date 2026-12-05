module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2312_07707.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Theory, Matrix Square Roots, and Lyapunov Differential Inequalities

This module develops the quadratic-form, principal-square-root, generalized Rayleigh, matrix Young
inequality, and continuous-time Lyapunov comparison lemmas for `arXiv:2312.07707v1`, building
directly on canonical `Matrix.quadForm`, `Matrix.IsHermitian.minEigenvalue`, `CFC.sqrt`, and
`PaperLib.Analysis.ODE.LyapunovComparison` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07707.dotProduct_mulVec_symm`,
  `Papers.arxiv_2312_07707.quadForm_le_neg_of_neg_posSemidef`, and
  `Papers.arxiv_2312_07707.quadForm_le_opNorm_mul_norm_sq`: algebraic and Loewner-order helpers
  on `Matrix.quadForm`.
* `Papers.arxiv_2312_07707.minEigenvalue_mul_norm_sq_le_quadForm`,
  `Papers.arxiv_2312_07707.norm_sq_le_quadForm_div_minEigenvalue`,
  `Papers.arxiv_2312_07707.norm_le_sqrt_quadForm_div_minEigenvalue`, and
  `Papers.arxiv_2312_07707.exists_unit_vec_quadForm_eq_minEigenvalue`: Rayleigh quotient lower
  bound and eigenvector sharpness linking `Matrix.IsHermitian.minEigenvalue` and `Matrix.quadForm`.
* `Papers.arxiv_2312_07707.posDef_tildeW`, `Papers.arxiv_2312_07707.minEigenvalue_tildeW_pos`,
  and `Papers.arxiv_2312_07707.minEigenvalue_tildeW_mul_quadForm_le`: properties of `CFC.sqrt P`,
  `CFC.sqrt P⁻¹`, and the generalized Rayleigh bound for $\tilde{W} = P^{-1/2} W P^{-1/2}$.
* `Papers.arxiv_2312_07707.matrix_young_inequality`,
  `Papers.arxiv_2312_07707.hasDerivAt_quadForm`, and
  `Papers.arxiv_2312_07707.lyapunov_pointwise_decay_ineq`: Matrix Young inequality and
  quadratic Lyapunov derivative bounds.
* `Papers.arxiv_2312_07707.lyapunov_exp_decay_bound` and
  `Papers.arxiv_2312_07707.limsup_norm_le_of_lyapunov_deriv_ineq`: exponential decay bound via
  `ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg` and infinite-horizon $\limsup$ bound.

## Source correspondence

* Section 1, Notation (`l4dc2024-sample.tex`, lines 104–113): Rayleigh quotient lower bound on
  `Matrix.quadForm` and `Matrix.IsHermitian.minEigenvalue`.
* Section 3.4, Proposition 1 proof (`\label{thm:main}`, lines 340–382):
  `matrix_young_inequality`, `hasDerivAt_quadForm`, `lyapunov_pointwise_decay_ineq`,
  `minEigenvalue_tildeW_mul_quadForm_le`, `lyapunov_exp_decay_bound`,
  `limsup_norm_le_of_lyapunov_deriv_ineq`.
-/

public section

namespace Papers.arxiv_2312_07707

open Matrix PaperLib Filter
open scoped RealInnerProductSpace MatrixOrder Topology

/-! ### Section 1: Quadratic Form Helpers on `Matrix.quadForm` -/

/-- Evaluating `Matrix.quadForm` at the zero vector yields zero. -/
theorem quadForm_zero_right {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.quadForm P (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp

/-- The quadratic form of the identity matrix equals the squared Euclidean norm $\|x\|^2$. -/
theorem quadForm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  simp [Matrix.quadForm_apply]

/-- For a real symmetric matrix $P$, the bilinear pairing $x^\top P y$ is symmetric in $x$ and
$y$. -/
theorem dotProduct_mulVec_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian)
    (x y : Fin n → ℝ) :
    x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  have hPT : Pᵀ = P := by simpa [IsHermitian] using hP
  calc
    x ⬝ᵥ (P *ᵥ y) = (x ᵥ* P) ⬝ᵥ y := by rw [dotProduct_mulVec]
    _ = (Pᵀ *ᵥ x) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (P *ᵥ x) := by rw [hPT, dotProduct_comm]

/-- Expansion of $P(x - y)$ in `Matrix.quadForm` for a symmetric matrix $P$. -/
theorem quadForm_sub_right {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.quadForm P (x - y) =
      Matrix.quadForm P x - 2 * (x.ofLp ⬝ᵥ (P *ᵥ y.ofLp)) + Matrix.quadForm P y := by
  simp only [Matrix.quadForm_eq_dotProduct, WithLp.ofLp_sub, mulVec_sub, dotProduct_sub,
    sub_dotProduct]
  have hsymm := dotProduct_mulVec_symm hP y.ofLp x.ofLp
  linarith

/-- If $M + W \preceq 0$ (i.e., $-(M + W)$ is positive semidefinite), then
$x^\top M x \le - x^\top W x$ for every $x$. -/
theorem quadForm_le_neg_of_neg_posSemidef {n : ℕ} {M W : Matrix (Fin n) (Fin n) ℝ}
    (h : (-(M + W)).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.quadForm M x ≤ -Matrix.quadForm W x := by
  have h0 : 0 ≤ Matrix.quadForm (-(M + W)) x := Matrix.quadForm_nonneg h x
  rw [Matrix.quadForm_neg, Matrix.quadForm_add] at h0; linarith

/-- Upper bound on $v^\top L v$ via the operator norm: $v^\top L v \le \|L\|\,\|v\|^2$. -/
theorem quadForm_le_opNorm_mul_norm_sq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.quadForm L v ≤ ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖v‖ ^ 2 := by
  rw [Matrix.quadForm_apply]
  have hcs : ⟪v, Matrix.toEuclideanLin L v⟫ ≤ ‖v‖ * ‖Matrix.toEuclideanLin L v‖ :=
    real_inner_le_norm v (Matrix.toEuclideanLin L v)
  have hmul := mul_le_mul_of_nonneg_left
    ((Matrix.toEuclideanLin L).toContinuousLinearMap.le_opNorm v) (norm_nonneg v)
  calc ⟪v, Matrix.toEuclideanLin L v⟫
    _ ≤ ‖v‖ * (‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖v‖) := hcs.trans hmul
    _ = ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖v‖ ^ 2 := by ring

/-! ### Section 2: Rayleigh Quotient Bound and Sharpness on `Matrix.IsHermitian.minEigenvalue` -/

/-- **Rayleigh quotient inequality** (via `PaperLib.Analysis.Matrix.HermitianInverse`):
for any real symmetric $n \times n$ matrix $P$ ($n \ge 1$) and any vector $x \in \mathbb{R}^n$,
$\lambda_{\min}(P) \|x\|^2 \le x^\top P x$. -/
theorem minEigenvalue_mul_norm_sq_le_quadForm {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    hP.minEigenvalue * ‖x‖ ^ 2 ≤ Matrix.quadForm P x := by
  simpa only [Matrix.quadForm_apply, RCLike.re_to_real] using
    hP.minEigenvalue_mul_norm_sq_le_re_inner x

/-- Upper bound on the squared Euclidean norm $\|x\|^2$ in terms of the quadratic form $x^\top P x$
and $\lambda_{\min}(P) > 0$ for a positive-definite matrix $P$. -/
theorem norm_sq_le_quadForm_div_minEigenvalue {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ Matrix.quadForm P x / hP.isHermitian.minEigenvalue := by
  rw [le_div_iff₀' hP.minEigenvalue_pos]
  exact minEigenvalue_mul_norm_sq_le_quadForm hP.isHermitian x

/-- Upper bound on the Euclidean norm $\|x\|$ in terms of $\sqrt{x^\top P x / \lambda_{\min}(P)}$
for a positive-definite matrix $P$. -/
theorem norm_le_sqrt_quadForm_div_minEigenvalue {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt (Matrix.quadForm P x / hP.isHermitian.minEigenvalue) := by
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (norm_sq_le_quadForm_div_minEigenvalue hP x)

/-- Sharpness of the Rayleigh quotient lower bound: there exists a unit vector $x \in \mathbb{R}^n$
with $\|x\| = 1$ and $x^\top P x = \lambda_{\min}(P)$. -/
theorem exists_unit_vec_quadForm_eq_minEigenvalue {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ Matrix.quadForm P x = hP.minEigenvalue := by
  obtain ⟨i, hi⟩ := hP.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨hP.eigenvectorBasis i, hP.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [← hi, hP.eigenvalues_eq i, Matrix.quadForm_eq_dotProduct]
  simp

/-! ### Section 3: Principal Square Root `CFC.sqrt` and Congruent Matrix $\tilde{W}$ -/

/-- The principal square root $P^{1/2} = \mathrm{CFC.sqrt}(P)$ of a positive-semidefinite matrix
$P$ is positive semidefinite. -/
theorem posSemidef_cfcSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    (CFC.sqrt P).PosSemidef := by
  have hnonneg : 0 ≤ P := hP.nonneg
  exact (CFC.sqrt_nonneg P).posSemidef

/-- The principal square root $P^{1/2}$ of a positive-semidefinite matrix $P$ satisfies
$P^{1/2} P^{1/2} = P$. -/
theorem cfcSqrt_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    CFC.sqrt P * CFC.sqrt P = P := by
  have hnonneg : 0 ≤ P := hP.nonneg
  simpa [sq] using CFC.sq_sqrt P

/-- The squared Euclidean norm of $P^{1/2} e$ equals the quadratic form $e^\top P e$. -/
theorem norm_sq_cfcSqrt_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (e : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt P) e‖ ^ 2 = Matrix.quadForm P e := by
  calc
    ‖Matrix.toEuclideanLin (CFC.sqrt P) e‖ ^ 2 =
        Matrix.quadForm 1 (Matrix.toEuclideanLin (CFC.sqrt P) e) := (quadForm_one _).symm
    _ = Matrix.quadForm ((CFC.sqrt P)ᵀ * 1 * CFC.sqrt P) e :=
      (Matrix.quadForm_transpose_mul_mul (CFC.sqrt P) 1 e).symm
    _ = Matrix.quadForm P e := by
      have hT : (CFC.sqrt P)ᵀ = CFC.sqrt P := (posSemidef_cfcSqrt hP).isHermitian
      rw [mul_one, hT, cfcSqrt_mul_self hP]

/-- If $P$ is positive definite, its principal square root `CFC.sqrt P` is invertible. -/
theorem isUnit_cfcSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) := by
  have hdet : IsUnit (CFC.sqrt P * CFC.sqrt P).det := by
    rw [cfcSqrt_mul_self hP.posSemidef]
    exact (isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [det_mul] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- The principal square root `CFC.sqrt P` of a positive-definite matrix $P$ is positive
definite. -/
theorem posDef_cfcSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (CFC.sqrt P).PosDef :=
  (posSemidef_cfcSqrt hP.posSemidef).posDef_iff_isUnit.mpr (isUnit_cfcSqrt hP)

/-- Right-inverse identity $P^{1/2} P^{-1/2} = I_n$ for a positive-definite matrix $P$. -/
theorem cfcSqrt_mul_cfcSqrt_inv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    CFC.sqrt P * CFC.sqrt P⁻¹ = 1 := by
  rw [← hP.posSemidef.inv_sqrt]
  exact mul_nonsing_inv (CFC.sqrt P) ((isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hP))

/-- Left-inverse identity $P^{-1/2} P^{1/2} = I_n$ for a positive-definite matrix $P$. -/
theorem cfcSqrt_inv_mul_cfcSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    CFC.sqrt P⁻¹ * CFC.sqrt P = 1 := by
  rw [← hP.posSemidef.inv_sqrt]
  exact nonsing_inv_mul (CFC.sqrt P) ((isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hP))

private theorem posDef_cfcSqrt_inv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (CFC.sqrt P⁻¹).PosDef := by
  rw [← hP.posSemidef.inv_sqrt]; exact (posDef_cfcSqrt hP).inv

/-- If $P \succ 0$ and $W \succ 0$, the congruent matrix $\tilde{W} = P^{-1/2} W P^{-1/2}$ is
positive definite. -/
theorem posDef_tildeW {n : ℕ} {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) : (tildeW P W).PosDef := by
  have hinv : (CFC.sqrt P⁻¹).PosDef := posDef_cfcSqrt_inv hP
  have h : ((CFC.sqrt P⁻¹)ᴴ * W * CFC.sqrt P⁻¹).PosDef :=
    hW.conjTranspose_mul_mul_same hinv.mulVec_injective
  rwa [hinv.isHermitian.eq, ← tildeW_def] at h

/-- The congruent matrix $\tilde{W} = P^{-1/2} W P^{-1/2}$ is symmetric. -/
theorem isHermitian_tildeW {n : ℕ} {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) : (tildeW P W).IsHermitian :=
  (posDef_tildeW hP hW).isHermitian

/-- The minimum eigenvalue $\lambda_{\min}(P^{-1/2} W P^{-1/2})$ is strictly positive when
$P \succ 0$ and $W \succ 0$. -/
theorem minEigenvalue_tildeW_pos {n : ℕ} [NeZero n] {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) :
    0 < (isHermitian_tildeW hP hW).minEigenvalue :=
  (posDef_tildeW hP hW).minEigenvalue_pos

/-- Factorization of the quadratic form $e^\top W e$ through $P^{1/2}$ and
$\tilde{W} = P^{-1/2} W P^{-1/2}$:
$e^\top W e = (P^{1/2} e)^\top (P^{-1/2} W P^{-1/2}) (P^{1/2} e)$. -/
theorem quadForm_tildeW_cfcSqrt {n : ℕ} {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (e : EuclideanSpace ℝ (Fin n)) :
    Matrix.quadForm (tildeW P W) (Matrix.toEuclideanLin (CFC.sqrt P) e) = Matrix.quadForm W e := by
  rw [← Matrix.quadForm_transpose_mul_mul (CFC.sqrt P) (tildeW P W) e]
  have hT : (CFC.sqrt P)ᵀ = CFC.sqrt P := (posSemidef_cfcSqrt hP.posSemidef).isHermitian
  have hmat : (CFC.sqrt P)ᵀ * tildeW P W * CFC.sqrt P = W := by
    calc
      (CFC.sqrt P)ᵀ * tildeW P W * CFC.sqrt P =
          (CFC.sqrt P * CFC.sqrt P⁻¹) * W * (CFC.sqrt P⁻¹ * CFC.sqrt P) := by
        rw [hT, tildeW_def]; noncomm_ring
      _ = W := by
        rw [cfcSqrt_mul_cfcSqrt_inv hP, cfcSqrt_inv_mul_cfcSqrt hP, one_mul, mul_one]
  rw [hmat]

/-- **Generalized Rayleigh Quotient Bound**: for $P \succ 0$ and $W \succ 0$,
$\lambda_{\min}(P^{-1/2} W P^{-1/2})\, e^\top P e \le e^\top W e$ for all $e \in \mathbb{R}^n$. -/
theorem minEigenvalue_tildeW_mul_quadForm_le {n : ℕ} [NeZero n] {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (e : EuclideanSpace ℝ (Fin n)) :
    (isHermitian_tildeW hP hW).minEigenvalue * Matrix.quadForm P e ≤ Matrix.quadForm W e := by
  let z : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (CFC.sqrt P) e
  have hray := minEigenvalue_mul_norm_sq_le_quadForm (isHermitian_tildeW hP hW) z
  rwa [norm_sq_cfcSqrt_mulVec hP.posSemidef e, quadForm_tildeW_cfcSqrt hP e] at hray

/-- Negated form of the generalized Rayleigh quotient bound:
$-e^\top W e \le -\lambda_{\min}(P^{-1/2} W P^{-1/2})\, e^\top P e$. -/
theorem neg_quadForm_le_neg_minEigenvalue_tildeW_mul_quadForm {n : ℕ} [NeZero n]
    {P W : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hW : W.PosDef)
    (e : EuclideanSpace ℝ (Fin n)) :
    -Matrix.quadForm W e ≤ -(isHermitian_tildeW hP hW).minEigenvalue * Matrix.quadForm P e := by
  linarith [minEigenvalue_tildeW_mul_quadForm_le hP hW e]

/-! ### Section 4: Matrix Young Inequality and Quadratic Lyapunov Derivative -/

/-- **Matrix Young Inequality**: for any real symmetric matrix $P$, any positive-definite matrix
$L \succ 0$, and any vectors $e, \phi \in \mathbb{R}^n$,
$2 e^\top P \phi \le \phi^\top L \phi + e^\top (P L^{-1} P) e$. -/
theorem matrix_young_inequality {n : ℕ} {P L : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (hL : L.PosDef) (e φ : EuclideanSpace ℝ (Fin n)) :
    2 * (e.ofLp ⬝ᵥ (P *ᵥ φ.ofLp)) ≤ Matrix.quadForm L φ + Matrix.quadForm (P * L⁻¹ * P) e := by
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin L φ
  let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin P e
  have hnonneg : 0 ≤ Matrix.quadForm L⁻¹ (u - v) :=
    Matrix.quadForm_nonneg hL.inv.posSemidef (u - v)
  rw [quadForm_sub_right hL.inv.isHermitian u v] at hnonneg
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL.isUnit
  have hLLinv : L⁻¹ * L = 1 := nonsing_inv_mul L hLdet
  have hLinvL : L * L⁻¹ = 1 := mul_nonsing_inv L hLdet
  have hLT : Lᵀ = L := hL.isHermitian
  have hPT : Pᵀ = P := hP
  have hu : Matrix.quadForm L⁻¹ u = Matrix.quadForm L φ := by
    rw [← Matrix.quadForm_transpose_mul_mul L L⁻¹ φ, hLT, Matrix.mul_assoc, hLLinv, mul_one]
  have hv : Matrix.quadForm L⁻¹ v = Matrix.quadForm (P * L⁻¹ * P) e := by
    rw [← Matrix.quadForm_transpose_mul_mul P L⁻¹ e, hPT]
  have huv : u.ofLp ⬝ᵥ (L⁻¹ *ᵥ v.ofLp) = e.ofLp ⬝ᵥ (P *ᵥ φ.ofLp) := by
    change (L *ᵥ φ.ofLp) ⬝ᵥ (L⁻¹ *ᵥ (P *ᵥ e.ofLp)) = e.ofLp ⬝ᵥ (P *ᵥ φ.ofLp)
    calc
      (L *ᵥ φ.ofLp) ⬝ᵥ (L⁻¹ *ᵥ (P *ᵥ e.ofLp)) =
          (L⁻¹ *ᵥ (P *ᵥ e.ofLp)) ⬝ᵥ (L *ᵥ φ.ofLp) := dotProduct_comm _ _
      _ = φ.ofLp ⬝ᵥ (L *ᵥ (L⁻¹ *ᵥ (P *ᵥ e.ofLp))) := dotProduct_mulVec_symm hL.isHermitian _ _
      _ = φ.ofLp ⬝ᵥ (P *ᵥ e.ofLp) := by rw [mulVec_mulVec, hLinvL, one_mulVec]
      _ = e.ofLp ⬝ᵥ (P *ᵥ φ.ofLp) := dotProduct_mulVec_symm hP _ _
  linarith

/-- Time derivative of a quadratic Lyapunov function $V(t) = e(t)^\top P e(t)$ along a
differentiable trajectory $e : \mathbb{R} \to \mathbb{R}^n$:
$\frac{d}{dt}(e(t)^\top P e(t)) = 2 e(t)^\top P \dot{e}(t)$. -/
theorem hasDerivAt_quadForm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {e' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ Matrix.quadForm P (e s)) (2 * ((e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp))) t := by
  let LP : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin P).toContinuousLinearMap
  have hLP : HasDerivAt (fun s ↦ LP (e s)) (LP e') t := LP.hasFDerivAt.comp_hasDerivAt t he
  have hinner : HasDerivAt (fun s ↦ ⟪e s, LP (e s)⟫) (⟪e t, LP e'⟫ + ⟪e', LP (e t)⟫) t :=
    he.inner ℝ hLP
  have hfun : (fun s ↦ Matrix.quadForm P (e s)) = (fun s ↦ ⟪e s, LP (e s)⟫) := by
    ext s; rw [Matrix.quadForm_apply]; rfl
  have hderiv : ⟪e t, LP e'⟫ + ⟪e', LP (e t)⟫ = 2 * ((e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp)) := by
    have h1 : ⟪e t, LP e'⟫ = (e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp) := by
      simp [LP, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h2 : ⟪e', LP (e t)⟫ = (e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp) := by
      simp only [LP, Matrix.toEuclideanLin, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm, dotProduct_mulVec_symm hP]
    linarith
  rwa [← hfun, hderiv] at hinner

/-- Algebraic identity expanding the Lyapunov derivative along the affine error dynamics
$\dot{e} = A e + \phi$:
$2 e^\top P (A e + \phi) = e^\top (A^\top P + P A) e + 2 e^\top P \phi$. -/
theorem two_mul_dotProduct_mulVec_add {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (A : Matrix (Fin n) (Fin n) ℝ) (e φ : EuclideanSpace ℝ (Fin n)) :
    2 * (e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp + φ.ofLp))) =
      Matrix.quadForm (Aᵀ * P + P * A) e + 2 * (e.ofLp ⬝ᵥ (P *ᵥ φ.ofLp)) := by
  have hPT : Pᵀ = P := hP
  have hAe : 2 * (e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp))) = Matrix.quadForm (Aᵀ * P + P * A) e := by
    rw [Matrix.quadForm_add]
    have h1 : Matrix.quadForm (P * A) e = e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp)) := by
      rw [Matrix.quadForm_eq_dotProduct, mulVec_mulVec]
    have h2 : Matrix.quadForm (Aᵀ * P) e = e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp)) := by
      calc
        Matrix.quadForm (Aᵀ * P) e = Matrix.quadForm (Aᵀ * P)ᵀ e :=
          (Matrix.quadForm_transpose _ e).symm
        _ = Matrix.quadForm (P * A) e := by rw [transpose_mul, transpose_transpose, hPT]
        _ = e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp)) := h1
    linarith
  simp only [mulVec_add, dotProduct_add]; linarith

/-- Pointwise Lyapunov derivative bound combining the affine error expansion, Matrix Young
Inequality, sector bound $\phi^\top L \phi \le c^0 + c^1 e^\top K e$, matrix inequality
$A^\top P + P A + P L^{-1} P + c^1 K + W \preceq 0$, and generalized Rayleigh quotient bound:
$2 e^\top P (A e + \phi) \le -\lambda_{\min}(P^{-1/2} W P^{-1/2})\, e^\top P e + c^0$. -/
theorem lyapunov_pointwise_decay_ineq {n : ℕ} [NeZero n]
    {A P W L K : Matrix (Fin n) (Fin n) ℝ} {c0 c1 : ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hL : L.PosDef)
    (hLMI : (-(Aᵀ * P + P * A + P * L⁻¹ * P + c1 • K + W)).PosSemidef)
    (e φ : EuclideanSpace ℝ (Fin n))
    (hsector : Matrix.quadForm L φ ≤ c0 + c1 * Matrix.quadForm K e) :
    2 * (e.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ e.ofLp + φ.ofLp))) ≤
      -(isHermitian_tildeW hP hW).minEigenvalue * Matrix.quadForm P e + c0 := by
  have hexp := two_mul_dotProduct_mulVec_add hP.isHermitian A e φ
  have hyoung := matrix_young_inequality hP.isHermitian hL e φ
  have hmat :
      Matrix.quadForm (Aᵀ * P + P * A) e + Matrix.quadForm (P * L⁻¹ * P) e +
          c1 * Matrix.quadForm K e =
        Matrix.quadForm (Aᵀ * P + P * A + P * L⁻¹ * P + c1 • K) e := by
    simp only [Matrix.quadForm_add, Matrix.quadForm_smul]
  have hlmi_e := quadForm_le_neg_of_neg_posSemidef hLMI e
  have hray := neg_quadForm_le_neg_minEigenvalue_tildeW_mul_quadForm hP hW e
  linarith

/-! ### Section 5: Continuous-Time Lyapunov Inequality (via `LyapunovComparison`) & Asymptotics -/

/-- **Continuous-Time Lyapunov Differential Inequality** (via
`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg`): if $V : \mathbb{R} \to \mathbb{R}$
satisfies $\dot{V}(t) \le -\alpha V(t) + c^0$ for all $t \ge 0$ with $\alpha > 0$, then for all
$t \ge 0$, $V(t) \le V(0) e^{-\alpha t} + \frac{c^0}{\alpha} (1 - e^{-\alpha t})$. -/
theorem lyapunov_exp_decay_bound {V V' : ℝ → ℝ} {α c0 : ℝ} (hα : 0 < α)
    (hV : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hineq : ∀ t ≥ 0, V' t ≤ -α * V t + c0) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)) :=
  ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hα
    (fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hV s hs).hasDerivWithinAt)
    (fun s hs ↦ hineq s hs) ht

/-- If $\dot{V}(t) \le -\alpha V(t) + c^0$ for all $t \ge 0$ with $\alpha > 0$ and the initial
value satisfies $V(0) \le c^0 / \alpha$, then $V(t) \le c^0 / \alpha$ for all $t \ge 0$. -/
theorem lyapunov_le_ratio_of_init_le {V V' : ℝ → ℝ} {α c0 : ℝ} (hα : 0 < α)
    (hV : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hineq : ∀ t ≥ 0, V' t ≤ -α * V t + c0)
    (h0 : V 0 ≤ c0 / α) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ c0 / α := by
  have hdecay := lyapunov_exp_decay_bound hα hV hineq ht
  have hinit : V 0 * Real.exp (-α * t) ≤ (c0 / α) * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
  linarith

/-- For $\alpha > 0$ and $t \ge 0$, the exponential factor $1 - e^{-\alpha t}$ satisfies
$0 \le 1 - e^{-\alpha t} \le 1$. -/
theorem one_sub_exp_neg_mul_bounds {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-α * t) ∧ 1 - Real.exp (-α * t) ≤ 1 := by
  refine ⟨?_, by linarith [Real.exp_pos (-α * t)]⟩
  have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

/-- Combining the Rayleigh quotient lower bound $\lambda_{\min}(P)\|e(t)\|^2 \le V(t)$ with the
exponential decay inequality for $V(t) = e(t)^\top P e(t)$ yields the explicit transient bound
$\lambda_{\min}(P)\|e(t)\|^2 \le V(0) e^{-\alpha t} + \frac{c^0}{\alpha}(1 - e^{-\alpha t})$. -/
theorem minEigenvalue_mul_norm_sq_le_of_quadForm_exp_decay {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {α c0 : ℝ}
    (hbound : ∀ t ≥ 0,
      Matrix.quadForm P (e t) ≤
        Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)))
    {t : ℝ} (ht : 0 ≤ t) :
    hP.isHermitian.minEigenvalue * ‖e t‖ ^ 2 ≤
      Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)) :=
  (minEigenvalue_mul_norm_sq_le_quadForm hP.isHermitian (e t)).trans (hbound t ht)

/-- Pointwise upper bound on the Euclidean norm $\|e(t)\|$ for $t \ge 0$ under exponential decay
of the quadratic Lyapunov function $e(t)^\top P e(t)$. -/
theorem norm_le_sqrt_of_quadForm_exp_decay {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {α c0 : ℝ}
    (hbound : ∀ t ≥ 0,
      Matrix.quadForm P (e t) ≤
        Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ≤
      Real.sqrt
        ((Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) /
          hP.isHermitian.minEigenvalue) := by
  refine (norm_le_sqrt_quadForm_div_minEigenvalue hP (e t)).trans ?_
  exact Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (hbound t ht) hP.minEigenvalue_pos.le)

/-- The norm trajectory $t \mapsto \|e(t)\|$ is always cobounded above along `atTop` because
$\|e(t)\| \ge 0$. -/
theorem isCoboundedUnder_norm {n : ℕ} (e : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖e t‖) :=
  isCoboundedUnder_le_of_le atTop fun t ↦ norm_nonneg (e t)

/-- Under the quadratic Lyapunov exponential decay bound, the error norm $t \mapsto \|e(t)\|$
is eventually bounded above along `atTop`. -/
theorem isBoundedUnder_norm_of_quadForm_exp_decay {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {α c0 : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c0)
    (hbound : ∀ t ≥ 0,
      Matrix.quadForm P (e t) ≤
        Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖e t‖) := by
  refine isBoundedUnder_of_eventually_le
    (a := Real.sqrt ((Matrix.quadForm P (e 0) + c0 / α) / hP.isHermitian.minEigenvalue)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (norm_le_sqrt_of_quadForm_exp_decay hP hbound ht).trans ?_
  apply Real.sqrt_le_sqrt
  refine div_le_div_of_nonneg_right ?_ hP.minEigenvalue_pos.le
  have h1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hV0 : 0 ≤ Matrix.quadForm P (e 0) := Matrix.quadForm_nonneg hP.posSemidef (e 0)
  have hc0α : 0 ≤ c0 / α := div_nonneg hc0 hα.le
  have h2 : 1 - Real.exp (-α * t) ≤ 1 := (one_sub_exp_neg_mul_bounds hα ht).2
  nlinarith

/-- Auxiliary limit lemma: as $t \to +\infty$, the upper-bound envelope
$\sqrt{(V_0 e^{-\alpha t} + (c^0/\alpha)(1 - e^{-\alpha t})) / \lambda_{\min}(P)}$ converges to
$\sqrt{c^0 / (\lambda_{\min}(P)\,\alpha)}$. -/
theorem tendsto_sqrt_quadForm_decay_envelope {V0 α c0 lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto
      (fun t : ℝ ↦ Real.sqrt ((V0 * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) / lam))
      atTop
      (𝓝 (Real.sqrt (c0 / (lam * α)))) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
    have hcomp :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hα tendsto_id)
    simpa only [Function.comp_def, neg_mul, id_eq] using hcomp
  have hnum :
      Tendsto (fun t : ℝ ↦ V0 * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)))
        atTop (𝓝 (V0 * 0 + (c0 / α) * (1 - 0))) :=
    (hexp.const_mul V0).add ((tendsto_const_nhds.sub hexp).const_mul (c0 / α))
  have hdiv :
      Tendsto (fun t : ℝ ↦ (V0 * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) / lam)
        atTop (𝓝 ((V0 * 0 + (c0 / α) * (1 - 0)) / lam)) :=
    hnum.div_const lam
  have heq : (V0 * 0 + (c0 / α) * (1 - 0)) / lam = c0 / (lam * α) := by
    have hα_ne : α ≠ 0 := hα.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp; ring
  rw [heq] at hdiv
  exact (Real.continuous_sqrt.tendsto _).comp hdiv

/-- **Asymptotic $\limsup$ Error Bound**: if the quadratic Lyapunov function $e(t)^\top P e(t)$
satisfies the exponential decay inequality with rate $\alpha > 0$ and disturbance floor $c^0 \ge 0$,
then
$\limsup_{t \to +\infty} \|e(t)\| \le \sqrt{\frac{c^0}{\lambda_{\min}(P)\,\alpha}}$. -/
theorem limsup_norm_le_of_quadForm_exp_decay {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {α c0 : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c0)
    (hbound : ∀ t ≥ 0,
      Matrix.quadForm P (e t) ≤
        Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) :
    limsup (fun t ↦ ‖e t‖) atTop ≤ Real.sqrt (c0 / (hP.isHermitian.minEigenvalue * α)) := by
  let env : ℝ → ℝ := fun t ↦
    Real.sqrt
      ((Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t))) /
        hP.isHermitian.minEigenvalue)
  have hlam : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have henv_tendsto :
      Tendsto env atTop (𝓝 (Real.sqrt (c0 / (hP.isHermitian.minEigenvalue * α)))) :=
    tendsto_sqrt_quadForm_decay_envelope hα hlam
  have hle : ∀ᶠ t in atTop, ‖e t‖ ≤ env t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hV0 : 0 ≤ Matrix.quadForm P (e 0) := Matrix.quadForm_nonneg hP.posSemidef (e 0)
    have h1 : 0 ≤ 1 - Real.exp (-α * t) := (one_sub_exp_neg_mul_bounds hα ht).1
    have hnum_nonneg :
        0 ≤ Matrix.quadForm P (e 0) * Real.exp (-α * t) + (c0 / α) * (1 - Real.exp (-α * t)) :=
      add_nonneg (mul_nonneg hV0 (Real.exp_pos _).le) (mul_nonneg (div_nonneg hc0 hα.le) h1)
    rw [Real.le_sqrt (norm_nonneg _) (div_nonneg hnum_nonneg hlam.le)]
    exact (norm_sq_le_quadForm_div_minEigenvalue hP (e t)).trans
      (div_le_div_of_nonneg_right (hbound t ht) hlam.le)
  calc
    limsup (fun t ↦ ‖e t‖) atTop ≤ limsup env atTop :=
      limsup_le_limsup hle (isCoboundedUnder_norm e) henv_tendsto.isBoundedUnder_le
    _ = Real.sqrt (c0 / (hP.isHermitian.minEigenvalue * α)) :=
      henv_tendsto.limsup_eq

/-- End-to-end Lyapunov differential inequality to asymptotic $\limsup$ error bound: if
$V(t) = e(t)^\top P e(t)$ has derivative $V'(t) \le -\lambda_{\min}(\tilde{W}) V(t) + c^0$ for all
$t \ge 0$, then
$\limsup_{t \to +\infty} \|e(t)\| \le
  \sqrt{\frac{c^0}{\lambda_{\min}(P)\,\lambda_{\min}(P^{-1/2} W P^{-1/2})}}$. -/
theorem limsup_norm_le_of_lyapunov_deriv_ineq {n : ℕ} [NeZero n]
    {P W : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hW : W.PosDef)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {V' : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 ≤ c0)
    (hV : ∀ t ≥ 0, HasDerivAt (fun s ↦ Matrix.quadForm P (e s)) (V' t) t)
    (hineq : ∀ t ≥ 0,
      V' t ≤ -(isHermitian_tildeW hP hW).minEigenvalue * Matrix.quadForm P (e t) + c0) :
    limsup (fun t ↦ ‖e t‖) atTop ≤
      Real.sqrt
        (c0 / (hP.isHermitian.minEigenvalue * (isHermitian_tildeW hP hW).minEigenvalue)) := by
  have hα : 0 < (isHermitian_tildeW hP hW).minEigenvalue := minEigenvalue_tildeW_pos hP hW
  refine limsup_norm_le_of_quadForm_exp_decay hP hα hc0 fun t ht ↦ ?_
  exact lyapunov_exp_decay_bound hα hV hineq ht

end Papers.arxiv_2312_07707
