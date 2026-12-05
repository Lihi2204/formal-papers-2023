module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Dimensional Constant and Euclidean $k$-Hessian Operator Symmetries

Foundational algebraic and differential identities for the dimensional constant
$c_{n,k} = \frac{1}{n}\binom{n}{k}$ and the Euclidean $k$-Hessian operator
$S_k(D^2 u) = \sigma_k(\Lambda(D^2 u))$ introduced in Section 1 of `arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.hessianRadialConst`: dimensional constant
  $c_{n,k} = \frac{1}{n}\binom{n}{k}$, together with positivity and binomial identities.
* `Papers.arxiv_2305_19364.elemSymmMatrix_eq_sum_principalMinors`: sum of $k \times k$ principal
  minors characterization of $S_k(A)$.
* `Papers.arxiv_2305_19364.kHessianOp_one_eq_laplacian`,
  `Papers.arxiv_2305_19364.kHessianOp_self_eq_det`,
  `Papers.arxiv_2305_19364.elemSymmMatrix_two_eq`,
  `Papers.arxiv_2305_19364.kHessianOp_two_eq_laplacian_sq_sub_frob`: Laplacian ($k = 1$),
  Monge–Ampère ($k = n$), and quadratic ($k = 2$) specializations.
* `Papers.arxiv_2305_19364.kHessianOp_smul`,
  `Papers.arxiv_2305_19364.euclidHessian_comp_smul`,
  `Papers.arxiv_2305_19364.kHessianOp_comp_smul`,
  `Papers.arxiv_2305_19364.kHessianOp_comp_linearIsometryEquiv`: $k$-homogeneity, spatial
  dilation, and orthogonal rotation invariance of $S_k(D^2 u)$.

## Source correspondence

* Section 1 (`k-Hessian_similarity_solutions.tex`, lines 78–86 and 154–158):
  definition of $S_k(D^2 u)$ as the sum of $k \times k$ principal minors, $k = 1$ Laplacian,
  $k = n$ Monge–Ampère, $k = 2$ identity $S_2(D^2 u) = \frac{1}{2}((\Delta u)^2 - |D^2 u|^2)$,
  $k$-homogeneity, orthogonal rotation invariance, and the constant $c_{n,k}$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InnerProductSpace Laplacian Matrix
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_19364

/-- Dimensional constant $c_{n,k} = \frac{1}{n}\binom{n}{k}$ appearing in the radial $k$-Hessian
operator, set to $0$ when $n = 0$. -/
def hessianRadialConst (n k : ℕ) : ℝ :=
  if n = 0 then 0 else (Nat.choose n k : ℝ) / (n : ℝ)

/-- Definitional unfolding of `hessianRadialConst n k`. -/
theorem hessianRadialConst_def (n k : ℕ) :
    hessianRadialConst n k = if n = 0 then 0 else (Nat.choose n k : ℝ) / (n : ℝ) :=
  (rfl)

/-- Evaluation of `hessianRadialConst n k` for $n \ge 1$. -/
@[simp, grind =]
theorem hessianRadialConst_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    hessianRadialConst n k = (Nat.choose n k : ℝ) / (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  simp [hessianRadialConst, hne]

/-- At dimension zero, `hessianRadialConst 0 k` vanishes. -/
@[simp, grind =]
theorem hessianRadialConst_zero (k : ℕ) :
    hessianRadialConst 0 k = 0 := by
  simp [hessianRadialConst]

/-- Positivity of $c_{n,k}$ for $1 \le k \le n$. -/
theorem hessianRadialConst_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < hessianRadialConst n k := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  rw [hessianRadialConst_of_pos hn1]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) (Nat.cast_pos.mpr hn1)

/-- Nonnegativity of $c_{n,k}$ for all $n, k \in \mathbb{N}$. -/
theorem hessianRadialConst_nonneg (n k : ℕ) :
    0 ≤ hessianRadialConst n k := by
  unfold hessianRadialConst
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For $n \ge 1$, the first radial constant $c_{n,1}$ equals $1$. -/
theorem hessianRadialConst_one {n : ℕ} (hn : 1 ≤ n) :
    hessianRadialConst n 1 = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hessianRadialConst_of_pos hn, Nat.choose_one_right, div_self hn_ne]

/-- For $n \ge 1$, the top radial constant $c_{n,n}$ equals $1 / n$. -/
theorem hessianRadialConst_self {n : ℕ} (hn : 1 ≤ n) :
    hessianRadialConst n n = 1 / (n : ℝ) := by
  rw [hessianRadialConst_of_pos hn, Nat.choose_self, Nat.cast_one]

/-- Binomial identity $n c_{n,k} = \binom{n}{k}$ for $n \ge 1$. -/
theorem mul_hessianRadialConst {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) * hessianRadialConst n k = (Nat.choose n k : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hessianRadialConst_of_pos hn, mul_div_cancel₀ _ hn_ne]

/-- Absorption identity $\binom{n - 1}{k - 1} = k c_{n,k}$ for $1 \le k \le n$. -/
theorem choose_pred_eq_mul_hessianRadialConst {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * hessianRadialConst n k := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
    have h1 : (n - 1) + 1 = n := by omega
    have h2 : (k - 1) + 1 = k := by omega
    have h3 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [h1, h2] at h3
    linarith
  have hreal : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast hnat
  rw [hessianRadialConst_of_pos hn1]
  field_simp [hn_ne]
  linarith

/-- Binomial difference identity $\binom{n}{k} - \binom{n - 1}{k - 1} = (n - k) c_{n,k}$
for $1 \le k \le n$. -/
theorem choose_sub_choose_pred_eq_hessianRadialConst {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) - (Nat.choose (n - 1) (k - 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * hessianRadialConst n k := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  rw [← mul_hessianRadialConst hn1 k, choose_pred_eq_mul_hessianRadialConst hk1 hkn,
    Nat.cast_sub hkn]
  ring

/-- For $k \le n$, the $k$-th elementary symmetric polynomial $S_k(A)$ equals the sum of all
$k \times k$ principal minors of $A$. -/
theorem elemSymmMatrix_eq_sum_principalMinors {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.elemSymmMatrix k A =
      ∑ s ∈ Finset.univ.powersetCard k,
        (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
  rw [TauCeti.PDE.elemSymmMatrix_of_le hkn]
  have hcp := Matrix.charpoly_coeff_eq_sum_minors A k (by simpa [Fintype.card_fin] using hkn)
  simp only [Fintype.card_fin] at hcp
  rw [hcp, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]

/-- Each entry $(i, j)$ of `euclidHessian u x` agrees with the second iterated Fréchet derivative
evaluated on $(e_i, e_j)$ when $u$ is $C^2$ at $x$. -/
private lemma euclidHessian_apply_eq_iteratedFDeriv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    TauCeti.PDE.euclidHessian u x i j =
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have h1 := (hdf.hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)).fderiv
    rw [h1]
    simp
  rw [iteratedFDeriv_two_apply, TauCeti.PDE.euclidHessian_apply]
  exact hclm

/-- For $n \ge 1$ and $u$ of class $C^2$ at $x$, the first $k$-Hessian operator $S_1(D^2 u)(x)$
coincides with both the trace of `euclidHessian u x` and the Euclidean Laplacian $(\Delta u)(x)$. -/
theorem kHessianOp_one_eq_laplacian {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.PDE.kHessianOp 1 u x = (Δ u) x := by
  rw [TauCeti.PDE.kHessianOp_def, TauCeti.PDE.elemSymmMatrix_one hn, Matrix.trace,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, EuclideanSpace.basisFun_apply]
  exact euclidHessian_apply_eq_iteratedFDeriv hu i i

/-- The top $k$-Hessian operator $S_n(D^2 u)(x)$ is the Monge–Ampère determinant
$\det(D^2 u(x))$. -/
@[simp]
theorem kHessianOp_self_eq_det {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.kHessianOp n u x = (TauCeti.PDE.euclidHessian u x).det := by
  rw [TauCeti.PDE.kHessianOp_def, TauCeti.PDE.elemSymmMatrix_self]

/-- Newton's quadratic identity $S_2(A) = \frac{1}{2}\bigl((\mathrm{tr}\,A)^2 -
\mathrm{tr}(A^2)\bigr)$ for any $n \times n$ real matrix $A$. -/
theorem elemSymmMatrix_two_eq_trace_sq_sub_trace_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.elemSymmMatrix 2 A = ((A.trace) ^ 2 - (A * A).trace) / 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [TauCeti.PDE.elemSymmMatrix_of_gt]
    · rw [TauCeti.PDE.elemSymmMatrix_of_gt (by omega)]
      simp [Matrix.trace, Matrix.mul_apply]
      ring
  · have hn1 : 1 ≤ n := by omega
    have htr := TauCeti.PDE.trace_newtonTensor_mul_self (N := n) (k := 2) (by omega) hn A
    change (TauCeti.PDE.newtonTensor 1 A * A).trace = (2 : ℕ) * TauCeti.PDE.elemSymmMatrix 2 A
      at htr
    rw [TauCeti.PDE.newtonTensor_succ 0 A, TauCeti.PDE.newtonTensor_zero, Matrix.one_mul,
      TauCeti.PDE.elemSymmMatrix_one hn1, sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
    push_cast at htr
    nlinarith

/-- For a symmetric (`IsHermitian`) matrix $A$,
$S_2(A) = \frac{1}{2}\bigl((\mathrm{tr}\,A)^2 - \mathrm{tr}(A^\top A)\bigr)$. -/
theorem elemSymmMatrix_two_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    TauCeti.PDE.elemSymmMatrix 2 A = ((A.trace) ^ 2 - (Aᵀ * A).trace) / 2 := by
  have hAt : Aᵀ = A := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  rw [hAt, elemSymmMatrix_two_eq_trace_sq_sub_trace_mul]

/-- For a $C^2$ function $u$ at $x$ ($n \ge 1$),
$S_2(D^2 u)(x) = \frac{1}{2}\bigl(((\Delta u)(x))^2 -
\sum_{i,j} (\partial_i \partial_j u(x))^2\bigr)$. -/
theorem kHessianOp_two_eq_laplacian_sq_sub_frob {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.PDE.kHessianOp 2 u x =
      (((Δ u) x) ^ 2 -
        ∑ i : Fin n, ∑ j : Fin n, (TauCeti.PDE.euclidHessian u x i j) ^ 2) / 2 := by
  have hH : (TauCeti.PDE.euclidHessian u x).IsHermitian :=
    TauCeti.PDE.hessianMatrix_isHermitian_of_contDiffAt hu
  have hlap : (Δ u) x = (TauCeti.PDE.euclidHessian u x).trace := by
    rw [← kHessianOp_one_eq_laplacian hn hu, TauCeti.PDE.kHessianOp_def,
      TauCeti.PDE.elemSymmMatrix_one hn]
  have hfrob : ((TauCeti.PDE.euclidHessian u x)ᵀ * TauCeti.PDE.euclidHessian u x).trace =
      ∑ i : Fin n, ∑ j : Fin n, (TauCeti.PDE.euclidHessian u x i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  rw [TauCeti.PDE.kHessianOp_def, elemSymmMatrix_two_eq hH, hlap, hfrob]

/-- $k$-homogeneity of `elemSymmMatrix`: $S_k(c A) = c^k S_k(A)$. -/
theorem elemSymmMatrix_smul (k : ℕ) (c : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.elemSymmMatrix k (c • A) = c ^ k * TauCeti.PDE.elemSymmMatrix k A :=
  TauCeti.PDE.pvElemSymm_smul k c A

/-- $k$-homogeneity of `kHessianOp` for a function $u$ that is $C^2$ at $x$:
$S_k(D^2(c u))(x) = c^k S_k(D^2 u)(x)$. -/
theorem kHessianOp_smul {n : ℕ} (k : ℕ) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.PDE.kHessianOp k (fun y ↦ c * u y) x = c ^ k * TauCeti.PDE.kHessianOp k u x := by
  rw [TauCeti.PDE.kHessianOp_def, TauCeti.PDE.hessianMatrix_smul_of_contDiffAt c hu,
    elemSymmMatrix_smul, ← TauCeti.PDE.kHessianOp_def]

/-- Matrix representation of a continuous linear map on `EuclideanSpace ℝ (Fin n)` in the standard
basis. -/
private def clmMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ (L (EuclideanSpace.single q 1)).ofLp p

/-- Standard basis expansion of a vector in `EuclideanSpace ℝ (Fin n)`. -/
private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ p : Fin n, v.ofLp p • EuclideanSpace.single p (1 : ℝ) := by
  ext q
  simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

/-- Hessian transformation rule under right composition by a continuous linear map $L$:
$D^2(u \circ L)(x) = M_L^\top D^2 u(L x) M_L$ when $u$ is $C^2$ at $L x$. -/
private lemma euclidHessian_comp_clm {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u (L x)) :
    TauCeti.PDE.euclidHessian (fun y ↦ u (L y)) x =
      (clmMatrix L)ᵀ * TauCeti.PDE.euclidHessian u (L x) * clmMatrix L := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (L x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev_u : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (L y) :=
    (L.continuous.tendsto x).eventually
      ((hu.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
  have hf1 : ∀ᶠ y in 𝓝 x, ∀ j : Fin n,
      fderiv ℝ (fun z ↦ u (L z)) y (EuclideanSpace.single j 1) =
        ∑ q : Fin n, clmMatrix L q j *
          fderiv ℝ u (L y) (EuclideanSpace.single q 1) := by
    filter_upwards [hev_u] with y hy j
    have hcomp : fderiv ℝ (u ∘ L) y = (fderiv ℝ u (L y)).comp L :=
      (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
    change fderiv ℝ (u ∘ L) y (EuclideanSpace.single j 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [euclideanSpace_eq_sum_single (L (EuclideanSpace.single j 1))]
    simp only [map_sum, map_smul, smul_eq_mul, clmMatrix, Matrix.of_apply]
  ext i j
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ u (L z)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ ∑ q : Fin n, clmMatrix L q j *
        fderiv ℝ u (L y) (EuclideanSpace.single q 1) :=
    hf1.mono fun y hy ↦ hy j
  rw [TauCeti.PDE.euclidHessian_apply, hcongr.fderiv_eq]
  have hd_term : ∀ q : Fin n,
      HasFDerivAt (fun y ↦ clmMatrix L q j * fderiv ℝ u (L y) (EuclideanSpace.single q 1))
        (clmMatrix L q j •
          ((fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single q 1)) (L x)).comp L)) x := by
    intro q
    have hdq : HasFDerivAt (fun w ↦ fderiv ℝ u w (EuclideanSpace.single q 1))
        (fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single q 1)) (L x)) (L x) :=
      (hdf.clm_apply (differentiableAt_const _)).hasFDerivAt
    exact (hdq.comp x L.hasFDerivAt).const_mul (clmMatrix L q j)
  rw [(HasFDerivAt.fun_sum fun q _ ↦ hd_term q).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  have hinner : ∀ q : Fin n,
      fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single q 1)) (L x)
        (L (EuclideanSpace.single i 1)) =
        ∑ p : Fin n, clmMatrix L p i * TauCeti.PDE.euclidHessian u (L x) p q := fun q ↦ by
    conv_lhs => rw [euclideanSpace_eq_sum_single (L (EuclideanSpace.single i 1))]
    simp only [map_sum, map_smul, smul_eq_mul, clmMatrix, Matrix.of_apply,
      TauCeti.PDE.euclidHessian_apply]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs : ((clmMatrix L)ᵀ * TauCeti.PDE.euclidHessian u (L x) * clmMatrix L) i j =
      ∑ p : Fin n, ∑ q : Fin n,
        clmMatrix L q j * (clmMatrix L p i * TauCeti.PDE.euclidHessian u (L x) p q) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  exact hrhs.symm

/-- Spatial dilation rule for `euclidHessian`: for $u$ of class $C^2$ at $b \cdot x$,
$D^2(y \mapsto u(b y))(x) = b^2 D^2 u(b x)$. -/
theorem euclidHessian_comp_smul {n : ℕ} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (b • x)) :
    TauCeti.PDE.euclidHessian (fun y ↦ u (b • y)) x =
      (b ^ 2) • TauCeti.PDE.euclidHessian u (b • x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hL : clmMatrix L = b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext p q
    simp only [clmMatrix, L, Matrix.of_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases hpq : p = q <;> simp [hpq, EuclideanSpace.single]
  have h := euclidHessian_comp_clm L (x := x) (by simpa [L] using hu)
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply, hL,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, ← sq] using h

/-- Spatial dilation rule for `kHessianOp`: for $u$ of class $C^2$ at $b \cdot x$,
$S_k(D^2(y \mapsto u(b y)))(x) = b^{2k} S_k(D^2 u)(b x)$. -/
theorem kHessianOp_comp_smul {n : ℕ} (k : ℕ) (b : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (b • x)) :
    TauCeti.PDE.kHessianOp k (fun y ↦ u (b • y)) x =
      b ^ (2 * k) * TauCeti.PDE.kHessianOp k u (b • x) := by
  rw [TauCeti.PDE.kHessianOp_def, euclidHessian_comp_smul b hu, elemSymmMatrix_smul,
    ← pow_mul, ← TauCeti.PDE.kHessianOp_def]

/-- Orthogonal rotation invariance of `kHessianOp`: for any linear isometry equivalence
$Q : \mathbb{R}^n \simeq_{\ell_2} \mathbb{R}^n$ and $u$ of class $C^2$ at $Q x$,
$S_k(D^2(u \circ Q))(x) = S_k(D^2 u)(Q x)$. -/
theorem kHessianOp_comp_linearIsometryEquiv {n : ℕ} (k : ℕ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (Q x)) :
    TauCeti.PDE.kHessianOp k (fun y ↦ u (Q y)) x = TauCeti.PDE.kHessianOp k u (Q x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hLQ : ∀ v, L v = Q v := fun _ ↦ rfl
  have horth : (clmMatrix L)ᵀ * clmMatrix L = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, clmMatrix, Matrix.of_apply, hLQ,
      Matrix.one_apply]
    have hinn : inner ℝ (Q (EuclideanSpace.single p 1)) (Q (EuclideanSpace.single q 1)) =
        ∑ r : Fin n, (Q (EuclideanSpace.single p 1)).ofLp r *
          (Q (EuclideanSpace.single q 1)).ofLp r := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [Q.inner_map_map, EuclideanSpace.inner_single_left] at hinn
    have hdelta : (EuclideanSpace.single q (1 : ℝ)).ofLp p = if p = q then 1 else 0 := by
      by_cases hpq : p = q <;> simp [hpq, EuclideanSpace.single]
    rw [← hinn, hdelta]
    simp
  have h := euclidHessian_comp_clm L (x := x) (by simpa [hLQ] using hu)
  rw [TauCeti.PDE.kHessianOp_def]
  change TauCeti.PDE.elemSymmMatrix k (TauCeti.PDE.euclidHessian (fun y ↦ u (L y)) x) = _
  rw [h, TauCeti.PDE.elemSymmMatrix_conj_orth k horth, hLQ, ← TauCeti.PDE.kHessianOp_def]

end Papers.arxiv_2305_19364
end
