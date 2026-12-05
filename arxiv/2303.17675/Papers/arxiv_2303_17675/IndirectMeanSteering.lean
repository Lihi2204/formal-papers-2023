module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Covariance Steering Control Design", arXiv:2303.17675 (v1),
   https://arxiv.org/abs/2303.17675v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2303_17675.ProblemFormulation

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Indirect Data-Driven Mean Steering (`arXiv:2303.17675v1`, Section IV-B & Appendix A)

Formalization of Section IV-B and Appendix A (`Proof of Theorem 1`),
equations (20)–(23) and Theorem 1, of Joshua Pilipovsky and Panagiotis
Tsiotras, *Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`).

## Main declarations

- `Papers.arxiv_2303_17675.stackedDataMatrix` and
  `Papers.arxiv_2303_17675.dataNullspaceProj`: stacked input–state Hankel data matrix
  $W_0 = \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix}$ and orthogonal projector
  $\Pi_{W_0} = I_T - W_0^\dagger W_0$ onto $\ker(W_0)$, together with
  `Papers.arxiv_2303_17675.stackedDataMatrix_mul_dataNullspaceProj`,
  `Papers.arxiv_2303_17675.dataNullspaceProj_idempotent`,
  `Papers.arxiv_2303_17675.dataNullspaceProj_isHermitian`,
  `Papers.arxiv_2303_17675.mulVec_stackedDataMatrix_eq_iff`, and
  `Papers.arxiv_2303_17675.hankelWindowNat_succ_mul_dataNullspaceProj`.
- `Papers.arxiv_2303_17675.sysIdMatrix`, `Papers.arxiv_2303_17675.sysIdCtrlMat`, and
  `Papers.arxiv_2303_17675.sysIdStateMat`: Moore–Penrose system identification matrix
  $F = X_{1,T} W_0^\dagger = [F_v \ \ F_\mu]$, horizontal block partition
  `Papers.arxiv_2303_17675.sysIdMatrix_eq_fromCols`, exact recovery
  `Papers.arxiv_2303_17675.sysIdMatrix_eq_fromCols_system`,
  `Papers.arxiv_2303_17675.sysIdCtrlMat_eq_B`, `Papers.arxiv_2303_17675.sysIdStateMat_eq_A`,
  and Theorem 1 in stacked (`Papers.arxiv_2303_17675.theorem1_meanDynamics_stacked`),
  partitioned (`Papers.arxiv_2303_17675.theorem1_meanDynamics_partitioned`), and Euclidean
  (`Papers.arxiv_2303_17675.theorem1_meanDynamics_euclidean`) forms.
- `Papers.arxiv_2303_17675.frobeniusNorm_sq_eq_trace`,
  `Papers.arxiv_2303_17675.frobeniusNorm_sq_sub_mul_stackedDataMatrix`,
  `Papers.arxiv_2303_17675.sysIdMatrix_isMin_frobeniusNorm`, and
  `Papers.arxiv_2303_17675.eq_sysIdMatrix_of_frobeniusNorm_le`: Frobenius-norm least-squares
  orthogonality decomposition, global optimality, and uniqueness of $[F_v \ \ F_\mu] = [B \ \ A]$.
- `Papers.arxiv_2303_17675.dataDrivenMeanTrajectory`,
  `Papers.arxiv_2303_17675.IndirectMeanFeasible`,
  `Papers.arxiv_2303_17675.IsIndirectMeanOptimal`, and
  `Papers.arxiv_2303_17675.indirectMeanOptVal`: indirect data-driven mean-steering quadratic
  program, convexity (`Papers.arxiv_2303_17675.convex_indirectMeanFeasible`,
  `Papers.arxiv_2303_17675.convexOn_meanCost`), and exact equivalence with the model-based mean
  subproblem (`Papers.arxiv_2303_17675.indirectMeanFeasible_iff_problem2aFeasible`,
  `Papers.arxiv_2303_17675.isIndirectMeanOptimal_iff_isProblem2aOptimal`,
  `Papers.arxiv_2303_17675.indirectMeanOptVal_eq_problem2aOptVal`).

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`):
- Appendix A (`Proof of Theorem 1`), eq. (A.1)–(A.2b): `stackedDataMatrix`, `dataNullspaceProj`,
  `stackedDataMatrix_mul_dataNullspaceProj`, `dataNullspaceProj_idempotent`,
  `dataNullspaceProj_isHermitian`, `mulVec_stackedDataMatrix_eq_iff`,
  `hankelWindowNat_succ_mul_dataNullspaceProj`.
- Section IV-B, Theorem 1, eq. (20) and eq. (23):
  `sysIdMatrix`, `sysIdCtrlMat`, `sysIdStateMat`, `sysIdMatrix_eq_fromCols`,
  `sysIdMatrix_eq_fromCols_system`, `sysIdCtrlMat_eq_B`, `sysIdStateMat_eq_A`,
  `theorem1_meanDynamics_stacked`, `theorem1_meanDynamics_partitioned`,
  `theorem1_meanDynamics_euclidean`.
- Section IV-B, Remark 4 and eq. (21): `frobeniusNorm_sq_eq_trace`,
  `frobeniusNorm_sq_sub_mul_stackedDataMatrix`, `sysIdMatrix_isMin_frobeniusNorm`,
  `eq_sysIdMatrix_of_frobeniusNorm_le`.
- Section IV-B, eq. (22a)–(22b): `dataDrivenMeanTrajectory`,
  `IndirectMeanFeasible`, `IsIndirectMeanOptimal`, `indirectMeanOptVal`,
  `convex_indirectMeanFeasible`, `convexOn_meanCost`, `indirectMeanFeasible_iff_problem2aFeasible`,
  `isIndirectMeanOptimal_iff_isProblem2aOptimal`, `indirectMeanOptVal_eq_problem2aOptVal`.

## Formalization Notes

- In `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Section IV-B,
  equation (23) (lines 388–399), the text states $F_\mu \in \mathbb{R}^{n \times n}$,
  $F_v \in \mathbb{R}^{n \times m}$, and
  $F := X_{1,T} W_0^\dagger \in \mathbb{R}^{n \times (m + n)}$,
  but typesets the block partition vertically as $\begin{bmatrix} F_v \\ F_\mu \end{bmatrix}$
  instead of horizontally as $[F_v \ \ F_\mu]$. For $m \neq n$ (such as $n = 2, m = 1$ in
  Section VI), $F_v$ and $F_\mu$ have unequal column counts so the vertical stack is not
  dimensionally conformable, and even for $m = n = 1$, a vertical stack of two $1 \times 1$ blocks
  has $2$ rows and $1$ column rather than $1$ row and $2$ columns. Witnessed in
  `Papers.arxiv_2303_17675.counterexample_eq23_vertical_partition`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open scoped Matrix RealInnerProductSpace

/-! ### Section 1: Stacked Data Matrix, Nullspace Projector, and Rouché–Capelli Parametrization -/

section DataMatrixAndNullspace

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Stacked input–state trajectory data matrix
$W_0 = \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix} \in \mathbb{R}^{(m + n) \times T}$. -/
def stackedDataMatrix (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Matrix (m ⊕ n) (Fin T) ℝ :=
  Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T)

omit [Fintype n] [Fintype m] in
/-- Definitional formula for `stackedDataMatrix`. -/
theorem stackedDataMatrix_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    stackedDataMatrix u x T =
      Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T) := rfl

omit [Fintype n] [Fintype m] in
/-- Entrywise evaluation of `stackedDataMatrix` in the upper input block. -/
@[simp, grind =]
lemma stackedDataMatrix_apply_inl (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (i : m) (c : Fin T) :
    stackedDataMatrix u x T (Sum.inl i) c = u (c : ℕ) i := by
  simp [stackedDataMatrix_def]

omit [Fintype n] [Fintype m] in
/-- Entrywise evaluation of `stackedDataMatrix` in the lower state block. -/
@[simp, grind =]
lemma stackedDataMatrix_apply_inr (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (i : n) (c : Fin T) :
    stackedDataMatrix u x T (Sum.inr i) c = x (c : ℕ) i := by
  simp [stackedDataMatrix_def]

omit [Fintype n] [Fintype m] in
/-- Action of `stackedDataMatrix` on a column vector $g \in \mathbb{R}^T$. -/
lemma stackedDataMatrix_mulVec (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (g : Fin T → ℝ) :
    stackedDataMatrix u x T *ᵥ g =
      Sum.elim (Dynamics.hankelWindowNat u 0 T *ᵥ g) (Dynamics.hankelWindowNat x 0 T *ᵥ g) := by
  rw [stackedDataMatrix_def, Matrix.fromRows_mulVec]

/-- Orthogonal projector $\Pi_{W_0} := I_T - W_0^\dagger W_0 \in \mathbb{R}^{T \times T}$ onto the
nullspace of the stacked input–state data matrix $W_0$. -/
noncomputable def dataNullspaceProj (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Matrix (Fin T) (Fin T) ℝ :=
  1 - (stackedDataMatrix u x T).pinv * stackedDataMatrix u x T

/-- Definitional formula for `dataNullspaceProj`. -/
theorem dataNullspaceProj_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    dataNullspaceProj u x T =
      1 - (stackedDataMatrix u x T).pinv * stackedDataMatrix u x T := rfl

/-- Action of `dataNullspaceProj` on a vector $w \in \mathbb{R}^T$. -/
@[grind =]
lemma dataNullspaceProj_mulVec (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (w : Fin T → ℝ) :
    dataNullspaceProj u x T *ᵥ w =
      w - (stackedDataMatrix u x T).pinv *ᵥ (stackedDataMatrix u x T *ᵥ w) := by
  rw [dataNullspaceProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Right multiplication of $W_0$ by $\Pi_{W_0}$ vanishes: $W_0 \Pi_{W_0} = 0$. -/
@[simp, grind =]
theorem stackedDataMatrix_mul_dataNullspaceProj (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    stackedDataMatrix u x T * dataNullspaceProj u x T = 0 := by
  rw [dataNullspaceProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self, sub_self]

/-- Idempotence of the nullspace projector: $\Pi_{W_0}^2 = \Pi_{W_0}$. -/
@[simp, grind =]
theorem dataNullspaceProj_idempotent (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    dataNullspaceProj u x T * dataNullspaceProj u x T = dataNullspaceProj u x T := by
  set W₀ := stackedDataMatrix u x T
  have hsq : (W₀.pinv * W₀) * (W₀.pinv * W₀) = W₀.pinv * W₀ := by
    rw [← Matrix.mul_assoc (W₀.pinv * W₀) W₀.pinv W₀, Matrix.pinv_mul_self_mul_pinv]
  calc (1 - W₀.pinv * W₀) * (1 - W₀.pinv * W₀)
      = 1 - W₀.pinv * W₀ - (W₀.pinv * W₀ - (W₀.pinv * W₀) * (W₀.pinv * W₀)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    _ = 1 - W₀.pinv * W₀ := by rw [hsq, sub_self, sub_zero]

/-- Symmetry of the real orthogonal nullspace projector $\Pi_{W_0}$. -/
theorem dataNullspaceProj_isHermitian (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    (dataNullspaceProj u x T).IsHermitian := by
  rw [dataNullspaceProj_def]
  exact Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul (stackedDataMatrix u x T))

/-- Rouché–Capelli solution parametrization for the full-row-rank data equation $W_0 g = q$: under
controllability and persistence of excitation of order $\dim(x) + 1$, $W_0 g = q$ holds if and
only if $g = W_0^\dagger q + \Pi_{W_0} w$ for some $w \in \mathbb{R}^T$. -/
theorem mulVec_stackedDataMatrix_eq_iff [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (g : Fin T → ℝ) (q : m ⊕ n → ℝ) :
    stackedDataMatrix u x T *ᵥ g = q ↔
      ∃ w : Fin T → ℝ,
        g = (stackedDataMatrix u x T).pinv *ᵥ q + dataNullspaceProj u x T *ᵥ w := by
  classical
  set W₀ := stackedDataMatrix u x T
  have hInner : Matrix.IsInnerInverse W₀ W₀.pinv :=
    (Matrix.isMoorePenroseInverse_pinv W₀).isInnerInverse
  have hRight : W₀ * W₀.pinv = 1 :=
    Dynamics.fromRows_hankelWindow_mul_pinv hCtrl hx hPE
  have hSol : W₀ *ᵥ (W₀.pinv *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, hRight, Matrix.one_mulVec]
  rw [hInner.mulVec_eq_iff_exists hSol]
  refine exists_congr fun w => ?_
  rw [dataNullspaceProj_mulVec]

/-- Annihilation of the shifted state Hankel window by the nullspace projector:
$X_{1,T} \Pi_{W_0} = 0$ along any LTI system trajectory. -/
theorem hankelWindowNat_succ_mul_dataNullspaceProj
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k) :
    Dynamics.hankelWindowNat x 1 T * dataNullspaceProj u x T = 0 := by
  rw [Dynamics.hankelWindowNat_succ_eq_fromCols_mul_fromRows sys.A sys.B u x T hx,
    ← stackedDataMatrix_def, Matrix.mul_assoc, stackedDataMatrix_mul_dataNullspaceProj,
    Matrix.mul_zero]

end DataMatrixAndNullspace

/-! ### Section 2: System Identification Matrix and Equivalent Mean Dynamics -/

section SystemIdentificationAndTheorem1

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Data-driven system identification matrix
$F := X_{1,T} W_0^\dagger \in \mathbb{R}^{n \times (m + n)}$ formed from the shifted state data
window and the Moore–Penrose pseudoinverse of $W_0$. -/
noncomputable def sysIdMatrix (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Matrix n (m ⊕ n) ℝ :=
  Dynamics.hankelWindowNat x 1 T * (stackedDataMatrix u x T).pinv

/-- Definitional formula for `sysIdMatrix`. -/
theorem sysIdMatrix_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    sysIdMatrix u x T = Dynamics.hankelWindowNat x 1 T * (stackedDataMatrix u x T).pinv := rfl

/-- Entrywise evaluation of `sysIdMatrix`. -/
@[simp, grind =]
lemma sysIdMatrix_apply (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (i : n) (j : m ⊕ n) :
    sysIdMatrix u x T i j =
      (Dynamics.hankelWindowNat x 1 T * (stackedDataMatrix u x T).pinv) i j := rfl

/-- Identified input matrix block $F_v \in \mathbb{R}^{n \times m}$ extracted from the left
$m$ columns of $F = X_{1,T} W_0^\dagger = [F_v \ \ F_\mu]$. -/
noncomputable def sysIdCtrlMat (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Matrix n m ℝ :=
  (sysIdMatrix u x T).submatrix id Sum.inl

/-- Definitional formula for `sysIdCtrlMat`. -/
theorem sysIdCtrlMat_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    sysIdCtrlMat u x T = (sysIdMatrix u x T).submatrix id Sum.inl := rfl

/-- Entrywise evaluation of `sysIdCtrlMat`. -/
@[simp, grind =]
lemma sysIdCtrlMat_apply (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (i : n) (j : m) :
    sysIdCtrlMat u x T i j = sysIdMatrix u x T i (Sum.inl j) := rfl

/-- Identified state transition matrix block $F_\mu \in \mathbb{R}^{n \times n}$ extracted from the
right $n$ columns of $F = X_{1,T} W_0^\dagger = [F_v \ \ F_\mu]$. -/
noncomputable def sysIdStateMat (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Matrix n n ℝ :=
  (sysIdMatrix u x T).submatrix id Sum.inr

/-- Definitional formula for `sysIdStateMat`. -/
theorem sysIdStateMat_def (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    sysIdStateMat u x T = (sysIdMatrix u x T).submatrix id Sum.inr := rfl

/-- Entrywise evaluation of `sysIdStateMat`. -/
@[simp, grind =]
lemma sysIdStateMat_apply (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (i j : n) :
    sysIdStateMat u x T i j = sysIdMatrix u x T i (Sum.inr j) := rfl

/-- Horizontal block partition $F = [F_v \ \ F_\mu]$ of `sysIdMatrix`. -/
theorem sysIdMatrix_eq_fromCols (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    sysIdMatrix u x T = Matrix.fromCols (sysIdCtrlMat u x T) (sysIdStateMat u x T) := by
  ext i (j | j) <;> simp

/-- Exact recovery of $[B \ \ A]$ by $F = X_{1,T} W_0^\dagger$ under controllability and
persistence of excitation. -/
theorem sysIdMatrix_eq_fromCols_system [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    sysIdMatrix u x T = Matrix.fromCols sys.B sys.A := by
  classical
  exact Dynamics.sysId_hankelWindow_mul_pinv hCtrl hx hPE

/-- Exact identification $F_v = B$ of the input matrix from trajectory data. -/
theorem sysIdCtrlMat_eq_B [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    sysIdCtrlMat u x T = sys.B := by
  rw [sysIdCtrlMat_def, sysIdMatrix_eq_fromCols_system hCtrl hx hPE]
  ext i j
  simp

/-- Exact identification $F_\mu = A$ of the state matrix from trajectory data. -/
theorem sysIdStateMat_eq_A [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    sysIdStateMat u x T = sys.A := by
  rw [sysIdStateMat_def, sysIdMatrix_eq_fromCols_system hCtrl hx hPE]
  ext i j
  simp

/-- Stacked data-driven representation of the mean dynamics: under controllability and persistence
of excitation of order $\dim(x) + 1$,
$A \mu_k + B v_k = X_{1,T} W_0^\dagger \begin{bmatrix} v_k \\ \mu_k \end{bmatrix}$. -/
theorem theorem1_meanDynamics_stacked [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (μk : n → ℝ) (vk : m → ℝ) :
    sys.A *ᵥ μk + sys.B *ᵥ vk =
      (Dynamics.hankelWindowNat x 1 T * (stackedDataMatrix u x T).pinv) *ᵥ
        Sum.elim vk μk := by
  change sys.A *ᵥ μk + sys.B *ᵥ vk = sysIdMatrix u x T *ᵥ Sum.elim vk μk
  rw [sysIdMatrix_eq_fromCols_system hCtrl hx hPE, Matrix.fromCols_mulVec_sumElim, add_comm]

/-- Partitioned data-driven representation of the mean dynamics: under controllability and
persistence of excitation of order $\dim(x) + 1$,
$A \mu_k + B v_k = F_\mu \mu_k + F_v v_k$. -/
theorem theorem1_meanDynamics_partitioned [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (μk : n → ℝ) (vk : m → ℝ) :
    sys.A *ᵥ μk + sys.B *ᵥ vk =
      sysIdStateMat u x T *ᵥ μk + sysIdCtrlMat u x T *ᵥ vk := by
  rw [sysIdStateMat_eq_A hCtrl hx hPE, sysIdCtrlMat_eq_B hCtrl hx hPE]

/-- Euclidean-space data-driven representation of the mean dynamics: under controllability and
persistence of excitation of order $\dim(x) + 1$,
$A \mu_k + B v_k = F_\mu \mu_k + F_v v_k$ on `EuclideanSpace ℝ n`. -/
theorem theorem1_meanDynamics_euclidean [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (μk : EuclideanSpace ℝ n) (vk : EuclideanSpace ℝ m) :
    sys.A.toEuclideanLin μk + sys.B.toEuclideanLin vk =
      (sysIdStateMat u x T).toEuclideanLin μk + (sysIdCtrlMat u x T).toEuclideanLin vk := by
  rw [sysIdStateMat_eq_A hCtrl hx hPE, sysIdCtrlMat_eq_B hCtrl hx hPE]

/-- Concrete counterexample witnessing the block-partition dimension mismatch in vertical stack
notation: for the controllable double integrator with $n = 2$ states and $m = 1$ input on horizon
$T = 5$, $F = X_{1,T} W_0^\dagger \in \mathbb{R}^{2 \times 3}$ equals the horizontal stack
$[F_v \ \ F_\mu]$, whereas $F_v \in \mathbb{R}^{2 \times 1}$ and $F_\mu \in \mathbb{R}^{2 \times 2}$
have unequal column counts ($1 \neq 2$) and any vertical stack of two $2$-row matrices has
$4 \neq 2$ rows; even for $m = n = 1$ on a controllable scalar system,
$F \in \mathbb{R}^{1 \times 2}$ has $1$ row and $2$ columns whereas a vertical stack of
$F_v, F_\mu \in \mathbb{R}^{1 \times 1}$ has $2$ rows and $1$ column (matching $F$ only after
transposition). -/
theorem counterexample_eq23_vertical_partition :
    (∃ (sys : LtiSystem (Fin 2) (Fin 1)) (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
        (∀ k < 5, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k) ∧
        Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) ∧
        sysIdMatrix u x 5 = Matrix.fromCols (sysIdCtrlMat u x 5) (sysIdStateMat u x 5) ∧
        Fintype.card (Fin 1) ≠ Fintype.card (Fin 2) ∧
        IsEmpty (Fin 1 ≃ Fin 2) ∧
        IsEmpty (Fin 2 ≃ Fin 2 ⊕ Fin 2) ∧
        Fintype.card (Fin 2) = 2 ∧
        Fintype.card (Fin 1 ⊕ Fin 2) = 3 ∧
        Fintype.card (Fin 2 ⊕ Fin 2) = 4) ∧
    (∃ (sys₁ : LtiSystem (Fin 1) (Fin 1)) (u₁ : ℕ → Fin 1 → ℝ) (x₁ : ℕ → Fin 1 → ℝ),
      Matrix.IsControllable sys₁.A sys₁.B ∧
        (∀ k < 3, x₁ (k + 1) = sys₁.A *ᵥ x₁ k + sys₁.B *ᵥ u₁ k) ∧
        Dynamics.IsPersistentlyExciting u₁ 3 (Fintype.card (Fin 1) + 1) ∧
        IsEmpty (Fin 1 ≃ Fin 1 ⊕ Fin 1) ∧
        Fintype.card (Fin 1) = 1 ∧
        Fintype.card (Fin 1 ⊕ Fin 1) = 2 ∧
        (Matrix.fromRows (sysIdCtrlMat u₁ x₁ 3) (sysIdStateMat u₁ x₁ 3))ᵀ =
          sysIdMatrix u₁ x₁ 3) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => if i = 0 then 1 else if j = 0 then 0 else 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
    let u : ℕ → Fin 1 → ℝ := fun k _ => if k = 2 then 1 else 0
    let x : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory A B 0 u
    have hW := Dynamics.willems_doubleIntegrator_witness (K := ℝ)
    dsimp only at hW
    have hCtrl : Matrix.IsControllable A B := by
      convert hW.1 using 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
    have hx : ∀ k < 5, x (k + 1) = A *ᵥ x k + B *ᵥ u k := fun k _ =>
      Matrix.controlTrajectory_succ A B 0 u k
    refine ⟨⟨A, B⟩, u, x, hCtrl, hx, hW.2.1, sysIdMatrix_eq_fromCols u x 5, by decide,
      ⟨fun e => by have h := Fintype.card_congr e; simp at h⟩,
      ⟨fun e => by have h := Fintype.card_congr e; simp at h⟩,
      by decide, by decide, by decide⟩
  · let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 3
    let u₁ : ℕ → Fin 1 → ℝ := fun k _ => if k = 1 then 1 else 0
    let x₁ : ℕ → Fin 1 → ℝ := Matrix.controlTrajectory A₁ B₁ 0 u₁
    have hCtrl₁ : Matrix.IsControllable A₁ B₁ := by
      rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro y
      have h0 : (A₁ ^ 0 * B₁) *ᵥ (fun _ : Fin 1 => (1 : ℝ)) ∈
          Matrix.reachableSubmodule A₁ B₁ :=
        Matrix.pow_mul_mulVec_mem_reachableSubmodule A₁ B₁ 0 _
      have hy : y = (y 0 / 3) • ((A₁ ^ 0 * B₁) *ᵥ (fun _ : Fin 1 => (1 : ℝ))) := by
        ext i
        fin_cases i
        simp [A₁, B₁, Matrix.mulVec, dotProduct]
      rw [hy]
      exact Submodule.smul_mem _ _ h0
    have hx₁ : ∀ k < 3, x₁ (k + 1) = A₁ *ᵥ x₁ k + B₁ *ᵥ u₁ k := fun k _ =>
      Matrix.controlTrajectory_succ A₁ B₁ 0 u₁ k
    have hPE₁ : Dynamics.IsPersistentlyExciting u₁ 3 (Fintype.card (Fin 1) + 1) := by
      rw [Dynamics.isPersistentlyExciting_iff]
      refine ⟨by simp, ?_⟩
      have hinj : Function.Injective (Dynamics.hankelMatrixNat u₁ 0 2 2).mulVec := by
        intro v₁ v₂ hv
        have hdiff : Dynamics.hankelMatrixNat u₁ 0 2 2 *ᵥ (v₁ - v₂) = 0 := by
          simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr hv
        have hv0 : (v₁ - v₂) 1 = 0 := by
          simpa [u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congr_fun hdiff ((0 : Fin 2), (0 : Fin 1))
        have hv1 : (v₁ - v₂) 0 = 0 := by
          simpa [u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congr_fun hdiff ((1 : Fin 2), (0 : Fin 1))
        ext i
        fin_cases i
        · exact sub_eq_zero.mp hv1
        · exact sub_eq_zero.mp hv0
      change (Dynamics.hankelMatrixNat u₁ 0 2 2).rank = 2
      simpa using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj
    have hT : (Matrix.fromRows (sysIdCtrlMat u₁ x₁ 3) (sysIdStateMat u₁ x₁ 3))ᵀ =
        sysIdMatrix u₁ x₁ 3 := by
      rw [Matrix.transpose_fromRows, sysIdMatrix_eq_fromCols u₁ x₁ 3]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
    refine ⟨⟨A₁, B₁⟩, u₁, x₁, hCtrl₁, hx₁, hPE₁,
      ⟨fun e => by have h := Fintype.card_congr e; simp at h⟩,
      by decide, by decide, hT⟩

end SystemIdentificationAndTheorem1

/-! ### Section 3: Frobenius Norm Least-Squares Interpretation -/

section FrobeniusLeastSquares

open scoped Matrix.Norms.Frobenius

/-- Trace-square identity for the real matrix Frobenius norm:
$\|M\|_F^2 = \mathrm{tr}(M^\top M)$. -/
theorem frobeniusNorm_sq_eq_trace {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  have hnonneg : 0 ≤ ∑ i : p, ∑ j : q, (M i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)
  have hnorm : ‖M‖ ^ 2 = ∑ i : p, ∑ j : q, (M i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hsub : (∑ i : p, ∑ j : q, ‖M i j‖ ^ (2 : ℝ)) = ∑ i : p, ∑ j : q, (M i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [hsub, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  rw [hnorm, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.transpose_apply]
  ring

/-- Unconditional Pythagorean orthogonal decomposition for the Frobenius least-squares objective:
$\|X_{1,T} - M W_0\|_F^2 = \|X_{1,T} - F W_0\|_F^2 + \|(F - M) W_0\|_F^2$ for every matrix
$M \in \mathbb{R}^{n \times (m + n)}$. -/
theorem frobeniusNorm_sq_sub_mul_stackedDataMatrix {n m : Type*} [Fintype n] [Fintype m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (M : Matrix n (m ⊕ n) ℝ) :
    ‖Dynamics.hankelWindowNat x 1 T - M * stackedDataMatrix u x T‖ ^ 2 =
      ‖Dynamics.hankelWindowNat x 1 T - sysIdMatrix u x T * stackedDataMatrix u x T‖ ^ 2 +
        ‖(sysIdMatrix u x T - M) * stackedDataMatrix u x T‖ ^ 2 := by
  set X₁ := Dynamics.hankelWindowNat x 1 T
  set W₀ := stackedDataMatrix u x T
  set F := sysIdMatrix u x T
  set R := X₁ - F * W₀
  set D := (F - M) * W₀
  have hsplit : X₁ - M * W₀ = R + D := by
    dsimp only [R, D]
    rw [Matrix.sub_mul]
    abel
  have hR_proj : R = X₁ * dataNullspaceProj u x T := by
    dsimp only [R, F, X₁, W₀]
    rw [sysIdMatrix_def, dataNullspaceProj_def, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc]
  have hproj_symm : (dataNullspaceProj u x T)ᵀ = dataNullspaceProj u x T := by
    have hH := dataNullspaceProj_isHermitian u x T
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  have hDR : D * Rᵀ = 0 := by
    calc D * Rᵀ
        = ((F - M) * W₀) * (X₁ * dataNullspaceProj u x T)ᵀ := by rw [hR_proj]
      _ = ((F - M) * W₀) * ((dataNullspaceProj u x T)ᵀ * X₁ᵀ) := by
            rw [Matrix.transpose_mul]
      _ = (F - M) * (W₀ * dataNullspaceProj u x T) * X₁ᵀ := by
            rw [hproj_symm]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            dsimp only [W₀]
            rw [stackedDataMatrix_mul_dataNullspaceProj, Matrix.mul_zero, Matrix.zero_mul]
  have htr1 : (Rᵀ * D).trace = 0 := by
    rw [Matrix.trace_mul_comm, hDR, Matrix.trace_zero]
  have htr2 : (Dᵀ * R).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, htr1]
  rw [hsplit, frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace,
    Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, htr1, htr2, add_zero, zero_add]

/-- Global optimality of $F = X_{1,T} W_0^\dagger$ for the Frobenius least-squares problem
$\min_{M} \|X_{1,T} - M W_0\|_F$. -/
theorem sysIdMatrix_isMin_frobeniusNorm {n m : Type*} [Fintype n] [Fintype m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) (M : Matrix n (m ⊕ n) ℝ) :
    ‖Dynamics.hankelWindowNat x 1 T - sysIdMatrix u x T * stackedDataMatrix u x T‖ ≤
      ‖Dynamics.hankelWindowNat x 1 T - M * stackedDataMatrix u x T‖ := by
  have hsq :
      ‖Dynamics.hankelWindowNat x 1 T - sysIdMatrix u x T * stackedDataMatrix u x T‖ ^ 2 ≤
        ‖Dynamics.hankelWindowNat x 1 T - M * stackedDataMatrix u x T‖ ^ 2 := by
    nth_rw 2 [frobeniusNorm_sq_sub_mul_stackedDataMatrix]
    exact le_add_of_nonneg_right (sq_nonneg ‖(sysIdMatrix u x T - M) * stackedDataMatrix u x T‖)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Uniqueness of the Frobenius least-squares minimizer: under controllability and persistence of
excitation of order $\dim(x) + 1$, any matrix $M \in \mathbb{R}^{n \times (m + n)}$ achieving
$\|X_{1,T} - M W_0\|_F \le \|X_{1,T} - F W_0\|_F$ equals $F = [B \ \ A]$. -/
theorem eq_sysIdMatrix_of_frobeniusNorm_le
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    {M : Matrix n (m ⊕ n) ℝ}
    (hle : ‖Dynamics.hankelWindowNat x 1 T - M * stackedDataMatrix u x T‖ ≤
      ‖Dynamics.hankelWindowNat x 1 T - sysIdMatrix u x T * stackedDataMatrix u x T‖) :
    M = sysIdMatrix u x T := by
  classical
  have hsq :
      ‖Dynamics.hankelWindowNat x 1 T - M * stackedDataMatrix u x T‖ ^ 2 ≤
        ‖Dynamics.hankelWindowNat x 1 T - sysIdMatrix u x T * stackedDataMatrix u x T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [frobeniusNorm_sq_sub_mul_stackedDataMatrix] at hsq
  have hrem_sq : ‖(sysIdMatrix u x T - M) * stackedDataMatrix u x T‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hrem_norm : ‖(sysIdMatrix u x T - M) * stackedDataMatrix u x T‖ = 0 :=
    sq_eq_zero_iff.mp hrem_sq
  have hrem : (sysIdMatrix u x T - M) * stackedDataMatrix u x T = 0 :=
    norm_eq_zero.mp hrem_norm
  have hmul_pinv := congrArg (· * (stackedDataMatrix u x T).pinv) hrem
  rw [Matrix.mul_assoc, stackedDataMatrix_def,
    Dynamics.fromRows_hankelWindow_mul_pinv hCtrl hx hPE, Matrix.mul_one, Matrix.zero_mul,
    sub_eq_zero] at hmul_pinv
  exact hmul_pinv.symm

end FrobeniusLeastSquares

/-! ### Section 4: Data-Driven Mean Steering Quadratic Program -/

section IndirectMeanSteeringQP

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Nominal mean trajectory $\mu_k$ generated by the identified data-driven dynamics
$\mu_{k+1} = F_\mu \mu_k + F_v v_k$ starting from $\mu_0$. -/
noncomputable def dataDrivenMeanTrajectory [DecidableEq n] [DecidableEq m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    ℕ → EuclideanSpace ℝ n :=
  Nat.rec μ₀ fun k μk =>
    (sysIdStateMat u x T).toEuclideanLin μk + (sysIdCtrlMat u x T).toEuclideanLin (v k)

/-- Definitional formula for `dataDrivenMeanTrajectory`. -/
lemma dataDrivenMeanTrajectory_def [DecidableEq n] [DecidableEq m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    dataDrivenMeanTrajectory u x T μ₀ v =
      Nat.rec μ₀ fun k μk =>
        (sysIdStateMat u x T).toEuclideanLin μk + (sysIdCtrlMat u x T).toEuclideanLin (v k) := rfl

/-- Initial value of `dataDrivenMeanTrajectory` at $k = 0$. -/
@[simp, grind =]
lemma dataDrivenMeanTrajectory_zero [DecidableEq n] [DecidableEq m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    dataDrivenMeanTrajectory u x T μ₀ v 0 = μ₀ := rfl

/-- One-step recursion for `dataDrivenMeanTrajectory` at $k + 1$. -/
@[simp, grind =]
lemma dataDrivenMeanTrajectory_succ [DecidableEq n] [DecidableEq m]
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    dataDrivenMeanTrajectory u x T μ₀ v (k + 1) =
      (sysIdStateMat u x T).toEuclideanLin (dataDrivenMeanTrajectory u x T μ₀ v k) +
        (sysIdCtrlMat u x T).toEuclideanLin (v k) := rfl

/-- Coincidence of `dataDrivenMeanTrajectory` and `meanTrajectory` under controllability and
persistence of excitation. -/
theorem dataDrivenMeanTrajectory_eq_meanTrajectory [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (μ₀ : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    dataDrivenMeanTrajectory u x T μ₀ v = meanTrajectory sys μ₀ v := by
  simp_rw [dataDrivenMeanTrajectory_def, meanTrajectory_def,
    sysIdStateMat_eq_A hCtrl hx hPE, sysIdCtrlMat_eq_B hCtrl hx hPE]

/-- Feasibility predicate for the indirect data-driven mean steering quadratic program:
$\mu_0 = \mu_i$, $\mu_N = \mu_f$, and $\mu_{k+1} = F_\mu \mu_k + F_v v_k$ for all $0 \le k < N$. -/
def IndirectMeanFeasible [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) : Prop :=
  μ 0 = spec.initMean ∧
    μ spec.horizon = spec.termMean ∧
    ∀ k < spec.horizon,
      μ (k + 1) =
        (sysIdStateMat u x T).toEuclideanLin (μ k) + (sysIdCtrlMat u x T).toEuclideanLin (v k)

/-- Definitional unfolding of `IndirectMeanFeasible`. -/
lemma indirectMeanFeasible_def [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IndirectMeanFeasible spec u x T μ v =
      (μ 0 = spec.initMean ∧
        μ spec.horizon = spec.termMean ∧
        ∀ k < spec.horizon,
          μ (k + 1) =
            (sysIdStateMat u x T).toEuclideanLin (μ k) +
              (sysIdCtrlMat u x T).toEuclideanLin (v k)) := rfl

/-- Characterization of `IndirectMeanFeasible`. -/
@[grind =]
lemma indirectMeanFeasible_iff [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IndirectMeanFeasible spec u x T μ v ↔
      μ 0 = spec.initMean ∧
        μ spec.horizon = spec.termMean ∧
        ∀ k < spec.horizon,
          μ (k + 1) =
            (sysIdStateMat u x T).toEuclideanLin (μ k) +
              (sysIdCtrlMat u x T).toEuclideanLin (v k) := Iff.rfl

/-- Any feasible mean trajectory in the indirect program coincides with `dataDrivenMeanTrajectory`
on $0 \le k \le N$. -/
lemma IndirectMeanFeasible.eq_dataDrivenMeanTrajectory [DecidableEq n] [DecidableEq m]
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : IndirectMeanFeasible spec u x T μ v) {k : ℕ} (hk : k ≤ spec.horizon) :
    μ k = dataDrivenMeanTrajectory u x T spec.initMean v k := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    have hklt : k < spec.horizon := Nat.lt_of_succ_le hk
    rw [h.2.2 k hklt, ih hklt.le, dataDrivenMeanTrajectory_succ]

/-- Canonical `dataDrivenMeanTrajectory` form of a feasible indirect mean-steering pair. -/
lemma IndirectMeanFeasible.dataDrivenMeanTrajectory_feasible [DecidableEq n] [DecidableEq m]
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : IndirectMeanFeasible spec u x T μ v) :
    IndirectMeanFeasible spec u x T (dataDrivenMeanTrajectory u x T spec.initMean v) v :=
  ⟨rfl, (h.eq_dataDrivenMeanTrajectory le_rfl).symm.trans h.2.1, fun _ _ => rfl⟩

/-- Feasibility of `dataDrivenMeanTrajectory u x T spec.initMean v` reduces to the terminal
mean constraint. -/
lemma indirectMeanFeasible_dataDrivenMeanTrajectory_iff [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (v : ℕ → EuclideanSpace ℝ m) :
    IndirectMeanFeasible spec u x T (dataDrivenMeanTrajectory u x T spec.initMean v) v ↔
      dataDrivenMeanTrajectory u x T spec.initMean v spec.horizon = spec.termMean :=
  ⟨fun h => h.2.1, fun h => ⟨rfl, h, fun _ _ => rfl⟩⟩

/-- Cost invariance under replacing a feasible indirect mean trajectory with
`dataDrivenMeanTrajectory`. -/
lemma IndirectMeanFeasible.meanCost_eq [DecidableEq n] [DecidableEq m]
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {μ : ℕ → EuclideanSpace ℝ n} {v : ℕ → EuclideanSpace ℝ m}
    (h : IndirectMeanFeasible spec u x T μ v) :
    meanCost spec μ v = meanCost spec (dataDrivenMeanTrajectory u x T spec.initMean v) v :=
  Finset.sum_congr rfl fun _ hk => by
    rw [h.eq_dataDrivenMeanTrajectory (Finset.mem_range.mp hk).le]

/-- Optimality predicate for the indirect data-driven mean steering quadratic program. -/
def IsIndirectMeanOptimal [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) : Prop :=
  IndirectMeanFeasible spec u x T μ v ∧
    ∀ μ' v', IndirectMeanFeasible spec u x T μ' v' →
      meanCost spec μ v ≤ meanCost spec μ' v'

/-- Definitional unfolding of `IsIndirectMeanOptimal`. -/
lemma isIndirectMeanOptimal_def [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsIndirectMeanOptimal spec u x T μ v =
      (IndirectMeanFeasible spec u x T μ v ∧
        ∀ μ' v', IndirectMeanFeasible spec u x T μ' v' →
          meanCost spec μ v ≤ meanCost spec μ' v') := rfl

/-- Characterization of `IsIndirectMeanOptimal`. -/
@[grind =]
lemma isIndirectMeanOptimal_iff [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsIndirectMeanOptimal spec u x T μ v ↔
      IndirectMeanFeasible spec u x T μ v ∧
        ∀ μ' v', IndirectMeanFeasible spec u x T μ' v' →
          meanCost spec μ v ≤ meanCost spec μ' v' := Iff.rfl

/-- Optimal value $J_{\mu,\mathrm{ind}}^*$ of the indirect data-driven mean steering problem. -/
noncomputable def indirectMeanOptVal [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ μ v, IndirectMeanFeasible spec u x T μ v ∧ c = meanCost spec μ v }

/-- Definitional formula for `indirectMeanOptVal`. -/
lemma indirectMeanOptVal_def [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    indirectMeanOptVal spec u x T =
      sInf { c : ℝ | ∃ μ v, IndirectMeanFeasible spec u x T μ v ∧ c = meanCost spec μ v } := rfl

private lemma bddBelow_indirectMeanCost [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    BddBelow { c : ℝ | ∃ μ v, IndirectMeanFeasible spec u x T μ v ∧ c = meanCost spec μ v } :=
  ⟨0, by rintro c ⟨μ, v, _, rfl⟩; exact meanCost_nonneg spec μ v⟩

/-- Characterization of indirect mean-steering optimality via attainment of `indirectMeanOptVal`. -/
theorem isIndirectMeanOptimal_iff_feasible_and_eq_optVal [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsIndirectMeanOptimal spec u x T μ v ↔
      IndirectMeanFeasible spec u x T μ v ∧
        meanCost spec μ v = indirectMeanOptVal spec u x T := by
  have hB := bddBelow_indirectMeanCost spec u x T
  rw [isIndirectMeanOptimal_iff, indirectMeanOptVal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ => ⟨hfeas, le_antisymm ?_ (csInf_le hB ⟨μ, v, hfeas, rfl⟩)⟩,
    fun ⟨hfeas, heq⟩ => ⟨hfeas, fun μ' v' hfeas' => heq ▸ csInf_le hB ⟨μ', v', hfeas', rfl⟩⟩⟩
  exact le_csInf ⟨_, μ, v, hfeas, rfl⟩ fun c ⟨μ', v', hfeas', hc⟩ => hc ▸ hmin μ' v' hfeas'

/-- Zero-horizon evaluation of `indirectMeanOptVal` when initial and terminal means match. -/
@[simp]
lemma indirectMeanOptVal_zero_horizon [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (hN : spec.horizon = 0)
    (hBC : spec.initMean = spec.termMean)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    indirectMeanOptVal spec u x T = 0 := by
  have hfeas : IndirectMeanFeasible spec u x T (fun _ => spec.initMean) 0 :=
    ⟨rfl, hBC, fun k hk => by simp [hN] at hk⟩
  have hcost : meanCost spec (fun _ => spec.initMean) 0 = 0 := meanCost_zero_horizon spec hN _ _
  have hopt : IsIndirectMeanOptimal spec u x T (fun _ => spec.initMean) 0 :=
    ⟨hfeas, fun μ' v' _ => hcost ▸ meanCost_nonneg spec μ' v'⟩
  exact ((isIndirectMeanOptimal_iff_feasible_and_eq_optVal spec u x T _ _).mp hopt).2.symm.trans
    hcost

/-- Convexity of the feasible trajectory–control set for the indirect data-driven mean steering
problem. -/
theorem convex_indirectMeanFeasible [DecidableEq n] [DecidableEq m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Convex ℝ { p : (ℕ → EuclideanSpace ℝ n) × (ℕ → EuclideanSpace ℝ m) |
      IndirectMeanFeasible spec u x T p.1 p.2 } := by
  rintro ⟨μ₁, v₁⟩ h₁ ⟨μ₂, v₂⟩ h₂ a b ha hb hab
  change IndirectMeanFeasible spec u x T μ₁ v₁ at h₁
  change IndirectMeanFeasible spec u x T μ₂ v₂ at h₂
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · change a • μ₁ 0 + b • μ₂ 0 = spec.initMean
    rw [h₁.1, h₂.1, Convex.combo_self hab]
  · change a • μ₁ spec.horizon + b • μ₂ spec.horizon = spec.termMean
    rw [h₁.2.1, h₂.2.1, Convex.combo_self hab]
  · change a • μ₁ (k + 1) + b • μ₂ (k + 1) =
      (sysIdStateMat u x T).toEuclideanLin (a • μ₁ k + b • μ₂ k) +
        (sysIdCtrlMat u x T).toEuclideanLin (a • v₁ k + b • v₂ k)
    rw [h₁.2.2 k hk, h₂.2.2 k hk, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    module

private lemma convexOn_dotProduct_mulVec {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ d => z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
  set B : (d → ℝ) → (d → ℝ) → ℝ := fun w₁ w₂ => w₁ ⬝ᵥ (Q *ᵥ w₂)
  have hnonneg : 0 ≤ B (z₁.ofLp - z₂.ofLp) (z₁.ofLp - z₂.ofLp) := by
    simpa only [B, star_trivial] using hQ.dotProduct_mulVec_nonneg (z₁.ofLp - z₂.ofLp)
  have hid :
      a * B z₁.ofLp z₁.ofLp + b * B z₂.ofLp z₂.ofLp -
        B (a • z₁.ofLp + b • z₂.ofLp) (a • z₁.ofLp + b • z₂.ofLp) =
      a * b * B (z₁.ofLp - z₂.ofLp) (z₁.ofLp - z₂.ofLp) := by
    simp only [B, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have ha' : a = a * (a + b) := by rw [hab, mul_one]
    have hb' : b = b * (a + b) := by rw [hab, mul_one]
    nth_rw 1 [ha']
    nth_rw 2 [hb']
    ring
  have hmul : 0 ≤ a * b * B (z₁.ofLp - z₂.ofLp) (z₁.ofLp - z₂.ofLp) :=
    mul_nonneg (mul_nonneg ha hb) hnonneg
  rw [← hid, sub_nonneg] at hmul
  change B (a • z₁ + b • z₂).ofLp (a • z₁ + b • z₂).ofLp ≤
    a • B z₁.ofLp z₁.ofLp + b • B z₂.ofLp z₂.ofLp
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  exact hmul

/-- Global convexity of the quadratic mean-steering objective $J_\mu(\mu, v)$ over all state and
control trajectories. -/
theorem convexOn_meanCost
    (spec : CovarianceSteeringSpec n m) :
    ConvexOn ℝ Set.univ
      (fun p : (ℕ → EuclideanSpace ℝ n) × (ℕ → EuclideanSpace ℝ m) =>
        meanCost spec p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
  simp only [meanCost_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hQ := (convexOn_dotProduct_mulVec (spec.stateWeight_posSemidef k)).2
    (Set.mem_univ (p₁.1 k)) (Set.mem_univ (p₂.1 k)) ha hb hab
  have hR := (convexOn_dotProduct_mulVec (spec.ctrlWeight_posSemidef k)).2
    (Set.mem_univ (p₁.2 k)) (Set.mem_univ (p₂.2 k)) ha hb hab
  simp only [smul_eq_mul] at hQ hR
  linarith

/-- Equivalence between indirect data-driven mean-steering feasibility and model-based mean
subproblem feasibility under controllability and persistence of excitation. -/
theorem indirectMeanFeasible_iff_problem2aFeasible [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IndirectMeanFeasible spec u x T μ v ↔ Problem2aFeasible sys spec μ v := by
  rw [indirectMeanFeasible_iff, problem2aFeasible_iff,
    sysIdStateMat_eq_A hCtrl hx hPE, sysIdCtrlMat_eq_B hCtrl hx hPE]

/-- Equivalence between indirect data-driven mean-steering optimality and model-based mean
subproblem optimality under controllability and persistence of excitation. -/
theorem isIndirectMeanOptimal_iff_isProblem2aOptimal [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (spec : CovarianceSteeringSpec n m)
    (μ : ℕ → EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ m) :
    IsIndirectMeanOptimal spec u x T μ v ↔ IsProblem2aOptimal sys spec μ v := by
  rw [isIndirectMeanOptimal_iff, isProblem2aOptimal_iff,
    indirectMeanFeasible_iff_problem2aFeasible hCtrl hx hPE]
  refine and_congr_right fun _ => forall₂_congr fun μ' v' => ?_
  rw [indirectMeanFeasible_iff_problem2aFeasible hCtrl hx hPE]

/-- Equality of optimal values between the indirect data-driven mean steering program and the
model-based mean subproblem under controllability and persistence of excitation. -/
theorem indirectMeanOptVal_eq_problem2aOptVal [DecidableEq n] [DecidableEq m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (spec : CovarianceSteeringSpec n m) :
    indirectMeanOptVal spec u x T = problem2aOptVal sys spec := by
  rw [indirectMeanOptVal_def, problem2aOptVal_def]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, indirectMeanFeasible_iff_problem2aFeasible hCtrl hx hPE]

end IndirectMeanSteeringQP

/-! ### Section 5: Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Non-vacuity witness on the controllable double-integrator benchmark ($n = 2, m = 1, T = 5$,
steering horizon $N = 2$): controllability, persistence of excitation, exact system
identification, indirect mean-steering feasibility, and indirect mean-steering optimality are
jointly inhabited on a non-degenerate system. -/
theorem exists_indirectMeanOptimal_doubleIntegrator :
    ∃ (sys : LtiSystem (Fin 2) (Fin 1)) (spec : CovarianceSteeringSpec (Fin 2) (Fin 1))
      (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ)
      (μ : ℕ → EuclideanSpace ℝ (Fin 2)) (v : ℕ → EuclideanSpace ℝ (Fin 1)),
      Matrix.IsControllable sys.A sys.B ∧
        (∀ k < 5, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k) ∧
        Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) ∧
        sysIdMatrix u x 5 = Matrix.fromCols sys.B sys.A ∧
        IndirectMeanFeasible spec u x 5 μ v ∧
        IsIndirectMeanOptimal spec u x 5 μ v ∧
        IsProblem2aOptimal sys spec μ v := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 then 1 else if j = 0 then 0 else 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
  let sys : LtiSystem (Fin 2) (Fin 1) := ⟨A, B⟩
  let u : ℕ → Fin 1 → ℝ := fun k _ => if k = 2 then 1 else 0
  let x : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory A B 0 u
  have hW := Dynamics.willems_doubleIntegrator_witness (K := ℝ)
  dsimp only at hW
  have hCtrl : Matrix.IsControllable sys.A sys.B := by
    convert hW.1 using 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  have hx : ∀ k < 5, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k := fun k _ =>
    Matrix.controlTrajectory_succ A B 0 u k
  let μf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let spec : CovarianceSteeringSpec (Fin 2) (Fin 1) :=
    { horizon := 2, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
      termMean := μf, termCov := 1, termCov_posDef := Matrix.PosDef.one,
      stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
      ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
  let v : ℕ → EuclideanSpace ℝ (Fin 1) := fun k =>
    WithLp.toLp 2 ![if k = 0 then (1 : ℝ) else -1]
  let μ := meanTrajectory sys spec.initMean v
  have hdyn_eq : ∀ (μk : EuclideanSpace ℝ (Fin 2)) (vk : EuclideanSpace ℝ (Fin 1)),
      (sys.A.toEuclideanLin μk + sys.B.toEuclideanLin vk) 0 = μk 0 + μk 1 ∧
      (sys.A.toEuclideanLin μk + sys.B.toEuclideanLin vk) 1 = μk 1 + vk 0 := by
    intro μk vk
    refine ⟨?_, ?_⟩ <;> simp [sys, A, B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have huniq : ∀ μ' v', Problem2aFeasible sys spec μ' v' →
      μ' 0 = μ 0 ∧ μ' 1 = μ 1 ∧ v' 0 = v 0 ∧ v' 1 = v 1 := by
    intro μ' v' h'
    have h0' : μ' 0 = 0 := h'.1
    have hs0 := h'.2.2 0 (by simp [spec])
    have hs1 := h'.2.2 1 (by simp [spec])
    have hterm : μ' 2 = μf := h'.2.1
    have hstep0 := hdyn_eq (μ' 0) (v' 0)
    have hstep1 := hdyn_eq (μ' 1) (v' 1)
    have hv0_val : v' 0 0 = 1 := by
      have h20 : μ' 2 0 = 1 := by simp [hterm, μf]
      have h10 : μ' 1 0 = 0 := by
        rw [hs0, hstep0.1, h0']
        simp
      have h11 : μ' 1 1 = v' 0 0 := by
        rw [hs0, hstep0.2, h0']
        simp
      rw [hs1, hstep1.1, h10, h11, zero_add] at h20
      exact h20
    have hv0 : v' 0 = v 0 := by
      ext i
      fin_cases i
      simpa [v] using hv0_val
    have hμ1_0 : μ' 1 0 = μ 1 0 := by
      rw [hs0, hstep0.1, h0']
      simp [μ, spec, sys, A, B, v, Matrix.toLpLin_apply]
    have hμ1_1 : μ' 1 1 = μ 1 1 := by
      rw [hs0, hstep0.2, h0', hv0_val]
      simp [μ, spec, sys, A, B, v, Matrix.toLpLin_apply]
    have hμ1 : μ' 1 = μ 1 := by
      ext i
      fin_cases i
      · exact hμ1_0
      · exact hμ1_1
    have hv1_val : v' 1 0 = -1 := by
      have h21 : μ' 2 1 = 0 := by simp [hterm, μf]
      have h11 : μ' 1 1 = 1 := by
        rw [hμ1]
        simp [μ, spec, sys, A, B, v, Matrix.toLpLin_apply]
      rw [hs1, hstep1.2, h11] at h21
      linarith
    have hv1 : v' 1 = v 1 := by
      ext i
      fin_cases i
      simpa [v] using hv1_val
    refine ⟨?_, hμ1, hv0, hv1⟩
    simpa [μ] using h0'
  have h2aFeas : Problem2aFeasible sys spec μ v := by
    refine ⟨rfl, ?_, fun _ _ => rfl⟩
    ext i
    fin_cases i
    · simp [μ, spec, sys, A, B, v, μf, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp [μ, spec, sys, A, B, v, μf, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h2aOpt : IsProblem2aOptimal sys spec μ v := by
    refine ⟨h2aFeas, fun μ' v' h' => ?_⟩
    obtain ⟨h0, h1, hv0, hv1⟩ := huniq μ' v' h'
    rw [meanCost_def, meanCost_def, show spec.horizon = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hv0, hv1]
  have hindFeas := (indirectMeanFeasible_iff_problem2aFeasible hCtrl hx hW.2.1 spec μ v).mpr h2aFeas
  have hindOpt :=
    (isIndirectMeanOptimal_iff_isProblem2aOptimal hCtrl hx hW.2.1 spec μ v).mpr h2aOpt
  exact ⟨sys, spec, u, x, μ, v, hCtrl, hx, hW.2.1,
    sysIdMatrix_eq_fromCols_system hCtrl hx hW.2.1, hindFeas, hindOpt, h2aOpt⟩

end BenchmarkWitness

end Papers.arxiv_2303_17675
