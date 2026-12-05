module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duván Cardona, André Pedroso Kowacs,
   "Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles",
   arXiv:2310.17288, https://arxiv.org/abs/2310.17288. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import PaperLib.RepresentationTheory.Continuous.SymbolCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Foundational Definitions, Smallest Singular Value, and Lemma 3.1

This module formalizes the foundational definitions of Section 2 and
Section 3, together with Lemma 3.1, from
Duván Cardona and André Pedroso Kowacs, *Global hypoellipticity of $G$-invariant operators on
homogeneous vector bundles* (`arXiv:2310.17288v1`):

1. **Rectangular Hilbert–Schmidt norm and column decomposition**:
   `rectHilbertSchmidtNormSq`, `rectHilbertSchmidtNorm`, their identity with
   `TauCeti.matrixHilbertSchmidtNormSq` on square matrices and $\mathrm{Re}\,\mathrm{Tr}(A^* A)$,
   and their Euclidean column expansion via `colVec` and `singleColMatrix`.
2. **Smallest singular value $\lambda_{\min}[A]$ and Lemma 3.1**:
   `smallestSingularValue`, existence of a unit eigenvector of $A^* A$ with eigenvalue
   $\lambda_{\min}[A]^2$ (`exists_unit_eigenvector_smallestSingularValue`), variational lower and
   upper bounds (`le_smallestSingularValue_iff`), diagonal and single-column formulas, and Lemma
   3.1 (`smallestSingularValue_mul_rectHilbertSchmidtNorm_le`,
   `smallestSingularValue_mul_matrixHilbertSchmidtNorm_le`):
   $$\|A B\|_{HS} \ge \lambda_{\min}[A] \|B\|_{HS}.$$
3. **Group Fourier transform, quantisation, and Sobolev spaces on compact Lie groups**:
   `repMatrix`, `groupFourierMatrix`, `quantisationG`, `fourierMultiplierG`, Sobolev scale
   $H^s(G)$ (`InSobolevG`, `sobolevNormSqG`, `sobolevNormG`), distributions
   $\mathcal{D}'(G) = \bigcup_{s \in \mathbb{R}} H^s(G)$ (`IsDistributionG`), smooth functions
   $C^\infty(G) = \bigcap_{s \in \mathbb{R}} H^s(G)$ (`IsSmoothG`), Weyl eigenvalue counting
   convergence (`HasWeylCountingBound`), and global hypoellipticity (`IsGloballyHypoellipticG`).
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped BigOperators ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2310_17288

/-! ### 1. Rectangular Hilbert–Schmidt Norm and Euclidean Column Vectors -/

section HilbertSchmidt

/-- Squared Hilbert–Schmidt norm `‖A‖_{HS}^2 = ∑ i, ∑ j, ‖A i j‖ ^ 2` of a rectangular complex
matrix `A ∈ ℂ^{m × n}` (`main.tex:453`). -/
def rectHilbertSchmidtNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Hilbert–Schmidt norm `‖A‖_{HS} = √(∑ i, ∑ j, ‖A i j‖ ^ 2)` of a rectangular complex matrix
`A ∈ ℂ^{m × n}` (`main.tex:453`). -/
def rectHilbertSchmidtNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (rectHilbertSchmidtNormSq A)

/-- Definitional expansion of `rectHilbertSchmidtNormSq`. -/
theorem rectHilbertSchmidtNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    rectHilbertSchmidtNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rfl

/-- Definitional expansion of `rectHilbertSchmidtNorm`. -/
theorem rectHilbertSchmidtNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    rectHilbertSchmidtNorm A = Real.sqrt (rectHilbertSchmidtNormSq A) := by
  rfl

/-- Nonnegativity of `rectHilbertSchmidtNormSq`. -/
theorem rectHilbertSchmidtNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ rectHilbertSchmidtNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `rectHilbertSchmidtNorm`. -/
theorem rectHilbertSchmidtNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ rectHilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

/-- Squaring `rectHilbertSchmidtNorm A` recovers `rectHilbertSchmidtNormSq A`. -/
@[simp, grind =]
theorem sq_rectHilbertSchmidtNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    rectHilbertSchmidtNorm A ^ 2 = rectHilbertSchmidtNormSq A :=
  Real.sq_sqrt (rectHilbertSchmidtNormSq_nonneg A)

/-- The squared Hilbert–Schmidt norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    rectHilbertSchmidtNormSq (0 : Matrix m n ℂ) = 0 := by
  simp [rectHilbertSchmidtNormSq]

/-- The Hilbert–Schmidt norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    rectHilbertSchmidtNorm (0 : Matrix m n ℂ) = 0 := by
  simp [rectHilbertSchmidtNorm]

/-- On square matrices, `rectHilbertSchmidtNormSq` coincides with
`TauCeti.matrixHilbertSchmidtNormSq`. -/
theorem rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    rectHilbertSchmidtNormSq A = TauCeti.matrixHilbertSchmidtNormSq A := by
  rw [rectHilbertSchmidtNormSq_def, TauCeti.matrixHilbertSchmidtNormSq_def]

/-- On square matrices, `rectHilbertSchmidtNorm` coincides with
`TauCeti.matrixHilbertSchmidtNorm`. -/
theorem rectHilbertSchmidtNorm_eq_matrixHilbertSchmidtNorm {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    rectHilbertSchmidtNorm A = TauCeti.matrixHilbertSchmidtNorm A := by
  rw [rectHilbertSchmidtNorm_def, TauCeti.matrixHilbertSchmidtNorm_def,
    rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq]

/-- Trace identity `‖A‖_{HS}^2 = Re Tr(A^* A)` (`main.tex:453`). -/
theorem rectHilbertSchmidtNormSq_eq_re_trace_conjTranspose_mul {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    rectHilbertSchmidtNormSq A = Complex.re (Aᴴ * A).trace := by
  rw [rectHilbertSchmidtNormSq_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

/-- The `j`-th column of a matrix `B : Matrix n p ℂ` as a vector in `EuclideanSpace ℂ n`. -/
def colVec {n p : Type*} (B : Matrix n p ℂ) (j : p) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i : n ↦ B i j

/-- Coordinate evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {n p : Type*} (B : Matrix n p ℂ) (j : p) (i : n) :
    colVec B j i = B i j := by
  rfl

/-- The squared Euclidean norm of `colVec B j` is `∑ i, ‖B i j‖ ^ 2`. -/
theorem norm_colVec_sq {n p : Type*} [Fintype n] (B : Matrix n p ℂ) (j : p) :
    ‖colVec B j‖ ^ 2 = ∑ i : n, ‖B i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- The squared Hilbert–Schmidt norm equals the sum of squared Euclidean norms of the columns. -/
theorem rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq {n p : Type*} [Fintype n] [Fintype p]
    (B : Matrix n p ℂ) :
    rectHilbertSchmidtNormSq B = ∑ j : p, ‖colVec B j‖ ^ 2 := by
  simp_rw [norm_colVec_sq, rectHilbertSchmidtNormSq_def]
  exact Finset.sum_comm

/-- Left matrix multiplication acts on each column via `Matrix.toEuclideanLin`. -/
theorem colVec_mul {m n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (j : p) :
    colVec (A * B) j = A.toEuclideanLin (colVec B j) := by
  ext i
  simp [colVec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Matrix in `ℂ^{n × p}` whose `j₀`-th column is `v` and all other columns are `0`
(`main.tex:635, 699, 743, 829`). -/
def singleColMatrix {n p : Type*} [DecidableEq p] (j₀ : p) (v : EuclideanSpace ℂ n) :
    Matrix n p ℂ :=
  fun i j ↦ if j = j₀ then v i else 0

/-- Entrywise evaluation of `singleColMatrix`. -/
@[simp, grind =]
theorem singleColMatrix_apply {n p : Type*} [DecidableEq p]
    (j₀ : p) (v : EuclideanSpace ℂ n) (i : n) (j : p) :
    singleColMatrix j₀ v i j = if j = j₀ then v i else 0 := by
  rfl

/-- Column extraction of `singleColMatrix`. -/
theorem colVec_singleColMatrix {n p : Type*} [DecidableEq p]
    (j₀ : p) (v : EuclideanSpace ℂ n) (j : p) :
    colVec (singleColMatrix j₀ v) j = if j = j₀ then v else 0 := by
  ext i
  by_cases hj : j = j₀ <;> simp [colVec, singleColMatrix, hj]

/-- The squared Hilbert–Schmidt norm of `singleColMatrix j₀ v` equals `‖v‖ ^ 2`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNormSq_singleColMatrix {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (j₀ : p) (v : EuclideanSpace ℂ n) :
    rectHilbertSchmidtNormSq (singleColMatrix j₀ v) = ‖v‖ ^ 2 := by
  rw [rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq]
  simp_rw [colVec_singleColMatrix]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hj₀
    exact False.elim (hj₀ (Finset.mem_univ j₀))

/-- The Hilbert–Schmidt norm of `singleColMatrix j₀ v` equals `‖v‖`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNorm_singleColMatrix {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (j₀ : p) (v : EuclideanSpace ℂ n) :
    rectHilbertSchmidtNorm (singleColMatrix j₀ v) = ‖v‖ := by
  rw [rectHilbertSchmidtNorm_def, rectHilbertSchmidtNormSq_singleColMatrix,
    Real.sqrt_sq (norm_nonneg v)]

/-- Multiplying `A` on the right by `singleColMatrix j₀ v` applies `A.toEuclideanLin` to `v` in
column `j₀`. -/
theorem mul_singleColMatrix {m n p : Type*} [Fintype n] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℂ) (j₀ : p) (v : EuclideanSpace ℂ n) :
    A * singleColMatrix j₀ v = singleColMatrix j₀ (A.toEuclideanLin v) := by
  ext i j
  by_cases hj : j = j₀
  · subst hj
    simp [singleColMatrix, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · simp [singleColMatrix, Matrix.mul_apply, hj]

/-- The squared Hilbert–Schmidt norm of `A * singleColMatrix j₀ v` equals
`‖A.toEuclideanLin v‖ ^ 2`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNormSq_mul_singleColMatrix {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℂ) (j₀ : p) (v : EuclideanSpace ℂ n) :
    rectHilbertSchmidtNormSq (A * singleColMatrix j₀ v) = ‖A.toEuclideanLin v‖ ^ 2 := by
  rw [mul_singleColMatrix, rectHilbertSchmidtNormSq_singleColMatrix]

/-- The Hilbert–Schmidt norm of `A * singleColMatrix j₀ v` equals `‖A.toEuclideanLin v‖`. -/
@[simp, grind =]
theorem rectHilbertSchmidtNorm_mul_singleColMatrix {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℂ) (j₀ : p) (v : EuclideanSpace ℂ n) :
    rectHilbertSchmidtNorm (A * singleColMatrix j₀ v) = ‖A.toEuclideanLin v‖ := by
  rw [mul_singleColMatrix, rectHilbertSchmidtNorm_singleColMatrix]

end HilbertSchmidt

/-! ### 2. Smallest Singular Value $\lambda_{\min}[A]$ and Lemma 3.1 -/

section SmallestSingularValue

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

private lemma toEuclideanLin_singularValues_congr {d₁ d₂ : DecidableEq n} (A : Matrix m n ℂ) :
    (let _ := d₁; A.toEuclideanLin.singularValues) =
      (let _ := d₂; A.toEuclideanLin.singularValues) := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The smallest singular value $\lambda_{\min}[A] \ge 0$ of a rectangular complex matrix
`A : Matrix m n ℂ` (`main.tex:454, 591`), equal to the `(Fintype.card n - 1)`-th singular value of
`A.toEuclideanLin : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m` when `n` is nonempty (and `0`
when `n` is empty). -/
def smallestSingularValue (A : Matrix m n ℂ) : ℝ :=
  let _ := Classical.decEq n
  if Fintype.card n = 0 then 0
  else A.toEuclideanLin.singularValues (Fintype.card n - 1)

/-- Definitional expansion of `smallestSingularValue` under `[DecidableEq n]`. -/
theorem smallestSingularValue_def [DecidableEq n] (A : Matrix m n ℂ) :
    smallestSingularValue A =
      if Fintype.card n = 0 then 0
      else A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  unfold smallestSingularValue
  split_ifs with h
  · rfl
  · exact congrFun (congrArg DFunLike.coe (toEuclideanLin_singularValues_congr A))
      (Fintype.card n - 1)

/-- When `n` is nonempty, `smallestSingularValue A` is the `(Fintype.card n - 1)`-th singular
value of `A.toEuclideanLin`. -/
theorem smallestSingularValue_of_nonempty [DecidableEq n] [Nonempty n] (A : Matrix m n ℂ) :
    smallestSingularValue A = A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [smallestSingularValue_def, ite_eq_right_iff.mpr fun h ↦ (Fintype.card_ne_zero h).elim]

/-- When `n` is empty, `smallestSingularValue A = 0`. -/
@[simp, grind =]
theorem smallestSingularValue_of_isEmpty [IsEmpty n] (A : Matrix m n ℂ) :
    smallestSingularValue A = 0 := by
  classical
  rw [smallestSingularValue_def, ite_eq_left_iff.mpr fun h ↦ (h Fintype.card_eq_zero).elim]

/-- Nonnegativity of `smallestSingularValue A` (`\lambda_{\min}[A] \ge 0`, `main.tex:454`). -/
theorem smallestSingularValue_nonneg (A : Matrix m n ℂ) : 0 ≤ smallestSingularValue A := by
  classical
  rw [smallestSingularValue_def]
  split_ifs
  · exact le_refl 0
  · exact A.toEuclideanLin.singularValues_nonneg _

/-- The smallest singular value of the zero matrix is `0`. -/
@[simp, grind =]
theorem smallestSingularValue_zero : smallestSingularValue (0 : Matrix m n ℂ) = 0 := by
  classical
  rw [smallestSingularValue_def]
  split_ifs <;> simp

/-- For every vector `v : EuclideanSpace ℂ n`,
`smallestSingularValue A * ‖v‖ ≤ ‖A.toEuclideanLin v‖`. -/
theorem smallestSingularValue_mul_norm_le [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    smallestSingularValue A * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  by_cases hn : Nonempty n
  · rw [smallestSingularValue_of_nonempty]
    refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    apply hi
    have hi_lt : (i : ℕ) < Fintype.card n := i.isLt.trans_eq finrank_euclideanSpace
    change (i : ℕ) ≤ Fintype.card n - 1
    omega
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

/-- Squared vector norm lower bound:
`smallestSingularValue A ^ 2 * ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2`. -/
theorem sq_smallestSingularValue_mul_norm_sq_le [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    smallestSingularValue A ^ 2 * ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (smallestSingularValue_nonneg A) (norm_nonneg v))
    (smallestSingularValue_mul_norm_le A v) 2

/-- Existence of a unit right singular vector attaining `smallestSingularValue A`
(`main.tex:625-628, 733-736, 823-826`). -/
theorem exists_unit_eigenvector_smallestSingularValue [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℂ) :
    ∃ v : EuclideanSpace ℂ n,
      ‖v‖ = 1 ∧
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) v =
        ((smallestSingularValue A ^ 2 : ℝ) : ℂ) • v ∧
      ‖A.toEuclideanLin v‖ = smallestSingularValue A := by
  have hcard : 0 < Fintype.card n := Fintype.card_pos
  have hlt : Fintype.card n - 1 < Module.finrank ℂ (EuclideanSpace ℂ n) := by
    rw [finrank_euclideanSpace]
    omega
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) := ⟨Fintype.card n - 1, hlt⟩
  refine ⟨A.toEuclideanLin.rightSingularBasis idx,
    A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, ?_, ?_⟩
  · simpa [idx, smallestSingularValue_of_nonempty] using
      A.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx
  · simp [idx, smallestSingularValue_of_nonempty]

/-- Upper bound on `smallestSingularValue A` from a test vector `v` with `‖v‖ = 1`. -/
theorem smallestSingularValue_le_of_unit [DecidableEq n]
    (A : Matrix m n ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    smallestSingularValue A ≤ ‖A.toEuclideanLin v‖ := by
  simpa [hv] using smallestSingularValue_mul_norm_le A v

/-- Variational characterization of `c ≤ smallestSingularValue A` when `n` is nonempty. -/
theorem le_smallestSingularValue_iff [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℂ) (c : ℝ) :
    c ≤ smallestSingularValue A ↔
      ∀ v : EuclideanSpace ℂ n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  constructor
  · intro hc v
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg v)).trans
      (smallestSingularValue_mul_norm_le A v)
  · intro h
    obtain ⟨v, hv1, -, hvA⟩ := exists_unit_eigenvector_smallestSingularValue A
    have hv := h v
    rwa [hv1, mul_one, hvA] at hv

/-- **Lemma 3.1** (`\label{lemmasingvalue}`, `main.tex:591-607`, squared form): for compatible
complex matrices `A ∈ ℂ^{m × n}` and `B ∈ ℂ^{n × p}`,
`smallestSingularValue A ^ 2 * rectHilbertSchmidtNormSq B ≤ rectHilbertSchmidtNormSq (A * B)`. -/
theorem sq_smallestSingularValue_mul_rectHilbertSchmidtNormSq_le
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    smallestSingularValue A ^ 2 * rectHilbertSchmidtNormSq B ≤
      rectHilbertSchmidtNormSq (A * B) := by
  classical
  rw [rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq B,
    rectHilbertSchmidtNormSq_eq_sum_norm_colVec_sq (A * B), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [colVec_mul]
  exact sq_smallestSingularValue_mul_norm_sq_le A (colVec B j)

/-- **Lemma 3.1** (`\label{lemmasingvalue}`, `main.tex:591-607`): for compatible complex matrices
`A ∈ ℂ^{m × n}` and `B ∈ ℂ^{n × p}`,
`smallestSingularValue A * rectHilbertSchmidtNorm B ≤ rectHilbertSchmidtNorm (A * B)`. -/
theorem smallestSingularValue_mul_rectHilbertSchmidtNorm_le
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    smallestSingularValue A * rectHilbertSchmidtNorm B ≤
      rectHilbertSchmidtNorm (A * B) := by
  rw [rectHilbertSchmidtNorm_def, rectHilbertSchmidtNorm_def,
    ← Real.sqrt_sq (smallestSingularValue_nonneg A), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_smallestSingularValue_mul_rectHilbertSchmidtNormSq_le A B)

/-- **Lemma 3.1** (`\label{lemmasingvalue}`, square-matrix `TauCeti.matrixHilbertSchmidtNormSq`
specialization). -/
theorem sq_smallestSingularValue_mul_matrixHilbertSchmidtNormSq_le (A B : Matrix n n ℂ) :
    smallestSingularValue A ^ 2 * TauCeti.matrixHilbertSchmidtNormSq B ≤
      TauCeti.matrixHilbertSchmidtNormSq (A * B) := by
  rw [← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
    ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq]
  exact sq_smallestSingularValue_mul_rectHilbertSchmidtNormSq_le A B

/-- **Lemma 3.1** (`\label{lemmasingvalue}`, square-matrix `TauCeti.matrixHilbertSchmidtNorm`
specialization). -/
theorem smallestSingularValue_mul_matrixHilbertSchmidtNorm_le (A B : Matrix n n ℂ) :
    smallestSingularValue A * TauCeti.matrixHilbertSchmidtNorm B ≤
      TauCeti.matrixHilbertSchmidtNorm (A * B) := by
  rw [← rectHilbertSchmidtNorm_eq_matrixHilbertSchmidtNorm,
    ← rectHilbertSchmidtNorm_eq_matrixHilbertSchmidtNorm]
  exact smallestSingularValue_mul_rectHilbertSchmidtNorm_le A B

private lemma toEuclideanLin_diagonal_apply [DecidableEq n]
    (d : n → ℂ) (v : EuclideanSpace ℂ n) (j : n) :
    (Matrix.diagonal d).toEuclideanLin v j = d j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma norm_toEuclideanLin_diagonal_sq [DecidableEq n]
    (d : n → ℂ) (v : EuclideanSpace ℂ n) :
    ‖(Matrix.diagonal d).toEuclideanLin v‖ ^ 2 = ∑ j : n, ‖d j‖ ^ 2 * ‖v j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_diagonal_apply, norm_mul, mul_pow]

/-- For a diagonal matrix `Matrix.diagonal d` on a nonempty index type `n` and `0 ≤ c`,
`c ≤ smallestSingularValue (Matrix.diagonal d)` if and only if `∀ j : n, c ≤ ‖d j‖`
(used in Example 3.1, `main.tex:773-779`). -/
theorem le_smallestSingularValue_diagonal_iff [DecidableEq n] [Nonempty n]
    (d : n → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    c ≤ smallestSingularValue (Matrix.diagonal d) ↔ ∀ j : n, c ≤ ‖d j‖ := by
  rw [le_smallestSingularValue_iff]
  constructor
  · intro h j
    let e_j : EuclideanSpace ℂ n := EuclideanSpace.single j 1
    have he1 : ‖e_j‖ = 1 := by simp [e_j]
    have h1 := h e_j
    rw [he1, mul_one] at h1
    have hsq : ‖(Matrix.diagonal d).toEuclideanLin e_j‖ ^ 2 = ‖d j‖ ^ 2 := by
      rw [norm_toEuclideanLin_diagonal_sq]
      rw [Finset.sum_eq_single j]
      · simp [e_j]
      · intro i _ hij
        simp [e_j, hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hnorm : ‖(Matrix.diagonal d).toEuclideanLin e_j‖ = ‖d j‖ := by
      rw [← Real.sqrt_sq (norm_nonneg ((Matrix.diagonal d).toEuclideanLin e_j)), hsq,
        Real.sqrt_sq (norm_nonneg (d j))]
    rwa [hnorm] at h1
  · intro hd v
    have hsq : (c * ‖v‖) ^ 2 ≤ ‖(Matrix.diagonal d).toEuclideanLin v‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum, norm_toEuclideanLin_diagonal_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hd j) 2) (sq_nonneg _)
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith)

/-- If a diagonal entry `d j` vanishes, then `smallestSingularValue (Matrix.diagonal d) = 0`
(used in Example 3.2, `main.tex:789-792`). -/
theorem smallestSingularValue_diagonal_eq_zero_of_eq_zero [DecidableEq n]
    (d : n → ℂ) (j : n) (hj : d j = 0) :
    smallestSingularValue (Matrix.diagonal d) = 0 := by
  have : Nonempty n := ⟨j⟩
  apply le_antisymm
  · let e_j : EuclideanSpace ℂ n := EuclideanSpace.single j 1
    have he1 : ‖e_j‖ = 1 := by simp [e_j]
    have hle := smallestSingularValue_le_of_unit (Matrix.diagonal d) he1
    have hzero : (Matrix.diagonal d).toEuclideanLin e_j = 0 := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [toEuclideanLin_diagonal_apply, e_j, hj]
      · simp [toEuclideanLin_diagonal_apply, e_j, hij]
    simpa [hzero] using hle
  · exact smallestSingularValue_nonneg _

/-- For a single-column matrix `A : Matrix m (Fin 1) ℂ`, its smallest singular value equals the
Euclidean norm of its column `√(∑ i : m, ‖A i 0‖ ^ 2)` (used in Example 3.5, `main.tex:908`). -/
theorem smallestSingularValue_singleCol_eq_sqrt_sum (A : Matrix m (Fin 1) ℂ) :
    smallestSingularValue A = Real.sqrt (∑ i : m, ‖A i 0‖ ^ 2) := by
  let e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_e0 : ‖A.toEuclideanLin e0‖ = Real.sqrt (∑ i : m, ‖A i 0‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (A.toEuclideanLin e0)), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, e0]
  apply le_antisymm
  · rw [← hnorm_e0]
    exact smallestSingularValue_le_of_unit A he0
  · rw [le_smallestSingularValue_iff]
    intro v
    have hv_eq : v = v.ofLp 0 • e0 := by
      ext j
      fin_cases j
      simp [e0]
    have hv_norm : ‖v‖ = ‖v.ofLp 0‖ := by
      calc ‖v‖ = ‖v.ofLp 0 • e0‖ := congrArg norm hv_eq
        _ = ‖v.ofLp 0‖ := by rw [norm_smul, he0, mul_one]
    have hAv_norm : ‖A.toEuclideanLin v‖ = ‖v.ofLp 0‖ * Real.sqrt (∑ i : m, ‖A i 0‖ ^ 2) := by
      calc ‖A.toEuclideanLin v‖ = ‖A.toEuclideanLin (v.ofLp 0 • e0)‖ := by rw [← hv_eq]
        _ = ‖v.ofLp 0‖ * Real.sqrt (∑ i : m, ‖A i 0‖ ^ 2) := by
          rw [map_smul, norm_smul, hnorm_e0]
    rw [hv_norm, hAv_norm, mul_comm]

end SmallestSingularValue

/-! ### 3. Group Fourier Transform, Quantisation, and Sobolev Scale on Compact Groups -/

section GroupSobolevAndHypoellipticity

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Matrix representation of `m.rep x` in the canonical orthonormal basis `m.basis` of an
irreducible unitary representation model `m : TauCeti.IrrepModel ℂ G` (`main.tex:319`). -/
def repMatrix (m : TauCeti.IrrepModel ℂ G) (x : G) : Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.rep x).toLinearMap

/-- Definitional expansion of `repMatrix`. -/
theorem repMatrix_def (m : TauCeti.IrrepModel ℂ G) (x : G) :
    repMatrix m x =
      LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.rep x).toLinearMap := by
  rfl

/-- Matrix-valued group Fourier coefficient $\widehat{f}(\xi) = \int_G f(x) \xi(x)^* \, dx$ of
`f : G → ℂ` at `m : TauCeti.IrrepModel ℂ G` in the basis `m.basis` (`main.tex:321`). -/
def groupFourierMatrix [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : TauCeti.IrrepModel ℂ G) (f : G → ℂ) :
    Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.fourierOp f).toLinearMap

/-- Definitional expansion of `groupFourierMatrix`. -/
theorem groupFourierMatrix_def [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (m : TauCeti.IrrepModel ℂ G) (f : G → ℂ) :
    groupFourierMatrix m f =
      LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.fourierOp f).toLinearMap := by
  rfl

/-- Global matrix-valued quantisation formula on a compact group `G` over a finite set of
frequencies `S : Finset ι` (`main.tex:303, 344`):
$$A f(x) = \sum_{[\xi] \in S} d_\xi \mathrm{Tr}\big(\xi(x) \sigma_A(x, \xi) \widehat{f}(\xi)\big).$$
-/
def quantisationG (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (σ : G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) : ℂ :=
  ∑ ξ ∈ S, ((models ξ).dim : ℂ) * (repMatrix (models ξ) x * σ x ξ * u ξ).trace

/-- Definitional expansion of `quantisationG`. -/
theorem quantisationG_def (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (σ : G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) :
    quantisationG models S σ u x =
      ∑ ξ ∈ S, ((models ξ).dim : ℂ) * (repMatrix (models ξ) x * σ x ξ * u ξ).trace := by
  rfl

/-- Fourier inversion synthesis `∑_{\xi ∈ S} d_\xi Tr(\xi(x) u(\xi))` as the identity-symbol case
of `quantisationG` (`main.tex:325`). -/
def fourierInversionG (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) : ℂ :=
  quantisationG models S (fun _ _ ↦ 1) u x

/-- For a left-invariant symbol `σ(x, ξ) = σ₀(ξ)` independent of `x ∈ G`, `quantisationG` equals
`fourierInversionG` applied to the multiplied Fourier coefficients `σ₀(ξ) u(ξ)`
(`main.tex:344-346`). -/
theorem quantisationG_leftInvariant (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (σ₀ : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) :
    quantisationG models S (fun _ ξ ↦ σ₀ ξ) u x =
      fourierInversionG models S (fun ξ ↦ σ₀ ξ * u ξ) x := by
  simp only [fourierInversionG, quantisationG, Matrix.mul_one, Matrix.mul_assoc]

/-- Action of a left-invariant Fourier multiplier with matrix symbol `σ_D` on Fourier coefficient
families: `(fourierMultiplierG σ_D u) ξ = σ_D ξ * u ξ` (`main.tex:346, 611`). -/
def fourierMultiplierG {models : ι → TauCeti.IrrepModel ℂ G}
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ :=
  fun ξ ↦ σ_D ξ * u ξ

/-- Pointwise evaluation of `fourierMultiplierG`. -/
@[simp, grind =]
theorem fourierMultiplierG_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    fourierMultiplierG σ_D u ξ = σ_D ξ * u ξ := by
  rfl

/-- Frequency-wise Sobolev energy term
$d_\xi \langle \xi \rangle^{2s} \|\widehat{u}(\xi)\|_{HS}^2$ at $[\xi] \in \widehat{G}$
(`main.tex:451`). -/
def sobolevTermG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) : ℝ :=
  ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
    TauCeti.matrixHilbertSchmidtNormSq (u ξ)

/-- Definitional expansion of `sobolevTermG`. -/
@[simp, grind =]
theorem sobolevTermG_apply (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    sobolevTermG models ν s u ξ =
      ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
        TauCeti.matrixHilbertSchmidtNormSq (u ξ) := by
  rfl

/-- Nonnegativity of `sobolevTermG`. -/
theorem sobolevTermG_nonneg (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    0 ≤ sobolevTermG models ν s u ξ :=
  mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) _))
    (TauCeti.matrixHilbertSchmidtNormSq_nonneg (u ξ))

/-- Membership in the Sobolev space
$H^s(G) = \{u \in \mathcal{D}'(G) \mid \|u\|_{H^s(G)} < \infty\}$ (`main.tex:447-452`). -/
def InSobolevG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  Summable (sobolevTermG models ν s u)

/-- Characterization of `InSobolevG`. -/
@[simp, grind =]
theorem inSobolevG_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    InSobolevG models ν s u ↔ Summable (sobolevTermG models ν s u) :=
  Iff.rfl

/-- Squared Sobolev norm
$\|u\|_{H^s(G)}^2 = \sum_{[\xi] \in \widehat{G}} d_\xi \langle \xi \rangle^{2s}
\|\widehat{u}(\xi)\|_{HS}^2$ (`main.tex:451`). -/
def sobolevNormSqG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : ℝ :=
  ∑' ξ : ι, sobolevTermG models ν s u ξ

/-- Sobolev norm $\|u\|_{H^s(G)} = \sqrt{\|u\|_{H^s(G)}^2}$ (`main.tex:451`). -/
def sobolevNormG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : ℝ :=
  Real.sqrt (sobolevNormSqG models ν s u)

/-- Definitional expansion of `sobolevNormSqG`. -/
theorem sobolevNormSqG_def (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    sobolevNormSqG models ν s u = ∑' ξ : ι, sobolevTermG models ν s u ξ := by
  rfl

/-- Definitional expansion of `sobolevNormG`. -/
theorem sobolevNormG_def (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    sobolevNormG models ν s u = Real.sqrt (sobolevNormSqG models ν s u) := by
  rfl

/-- Nonnegativity of `sobolevNormSqG`. -/
theorem sobolevNormSqG_nonneg (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    0 ≤ sobolevNormSqG models ν s u :=
  tsum_nonneg (sobolevTermG_nonneg models ν s u)

/-- Squaring `sobolevNormG` gives `sobolevNormSqG`. -/
@[simp, grind =]
theorem sq_sobolevNormG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    sobolevNormG models ν s u ^ 2 = sobolevNormSqG models ν s u :=
  Real.sq_sqrt (sobolevNormSqG_nonneg models ν s u)

/-- Characterization of distributions on $G$ via the Sobolev scale:
$\mathcal{D}'(G) = \bigcup_{s \in \mathbb{R}} H^s(G)$ (`\label{eqSobolevEmbed}`, `main.tex:457`). -/
def IsDistributionG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∃ s : ℝ, InSobolevG models ν s u

/-- Characterization of smooth functions on $G$ via the Sobolev scale:
$C^\infty(G) = \bigcap_{s \in \mathbb{R}} H^s(G)$ (`\label{eqSobolevEmbed}`, `main.tex:457`). -/
def IsSmoothG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ s : ℝ, InSobolevG models ν s u

/-- Unfolding of `IsDistributionG`. -/
@[simp, grind =]
theorem isDistributionG_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsDistributionG models ν u ↔ ∃ s : ℝ, InSobolevG models ν s u :=
  Iff.rfl

/-- Unfolding of `IsSmoothG`. -/
@[simp, grind =]
theorem isSmoothG_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsSmoothG models ν u ↔ ∀ s : ℝ, InSobolevG models ν s u :=
  Iff.rfl

/-- Set-theoretic union/intersection form of equation (3.1) (`\label{eqSobolevEmbed}`,
`main.tex:457`): $\mathcal{D}'(G) = \bigcup_{s \in \mathbb{R}} H^s(G)$ and
$C^\infty(G) = \bigcap_{s \in \mathbb{R}} H^s(G)$. -/
theorem eqSobolevEmbed_sets (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) :
    {u | IsDistributionG models ν u} = (⋃ s : ℝ, {u | InSobolevG models ν s u}) ∧
      {u | IsSmoothG models ν u} = (⋂ s : ℝ, {u | InSobolevG models ν s u}) := by
  constructor <;> ext u <;> simp [IsDistributionG, IsSmoothG]

/-- Every smooth function in $C^\infty(G)$ is a distribution in $\mathcal{D}'(G)$. -/
theorem IsSmoothG.isDistributionG {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ}
    {u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ}
    (hu : IsSmoothG models ν u) : IsDistributionG models ν u :=
  ⟨0, hu 0⟩

/-- Weyl eigenvalue counting convergence characterization (`main.tex:459-460`):
$$\sum_{[\xi] \in \widehat{G}} d_\xi^2 \langle \xi \rangle^{-2t} < \infty
  \iff t > \frac{\dim(G)}{2}.$$
-/
def HasWeylCountingBound (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (dimG : ℝ) : Prop :=
  ∀ t : ℝ,
    Summable (fun ξ : ι ↦ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t)) ↔
      dimG / 2 < t

/-- Unfolding of `HasWeylCountingBound`. -/
@[simp, grind =]
theorem hasWeylCountingBound_iff (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (dimG : ℝ) :
    HasWeylCountingBound models ν dimG ↔
      ∀ t : ℝ,
        Summable (fun ξ : ι ↦ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t)) ↔
          dimG / 2 < t :=
  Iff.rfl

/-- From `HasWeylCountingBound models ν dimG`, there exists `t₀ : ℝ` (namely `dimG / 2 + 1`) such
that $\sum_{[\xi] \in \widehat{G}} d_\xi^2 \langle \xi \rangle^{-2 t_0} < \infty$. -/
theorem HasWeylCountingBound.exists_summable
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} {dimG : ℝ}
    (hw : HasWeylCountingBound models ν dimG) :
    ∃ t₀ : ℝ,
      Summable (fun ξ : ι ↦ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t₀)) :=
  ⟨dimG / 2 + 1, (hw (dimG / 2 + 1)).mpr (by linarith)⟩

/-- Global hypoellipticity of a left-invariant pseudo-differential operator (Fourier multiplier)
$D$ with matrix symbol $\sigma_D$ on a compact Lie group $G$ (`main.tex:264-268, 487-500`):
every distribution $u \in \mathcal{D}'(G)$ such that $D u \in C^\infty(G)$ satisfies
$u \in C^\infty(G)$. -/
def IsGloballyHypoellipticG (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) : Prop :=
  ∀ u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
    IsDistributionG models ν u →
    IsSmoothG models ν (fourierMultiplierG σ_D u) →
    IsSmoothG models ν u

/-- Unfolding of `IsGloballyHypoellipticG`. -/
@[simp, grind =]
theorem isGloballyHypoellipticG_iff_def (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) :
    IsGloballyHypoellipticG models ν σ_D ↔
      ∀ u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ,
        IsDistributionG models ν u →
        IsSmoothG models ν (fourierMultiplierG σ_D u) →
        IsSmoothG models ν u :=
  Iff.rfl

end GroupSobolevAndHypoellipticity

end Papers.arxiv_2310_17288
