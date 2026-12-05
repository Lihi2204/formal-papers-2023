module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Mondal, K. C. Sivakumar, "A short
   survey of $Z$-matrices and new results on the subclass of $F_0$-matrices", arXiv:2305.05547,
   https://arxiv.org/abs/2305.05547v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05547/README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.Q0Matrix
public import PaperLib.Optimization.Complementarity.QMatrix

/-!
# Core Definitions for Subclasses of $Z$-Matrices and $F_0$-Matrices (`arXiv:2305.05547`)

This module defines the matrix classes, spectral-radius extrema over fixed-order principal
submatrices, bordered block representations, $3 \times 3$ circulant subclasses, monotonicity and
complementarity predicates, and type $D$ / minor predicates studied in Samir Mondal and K. C.
Sivakumar, *"A short survey of $Z$-matrices and new results on the subclass of $F_0$-matrices"*
(`arXiv:2305.05547v1`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Matrix.IsZMatrix`, `Matrix.IsMMatrix`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsSingularMMatrix`,
`Matrix.IsHMatrix`, `Matrix.comparisonMatrix`, `Matrix.IsBlockReducible`,
`Matrix.IsBlockIrreducible`, `Matrix.pinv`, `IsGroupInvertible`, `drazinInverse`,
`Matrix.IsTridiagonal`, `Complementarity.IsLCPSolution`, `Complementarity.IsLCPFeasible`,
`Matrix.IsQMatrix`, `Matrix.IsQ0Matrix`, `Matrix.IsR0Matrix`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Principal submatrices and fixed-order spectral radius extrema -/

section PrincipalSubmatrices

variable {ι R : Type*}

/-- The principal submatrix of `A : Matrix ι ι R` restricted to `s : Finset ι`. -/
def principalSubmatrix (A : Matrix ι ι R) (s : Finset ι) : Matrix s s R :=
  A.submatrix (Subtype.val : s → ι) Subtype.val

/-- Definitional expansion of `principalSubmatrix`. -/
theorem principalSubmatrix_def (A : Matrix ι ι R) (s : Finset ι) :
    principalSubmatrix A s = A.submatrix (Subtype.val : s → ι) Subtype.val := by
  rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp]
theorem principalSubmatrix_apply (A : Matrix ι ι R) (s : Finset ι) (i j : s) :
    principalSubmatrix A s i j = A i.1 j.1 := by
  rfl

/-- The determinant of `principalSubmatrix A s` is `A.principalMinor s`. -/
@[simp]
theorem det_principalSubmatrix [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) :
    (principalSubmatrix A s).det = A.principalMinor s := by
  rw [principalSubmatrix_def, Matrix.principalMinor_def]

/-- For a real square matrix `B : Matrix ι ι ℝ` and order `r : ℕ`, `maxPrincipalPerronRoot B r`
($\rho_r(B)$ in Section 2 of `arXiv:2305.05547`) is the maximum of `Matrix.perronRoot` over all
principal submatrices of `B` of order `r` (defaulting to `0` if no such subset exists). -/
noncomputable def maxPrincipalPerronRoot [Fintype ι] (B : Matrix ι ι ℝ) (r : ℕ) : ℝ :=
  ((((Finset.univ : Finset ι).powersetCard r).sup fun s : Finset ι ↦
    Real.toNNReal (Matrix.perronRoot (principalSubmatrix B s))) : NNReal)

/-- Definitional expansion of `maxPrincipalPerronRoot`. -/
theorem maxPrincipalPerronRoot_def [Fintype ι] (B : Matrix ι ι ℝ) (r : ℕ) :
    maxPrincipalPerronRoot B r =
      ((((Finset.univ : Finset ι).powersetCard r).sup fun s : Finset ι ↦
        Real.toNNReal (Matrix.perronRoot (principalSubmatrix B s))) : NNReal) := by
  rfl

/-- `maxPrincipalPerronRoot B r` is always nonnegative. -/
theorem maxPrincipalPerronRoot_nonneg [Fintype ι] (B : Matrix ι ι ℝ) (r : ℕ) :
    0 ≤ maxPrincipalPerronRoot B r :=
  NNReal.coe_nonneg _

/-- Every principal submatrix of order `r` has Perron root at most `maxPrincipalPerronRoot B r`. -/
theorem perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot [Fintype ι]
    (B : Matrix ι ι ℝ) {s : Finset ι} {r : ℕ} (hs : s.card = r) :
    Matrix.perronRoot (principalSubmatrix B s) ≤ maxPrincipalPerronRoot B r := by
  rw [maxPrincipalPerronRoot_def]
  have hmem : s ∈ (Finset.univ : Finset ι).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  have hle : Real.toNNReal (Matrix.perronRoot (principalSubmatrix B s)) ≤
      ((Finset.univ : Finset ι).powersetCard r).sup fun t : Finset ι ↦
        Real.toNNReal (Matrix.perronRoot (principalSubmatrix B t)) :=
    Finset.le_sup
      (f := fun t : Finset ι ↦ Real.toNNReal (Matrix.perronRoot (principalSubmatrix B t))) hmem
  have hcoe := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (Matrix.perronRoot_nonneg _)] at hcoe

/-- `maxPrincipalPerronRoot B r ≤ t` (for `0 ≤ t`) holds iff every principal submatrix of `B` of
order `r` has Perron root at most `t`. -/
theorem maxPrincipalPerronRoot_le_iff [Fintype ι] {B : Matrix ι ι ℝ} {r : ℕ} {t : ℝ}
    (ht : 0 ≤ t) :
    maxPrincipalPerronRoot B r ≤ t ↔
      ∀ s : Finset ι, s.card = r → Matrix.perronRoot (principalSubmatrix B s) ≤ t := by
  constructor
  · intro h s hs
    exact (perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot B hs).trans h
  · intro h
    rw [maxPrincipalPerronRoot_def, ← Real.coe_toNNReal t ht, NNReal.coe_le_coe,
      Finset.sup_le_iff]
    intro s hs
    rw [Real.toNNReal_le_toNNReal_iff ht]
    exact h s (Finset.mem_powersetCard.mp hs).2

/-- When `r ≤ Fintype.card ι`, `maxPrincipalPerronRoot B r < t` holds iff every principal
submatrix of `B` of order `r` has Perron root strictly less than `t`. -/
theorem maxPrincipalPerronRoot_lt_iff [Fintype ι] {B : Matrix ι ι ℝ} {r : ℕ}
    (hr : r ≤ Fintype.card ι) {t : ℝ} :
    maxPrincipalPerronRoot B r < t ↔
      ∀ s : Finset ι, s.card = r → Matrix.perronRoot (principalSubmatrix B s) < t := by
  obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hr
  constructor
  · intro hlt s hs
    exact (perronRoot_principalSubmatrix_le_maxPrincipalPerronRoot B hs).trans_lt hlt
  · intro hall
    have ht0 : 0 < t :=
      (Matrix.perronRoot_nonneg (principalSubmatrix B s₀)).trans_lt (hall s₀ hs₀.2)
    rw [maxPrincipalPerronRoot_def, ← Real.coe_toNNReal t ht0.le, NNReal.coe_lt_coe]
    rw [Finset.sup_lt_iff (Real.toNNReal_pos.mpr ht0)]
    intro s hs
    exact (Real.toNNReal_lt_toNNReal_iff ht0).mpr (hall s (Finset.mem_powersetCard.mp hs).2)

/-- `t < maxPrincipalPerronRoot B r` holds (for `0 ≤ t`) iff there exists a principal submatrix of
`B` of order `r` with Perron root strictly greater than `t`. -/
theorem lt_maxPrincipalPerronRoot_iff [Fintype ι] {B : Matrix ι ι ℝ} {r : ℕ} {t : ℝ}
    (ht : 0 ≤ t) :
    t < maxPrincipalPerronRoot B r ↔
      ∃ s : Finset ι, s.card = r ∧ t < Matrix.perronRoot (principalSubmatrix B s) := by
  rw [← not_le, maxPrincipalPerronRoot_le_iff ht]
  push Not
  rfl

end PrincipalSubmatrices

/-! ### 2. Subclasses of $Z$-matrices and their inverse classes -/

section MatrixSubclasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every $M$-matrix has nonnegative diagonal entries. -/
theorem isMMatrix_diag_nonneg {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) (i : ι) : 0 ≤ A i i := by
  have hshift := (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA).2
  by_contra hlt
  push Not at hlt
  have hpos := (hshift (-A i i / 2) (by linarith)).diag_pos i
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hpos
  linarith

/-- A real square matrix `A` is an **inverse $M$-matrix** (`main.tex:157`) if `A` is invertible,
entrywise nonnegative, and `A⁻¹` is an $M$-matrix. -/
def IsInverseMMatrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ A.IsEntrywiseNonneg ∧ A⁻¹.IsMMatrix

/-- Definitional expansion of `IsInverseMMatrix`. -/
theorem isInverseMMatrix_def (A : Matrix ι ι ℝ) :
    IsInverseMMatrix A ↔ IsUnit A ∧ A.IsEntrywiseNonneg ∧ A⁻¹.IsMMatrix := Iff.rfl

/-- Simp characterization of `IsInverseMMatrix`. -/
@[simp]
theorem isInverseMMatrix_iff {A : Matrix ι ι ℝ} :
    IsInverseMMatrix A ↔ IsUnit A ∧ A.IsEntrywiseNonneg ∧ A⁻¹.IsMMatrix := Iff.rfl

/-- A real square matrix `A` is an **$N$-matrix** (`main.tex:162`, Fan 1966) if `A` is a
$Z$-matrix with negative determinant all of whose proper principal submatrices are nonsingular
$M$-matrices. -/
def IsNMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsZMatrix ∧ A.det < 0 ∧
    ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsNonsingularMMatrix

/-- Definitional expansion of `IsNMatrix`. -/
theorem isNMatrix_def (A : Matrix ι ι ℝ) :
    IsNMatrix A ↔
      A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsNonsingularMMatrix :=
  Iff.rfl

/-- Simp characterization of `IsNMatrix`. -/
@[simp]
theorem isNMatrix_iff {A : Matrix ι ι ℝ} :
    IsNMatrix A ↔
      A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsNonsingularMMatrix :=
  Iff.rfl

/-- A real square matrix `A` is an **$N_0$-matrix** (`main.tex:169`, G. A. Johnson 1982) if `A` is
a $Z$-matrix with negative determinant all of whose proper principal submatrices are (not
necessarily invertible) $M$-matrices. -/
def IsN0Matrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsZMatrix ∧ A.det < 0 ∧
    ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsMMatrix

/-- Definitional expansion of `IsN0Matrix`. -/
theorem isN0Matrix_def (A : Matrix ι ι ℝ) :
    IsN0Matrix A ↔
      A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsMMatrix := Iff.rfl

/-- Simp characterization of `IsN0Matrix`. -/
@[simp]
theorem isN0Matrix_iff {A : Matrix ι ι ℝ} :
    IsN0Matrix A ↔
      A.IsZMatrix ∧ A.det < 0 ∧
        ∀ s : Finset ι, s ≠ Finset.univ → (principalSubmatrix A s).IsMMatrix := Iff.rfl

/-- Every $N$-matrix is an $N_0$-matrix (`main.tex:169`). -/
theorem IsNMatrix.isN0Matrix {A : Matrix ι ι ℝ} (hA : IsNMatrix A) : IsN0Matrix A :=
  ⟨hA.1, hA.2.1, fun s hs ↦ (hA.2.2 s hs).isMMatrix⟩

/-- Every $N_0$-matrix is invertible (`det A < 0`). -/
theorem IsN0Matrix.isUnit {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.2.1.ne)

/-- Every $N_0$-matrix has nonnegative diagonal entries whenever `2 ≤ Fintype.card ι`. -/
theorem IsN0Matrix.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsN0Matrix A)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) : 0 ≤ A i i := by
  have hne : ({i} : Finset ι) ≠ Finset.univ := by
    intro heq
    have h1 : ({i} : Finset ι).card = 1 := Finset.card_singleton i
    rw [heq, Finset.card_univ] at h1
    omega
  simpa using isMMatrix_diag_nonneg (hA.2.2 {i} hne) ⟨i, Finset.mem_singleton_self i⟩

/-- A real square matrix `A` is an **inverse $N_0$-matrix** (`main.tex:171`, G. A. Johnson 1985) if
`A` is invertible, entrywise nonpositive, and `A⁻¹` is an $N_0$-matrix. -/
def IsInverseN0Matrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ (∀ i j, A i j ≤ 0) ∧ IsN0Matrix A⁻¹

/-- Definitional expansion of `IsInverseN0Matrix`. -/
theorem isInverseN0Matrix_def (A : Matrix ι ι ℝ) :
    IsInverseN0Matrix A ↔ IsUnit A ∧ (∀ i j, A i j ≤ 0) ∧ IsN0Matrix A⁻¹ := Iff.rfl

/-- Simp characterization of `IsInverseN0Matrix`. -/
@[simp]
theorem isInverseN0Matrix_iff {A : Matrix ι ι ℝ} :
    IsInverseN0Matrix A ↔ IsUnit A ∧ (∀ i j, A i j ≤ 0) ∧ IsN0Matrix A⁻¹ := Iff.rfl

/-- Definition 1.1 (`\label{f_0defn}`, `main.tex:124-128`): a real square matrix `A` of order
`n ≥ 3` is an **$F_0$-matrix** if it is a $Z$-matrix such that (1) all principal submatrices of
orders at most `n - 2` are $M$-matrices, and (2) at least one principal submatrix of order `n - 1`
is an $N_0$-matrix. -/
def IsF0Matrix (A : Matrix ι ι ℝ) : Prop :=
  3 ≤ Fintype.card ι ∧ A.IsZMatrix ∧
    (∀ s : Finset ι, s.card ≤ Fintype.card ι - 2 → (principalSubmatrix A s).IsMMatrix) ∧
    (∃ s : Finset ι, s.card = Fintype.card ι - 1 ∧ IsN0Matrix (principalSubmatrix A s))

/-- Definitional expansion of `IsF0Matrix`. -/
theorem isF0Matrix_def (A : Matrix ι ι ℝ) :
    IsF0Matrix A ↔
      3 ≤ Fintype.card ι ∧ A.IsZMatrix ∧
        (∀ s : Finset ι, s.card ≤ Fintype.card ι - 2 → (principalSubmatrix A s).IsMMatrix) ∧
        (∃ s : Finset ι, s.card = Fintype.card ι - 1 ∧ IsN0Matrix (principalSubmatrix A s)) :=
  Iff.rfl

/-- Simp characterization of `IsF0Matrix`. -/
@[simp]
theorem isF0Matrix_iff {A : Matrix ι ι ℝ} :
    IsF0Matrix A ↔
      3 ≤ Fintype.card ι ∧ A.IsZMatrix ∧
        (∀ s : Finset ι, s.card ≤ Fintype.card ι - 2 → (principalSubmatrix A s).IsMMatrix) ∧
        (∃ s : Finset ι, s.card = Fintype.card ι - 1 ∧ IsN0Matrix (principalSubmatrix A s)) :=
  Iff.rfl

/-- Every $F_0$-matrix has nonnegative diagonal entries. -/
theorem IsF0Matrix.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsF0Matrix A) (i : ι) : 0 ≤ A i i := by
  have hcard : ({i} : Finset ι).card ≤ Fintype.card ι - 2 := by
    rw [Finset.card_singleton]
    have := hA.1
    omega
  simpa using isMMatrix_diag_nonneg (hA.2.2.1 {i} hcard) ⟨i, Finset.mem_singleton_self i⟩

/-- A real square matrix `A` is an **inverse $F_0$-matrix** (`main.tex:267, 795, 865`) if `A` is
invertible and `A⁻¹` is an $F_0$-matrix. -/
def IsInverseF0Matrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ IsF0Matrix A⁻¹

/-- Definitional expansion of `IsInverseF0Matrix`. -/
theorem isInverseF0Matrix_def (A : Matrix ι ι ℝ) :
    IsInverseF0Matrix A ↔ IsUnit A ∧ IsF0Matrix A⁻¹ := Iff.rfl

/-- Simp characterization of `IsInverseF0Matrix`. -/
@[simp]
theorem isInverseF0Matrix_iff {A : Matrix ι ι ℝ} :
    IsInverseF0Matrix A ↔ IsUnit A ∧ IsF0Matrix A⁻¹ := Iff.rfl

end MatrixSubclasses

/-! ### 3. Bordered $(n + 1) \times (n + 1)$ matrix representation -/

section BorderedMatrix

variable {ι R : Type*}

/-- The $(n + 1) \times (n + 1)$ bordered block matrix
$\begin{pmatrix} A & b \\ c^T & d \end{pmatrix}$ on `ι ⊕ Unit` (`main.tex:210-213, 296-299`). -/
def borderedMatrix (A : Matrix ι ι R) (b c : ι → R) (d : R) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ b i)
    (Matrix.of fun (_ : Unit) j ↦ c j) (Matrix.of fun (_ _ : Unit) ↦ d)

/-- Definitional expansion of `borderedMatrix`. -/
theorem borderedMatrix_def (A : Matrix ι ι R) (b c : ι → R) (d : R) :
    borderedMatrix A b c d =
      Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ b i)
        (Matrix.of fun (_ : Unit) j ↦ c j) (Matrix.of fun (_ _ : Unit) ↦ d) := by
  rfl

@[simp]
theorem borderedMatrix_inl_inl (A : Matrix ι ι R) (b c : ι → R) (d : R) (i j : ι) :
    borderedMatrix A b c d (Sum.inl i) (Sum.inl j) = A i j := by
  rfl

@[simp]
theorem borderedMatrix_inl_inr (A : Matrix ι ι R) (b c : ι → R) (d : R) (i : ι) (u : Unit) :
    borderedMatrix A b c d (Sum.inl i) (Sum.inr u) = b i := by
  rfl

@[simp]
theorem borderedMatrix_inr_inl (A : Matrix ι ι R) (b c : ι → R) (d : R) (u : Unit) (j : ι) :
    borderedMatrix A b c d (Sum.inr u) (Sum.inl j) = c j := by
  rfl

@[simp]
theorem borderedMatrix_inr_inr (A : Matrix ι ι R) (b c : ι → R) (d : R) (u v : Unit) :
    borderedMatrix A b c d (Sum.inr u) (Sum.inr v) = d := by
  rfl

/-- The transpose of `borderedMatrix A b c d` swaps `A` with `Aᵀ` and `b` with `c`. -/
@[simp]
theorem borderedMatrix_transpose (A : Matrix ι ι R) (b c : ι → R) (d : R) :
    (borderedMatrix A b c d)ᵀ = borderedMatrix Aᵀ c b d := by
  ext (i | u) (j | v) <;> rfl

end BorderedMatrix

/-! ### 4. Type $D$ matrices and minor predicates -/

section TypeDAndMinors

/-- The $n \times n$ matrix of type $D$ generated by `a : Fin n → ℝ`, with $(i, j)$-entry
`a (min i j)` (`main.tex:172-186`, Markham 1972). -/
def typeDMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a (min i j)

/-- Definitional expansion of `typeDMatrix`. -/
theorem typeDMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    typeDMatrix a = Matrix.of fun i j ↦ a (min i j) := by
  rfl

/-- Entrywise evaluation of `typeDMatrix`. -/
@[simp]
theorem typeDMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    typeDMatrix a i j = a (min i j) := by
  rfl

/-- `typeDMatrix a` is always symmetric. -/
theorem isSymm_typeDMatrix {n : ℕ} (a : Fin n → ℝ) : (typeDMatrix a).IsSymm := by
  ext i j
  simp [min_comm]

/-- A matrix `A : Matrix (Fin n) (Fin n) ℝ` is a **matrix of type $D$** (`main.tex:171-177`) if
`A = typeDMatrix a` for some strictly increasing sequence `a₁ < a₂ < ⋯ < aₙ`. -/
def IsTypeDMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a

/-- Definitional expansion of `IsTypeDMatrix`. -/
theorem isTypeDMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTypeDMatrix A ↔ ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a := Iff.rfl

/-- Simp characterization of `IsTypeDMatrix`. -/
@[simp]
theorem isTypeDMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsTypeDMatrix A ↔ ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a := Iff.rfl

/-- The $(n + 1) \times (n + 1)$ submatrix $A(i:j)$ obtained by deleting row `i` and column `j`
(`main.tex:868`). -/
def deleteRowCol {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) R :=
  A.submatrix i.succAbove j.succAbove

/-- Definitional expansion of `deleteRowCol`. -/
theorem deleteRowCol_def {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    deleteRowCol A i j = A.submatrix i.succAbove j.succAbove := by
  rfl

/-- Entrywise evaluation of `deleteRowCol`. -/
@[simp]
theorem deleteRowCol_apply {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) (r c : Fin n) :
    deleteRowCol A i j r c = A (i.succAbove r) (j.succAbove c) := by
  rfl

/-- A matrix `M : Matrix (Fin n) (Fin n) ℝ` is **totally nonpositive** (`main.tex:868`) if all its
minors of every order `k ≥ 1` are nonpositive. -/
def IsTotallyNonpositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k → Fin n), 1 ≤ k → StrictMono r → StrictMono c →
    (M.submatrix r c).det ≤ 0

/-- Definitional expansion of `IsTotallyNonpositive`. -/
theorem isTotallyNonpositive_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsTotallyNonpositive M ↔
      ∀ (k : ℕ) (r c : Fin k → Fin n), 1 ≤ k → StrictMono r → StrictMono c →
        (M.submatrix r c).det ≤ 0 := Iff.rfl

/-- Simp characterization of `IsTotallyNonpositive`. -/
@[simp]
theorem isTotallyNonpositive_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsTotallyNonpositive M ↔
      ∀ (k : ℕ) (r c : Fin k → Fin n), 1 ≤ k → StrictMono r → StrictMono c →
        (M.submatrix r c).det ≤ 0 := Iff.rfl

/-- Predicate that all minors of `M : Matrix (Fin n) (Fin n) ℝ` of order at least `2` are
nonpositive (`main.tex:871, 894`). -/
def HasNonposMinorsOfOrderAtLeastTwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k → Fin n), 2 ≤ k → StrictMono r → StrictMono c →
    (M.submatrix r c).det ≤ 0

/-- Definitional expansion of `HasNonposMinorsOfOrderAtLeastTwo`. -/
theorem hasNonposMinorsOfOrderAtLeastTwo_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasNonposMinorsOfOrderAtLeastTwo M ↔
      ∀ (k : ℕ) (r c : Fin k → Fin n), 2 ≤ k → StrictMono r → StrictMono c →
        (M.submatrix r c).det ≤ 0 := Iff.rfl

/-- Simp characterization of `HasNonposMinorsOfOrderAtLeastTwo`. -/
@[simp]
theorem hasNonposMinorsOfOrderAtLeastTwo_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    HasNonposMinorsOfOrderAtLeastTwo M ↔
      ∀ (k : ℕ) (r c : Fin k → Fin n), 2 ≤ k → StrictMono r → StrictMono c →
        (M.submatrix r c).det ≤ 0 := Iff.rfl

/-- Every totally nonpositive matrix has nonpositive minors of order at least two. -/
theorem IsTotallyNonpositive.hasNonposMinorsOfOrderAtLeastTwo {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsTotallyNonpositive M) :
    HasNonposMinorsOfOrderAtLeastTwo M :=
  fun k r c hk ↦ hM k r c (by omega)

end TypeDAndMinors

/-! ### 5. $3 \times 3$ Circulant matrix classes -/

section Circulant3

/-- The $3 \times 3$ cyclic permutation matrix $P = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\
1 & 0 & 0 \end{pmatrix}$ (`main.tex:237-241`). -/
def circulantShift3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `circulantShift3`. -/
theorem circulantShift3_def :
    circulantShift3 = ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  rfl

/-- The $3 \times 3$ real circulant matrix $\alpha_0 I + \alpha_1 P + \alpha_2 P^2$
(`main.tex:243, 807-812`). -/
def circulant3 (α₀ α₁ α₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![α₀, α₁, α₂], ![α₂, α₀, α₁], ![α₁, α₂, α₀]]

/-- Definitional expansion of `circulant3`. -/
theorem circulant3_def (α₀ α₁ α₂ : ℝ) :
    circulant3 α₀ α₁ α₂ = ![![α₀, α₁, α₂], ![α₂, α₀, α₁], ![α₁, α₂, α₀]] := by
  rfl

/-- `circulant3 α₀ α₁ α₂` agrees with the polynomial expansion $\alpha_0 I + \alpha_1 P +
\alpha_2 P^2$ (`\label{circulantmatrix}`, `main.tex:243`). -/
theorem circulant3_eq_add_powers (α₀ α₁ α₂ : ℝ) :
    circulant3 α₀ α₁ α₂ = α₀ • 1 + α₁ • circulantShift3 + α₂ • circulantShift3 ^ 2 := by
  rw [sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [circulant3, circulantShift3]

/-- The class $\mathcal{C}$ of $3 \times 3$ real circulant matrices (`main.tex:241-245`). -/
def IsCirculant3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ α₀ α₁ α₂ : ℝ, A = circulant3 α₀ α₁ α₂

/-- Definitional expansion of `IsCirculant3`. -/
theorem isCirculant3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCirculant3 A ↔ ∃ α₀ α₁ α₂ : ℝ, A = circulant3 α₀ α₁ α₂ := Iff.rfl

/-- Simp characterization of `IsCirculant3`. -/
@[simp]
theorem isCirculant3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsCirculant3 A ↔ ∃ α₀ α₁ α₂ : ℝ, A = circulant3 α₀ α₁ α₂ := Iff.rfl

/-- The subclass $\mathcal{C}^{(1)} = \{A \in \mathcal{C} : \alpha_0 + \alpha_1 + \alpha_2 = 1\}$
(`main.tex:252`). -/
def IsCirculant3SumOne (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = 1 ∧ A = circulant3 α₀ α₁ α₂

/-- Definitional expansion of `IsCirculant3SumOne`. -/
theorem isCirculant3SumOne_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCirculant3SumOne A ↔ ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = 1 ∧ A = circulant3 α₀ α₁ α₂ := Iff.rfl

/-- Simp characterization of `IsCirculant3SumOne`. -/
@[simp]
theorem isCirculant3SumOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsCirculant3SumOne A ↔ ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = 1 ∧ A = circulant3 α₀ α₁ α₂ := Iff.rfl

/-- The subclass $\mathcal{C}^{(-1)} = \{A \in \mathcal{C} : \alpha_0 + \alpha_1 + \alpha_2 = -1\}$
(`main.tex:256`). -/
def IsCirculant3SumNegOne (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = -1 ∧ A = circulant3 α₀ α₁ α₂

/-- Definitional expansion of `IsCirculant3SumNegOne`. -/
theorem isCirculant3SumNegOne_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCirculant3SumNegOne A ↔ ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = -1 ∧ A = circulant3 α₀ α₁ α₂ :=
  Iff.rfl

/-- Simp characterization of `IsCirculant3SumNegOne`. -/
@[simp]
theorem isCirculant3SumNegOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsCirculant3SumNegOne A ↔ ∃ α₀ α₁ α₂ : ℝ, α₀ + α₁ + α₂ = -1 ∧ A = circulant3 α₀ α₁ α₂ :=
  Iff.rfl

/-- The primitive cube root of unity $\omega = -\frac{1}{2} + i \frac{\sqrt{3}}{2}$
(`main.tex:247`). -/
noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Definitional expansion of `omega3`. -/
theorem omega3_def : omega3 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  rfl

@[simp]
theorem omega3_re : omega3.re = -1 / 2 := by
  rfl

@[simp]
theorem omega3_im : omega3.im = Real.sqrt 3 / 2 := by
  rfl

/-- The complex eigenvalue $z_A = \alpha_0 + \alpha_1 \omega + \alpha_2 \omega^2$ of a $3 \times 3$
circulant matrix $A$ (`main.tex:247`). -/
noncomputable def circulantEigenvalue (A : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  (A 0 0 : ℂ) + (A 0 1 : ℂ) * omega3 + (A 0 2 : ℂ) * omega3 ^ 2

/-- Definitional expansion of `circulantEigenvalue`. -/
theorem circulantEigenvalue_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    circulantEigenvalue A = (A 0 0 : ℂ) + (A 0 1 : ℂ) * omega3 + (A 0 2 : ℂ) * omega3 ^ 2 := by
  rfl

end Circulant3

/-! ### 6. Monotonicity, semimonotonicity, and left poverse -/

section MonotonicityAndComplementarity

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `G` is **row-monotone** (`main.tex:478-479`) if every vector `x` in the
range of `Gᵀ` with `G *ᵥ x ≥ 0` satisfies `x ≥ 0`. -/
def IsRowMonotone (G : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ∈ Set.range Gᵀ.mulVec → (∀ i, 0 ≤ (G *ᵥ x) i) → ∀ i, 0 ≤ x i

/-- Definitional expansion of `IsRowMonotone`. -/
theorem isRowMonotone_def (G : Matrix ι ι ℝ) :
    IsRowMonotone G ↔
      ∀ x : ι → ℝ, x ∈ Set.range Gᵀ.mulVec → (∀ i, 0 ≤ (G *ᵥ x) i) → ∀ i, 0 ≤ x i := Iff.rfl

/-- Simp characterization of `IsRowMonotone`. -/
@[simp]
theorem isRowMonotone_iff {G : Matrix ι ι ℝ} :
    IsRowMonotone G ↔
      ∀ x : ι → ℝ, x ∈ Set.range Gᵀ.mulVec → (∀ i, 0 ≤ (G *ᵥ x) i) → ∀ i, 0 ≤ x i := Iff.rfl

/-- A real square matrix `A` is **semimonotone** (`main.tex:289-290`) if for every nonzero
nonnegative vector `x`, there exists an index `k` with `x k > 0` and `(A *ᵥ x) k ≥ 0`. -/
def IsSemimonotone (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ k : ι, 0 < x k ∧ 0 ≤ (A *ᵥ x) k

/-- Definitional expansion of `IsSemimonotone`. -/
theorem isSemimonotone_def (A : Matrix ι ι ℝ) :
    IsSemimonotone A ↔
      ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ k : ι, 0 < x k ∧ 0 ≤ (A *ᵥ x) k := Iff.rfl

/-- Simp characterization of `IsSemimonotone`. -/
@[simp]
theorem isSemimonotone_iff {A : Matrix ι ι ℝ} :
    IsSemimonotone A ↔
      ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ k : ι, 0 < x k ∧ 0 ≤ (A *ᵥ x) k := Iff.rfl

/-- Remark 4.14 (`main.tex:735-737`): for a matrix `M`, `-M` has a **left poverse** if there exist
entrywise nonnegative matrices `U` and `V` such that `1 + V + U * M = 0` (equivalently,
`U * (-M) = 1 + V`). -/
def NegHasLeftPoverse [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ U V : Matrix ι ι ℝ, U.IsEntrywiseNonneg ∧ V.IsEntrywiseNonneg ∧ 1 + V + U * M = 0

/-- Definitional expansion of `NegHasLeftPoverse`. -/
theorem negHasLeftPoverse_def [DecidableEq ι] (M : Matrix ι ι ℝ) :
    NegHasLeftPoverse M ↔
      ∃ U V : Matrix ι ι ℝ, U.IsEntrywiseNonneg ∧ V.IsEntrywiseNonneg ∧ 1 + V + U * M = 0 :=
  Iff.rfl

/-- Simp characterization of `NegHasLeftPoverse`. -/
@[simp]
theorem negHasLeftPoverse_iff [DecidableEq ι] {M : Matrix ι ι ℝ} :
    NegHasLeftPoverse M ↔
      ∃ U V : Matrix ι ι ℝ, U.IsEntrywiseNonneg ∧ V.IsEntrywiseNonneg ∧ 1 + V + U * M = 0 :=
  Iff.rfl

end MonotonicityAndComplementarity

end Papers.arxiv_2305_05547
