module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_13342.MatrixPivot

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Skew-Symmetric Two-Element Pivots, Binary Kernels, and Hurwitz Stability

Algebraic and spectral theory of two-element skew-symmetric pivots under standard Lean axioms:

1. **Row/column swaps and sign flips**: `matrixSwap`, `signDiag`, `matrixNegSet`, and
   `matrixNegSingle`, together with symmetric-difference composition and `rowCokernel (A + 1)`
   invariance.
2. **Two-element skew-symmetric pivot**: `skewPivot`, skew-symmetry preservation, involutivity,
   commutation with sign flips and index permutations, mixed-vector pivot exchange, and exact
   transformation under matrix negation.
3. **Schur-complement rank reduction**: `rank_eq_two_add_rank_skewPivot_compl` over an arbitrary
   field.
4. **Unimodular invariance of `rowCokernel (A + 1)`**: `rowCokernelSkewPivotAddOneEquiv` via
   explicit unimodular block-triangular eliminations over `ℤ`.
5. **Binary (`ZMod 2`) pivot row-space/kernel invariance and invariant-factor divisibility**:
   `binaryPivot`, equality of row spaces and kernels of `1 + M` and `1 + binaryPivot M e f`, and
   divisibility of `Nat.card (rowCokernel B)` by the binary nullspace cardinality of `B`.
6. **Hurwitz stability of skew-symmetric determinant polynomials**: `IsHurwitzStable` and
   nonvanishing of `det (A_ℂ * diagonal w + 1)` in the open right half-plane.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2308_13342

/-! ### 1. Simultaneous row/column swaps and sign flips -/

/-- Simultaneous interchange of rows `i, j` and columns `i, j` in a square matrix. -/
def matrixSwap {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j : E) : Matrix E E R :=
  A.submatrix (Equiv.swap i j) (Equiv.swap i j)

/-- Definitional expansion of `matrixSwap`. -/
theorem matrixSwap_def {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j : E) :
    matrixSwap A i j = A.submatrix (Equiv.swap i j) (Equiv.swap i j) := by rfl

/-- Entrywise evaluation of `matrixSwap`. -/
@[simp]
theorem matrixSwap_apply {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j x y : E) :
    matrixSwap A i j x y = A (Equiv.swap i j x) (Equiv.swap i j y) := by rfl

/-- Swapping an index with itself leaves a matrix unchanged. -/
@[simp]
theorem matrixSwap_self {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i : E) :
    matrixSwap A i i = A := by ext x y; simp [matrixSwap_apply]

/-- Symmetry of `matrixSwap` in the swapped indices. -/
theorem matrixSwap_comm {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j : E) :
    matrixSwap A i j = matrixSwap A j i := by ext x y; simp [matrixSwap_apply, Equiv.swap_comm]

/-- Applying the same `matrixSwap` twice is the identity. -/
@[simp]
theorem matrixSwap_matrixSwap {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j : E) :
    matrixSwap (matrixSwap A i j) i j = A := by ext x y; simp [matrixSwap_apply]

/-- Transposition commutes with `matrixSwap`. -/
@[simp]
theorem matrixSwap_transpose {E R : Type*} [DecidableEq E] (A : Matrix E E R) (i j : E) :
    (matrixSwap A i j)ᵀ = matrixSwap Aᵀ i j := by rfl

/-- Negation commutes with `matrixSwap`. -/
@[simp]
theorem matrixSwap_neg {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) (i j : E) :
    matrixSwap (-A) i j = -matrixSwap A i j := by rfl

/-- Adding the identity matrix commutes with `matrixSwap`. -/
theorem matrixSwap_add_one {E R : Type*} [DecidableEq E] [AddZeroClass R] [One R]
    (A : Matrix E E R) (i j : E) :
    matrixSwap A i j + 1 = matrixSwap (A + 1) i j := by
  ext x y; simp [matrixSwap_apply, Matrix.one_apply]

/-- Simultaneous row and column swap preserves `rowCokernel`. -/
def rowCokernelMatrixSwapEquiv {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℤ) (i j : E) : rowCokernel (matrixSwap A i j) ≃+ rowCokernel A :=
  rowCokernelEquivSubmatrix (Equiv.swap i j) A

/-- Diagonal sign matrix with `-1` on `S` and `1` outside `S`. -/
def signDiag (R : Type*) [Zero R] [One R] [Neg R] {E : Type*} [DecidableEq E]
    (S : Finset E) : Matrix E E R :=
  Matrix.diagonal fun i ↦ if i ∈ S then -1 else 1

/-- Definitional expansion of `signDiag`. -/
theorem signDiag_def (R : Type*) [Zero R] [One R] [Neg R] {E : Type*} [DecidableEq E]
    (S : Finset E) : signDiag R S = Matrix.diagonal fun i ↦ if i ∈ S then -1 else 1 := by rfl

/-- Entrywise evaluation of `signDiag`. -/
@[simp]
theorem signDiag_apply (R : Type*) [Zero R] [One R] [Neg R] {E : Type*} [DecidableEq E]
    (S : Finset E) (i j : E) :
    signDiag R S i j = if i = j then (if i ∈ S then -1 else 1) else 0 := by
  simp [signDiag_def, Matrix.diagonal_apply]

/-- `signDiag R S` is symmetric. -/
@[simp]
theorem signDiag_transpose (R : Type*) [Zero R] [One R] [Neg R] {E : Type*} [DecidableEq E]
    (S : Finset E) : (signDiag R S)ᵀ = signDiag R S := by simp [signDiag_def]

/-- `signDiag R S` squares to the identity matrix. -/
@[simp]
theorem signDiag_mul_self {E R : Type*} [Fintype E] [DecidableEq E] [Ring R] (S : Finset E) :
    signDiag R S * signDiag R S = 1 := by
  rw [signDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := E) (α := R) with i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The determinant of `signDiag R S` is a unit over any commutative ring. -/
theorem isUnit_det_signDiag {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    (S : Finset E) : IsUnit (signDiag R S).det :=
  IsUnit.of_mul_eq_one (signDiag R S).det <| by
    rw [← Matrix.det_mul, signDiag_mul_self, Matrix.det_one]

/-- Simultaneous multiplication of rows in `S` by `-1` and columns in `S` by `-1`. -/
def matrixNegSet {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) (S : Finset E) :
    Matrix E E R :=
  Matrix.of fun i j ↦
    if j ∈ S then -(if i ∈ S then -A i j else A i j) else if i ∈ S then -A i j else A i j

/-- Definitional expansion of `matrixNegSet`. -/
theorem matrixNegSet_def {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) (S : Finset E) :
    matrixNegSet A S = Matrix.of fun i j ↦
      if j ∈ S then -(if i ∈ S then -A i j else A i j)
      else if i ∈ S then -A i j else A i j := by rfl

/-- Entrywise evaluation of `matrixNegSet` over a type with involutive negation. -/
@[simp]
theorem matrixNegSet_apply {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (S : Finset E) (i j : E) :
    matrixNegSet A S i j = if (i ∈ S) = (j ∈ S) then A i j else -A i j := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [matrixNegSet_def, hi, hj]

/-- Multiplicative sign-factor formula for `matrixNegSet` over a ring. -/
theorem matrixNegSet_apply_mul {E R : Type*} [DecidableEq E] [Ring R]
    (A : Matrix E E R) (S : Finset E) (i j : E) :
    matrixNegSet A S i j =
      (if i ∈ S then (-1 : R) else 1) * (if j ∈ S then (-1 : R) else 1) * A i j := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Diagonal congruence representation `matrixNegSet A S = signDiag R S * A * signDiag R S`. -/
theorem matrixNegSet_eq_signDiag_mul {E R : Type*} [Fintype E] [DecidableEq E] [Ring R]
    (A : Matrix E E R) (S : Finset E) :
    matrixNegSet A S = signDiag R S * A * signDiag R S := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [signDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

/-- Sign-flipping on the empty set leaves a matrix unchanged. -/
@[simp]
theorem matrixNegSet_empty {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) :
    matrixNegSet A ∅ = A := by ext i j; simp [matrixNegSet_def]

/-- Sequential sign flips compose via symmetric difference of index sets. -/
@[simp]
theorem matrixNegSet_symmDiff {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (S T : Finset E) :
    matrixNegSet (matrixNegSet A S) T = matrixNegSet A (symmDiff S T) := by
  ext i j
  by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
    by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
    simp [Finset.mem_symmDiff, hiS, hjS, hiT, hjT]

/-- Sign-flipping twice on the same set restores the original matrix. -/
theorem matrixNegSet_self {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (S : Finset E) : matrixNegSet (matrixNegSet A S) S = A := by simp

/-- Transposition commutes with `matrixNegSet`. -/
@[simp]
theorem matrixNegSet_transpose {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (S : Finset E) : (matrixNegSet A S)ᵀ = matrixNegSet Aᵀ S := by
  ext i j; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Negation commutes with `matrixNegSet`. -/
@[simp]
theorem matrixNegSet_neg {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (S : Finset E) : matrixNegSet (-A) S = -matrixNegSet A S := by
  ext i j; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Diagonal congruence formula for `matrixNegSet A S + 1`. -/
@[simp]
theorem matrixNegSet_add_one {E R : Type*} [Fintype E] [DecidableEq E] [Ring R]
    (A : Matrix E E R) (S : Finset E) :
    matrixNegSet A S + 1 = signDiag R S * (A + 1) * signDiag R S := by
  rw [matrixNegSet_eq_signDiag_mul, mul_add, add_mul, mul_one, signDiag_mul_self]

/-- Sign-flipping a single row `i` and column `i` by `-1`. -/
def matrixNegSingle {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) (i : E) :
    Matrix E E R := matrixNegSet A {i}

/-- Definitional expansion of `matrixNegSingle`. -/
theorem matrixNegSingle_def {E R : Type*} [DecidableEq E] [Neg R] (A : Matrix E E R) (i : E) :
    matrixNegSingle A i = matrixNegSet A {i} := by rfl

/-- Entrywise evaluation of `matrixNegSingle`. -/
@[simp]
theorem matrixNegSingle_apply {E R : Type*} [DecidableEq E] [InvolutiveNeg R]
    (A : Matrix E E R) (i x y : E) :
    matrixNegSingle A i x y = if (x = i) = (y = i) then A x y else -A x y := by
  simp [matrixNegSingle_def]

/-- Sign-flipping rows and columns in `S` preserves `rowCokernel (A + 1)`. -/
noncomputable def rowCokernelMatrixNegSetAddOneEquiv {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℤ) (S : Finset E) :
    rowCokernel (matrixNegSet A S + 1) ≃+ rowCokernel (A + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by rw [matrixNegSet_add_one])).trans
    (rowCokernelEquivOfUnitMul (isUnit_det_signDiag S) (isUnit_det_signDiag S))

/-- Principal unimodularity is preserved under `matrixNegSet`. -/
theorem isPrincipallyUnimodular_matrixNegSet_iff {E R : Type*} [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (S : Finset E) :
    IsPrincipallyUnimodular (matrixNegSet A S) ↔ IsPrincipallyUnimodular A := by
  have hsub : ∀ (B : Matrix E E R) (X : Finset E), finsetSubmatrix (matrixNegSet B S) X =
      signDiag R (Finset.univ.filter fun x : {x : E // x ∈ X} ↦ x.1 ∈ S) * finsetSubmatrix B X *
        signDiag R (Finset.univ.filter fun x : {x : E // x ∈ X} ↦ x.1 ∈ S) := fun B X ↦ by
    ext i j
    rw [finsetSubmatrix_apply, matrixNegSet_apply_mul]
    simp only [signDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, finsetSubmatrix_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    ring
  have hdet_eq : ∀ (B : Matrix E E R) (X : Finset E),
      (finsetSubmatrix (matrixNegSet B S) X).det = (finsetSubmatrix B X).det := fun B X ↦ by
    rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      signDiag_mul_self, Matrix.det_one, one_mul]
  simp only [isPrincipallyUnimodular_iff, isUnimodularMatrix_iff, hdet_eq]

/-! ### 2. Two-element skew-symmetric pivot `skewPivot` -/

/-- The two-element skew-symmetric pivot `A * {e, f}` of `A` about `e` and `f` (returning `A` when
`e = f`). -/
def skewPivot {E R : Type*} [DecidableEq E] [CommRing R] (A : Matrix E E R) (e f : E) :
    Matrix E E R :=
  if e = f then A
  else Matrix.of fun i j ↦
    if i = e then if j = e then 0 else if j = f then -A e f else -A e f * A f j
    else if i = f then if j = e then A e f else if j = f then 0 else A e f * A e j
    else if j = e then A e f * A f i else if j = f then -A e f * A e i
    else A i j + A e f * (A f i * A e j - A e i * A f j)

/-- Definitional expansion of `skewPivot`. -/
theorem skewPivot_def {E R : Type*} [DecidableEq E] [CommRing R] (A : Matrix E E R) (e f : E) :
    skewPivot A e f =
      if e = f then A
      else Matrix.of fun i j ↦
        if i = e then if j = e then 0 else if j = f then -A e f else -A e f * A f j
        else if i = f then if j = e then A e f else if j = f then 0 else A e f * A e j
        else if j = e then A e f * A f i else if j = f then -A e f * A e i
        else A i j + A e f * (A f i * A e j - A e i * A f j) := by rfl

/-- Pivoting on a repeated index `(e, e)` is the identity. -/
@[simp]
theorem skewPivot_self {E R : Type*} [DecidableEq E] [CommRing R] (A : Matrix E E R) (e : E) :
    skewPivot A e e = A := by simp [skewPivot_def]

/-- Entrywise expansion of `skewPivot A e f` when `e ≠ f`. -/
theorem skewPivot_apply_of_ne {E R : Type*} [DecidableEq E] [CommRing R]
    (A : Matrix E E R) {e f : E} (hef : e ≠ f) (i j : E) :
    skewPivot A e f i j =
      if i = e then if j = e then 0 else if j = f then -A e f else -A e f * A f j
      else if i = f then if j = e then A e f else if j = f then 0 else A e f * A e j
      else if j = e then A e f * A f i else if j = f then -A e f * A e i
      else A i j + A e f * (A f i * A e j - A e i * A f j) := by
  simp [skewPivot_def, hef]

/-- Ring homomorphisms commute with `skewPivot`. -/
theorem map_skewPivot {E R S : Type*} [DecidableEq E] [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Matrix E E R) (e f : E) :
    (skewPivot A e f).map φ = skewPivot (A.map φ) e f := by
  by_cases hef : e = f
  · subst hef; simp
  · ext i j; simp only [Matrix.map_apply, skewPivot_apply_of_ne _ hef]; split_ifs <;> simp

/-- Reindexing rows and columns by an equivalence commutes with `skewPivot`. -/
theorem skewPivot_submatrix_equiv {E₁ E₂ R : Type*} [DecidableEq E₁] [DecidableEq E₂]
    [CommRing R] (σ : E₁ ≃ E₂) (A : Matrix E₂ E₂ R) (e f : E₁) :
    skewPivot (A.submatrix σ σ) e f = (skewPivot A (σ e) (σ f)).submatrix σ σ := by
  by_cases hef : e = f
  · subst hef; simp
  · have hσef : σ e ≠ σ f := σ.injective.ne hef
    ext i j
    simp [skewPivot_apply_of_ne _ hef, skewPivot_apply_of_ne _ hσef, σ.apply_eq_iff_eq]

/-- For a skew-symmetric matrix `A`, `skewPivot A e f` is symmetric in `e` and `f`. -/
theorem skewPivot_comm {E R : Type*} [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (e f : E) :
    skewPivot A e f = skewPivot A f e := by
  have hfe : A f e = -A e f := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew e) f
  by_cases hef : e = f
  · subst hef; rfl
  · have hfe_ne : f ≠ e := Ne.symm hef
    ext i j
    rw [skewPivot_apply_of_ne _ hef, skewPivot_apply_of_ne _ hfe_ne, hfe]
    by_cases hie : i = e <;> by_cases hif : i = f <;>
      by_cases hje : j = e <;> by_cases hjf : j = f
    all_goals try (rw [hie] at hif; exact absurd hif hef)
    all_goals try (rw [hje] at hjf; exact absurd hjf hef)
    all_goals simp only [hie, hif, hje, hjf, hef, hfe_ne, ↓reduceIte]
    all_goals ring

/-- If `A` is skew-symmetric with zero diagonal, then `skewPivot A e f` is skew-symmetric with zero
diagonal. -/
theorem skewPivot_skewSymm {E R : Type*} [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) (e f : E) :
    (skewPivot A e f)ᵀ = -skewPivot A e f ∧ ∀ i, skewPivot A e f i i = 0 := by
  by_cases hef : e = f
  · subst hef; exact ⟨by simpa using hSkew, by simpa using hdiag⟩
  · have hfe_ne : f ≠ e := Ne.symm hef
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i j
      have hij : A j i = -A i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew i) j
      rw [Matrix.transpose_apply, Matrix.neg_apply,
        skewPivot_apply_of_ne _ hef, skewPivot_apply_of_ne _ hef]
      by_cases hie : i = e <;> by_cases hif : i = f <;>
        by_cases hje : j = e <;> by_cases hjf : j = f
      all_goals try (rw [hie] at hif; exact absurd hif hef)
      all_goals try (rw [hje] at hjf; exact absurd hjf hef)
      all_goals simp only [hie, hif, hje, hjf, hfe_ne, ↓reduceIte, hij]
      all_goals ring
    · rw [skewPivot_apply_of_ne _ hef]
      by_cases hie : i = e
      · simp [hie]
      · by_cases hif : i = f
        · rw [hif]; simp [hfe_ne]
        · simp only [hie, hif, ↓reduceIte, hdiag i]; ring

/-- If `A` is skew-symmetric with zero diagonal, `e ≠ f`, and `A e f ^ 2 = 1`, then `skewPivot`
about `(e, f)` is an involution. -/
theorem skewPivot_skewPivot {E R : Type*} [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    {e f : E} (hef : e ≠ f) (hz : A e f ^ 2 = 1) :
    skewPivot (skewPivot A e f) e f = A := by
  have hfe_ne : f ≠ e := Ne.symm hef
  ext i j
  have hskew : ∀ x y, A y x = -A x y := fun x y ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew x) y
  let B := skewPivot A e f
  change skewPivot B e f i j = A i j
  rw [skewPivot_apply_of_ne B hef]
  have hbef : B e f = -A e f := by simp [B, skewPivot_apply_of_ne A hef, hfe_ne]
  by_cases hie : i = e <;> by_cases hif : i = f <;>
    by_cases hje : j = e <;> by_cases hjf : j = f
  all_goals try (rw [hie] at hif; exact absurd hif hef)
  all_goals try (rw [hje] at hjf; exact absurd hjf hef)
  · rw [hie, hje]; simp [hdiag]
  · rw [hie, hjf]; simp [hfe_ne, hbef]
  · rw [hie]
    simp only [↓reduceIte, hje, hjf, hbef, B, skewPivot_apply_of_ne A hef, hfe_ne]
    linear_combination A e j * hz
  · rw [hif, hje]; simp [hfe_ne, hbef, hskew e f]
  · rw [hif, hjf]; simp [hfe_ne, hdiag]
  · rw [hif]
    simp only [hfe_ne, ↓reduceIte, hje, hjf, hbef, B, skewPivot_apply_of_ne A hef]
    linear_combination A f j * hz
  · rw [hje]
    simp only [hie, hif, ↓reduceIte, hbef, B, skewPivot_apply_of_ne A hef, hfe_ne, hskew e i]
    linear_combination -A e i * hz
  · rw [hjf]
    simp only [hie, hif, hfe_ne, ↓reduceIte, hbef, B, skewPivot_apply_of_ne A hef, hskew f i]
    linear_combination -A f i * hz
  · simp only [hie, hif, hje, hjf, ↓reduceIte, hbef, B, skewPivot_apply_of_ne A hef, hfe_ne]
    linear_combination -A e f * (A f i * A e j - A e i * A f j) * hz

/-- Sign-flipping on any subset `S` commutes with `skewPivot`. -/
theorem skewPivot_matrixNegSet {E R : Type*} [DecidableEq E] [CommRing R]
    (A : Matrix E E R) (S : Finset E) (e f : E) :
    skewPivot (matrixNegSet A S) e f = matrixNegSet (skewPivot A e f) S := by
  by_cases hef : e = f
  · subst hef; simp
  · ext i j
    let s : E → R := fun x ↦ if x ∈ S then -1 else 1
    have hs2 : ∀ x, s x ^ 2 = 1 := fun x ↦ by dsimp [s]; by_cases hx : x ∈ S <;> simp [hx]
    let B := matrixNegSet A S
    have hB : ∀ x y, B x y = s x * s y * A x y := fun x y ↦ matrixNegSet_apply_mul A S x y
    change skewPivot B e f i j = matrixNegSet (skewPivot A e f) S i j
    rw [skewPivot_apply_of_ne B hef, matrixNegSet_apply_mul, skewPivot_apply_of_ne A hef]
    change _ = s i * s j * _
    simp only [hB]
    by_cases hie : i = e <;> by_cases hif : i = f <;>
      by_cases hje : j = e <;> by_cases hjf : j = f
    all_goals try (rw [hie] at hif; exact absurd hif hef)
    all_goals try (rw [hje] at hjf; exact absurd hjf hef)
    all_goals try rw [hie]
    all_goals try rw [hif]
    all_goals try rw [hje]
    all_goals try rw [hjf]
    all_goals simp only [Ne.symm hef, hie, hif, hje, hjf, ↓reduceIte]
    · ring
    · ring
    · linear_combination -s e * s j * A e f * A f j * hs2 f
    · ring
    · ring
    · linear_combination s f * s j * A e f * A e j * hs2 e
    · linear_combination s i * s e * A e f * A f i * hs2 f
    · linear_combination -s i * s f * A e f * A e i * hs2 e
    · linear_combination
        s i * s j * A e f * (A f i * A e j - A e i * A f j) * (s e ^ 2 * hs2 f + hs2 e)

/-- Sign-flipping a single index `i` commutes with `skewPivot`. -/
theorem skewPivot_matrixNegSingle {E R : Type*} [DecidableEq E] [CommRing R]
    (A : Matrix E E R) (i e f : E) :
    skewPivot (matrixNegSingle A i) e f = matrixNegSingle (skewPivot A e f) i :=
  skewPivot_matrixNegSet A {i} e f

/-- Swapping two indices disjoint from `{e, f}` commutes with `skewPivot`. -/
theorem skewPivot_matrixSwap_of_ne {E R : Type*} [DecidableEq E] [CommRing R]
    (A : Matrix E E R) {i j e f : E}
    (hie : i ≠ e) (hif : i ≠ f) (hje : j ≠ e) (hjf : j ≠ f) :
    skewPivot (matrixSwap A i j) e f = matrixSwap (skewPivot A e f) i j := by
  rw [matrixSwap_def, skewPivot_submatrix_equiv, Equiv.swap_apply_of_ne_of_ne hie.symm hje.symm,
    Equiv.swap_apply_of_ne_of_ne hif.symm hjf.symm, ← matrixSwap_def]

/-- Swapping `e` and `f` commutes with `skewPivot A e f` for skew-symmetric `A`. -/
theorem skewPivot_matrixSwap_self {E R : Type*} [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (e f : E) :
    skewPivot (matrixSwap A e f) e f = matrixSwap (skewPivot A e f) e f := by
  have hSkewSwap : (matrixSwap A e f)ᵀ = -matrixSwap A e f := by
    rw [matrixSwap_transpose, hSkew, matrixSwap_neg]
  rw [skewPivot_comm hSkewSwap, matrixSwap_def, skewPivot_submatrix_equiv,
    Equiv.swap_apply_right, Equiv.swap_apply_left, ← matrixSwap_def]

/-- Exact behavior of `skewPivot` under matrix negation when `e ≠ f`: negating `A` before pivoting
differs from negating `skewPivot A e f` by sign-flipping `{e, f}`. -/
theorem skewPivot_neg {E R : Type*} [DecidableEq E] [CommRing R]
    (A : Matrix E E R) {e f : E} (hef : e ≠ f) :
    skewPivot (-A) e f = matrixNegSet (-skewPivot A e f) {e, f} := by
  ext i j
  let B : Matrix E E R := -A
  let C : Matrix E E R := -skewPivot A e f
  change skewPivot B e f i j = matrixNegSet C {e, f} i j
  rw [skewPivot_apply_of_ne B hef, matrixNegSet_apply]
  have hB : ∀ x y, B x y = -A x y := fun _ _ ↦ rfl
  have hC : C i j = -skewPivot A e f i j := rfl
  simp only [hB, hC, skewPivot_apply_of_ne A hef]
  by_cases hie : i = e <;> by_cases hif : i = f <;>
    by_cases hje : j = e <;> by_cases hjf : j = f
  all_goals try (rw [hie] at hif; exact absurd hif hef)
  all_goals try (rw [hje] at hjf; exact absurd hjf hef)
  all_goals simp only [hie, hif, hje, hjf, hef, Ne.symm hef, ↓reduceIte, Finset.mem_insert,
    Finset.mem_singleton, or_true, true_or, or_self, eq_iff_iff, true_iff, false_iff,
    not_true_eq_false]
  all_goals ring

/-- Explicit `3 × 3` skew-symmetric `{−1, 0, 1}` matrix showing that `skewPivot (-A) e f` need not
equal `-skewPivot A e f` over `ℤ`. -/
theorem exists_skewSymm_skewPivot_neg_ne :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      Aᵀ = -A ∧ (∀ i, A i i = 0) ∧ A 0 1 = 1 ∧ skewPivot (-A) 0 1 ≠ -skewPivot A 0 1 := by
  refine ⟨!![0, 1, 0; -1, 0, -1; 0, 1, 0], ?_, ?_, rfl, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  · intro h; have h02 := congrFun (congrFun h 0) 2; revert h02; decide

/-- Mixed-vector exchange property of `skewPivot`: if `y = A *ᵥ x` and `A e f ^ 2 = 1` for
skew-symmetric zero-diagonal `A`, then `skewPivot A e f` maps the vector obtained by replacing `x`
with `-y` on `{e, f}` to the vector obtained by replacing `y` with `-x` on `{e, f}`. -/
theorem skewPivot_mulVec_exchange {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    {e f : E} (hef : e ≠ f) (hz : A e f ^ 2 = 1) (x : E → R) :
    skewPivot A e f *ᵥ (fun j ↦ if j = e ∨ j = f then -(A *ᵥ x) j else x j) =
      fun i ↦ if i = e ∨ i = f then -x i else (A *ᵥ x) i := by
  have hfe_ne : f ≠ e := Ne.symm hef
  have hrest : ∀ g : E → R, ∑ j : E, g j = g e + g f + ∑ j ∈ (Finset.univ.erase e).erase f, g j :=
    fun g ↦ by
      have hf : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hfe_ne, Finset.mem_univ f⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ _ hf, add_assoc]
  have hye : (A *ᵥ x) e = A e f * x f + ∑ j ∈ (Finset.univ.erase e).erase f, A e j * x j := by
    change ∑ j : E, A e j * x j = _; rw [hrest]; simp [hdiag e]
  have hyf : (A *ᵥ x) f = -A e f * x e + ∑ j ∈ (Finset.univ.erase e).erase f, A f j * x j := by
    change ∑ j : E, A f j * x j = _
    have hfe : A f e = -A e f := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew e) f
    rw [hrest]; simp [hdiag f, hfe]
  ext i
  change ∑ j : E, skewPivot A e f i j * (if j = e ∨ j = f then -(A *ᵥ x) j else x j) = _
  rw [hrest]
  by_cases hie : i = e
  · subst hie
    have hsum : ∑ j ∈ (Finset.univ.erase i).erase f,
        skewPivot A i f i j * (if j = i ∨ j = f then -(A *ᵥ x) j else x j) =
        -(A i f * ∑ j ∈ (Finset.univ.erase i).erase f, A f j * x j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjf : j ≠ f := Finset.ne_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp only [skewPivot_apply_of_ne _ hef, ↓reduceIte, hjf, hji, or_self]; ring
    rw [hsum]
    simp only [skewPivot_apply_of_ne _ hef, ↓reduceIte, hef, hfe_ne, true_or, or_true, zero_mul,
      zero_add, hyf]
    ring_nf; simp [hz]
  · by_cases hif : i = f
    · subst hif
      have hsum : ∑ j ∈ (Finset.univ.erase e).erase i,
          skewPivot A e i i j * (if j = e ∨ j = i then -(A *ᵥ x) j else x j) =
          A e i * ∑ j ∈ (Finset.univ.erase e).erase i, A e j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hje : j ≠ e := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        simp only [skewPivot_apply_of_ne _ hef, hfe_ne, ↓reduceIte, hji, hje, or_self]; ring
      rw [hsum]
      simp only [skewPivot_apply_of_ne _ hef, hef, hfe_ne, ↓reduceIte, true_or, or_true, zero_mul,
        add_zero, hye]
      ring_nf; simp [hz]
    · have haie : A i e = -A e i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew e) i
      have haif : A i f = -A f i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew f) i
      have hyi : (A *ᵥ x) i =
          -A e i * x e - A f i * x f + ∑ j ∈ (Finset.univ.erase e).erase f, A i j * x j := by
        change ∑ j : E, A i j * x j = _; rw [hrest, haie, haif]; ring
      have hsum : ∑ j ∈ (Finset.univ.erase e).erase f,
          skewPivot A e f i j * (if j = e ∨ j = f then -(A *ᵥ x) j else x j) =
          ∑ j ∈ (Finset.univ.erase e).erase f, A i j * x j +
            A e f * A f i * ∑ j ∈ (Finset.univ.erase e).erase f, A e j * x j -
            A e f * A e i * ∑ j ∈ (Finset.univ.erase e).erase f, A f j * x j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjf : j ≠ f := Finset.ne_of_mem_erase hj
        have hje : j ≠ e := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        simp only [skewPivot_apply_of_ne _ hef, hie, hif, hje, hjf, ↓reduceIte, or_self]; ring
      rw [hsum]
      simp only [skewPivot_apply_of_ne _ hef, hie, hif, hfe_ne, ↓reduceIte, true_or, or_true,
        or_self, hye, hyf, hyi]
      ring_nf; simp [hz]

/-- Symmetric-difference step for mixed-vector pivot exchange across a set `S`. -/
theorem skewPivot_mulVec_symmDiff {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {A : Matrix E E R} (hSkew : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    {e f : E} (hef : e ≠ f) (hz : A e f ^ 2 = 1) {S : Finset E} {x y : E → R}
    (hS : A *ᵥ (fun j ↦ if j ∈ S then -y j else x j) =
      fun i ↦ if i ∈ S then -x i else y i) :
    skewPivot A e f *ᵥ (fun j ↦ if j ∈ symmDiff S {e, f} then -y j else x j) =
      fun i ↦ if i ∈ symmDiff S {e, f} then -x i else y i := by
  let u : E → R := fun j ↦ if j ∈ S then -y j else x j
  have hex := skewPivot_mulVec_exchange hSkew hdiag hef hz u
  rw [hS] at hex
  have hin : (fun j ↦ if j = e ∨ j = f then -(if j ∈ S then -x j else y j) else u j) =
      fun j ↦ if j ∈ symmDiff S {e, f} then -y j else x j := by
    ext j; simp only [u, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  have hout : (fun i ↦ if i = e ∨ i = f then -u i else if i ∈ S then -x i else y i) =
      fun i ↦ if i ∈ symmDiff S {e, f} then -x i else y i := by
    ext i; simp only [u, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  rwa [hin, hout] at hex

/-! ### 3. Schur-complement rank reduction of `skewPivot` over a field -/

private def equivTwoSumCompl {E : Type*} [Fintype E] [DecidableEq E] {e f : E} (hef : e ≠ f) :
    Fin 2 ⊕ {x : E // x ∈ ({e, f} : Finset E)ᶜ} ≃ E where
  toFun | Sum.inl 0 => e | Sum.inl 1 => f | Sum.inr x => x.1
  invFun x :=
    if hxe : x = e then Sum.inl 0
    else if hxf : x = f then Sum.inl 1 else Sum.inr ⟨x, by simp [hxe, hxf]⟩
  left_inv s := by
    rcases s with i | ⟨x, hx⟩
    · fin_cases i <;> simp [hef.symm]
    · have hxe : x ≠ e := by intro h; subst h; simp at hx
      have hxf : x ≠ f := by intro h; subst h; simp at hx
      simp [hxe, hxf]
  right_inv x := by
    by_cases hxe : x = e
    · subst hxe; simp
    · by_cases hxf : x = f
      · subst hxf; simp [hxe]
      · simp [hxe, hxf]

/-- Over any field, pivoting a skew-symmetric zero-diagonal matrix on `(e, f)` with
`A e f ∈ {1, -1}` reduces its rank by `2` upon deleting `{e, f}`. -/
theorem rank_eq_two_add_rank_skewPivot_compl {E F : Type*} [Fintype E] [DecidableEq E] [Field F]
    {A : Matrix E E F} (hSkew : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    {e f : E} (hef : e ≠ f) (hz : A e f = 1 ∨ A e f = -1) :
    A.rank = 2 + (finsetSubmatrix (skewPivot A e f) ({e, f}ᶜ)).rank := by
  let ε := equivTwoSumCompl hef
  let E' := {x : E // x ∈ ({e, f} : Finset E)ᶜ}
  let z : F := A e f
  have hz_sq : z ^ 2 = 1 := by rcases hz with h1 | hm1 <;> simp [z, *]
  have hfe : A f e = -z := by
    simpa [z, Matrix.transpose_apply] using congrFun (congrFun hSkew e) f
  let P : Matrix (Fin 2) (Fin 2) F := !![0, z; -z, 0]
  let Pinv : Matrix (Fin 2) (Fin 2) F := !![0, -z; z, 0]
  let B : Matrix (Fin 2) E' F := Matrix.of fun i j ↦ if i = 0 then A e j.1 else A f j.1
  let C : Matrix E' (Fin 2) F := Matrix.of fun i j ↦ if j = 0 then A i.1 e else A i.1 f
  let D : Matrix E' E' F := finsetSubmatrix A ({e, f}ᶜ)
  have hsub : A.submatrix ε ε = Matrix.fromBlocks P B C D := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [ε, equivTwoSumCompl, P, z, hdiag, hfe]
    · fin_cases i <;> simp [ε, equivTwoSumCompl, B]
    · fin_cases j <;> simp [ε, equivTwoSumCompl, C]
    · simp [ε, equivTwoSumCompl, D]
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv] <;> linear_combination hz_sq
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv] <;> linear_combination hz_sq
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hP_inv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  have hSchur : D - C * P⁻¹ * B = finsetSubmatrix (skewPivot A e f) ({e, f}ᶜ) := by
    rw [hP_inv]; ext i j
    have hie : i.1 ≠ e := by intro h; have hi := i.2; simp [h] at hi
    have hif : i.1 ≠ f := by intro h; have hi := i.2; simp [h] at hi
    have hje : j.1 ≠ e := by intro h; have hj := j.2; simp [h] at hj
    have hjf : j.1 ≠ f := by intro h; have hj := j.2; simp [h] at hj
    have haie : A i.1 e = -A e i.1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew e) i.1
    have haif : A i.1 f = -A f i.1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew f) i.1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, C, Pinv, B, D,
      finsetSubmatrix_apply, skewPivot_apply_of_ne _ hef, hie, hif, hje, hjf, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_ne_zero, haie, haif, z]
    ring
  rw [← Matrix.rank_submatrix A ε ε, hsub,
    Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B C D hP_unit, hSchur]
  simp

/-! ### 4. Unimodular invariance of `rowCokernel (A + 1)` under `skewPivot` -/

private noncomputable def rowCokernelSkewPivotAddOneEquivOfEqOne {E : Type*}
    [Fintype E] [DecidableEq E] {A : Matrix E E ℤ} {e f : E}
    (hSkew : Aᵀ = -A) (hef : e ≠ f) (hz : A e f = 1) :
    rowCokernel (skewPivot A e f + 1) ≃+ rowCokernel (A + 1) := by
  have hfe_ne : f ≠ e := Ne.symm hef
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by
    have hii : A i i = -A i i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew i) i
    omega
  have hfe : A f e = -1 := by
    simpa [Matrix.transpose_apply, hz] using congrFun (congrFun hSkew e) f
  let ε := equivTwoSumCompl hef
  let E' := {x : E // x ∈ ({e, f} : Finset E)ᶜ}
  have hne_ef : ∀ x : E', x.1 ≠ e ∧ x.1 ≠ f := fun x ↦
    ⟨by intro h; have hx := x.2; simp [h] at hx, by intro h; have hx := x.2; simp [h] at hx⟩
  let P₀ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Matrix.fromBlocks !![(0 : ℤ), 1; 1, 0] 0 0 1
  let Dneg : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ :=
    Matrix.fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 1
  let L : Matrix E' (Fin 2) ℤ := Matrix.of fun g i ↦ if i = 0 then -A e g.1 else A e g.1
  let K : Matrix (Fin 2) E' ℤ := Matrix.of fun _ h ↦ -A e h.1
  let U₁ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Matrix.fromBlocks 1 0 L 1
  let V₁ : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Matrix.fromBlocks 1 K 0 1
  let U : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := Dneg * U₁ * P₀
  let V : Matrix (Fin 2 ⊕ E') (Fin 2 ⊕ E') ℤ := P₀ * V₁ * Dneg
  have hP₀_det : P₀.det = -1 := by simp [P₀, Matrix.det_fin_two]
  have hDneg_det : Dneg.det = 1 := by simp [Dneg, Matrix.det_fin_two]
  have hU_unit : IsUnit U.det := by simp [U, U₁, Matrix.det_mul, hP₀_det, hDneg_det]
  have hV_unit : IsUnit V.det := by simp [V, V₁, Matrix.det_mul, hP₀_det, hDneg_det]
  let B : Matrix (Fin 2) E' ℤ := Matrix.of fun i h ↦ if i = 0 then A e h.1 else A f h.1
  let D₁ : Matrix E' E' ℤ := finsetSubmatrix (A + 1) ({e, f}ᶜ)
  have hM₀ : (A + 1).submatrix ε ε = Matrix.fromBlocks !![(1 : ℤ), 1; -1, 1] B (-Bᵀ) D₁ := by
    ext (i | g) (j | h)
    · fin_cases i <;> fin_cases j <;> simp [ε, equivTwoSumCompl, hef, hfe_ne, hdiag, hz, hfe]
    · obtain ⟨hhe, hhf⟩ := hne_ef h
      fin_cases i <;> simp [ε, equivTwoSumCompl, B, Matrix.one_apply_ne hhe.symm,
        Matrix.one_apply_ne hhf.symm]
    · obtain ⟨hge, hgf⟩ := hne_ef g
      have hage : A g.1 e = -A e g.1 := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew e) g.1
      have hagf : A g.1 f = -A f g.1 := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew f) g.1
      fin_cases j <;> simp [ε, equivTwoSumCompl, B, hage, hagf,
        Matrix.one_apply_ne hge, Matrix.one_apply_ne hgf]
    · simp [ε, equivTwoSumCompl, D₁]
  have hmul : U * (A + 1).submatrix ε ε * V = (skewPivot A e f + 1).submatrix ε ε := by
    have hassoc : U * (A + 1).submatrix ε ε * V =
        Dneg * (U₁ * ((P₀ * (A + 1).submatrix ε ε * P₀) * V₁)) * Dneg := by
      dsimp only [U, V]; simp only [Matrix.mul_assoc]
    rw [hassoc, hM₀]
    simp only [P₀, U₁, V₁, Dneg, Matrix.fromBlocks_multiply, one_mul, mul_one]
    ext (i | g) (j | h)
    · fin_cases i <;> fin_cases j <;>
        simp [ε, equivTwoSumCompl, skewPivot_apply_of_ne _ hef, hef, hfe_ne, hz]
    · obtain ⟨hhe, hhf⟩ := hne_ef h
      fin_cases i <;>
        simp [ε, equivTwoSumCompl, skewPivot_apply_of_ne _ hef, hfe_ne, hz, hhe, hhf,
          Matrix.one_apply_ne hhe.symm, Matrix.one_apply_ne hhf.symm, B, K,
          Matrix.vecHead, Matrix.vecTail]
    · obtain ⟨hge, hgf⟩ := hne_ef g
      fin_cases j <;>
        simp [ε, equivTwoSumCompl, skewPivot_apply_of_ne _ hef, hfe_ne, hz, hge, hgf,
          Matrix.one_apply_ne hge, Matrix.one_apply_ne hgf, B, L, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    · obtain ⟨hge, hgf⟩ := hne_ef g
      obtain ⟨hhe, hhf⟩ := hne_ef h
      simp [ε, equivTwoSumCompl, skewPivot_apply_of_ne _ hef, hge, hgf, hhe, hhf, hz, D₁,
        finsetSubmatrix_apply, B, K, L, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
      ring
  exact (rowCokernelEquivSubmatrix ε (skewPivot A e f + 1)).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [← hmul])).trans <|
      (rowCokernelEquivOfUnitMul hU_unit hV_unit).trans (rowCokernelEquivSubmatrix ε (A + 1))

/-- Unimodular invariance of `rowCokernel (A + 1)` under two-element skew-symmetric pivoting when
`A e f = ±1`. -/
noncomputable def rowCokernelSkewPivotAddOneEquiv {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℤ} {e f : E} (hSkew : Aᵀ = -A) (hef : e ≠ f) (hz : A e f = 1 ∨ A e f = -1) :
    rowCokernel (skewPivot A e f + 1) ≃+ rowCokernel (A + 1) :=
  if hz1 : A e f = 1 then
    rowCokernelSkewPivotAddOneEquivOfEqOne hSkew hef hz1
  else
    let A₁ := matrixNegSingle A f
    have hzm1 : A e f = -1 := hz.resolve_left hz1
    have hSkew₁ : A₁ᵀ = -A₁ := by simp [A₁, matrixNegSingle_def, hSkew]
    have hz₁ : A₁ e f = 1 := by simp [A₁, hef, hzm1]
    have hpiv : skewPivot A₁ e f = matrixNegSingle (skewPivot A e f) f :=
      skewPivot_matrixNegSingle A f e f
    (rowCokernelMatrixNegSetAddOneEquiv (skewPivot A e f) {f}).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq (by rw [← matrixNegSingle_def, ← hpiv])).trans <|
        (rowCokernelSkewPivotAddOneEquivOfEqOne hSkew₁ hef hz₁).trans
          (rowCokernelMatrixNegSetAddOneEquiv A {f})

/-! ### 5. Binary (`ZMod 2`) pivot row-space/kernel invariance and divisibility -/

/-- Binary two-element pivot `M * {e, f}` over `ZMod 2`. -/
def binaryPivot {E : Type*} [DecidableEq E] (M : Matrix E E (ZMod 2)) (e f : E) :
    Matrix E E (ZMod 2) := skewPivot M e f

/-- Definitional expansion of `binaryPivot`. -/
theorem binaryPivot_def {E : Type*} [DecidableEq E] (M : Matrix E E (ZMod 2)) (e f : E) :
    binaryPivot M e f = skewPivot M e f := by rfl

/-- Reducing an integer `skewPivot` modulo `2` yields the `binaryPivot` of the mod-`2` matrix. -/
theorem map_intCast_skewPivot_zmod2 {E : Type*} [DecidableEq E] (A : Matrix E E ℤ) (e f : E) :
    (skewPivot A e f).map (Int.castRingHom (ZMod 2)) =
      binaryPivot (A.map (Int.castRingHom (ZMod 2))) e f :=
  map_skewPivot (Int.castRingHom (ZMod 2)) A e f

/-- `Int.cast` normal-form simp lemma for reducing an integer `skewPivot` modulo `2`. -/
@[simp]
theorem map_intCast_skewPivot_zmod2_coe {E : Type*} [DecidableEq E] (A : Matrix E E ℤ) (e f : E) :
    (skewPivot A e f).map (Int.cast : ℤ → ZMod 2) =
      binaryPivot (A.map (Int.cast : ℤ → ZMod 2)) e f := by
  simpa using map_intCast_skewPivot_zmod2 A e f

/-- Over `ZMod 2`, `binaryPivot` preserves symmetry and zero diagonal. -/
theorem binaryPivot_symm_and_diag {E : Type*} [DecidableEq E]
    {M : Matrix E E (ZMod 2)} (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) (e f : E) :
    (binaryPivot M e f)ᵀ = binaryPivot M e f ∧ ∀ i, binaryPivot M e f i i = 0 := by
  have hSkew : Mᵀ = -M := by rw [hSymm]; ext i j; exact (CharTwo.neg_eq _).symm
  obtain ⟨hT, hd⟩ := skewPivot_skewSymm hSkew hdiag e f
  refine ⟨?_, hd⟩
  rw [binaryPivot_def, hT]; ext i j; exact CharTwo.neg_eq _

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma span_range_one_add_binaryPivot_le {E : Type*} [DecidableEq E]
    {M : Matrix E E (ZMod 2)} (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0)
    {e f : E} (hef : e ≠ f) (hne : M e f ≠ 0) :
    Submodule.span (ZMod 2) (Set.range fun i j ↦ (1 + binaryPivot M e f) i j) ≤
      Submodule.span (ZMod 2) (Set.range fun i j ↦ (1 + M) i j) := by
  have hfe_ne : f ≠ e := Ne.symm hef
  have hm1 : M e f = 1 := zmod2_eq_one_of_ne_zero hne
  have hfe : M f e = 1 := by
    simpa [Matrix.transpose_apply, hm1] using congrFun (congrFun hSymm e) f
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change (fun j ↦ (1 + binaryPivot M e f) i j) ∈ _
  by_cases hie : i = e
  · have hrow : (fun j ↦ (1 + binaryPivot M e f) i j) = fun j ↦ (1 + M) f j := by
      ext j; rw [hie]
      by_cases hje : j = e
      · rw [hje]; simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hfe_ne, hfe]
      · by_cases hjf : j = f
        · rw [hjf]
          simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hfe_ne, Matrix.one_apply_ne hef,
            hm1, hdiag]
        · simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hje, hjf, hm1,
            Matrix.one_apply_ne (Ne.symm hje), Matrix.one_apply_ne (Ne.symm hjf)]
    exact hrow ▸ Submodule.subset_span ⟨f, rfl⟩
  · by_cases hif : i = f
    · have hrow : (fun j ↦ (1 + binaryPivot M e f) i j) = fun j ↦ (1 + M) e j := by
        ext j; rw [hif]
        by_cases hje : j = e
        · rw [hje]
          simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hfe_ne, Matrix.one_apply_ne hfe_ne,
            hm1, hdiag]
        · by_cases hjf : j = f
          · rw [hjf]
            simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hfe_ne, Matrix.one_apply_ne hef,
              hm1]
          · simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, hfe_ne, hje, hjf, hm1,
              Matrix.one_apply_ne (Ne.symm hje), Matrix.one_apply_ne (Ne.symm hjf)]
      exact hrow ▸ Submodule.subset_span ⟨e, rfl⟩
    · have hrow : (fun j ↦ (1 + binaryPivot M e f) i j) =
          (fun j ↦ (1 + M) i j) + M e i • (fun j ↦ (1 + M) f j) +
            M f i • (fun j ↦ (1 + M) e j) := by
        have haie : M i e = M e i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm e) i
        have haif : M i f = M f i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm f) i
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, binaryPivot_def,
          skewPivot_apply_of_ne _ hef, hie, hif, ↓reduceIte, hm1]
        by_cases hje : j = e
        · rw [hje]
          simp only [↓reduceIte, Matrix.one_apply_ne hie, Matrix.one_apply_ne hfe_ne,
            Matrix.one_apply_eq, hfe, hdiag, haie, mul_one, one_mul, zero_add, add_zero]
          generalize M e i = a; generalize M f i = b; revert a b; decide
        · by_cases hjf : j = f
          · rw [hjf]
            simp only [hfe_ne, ↓reduceIte, Matrix.one_apply_ne hif, Matrix.one_apply_ne hef,
              Matrix.one_apply_eq, hdiag, haif, hm1, mul_one, zero_add, add_zero, CharTwo.neg_eq,
              one_mul]
            generalize M e i = a; generalize M f i = b; revert a b; decide
          · simp only [hje, hjf, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hje),
              Matrix.one_apply_ne (Ne.symm hjf), zero_add, one_mul, CharTwo.sub_eq_add]
            ring
      exact hrow ▸ Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))

/-- For a symmetric zero-diagonal matrix `M` over `ZMod 2` with `e ≠ f` and `M e f ≠ 0`, the binary
row spaces of `1 + binaryPivot M e f` and `1 + M` coincide. -/
theorem span_range_one_add_binaryPivot_eq {E : Type*} [DecidableEq E]
    {M : Matrix E E (ZMod 2)} (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0)
    {e f : E} (hef : e ≠ f) (hne : M e f ≠ 0) :
    Submodule.span (ZMod 2) (Set.range fun i j ↦ (1 + binaryPivot M e f) i j) =
      Submodule.span (ZMod 2) (Set.range fun i j ↦ (1 + M) i j) := by
  have hm1 : M e f = 1 := zmod2_eq_one_of_ne_zero hne
  have hSkew : Mᵀ = -M := by rw [hSymm]; ext i j; exact (CharTwo.neg_eq _).symm
  obtain ⟨hSymm', hdiag'⟩ := binaryPivot_symm_and_diag hSymm hdiag e f
  have hne' : binaryPivot M e f e f ≠ 0 := by
    simp [binaryPivot_def, skewPivot_apply_of_ne _ hef, Ne.symm hef, hm1]
  have hinv : binaryPivot (binaryPivot M e f) e f = M :=
    skewPivot_skewPivot hSkew hdiag hef (by simp [hm1])
  exact le_antisymm (span_range_one_add_binaryPivot_le hSymm hdiag hef hne)
    (by simpa [hinv] using span_range_one_add_binaryPivot_le hSymm' hdiag' hef hne')

/-- Equivalent `LinearMap.range` formulation of binary row-space invariance under `binaryPivot`. -/
theorem range_transpose_one_add_binaryPivot_mulVecLin {E : Type*} [Fintype E] [DecidableEq E]
    {M : Matrix E E (ZMod 2)} (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0)
    {e f : E} (hef : e ≠ f) (hne : M e f ≠ 0) :
    LinearMap.range (1 + binaryPivot M e f)ᵀ.mulVecLin =
      LinearMap.range (1 + M)ᵀ.mulVecLin := by
  have hspan : ∀ R : Matrix E E (ZMod 2), LinearMap.range Rᵀ.mulVecLin =
      Submodule.span (ZMod 2) (Set.range fun i j ↦ R i j) := fun R ↦ by
    apply le_antisymm
    · rintro v ⟨x, rfl⟩
      have hx : Rᵀ.mulVecLin x = ∑ i : E, x i • fun j ↦ R i j := by
        ext j; change (Rᵀ *ᵥ x) j = _
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j; change (Rᵀ *ᵥ Pi.single i 1) j = R i j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  rw [hspan, hspan, span_range_one_add_binaryPivot_eq hSymm hdiag hef hne]

/-- For a symmetric zero-diagonal matrix `M` over `ZMod 2` with `e ≠ f` and `M e f ≠ 0`, the
kernels of `(1 + binaryPivot M e f).mulVecLin` and `(1 + M).mulVecLin` coincide on the nose. -/
theorem ker_one_add_binaryPivot_mulVecLin {E : Type*} [Fintype E] [DecidableEq E]
    {M : Matrix E E (ZMod 2)} (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0)
    {e f : E} (hef : e ≠ f) (hne : M e f ≠ 0) :
    LinearMap.ker (1 + binaryPivot M e f).mulVecLin = LinearMap.ker (1 + M).mulVecLin := by
  ext v
  let φ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ w ⬝ᵥ v
      map_add' := fun x y ↦ by simp [dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [dotProduct, mul_assoc, Finset.mul_sum] }
  have hker_iff : ∀ R : Matrix E E (ZMod 2), v ∈ LinearMap.ker R.mulVecLin ↔
      Submodule.span (ZMod 2) (Set.range fun i j ↦ R i j) ≤ LinearMap.ker φ := fun R ↦ by
    rw [Submodule.span_le, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    exact ⟨by rintro h _ ⟨i, rfl⟩; exact h i, fun h i ↦ h (Set.mem_range_self i)⟩
  rw [hker_iff, hker_iff, span_range_one_add_binaryPivot_eq hSymm hdiag hef hne]

private lemma int_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.prod_insert hat, Finset.prod_insert hat, Int.natAbs_mul, ih]

/-- For any nonsingular integer matrix `B`, the cardinality of its mod-`2` kernel divides the
cardinality of `rowCokernel B`. -/
theorem natCard_ker_zmod2_dvd_natCard_rowCokernel {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E ℤ} (hB : B.det ≠ 0) :
    Nat.card (LinearMap.ker ((B.map (Int.castRingHom (ZMod 2))).mulVecLin)) ∣
      Nat.card (rowCokernel B) := by
  let k := Fintype.card E
  let e : Fin k ≃ E := (Fintype.equivFin E).symm
  obtain ⟨r, hrk, _, U, V, d, _, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form (B.submatrix e e)
  have hU_unit : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have hV_unit : IsUnit (V : Matrix (Fin k) (Fin k) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp V.isUnit
  have hdet_ne : (Matrix.rectDiagonal k k d).det ≠ 0 := by
    rw [← hSNF, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    exact mul_ne_zero (mul_ne_zero hU_unit.ne_zero hB) hV_unit.ne_zero
  have hr_eq : r = k := by
    by_contra hne
    exact hdet_ne <| Matrix.det_eq_zero_of_row_eq_zero ⟨r, Nat.lt_of_le_of_ne hrk hne⟩ fun _ ↦
      Matrix.rectDiagonal_apply_of_ge k k d (le_refl r)
  subst hr_eq
  rw [Matrix.rectDiagonal_eq_diagonal] at hSNF
  have hcard_coker : Nat.card (rowCokernel B) = ∏ i : Fin k, (d i).natAbs := by
    rw [natCard_rowCokernel_of_det_ne_zero hB]
    have hAbs := congrArg (Int.natAbs ∘ Matrix.det) hSNF
    have hU_abs : (U : Matrix (Fin k) (Fin k) ℤ).det.natAbs = 1 :=
      Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp hU_unit)
    have hV_abs : (V : Matrix (Fin k) (Fin k) ℤ).det.natAbs = 1 :=
      Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp hV_unit)
    simpa [Function.comp_apply, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
      Matrix.det_diagonal, Int.natAbs_mul, hU_abs, hV_abs, int_natAbs_prod] using hAbs
  let φ := Int.castRingHom (ZMod 2)
  let B₂ : Matrix E E (ZMod 2) := B.map φ
  let U₂ : Matrix (Fin k) (Fin k) (ZMod 2) := (U : Matrix (Fin k) (Fin k) ℤ).map φ
  let U₂i : Matrix (Fin k) (Fin k) (ZMod 2) := ((U⁻¹ : GL (Fin k) ℤ) : Matrix _ _ ℤ).map φ
  let V₂ : Matrix (Fin k) (Fin k) (ZMod 2) := (V : Matrix (Fin k) (Fin k) ℤ).map φ
  let V₂i : Matrix (Fin k) (Fin k) (ZMod 2) := ((V⁻¹ : GL (Fin k) ℤ) : Matrix _ _ ℤ).map φ
  have hU₂ : U₂i * U₂ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hV₂l : V₂i * V₂ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hV₂r : V₂ * V₂i = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hSNF₂ : U₂ * B₂.submatrix e e * V₂ = Matrix.diagonal (fun i ↦ φ (d i)) := by
    have h := congrArg (Matrix.map · φ) hSNF
    rw [Matrix.map_mul, Matrix.map_mul] at h
    exact h.trans (by ext i j; by_cases hij : i = j <;> simp [hij])
  let eKer : LinearMap.ker B₂.mulVecLin ≃ ∀ i : Fin k, {x : ZMod 2 // φ (d i) * x = 0} :=
    { toFun := fun ⟨x, hx⟩ i ↦ ⟨(V₂i *ᵥ (x ∘ e)) i, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
        have hx' : B₂.submatrix e e *ᵥ (x ∘ e) = 0 := by
          ext j; have hj := congrFun hx (e j)
          simpa [Matrix.mulVec, dotProduct] using
            (e.sum_comp (fun u ↦ B₂ (e j) u * x u)).trans hj
        have hdiag_vec : Matrix.diagonal (fun j ↦ φ (d j)) *ᵥ (V₂i *ᵥ (x ∘ e)) = 0 := by
          rw [← hSNF₂, Matrix.mulVec_mulVec, Matrix.mul_assoc (U₂ * B₂.submatrix e e) V₂ V₂i,
            hV₂r, mul_one, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
        simpa [Matrix.mulVec_diagonal] using congrFun hdiag_vec i⟩
      invFun := fun y ↦ ⟨fun u ↦ (V₂ *ᵥ fun i ↦ (y i).1) (e.symm u), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hy0 : Matrix.diagonal (fun i ↦ φ (d i)) *ᵥ (fun i ↦ (y i).1) = 0 := by
          ext i; simpa [Matrix.mulVec_diagonal] using (y i).2
        have h1 : U₂ *ᵥ (B₂.submatrix e e *ᵥ (V₂ *ᵥ fun i ↦ (y i).1)) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSNF₂, hy0]
        have hBVy : B₂.submatrix e e *ᵥ (V₂ *ᵥ fun i ↦ (y i).1) = 0 := by
          rw [← Matrix.one_mulVec (B₂.submatrix e e *ᵥ _), ← hU₂, ← Matrix.mulVec_mulVec,
            h1, Matrix.mulVec_zero]
        ext u; rw [Pi.zero_apply]
        have hu := congrFun hBVy (e.symm u); rw [Pi.zero_apply] at hu
        exact (by
          simpa [Matrix.mulVec, dotProduct] using
            (e.sum_comp (fun v ↦ B₂ u v * (V₂ *ᵥ fun i ↦ (y i).1) (e.symm v))).symm :
          (B₂ *ᵥ fun v ↦ (V₂ *ᵥ fun i ↦ (y i).1) (e.symm v)) u = _).trans hu⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        ext u
        simpa using congrFun (show V₂ *ᵥ (V₂i *ᵥ (x ∘ e)) = x ∘ e by
          rw [Matrix.mulVec_mulVec, hV₂r, Matrix.one_mulVec]) (e.symm u)
      right_inv := fun y ↦ by
        ext i
        simpa [Function.comp_def] using congrFun
          (show V₂i *ᵥ (V₂ *ᵥ fun j ↦ (y j).1) = fun j ↦ (y j).1 by
            rw [Matrix.mulVec_mulVec, hV₂l, Matrix.one_mulVec]) i }
  rw [Nat.card_congr eKer, Nat.card_pi, hcard_coker]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  by_cases h0 : φ (d i) = 0
  · have eqv : {x : ZMod 2 // φ (d i) * x = 0} ≃ ZMod 2 :=
      ⟨Subtype.val, fun x ↦ ⟨x, by simp [h0]⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eqv, Nat.card_zmod]
    exact Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d i) 2).mp h0)
  · have hm1 : φ (d i) = 1 := zmod2_eq_one_of_ne_zero h0
    have : Unique {x : ZMod 2 // φ (d i) * x = 0} :=
      ⟨⟨0, by simp⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa [hm1] using hx)⟩
    rw [Nat.card_unique]; exact one_dvd _

/-! ### 6. Hurwitz stability of real skew-symmetric determinant polynomials -/

/-- A complex multivariate polynomial `P` is Hurwitz stable if `P(w) ≠ 0` whenever every variable
`w e` has strictly positive real part. -/
def IsHurwitzStable {E : Type*} (P : MvPolynomial E ℂ) : Prop :=
  ∀ w : E → ℂ, (∀ e, 0 < (w e).re) → MvPolynomial.eval w P ≠ 0

/-- Definitional expansion of `IsHurwitzStable`. -/
theorem isHurwitzStable_def {E : Type*} (P : MvPolynomial E ℂ) :
    IsHurwitzStable P = (∀ w : E → ℂ, (∀ e, 0 < (w e).re) → MvPolynomial.eval w P ≠ 0) := by rfl

/-- Characterization of `IsHurwitzStable`. -/
@[simp]
theorem isHurwitzStable_iff {E : Type*} {P : MvPolynomial E ℂ} :
    IsHurwitzStable P ↔ ∀ w : E → ℂ, (∀ e, 0 < (w e).re) → MvPolynomial.eval w P ≠ 0 := by rfl

/-- If `z : ℂ` has strictly positive real part, then `z ≠ 0` and `z⁻¹` also has strictly positive
real part. -/
theorem ne_zero_and_inv_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z ≠ 0 ∧ 0 < (z⁻¹).re := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  exact ⟨hne, by rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hne)⟩

/-- For any real skew-symmetric matrix `A` and complex weights `w` in the open right half-plane,
`det (A_ℂ * diagonal w + 1) ≠ 0`. -/
theorem det_skewSymm_mul_diagonal_add_one_ne_zero_of_re_pos {E : Type*}
    [Fintype E] [DecidableEq E] {A : Matrix E E ℝ} (hSkew : Aᵀ = -A)
    {w : E → ℂ} (hw : ∀ e, 0 < (w e).re) :
    ((A.map (algebraMap ℝ ℂ)) * Matrix.diagonal w + 1).det ≠ 0 := by
  let AC : Matrix E E ℂ := A.map (algebraMap ℝ ℂ)
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : E → ℂ := Matrix.diagonal w *ᵥ v
  have hwnz : ∀ e, w e ≠ 0 := fun e ↦ (ne_zero_and_inv_re_pos_of_re_pos (hw e)).1
  have hwinv_re : ∀ e, 0 < ((w e)⁻¹).re := fun e ↦ (ne_zero_and_inv_re_pos_of_re_pos (hw e)).2
  have hu_def : ∀ e, u e = w e * v e := fun e ↦ by simp [u, Matrix.mulVec_diagonal]
  have hv_eq : ∀ e, v e = (w e)⁻¹ * u e := fun e ↦ by
    rw [hu_def, inv_mul_cancel_left₀ (hwnz e)]
  have hACu : AC *ᵥ u = -v := eq_neg_of_add_eq_zero_left <| by
    have hv0' : (AC * Matrix.diagonal w + 1) *ᵥ v = 0 := hv0
    simpa [u, Matrix.add_mulVec, Matrix.mulVec_mulVec] using hv0'
  have halg : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
  let S : ℂ := ∑ i : E, ∑ j : E, star (u i) * (A i j : ℂ) * u j
  have hS_skew : star S = -S := by
    calc
      star S = ∑ i : E, ∑ j : E, star (u j) * (A i j : ℂ) * u i := by
        dsimp only [S]
        simp only [map_sum, map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
          RingHom.id_apply, Complex.conj_ofReal]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : E, ∑ i : E, star (u j) * (A i j : ℂ) * u i := Finset.sum_comm
      _ = -S := by
        dsimp only [S]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hij : A i j = -A j i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSkew j) i
        rw [hij, Complex.ofReal_neg]; ring
  have hS_re_zero : S.re = 0 := by
    have hre := congrArg Complex.re hS_skew
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
  have hS_eval : S = -∑ i : E, (w i)⁻¹ * (Complex.normSq (u i) : ℂ) := by
    calc
      S = ∑ i : E, star (u i) * (AC *ᵥ u) i := by
        dsimp only [S, AC]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.map_apply, halg]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -∑ i : E, star (u i) * v i := by
        rw [hACu, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      _ = -∑ i : E, (w i)⁻¹ * (Complex.normSq (u i) : ℂ) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hv_eq i, ← Complex.mul_conj, Complex.star_def]; ring
  have hsum_zero : ∑ i : E, ((w i)⁻¹).re * Complex.normSq (u i) = 0 := by
    have hre := congrArg Complex.re hS_eval
    rw [hS_re_zero, Complex.neg_re, Complex.re_sum] at hre
    have hterm : ∀ i : E, ((w i)⁻¹ * (Complex.normSq (u i) : ℂ)).re =
        ((w i)⁻¹).re * Complex.normSq (u i) := fun i ↦ by simp [Complex.mul_re]
    simp_rw [hterm] at hre; linarith
  have hu_zero : ∀ i : E, u i = 0 := fun i ↦ by
    by_contra hui
    have hpos : 0 < ((w i)⁻¹).re * Complex.normSq (u i) :=
      mul_pos (hwinv_re i) (Complex.normSq_pos.mpr hui)
    have hle := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (le_of_lt (hwinv_re j)) (Complex.normSq_nonneg (u j)))
      (Finset.mem_univ i)
    linarith
  apply hv_ne; ext i; rw [Pi.zero_apply, hv_eq i, hu_zero i, mul_zero]

/-- For any real skew-symmetric matrix `A`, the multivariate determinant polynomial
`det (A_ℂ * diagonal X + 1)` is Hurwitz stable. -/
theorem isHurwitzStable_det_skewSymm_mul_diagonal_add_one {E : Type*}
    [Fintype E] [DecidableEq E] {A : Matrix E E ℝ} (hSkew : Aᵀ = -A) :
    IsHurwitzStable
      ((A.map (MvPolynomial.C.comp (algebraMap ℝ ℂ)) *
        Matrix.diagonal MvPolynomial.X + 1).det) := by
  rw [isHurwitzStable_iff]
  intro w hw
  have hmap : MvPolynomial.eval w
      ((A.map (MvPolynomial.C.comp (algebraMap ℝ ℂ)) *
        Matrix.diagonal MvPolynomial.X + 1).det) =
      ((A.map (algebraMap ℝ ℂ)) * Matrix.diagonal w + 1).det := by
    rw [RingHom.map_det]; congr 1; ext i j
    by_cases hij : i = j <;> simp [Matrix.mul_diagonal, hij]
  rw [hmap]
  exact det_skewSymm_mul_diagonal_add_one_ne_zero_of_re_pos hSkew hw

end Papers.arxiv_2308_13342
