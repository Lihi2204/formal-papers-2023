module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FMplex Core Definitions and Basic API

Core definitions for the formalization of *FMplex: A Novel Method for Solving Linear Real
Arithmetic Problems* (Nalbach, Promies, Ábrahám, Kobialka, `arXiv:2310.00995`, Sections 2–3).

## Main definitions

- `LinSys`: bundled finite system of weak rational linear inequalities `A x ≤ b` in `n` variables.
- `SatisfiesReal`, `SatisfiesRat`, `solSet`, `IsSatisfiable`: real and rational semantics.
- `subMatrix`, `subVec`, `RowsLinearIndependent`: row submatrices and row linear independence.
- `lowerBounds`, `upperBounds`, `noBounds`, `boundVal`: index partition and symbolic bounds.
- `FMRow`, `fmMatrix`: Fourier–Motzkin variable elimination transformation matrix.
- `projParentRow`, `projMatrix`, `projMatrixUnbounded`, `restrictedProj`,
  `restrictedProjUnbounded`: FMplex restricted projection matrices and systems.
- `fmpElimNeg`, `fmpElimPos`: FMplex variable elimination operators `FMP⁻_j` and `FMP⁺_j`.
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-- A finite system of weak linear constraints `A x ≤ b` in `n` real variables with rational
coefficients (`main.tex`, Section 2). -/
structure LinSys (n : ℕ) where
  /-- Number of linear inequality constraints (rows). -/
  rows : ℕ
  /-- Coefficient matrix `A ∈ ℚ^{rows × n}`. -/
  mat : Matrix (Fin rows) (Fin n) ℚ
  /-- Right-hand side vector `b ∈ ℚ^{rows}`. -/
  rhs : Fin rows → ℚ

/-- Evaluate the left-hand side `A x` of a rational matrix at a real assignment `α : Fin n → ℝ`. -/
def evalMat {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ) : ι → ℝ :=
  A.map (Rat.cast : ℚ → ℝ) *ᵥ α

/-- Cast the rational right-hand side vector `b` to `ℝ`. -/
def evalRhs {ι : Type*} (b : ι → ℚ) : ι → ℝ :=
  fun i => (b i : ℝ)

/-- Real satisfaction `α ⊨ (A x ≤ b)` (`main.tex:284-286`). -/
def SatisfiesReal {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ)
    (α : Fin n → ℝ) : Prop :=
  ∀ i : ι, evalMat A α i ≤ evalRhs b i

/-- Rational satisfaction `α ⊨ (A x ≤ b)` for `α : Fin n → ℚ`. -/
def SatisfiesRat {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ)
    (α : Fin n → ℚ) : Prop :=
  ∀ i : ι, (A *ᵥ α) i ≤ b i

/-- Solution set `sol(A x ≤ b) ⊆ (Fin n → ℝ)` (`main.tex:285`). -/
def solSet {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) : Set (Fin n → ℝ) :=
  { α | SatisfiesReal A b α }

/-- Satisfiability of `A x ≤ b` over `ℝ` (`main.tex:287`). -/
def IsSatisfiable {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) : Prop :=
  ∃ α : Fin n → ℝ, SatisfiesReal A b α

/-- Row submatrix `A[I]` keeping rows with indices in `I : Finset ι` (`main.tex:261`). -/
def subMatrix {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (I : Finset ι) :
    Matrix I (Fin n) ℚ :=
  A.submatrix (fun i : I => i.1) id

/-- Subvector `b[I]` keeping entries with indices in `I : Finset ι` (`main.tex:261`). -/
def subVec {ι : Type*} (b : ι → ℚ) (I : Finset ι) : I → ℚ :=
  fun i => b i.1

/-- Linear independence of the rows of `A` over `ℚ` (`main.tex:263`). -/
def RowsLinearIndependent {ι κ : Type*} (A : Matrix ι κ ℚ) : Prop :=
  LinearIndependent ℚ A.row

/-- Equality satisfaction `α ⊨ (A[I] x = b[I])` on a row subset `I` (`main.tex:179,302`). -/
def SatisfiesEqReal {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ)
    (I : Finset ι) (α : Fin n → ℝ) : Prop :=
  ∀ i ∈ I, evalMat A α i = evalRhs b i

/-- Restriction of a variable assignment `α : Fin n → ℝ` to a subset `Z` of variables
(`main.tex:280`). -/
def restrictAssign {n : ℕ} (Z : Set (Fin n)) (α : Fin n → ℝ) : Z → ℝ :=
  fun k => α k.1

/-- Evaluation of `evalMat` at a single row. -/
theorem evalMat_apply {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ) (i : ι) :
    evalMat A α i = ∑ k : Fin n, (A i k : ℝ) * α k := by
  simp [evalMat, mulVec, dotProduct]

/-- Evaluation of `evalRhs` at a single row. -/
@[simp]
theorem evalRhs_apply {ι : Type*} (b : ι → ℚ) (i : ι) :
    evalRhs b i = (b i : ℝ) := by
  rfl

/-- Characterization of `SatisfiesReal`. -/
theorem satisfiesReal_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℝ} :
    SatisfiesReal A b α ↔ ∀ i : ι, evalMat A α i ≤ evalRhs b i := by
  rfl

/-- Characterization of `SatisfiesRat`. -/
theorem satisfiesRat_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℚ} :
    SatisfiesRat A b α ↔ ∀ i : ι, (A *ᵥ α) i ≤ b i := by
  rfl

/-- Characterization of `IsSatisfiable`. -/
theorem isSatisfiable_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ} :
    IsSatisfiable A b ↔ ∃ α : Fin n → ℝ, SatisfiesReal A b α := by
  rfl

/-- Characterization of `SatisfiesEqReal`. -/
theorem satisfiesEqReal_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {I : Finset ι} {α : Fin n → ℝ} :
    SatisfiesEqReal A b I α ↔ ∀ i ∈ I, evalMat A α i = evalRhs b i := by
  rfl

/-- Entry of a row submatrix `subMatrix A I`. -/
@[simp]
theorem subMatrix_apply {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (I : Finset ι)
    (i : I) (j : Fin n) :
    subMatrix A I i j = A i.1 j := by
  rfl

/-- Entry of a subvector `subVec b I`. -/
@[simp]
theorem subVec_apply {ι : Type*} (b : ι → ℚ) (I : Finset ι) (i : I) :
    subVec b I i = b i.1 := by
  rfl

/-- The rank of any row submatrix `subMatrix A I` is at most `A.rank`. -/
theorem subMatrix_rank_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (I : Finset (Fin m)) :
    (subMatrix A I).rank ≤ A.rank :=
  Matrix.rank_submatrix_le A (fun i : I => i.1) id

/-- A matrix with linearly independent rows has rank equal to its number of rows. -/
theorem rowsLinearIndependent_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℚ} (h : RowsLinearIndependent A) :
    A.rank = Fintype.card ι :=
  LinearIndependent.rank_matrix h

/-- Application of `restrictAssign`. -/
@[simp]
theorem restrictAssign_apply {n : ℕ} (Z : Set (Fin n)) (α : Fin n → ℝ) (k : Z) :
    restrictAssign Z α k = α k.1 := by
  rfl

/-- Membership in `solSet`. -/
theorem mem_solSet_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℝ} :
    α ∈ solSet A b ↔ SatisfiesReal A b α := by
  rfl

/-- `SatisfiesReal` is equivalent to the pointwise matrix inequality over `ℝ`. -/
theorem satisfiesReal_iff_mulVec_le {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℝ} :
    SatisfiesReal A b α ↔ A.map (Rat.cast : ℚ → ℝ) *ᵥ α ≤ fun i => (b i : ℝ) := by
  rfl

/-- `SatisfiesRat` is equivalent to `A *ᵥ α ≤ b`. -/
theorem satisfiesRat_iff_mulVec_le {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℚ} :
    SatisfiesRat A b α ↔ A *ᵥ α ≤ b := by
  rfl

/-- Left multiplication by a rational matrix commutes with `evalMat`. -/
theorem evalMat_mul {ι' ι : Type*} [Fintype ι] {n : ℕ} (F : Matrix ι' ι ℚ)
    (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ) :
    evalMat (F * A) α = F.map (Rat.cast : ℚ → ℝ) *ᵥ evalMat A α := by
  have hmap : (F * A).map (Rat.cast : ℚ → ℝ) =
      F.map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [evalMat, hmap, ← mulVec_mulVec, evalMat]

/-- Left multiplication by a rational matrix commutes with `evalRhs`. -/
theorem evalRhs_mulVec {ι' ι : Type*} [Fintype ι] (F : Matrix ι' ι ℚ) (b : ι → ℚ) :
    evalRhs (F *ᵥ b) = F.map (Rat.cast : ℚ → ℝ) *ᵥ evalRhs b := by
  funext i
  simp [evalRhs, mulVec, dotProduct]

/-- Evaluation of a transformed row `f ᵥ* A` at `α`. -/
theorem dotProduct_rat_evalMat {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → ℚ)
    (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ) :
    (fun i => (f i : ℝ)) ⬝ᵥ evalMat A α =
      ∑ k : Fin n, ((f ᵥ* A) k : ℝ) * α k := by
  simp only [dotProduct, evalMat_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vecMul, dotProduct, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc]

/-- Evaluation of `f ⬝ᵥ b` cast to `ℝ`. -/
theorem dotProduct_rat_evalRhs {ι : Type*} [Fintype ι] (f b : ι → ℚ) :
    (fun i => (f i : ℝ)) ⬝ᵥ evalRhs b = ((f ⬝ᵥ b : ℚ) : ℝ) := by
  simp [dotProduct, evalRhs]

/-- Casting a rational solution to `ℝ` preserves `evalMat`. -/
theorem evalMat_ratCast {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℚ) (i : ι) :
    evalMat A (fun k => (α k : ℝ)) i = ((A *ᵥ α) i : ℝ) := by
  simp [evalMat_apply, mulVec, dotProduct]

/-- Every rational solution gives a real solution. -/
theorem satisfiesReal_of_satisfiesRat {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {α : Fin n → ℚ} (h : SatisfiesRat A b α) :
    SatisfiesReal A b (fun k => (α k : ℝ)) := by
  intro i
  rw [evalMat_ratCast, evalRhs_apply]
  exact Rat.cast_le.mpr (h i)

/-- Entrywise nonnegative left multiplication preserves satisfaction of `A x ≤ b`. -/
theorem satisfiesReal_mul_of_nonneg {ι' ι : Type*} [Fintype ι] {n : ℕ} {F : Matrix ι' ι ℚ}
    {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ} {α : Fin n → ℝ}
    (hF : ∀ r i, 0 ≤ F r i) (hα : SatisfiesReal A b α) :
    SatisfiesReal (F * A) (F *ᵥ b) α := by
  intro r
  rw [evalMat_mul, evalRhs_mulVec]
  change ∑ i : ι, (F r i : ℝ) * evalMat A α i ≤ ∑ i : ι, (F r i : ℝ) * evalRhs b i
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hα i) (Rat.cast_nonneg.mpr (hF r i))

/-- Submatrix satisfaction matches restricting `SatisfiesReal` to `I`. -/
theorem satisfiesReal_subMatrix_iff {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {I : Finset ι} {α : Fin n → ℝ} :
    SatisfiesReal (subMatrix A I) (subVec b I) α ↔
      ∀ i ∈ I, evalMat A α i ≤ evalRhs b i := by
  constructor
  · intro h i hi
    simpa [subMatrix, subVec, evalMat, evalRhs, mulVec, dotProduct] using h ⟨i, hi⟩
  · intro h i
    simpa [subMatrix, subVec, evalMat, evalRhs, mulVec, dotProduct] using h i.1 i.2

/-- Equality satisfaction on `I` matches submatrix equality. -/
theorem satisfiesEqReal_iff_subMatrix {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} {b : ι → ℚ}
    {I : Finset ι} {α : Fin n → ℝ} :
    SatisfiesEqReal A b I α ↔
      evalMat (subMatrix A I) α = evalRhs (subVec b I) := by
  constructor
  · intro h
    funext i
    simpa [subMatrix, subVec, evalMat, evalRhs, mulVec, dotProduct] using h i.1 i.2
  · intro h i hi
    have hi' := congr_fun h ⟨i, hi⟩
    simpa [subMatrix, subVec, evalMat, evalRhs, mulVec, dotProduct] using hi'

/-- `RowsLinearIndependent A` is equivalent to `∀ v, v ᵥ* A = 0 → v = 0`. -/
theorem rowsLinearIndependent_iff_vecMul {ι κ : Type*} [Fintype ι] {A : Matrix ι κ ℚ} :
    RowsLinearIndependent A ↔ ∀ v : ι → ℚ, v ᵥ* A = 0 → v = 0 := by
  rw [RowsLinearIndependent, Fintype.linearIndependent_iff]
  constructor
  · intro h v hv
    funext i
    apply h v
    funext j
    have hj := congr_fun hv j
    simpa [vecMul, dotProduct] using hj
  · intro h v hv
    have hv' : v ᵥ* A = 0 := by
      funext j
      have hj := congr_fun hv j
      simpa [vecMul, dotProduct] using hj
    intro i
    exact congr_fun (h v hv') i

/-- Lower-bound row indices `I_j^-(A) = {i | A_{i,j} < 0}` (`main.tex:316`). -/
def lowerBounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => A i j < 0

/-- Upper-bound row indices `I_j^+(A) = {i | A_{i,j} > 0}` (`main.tex:317`). -/
def upperBounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < A i j

/-- Zero-coefficient row indices `I_j^0(A) = {i | A_{i,j} = 0}` (`main.tex:317`). -/
def noBounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => A i j = 0

/-- Membership characterization for `lowerBounds`. -/
@[simp]
theorem mem_lowerBounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m} :
    i ∈ lowerBounds A j ↔ A i j < 0 := by
  simp [lowerBounds]

/-- Membership characterization for `upperBounds`. -/
@[simp]
theorem mem_upperBounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m} :
    i ∈ upperBounds A j ↔ 0 < A i j := by
  simp [upperBounds]

/-- Membership characterization for `noBounds`. -/
@[simp]
theorem mem_noBounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m} :
    i ∈ noBounds A j ↔ A i j = 0 := by
  simp [noBounds]

/-- Symbolic bound `bnd_j(a_i x ≤ b_i)` evaluated at `α : Fin n → ℝ` (`main.tex:311-312`).
Independent of `α j`. -/
noncomputable def boundVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℝ) : ℝ :=
  (∑ k ∈ Finset.univ.erase j, (-(A i k : ℝ) / (A i j : ℝ)) * α k) + (b i : ℝ) / (A i j : ℝ)

/-- `boundVal` does not depend on coordinate `j` of `α`. -/
@[simp]
theorem boundVal_update_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℝ) (r : ℝ) :
    boundVal A b j i (Function.update α j r) = boundVal A b j i α := by
  unfold boundVal
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Explicit formula for `boundVal`. -/
theorem boundVal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℝ) :
    boundVal A b j i α =
      (∑ k ∈ Finset.univ.erase j, (-(A i k : ℝ) / (A i j : ℝ)) * α k) +
        (b i : ℝ) / (A i j : ℝ) := by
  rfl

/-- Algebraic decomposition of `evalMat A α i` isolating variable `j`. -/
theorem evalMat_split_var {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ)
    (j : Fin n) (i : ι) :
    evalMat A α i = (A i j : ℝ) * α j + ∑ k ∈ Finset.univ.erase j, (A i k : ℝ) * α k := by
  rw [evalMat_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Evaluation of `evalMat` after updating coordinate `j`. -/
theorem evalMat_update {ι : Type*} {n : ℕ} (A : Matrix ι (Fin n) ℚ) (α : Fin n → ℝ)
    (j : Fin n) (r : ℝ) (i : ι) :
    evalMat A (Function.update α j r) i =
      (A i j : ℝ) * r + ∑ k ∈ Finset.univ.erase j, (A i k : ℝ) * α k := by
  rw [evalMat_split_var A (Function.update α j r) j i, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A row with `A i j = 0` is unaffected by updating variable `j`. -/
theorem evalMat_update_of_eq_zero {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℚ} (α : Fin n → ℝ)
    {j : Fin n} {i : ι} (h0 : A i j = 0) (r : ℝ) :
    evalMat A (Function.update α j r) i = evalMat A α i := by
  rw [evalMat_update, evalMat_split_var A α j i, h0]
  simp

/-- A row with `A i j ≠ 0` is satisfied with equality at `x_j = boundVal A b j i α`. -/
theorem evalMat_update_boundVal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hne : A i j ≠ 0) (α : Fin n → ℝ) :
    evalMat A (Function.update α j (boundVal A b j i α)) i = evalRhs b i := by
  have hne' : (A i j : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
  rw [evalMat_update, evalRhs_apply, boundVal, mul_add, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.univ.erase j, (A i j : ℝ) * (-(A i k : ℝ) / (A i j : ℝ) * α k) =
      -∑ k ∈ Finset.univ.erase j, (A i k : ℝ) * α k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hne']
  rw [hsum, mul_div_cancel₀ _ hne']
  ring

/-- Rearrangement of `(evalMat A α i - b i) / A i j` in terms of `boundVal`. -/
theorem evalMat_sub_rhs_div {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hne : A i j ≠ 0) (α : Fin n → ℝ) :
    (evalMat A α i - evalRhs b i) / (A i j : ℝ) = α j - boundVal A b j i α := by
  have hne' : (A i j : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
  rw [evalMat_split_var A α j i, evalRhs_apply, boundVal]
  have hsum : (∑ k ∈ Finset.univ.erase j, (A i k : ℝ) * α k) / (A i j : ℝ) =
      -∑ k ∈ Finset.univ.erase j, (-(A i k : ℝ) / (A i j : ℝ)) * α k := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [sub_div, add_div, mul_div_cancel_left₀ _ hne', hsum]
  ring

/-- Lower-bound characterization: when `A i j < 0`, row `i` holds iff `boundVal ≤ α j`. -/
theorem evalMat_le_iff_boundVal_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hneg : A i j < 0) (α : Fin n → ℝ) :
    evalMat A α i ≤ evalRhs b i ↔ boundVal A b j i α ≤ α j := by
  have hneg' : (A i j : ℝ) < 0 := Rat.cast_lt_zero.mpr hneg
  have hdiv := evalMat_sub_rhs_div (A := A) (b := b) (ne_of_lt hneg) α
  constructor
  · intro h
    have hnonneg : 0 ≤ (evalMat A α i - evalRhs b i) / (A i j : ℝ) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr h) hneg'.le
    linarith
  · intro h
    have hnonneg : 0 ≤ (evalMat A α i - evalRhs b i) / (A i j : ℝ) := by linarith
    have hsub : evalMat A α i - evalRhs b i ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hnonneg hneg'.le
      rwa [div_mul_cancel₀ _ hneg'.ne] at this
    linarith

/-- Upper-bound characterization: when `A i j > 0`, row `i` holds iff `α j ≤ boundVal`. -/
theorem evalMat_le_iff_le_boundVal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hpos : 0 < A i j) (α : Fin n → ℝ) :
    evalMat A α i ≤ evalRhs b i ↔ α j ≤ boundVal A b j i α := by
  have hpos' : (0 : ℝ) < (A i j : ℝ) := Rat.cast_pos.mpr hpos
  have hdiv := evalMat_sub_rhs_div (A := A) (b := b) (ne_of_gt hpos) α
  constructor
  · intro h
    have hnonpos : (evalMat A α i - evalRhs b i) / (A i j : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos'.le
    linarith
  · intro h
    have hnonpos : (evalMat A α i - evalRhs b i) / (A i j : ℝ) ≤ 0 := by linarith
    have hsub : evalMat A α i - evalRhs b i ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hnonpos hpos'.le
      rwa [div_mul_cancel₀ _ hpos'.ne'] at this
    linarith

/-- Tightness characterization: when `A i j ≠ 0`, row `i` is tight iff `α j = boundVal`. -/
theorem evalMat_eq_iff_eq_boundVal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hne : A i j ≠ 0) (α : Fin n → ℝ) :
    evalMat A α i = evalRhs b i ↔ α j = boundVal A b j i α := by
  have hne' : (A i j : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
  have hdiv := evalMat_sub_rhs_div (A := A) (b := b) hne α
  constructor
  · intro h
    rw [h, sub_self, zero_div] at hdiv
    linarith
  · intro h
    have : (evalMat A α i - evalRhs b i) / (A i j : ℝ) = 0 := by linarith
    have := (div_eq_zero_iff.mp this).resolve_right hne'
    linarith

/-! ### Fourier–Motzkin Variable Elimination (`main.tex`, Section 2.1) -/

/-- Row index type for the Fourier–Motzkin elimination matrix `FM_j(A x ≤ b)`
(`main.tex:332-336`). -/
abbrev FMRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) : Type :=
  ({ l : Fin m // A l j < 0 } × { u : Fin m // 0 < A u j }) ⊕ { i : Fin m // A i j = 0 }

/-- Fourier–Motzkin transformation matrix `F` for eliminating variable `x_j`
(`main.tex:334-336`). -/
def fmMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    Matrix (FMRow A j) (Fin m) ℚ :=
  Matrix.of fun r =>
    match r with
    | .inl (l, u) => -(A l.1 j)⁻¹ • Pi.single l.1 1 + (A u.1 j)⁻¹ • Pi.single u.1 1
    | .inr i => Pi.single i.1 1

/-- Every entry of the Fourier–Motzkin matrix `fmMatrix A j` is nonnegative (`main.tex:342`). -/
theorem fmMatrix_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (r : FMRow A j) (i : Fin m) :
    0 ≤ fmMatrix A j r i := by
  rcases r with ⟨l, u⟩ | k
  · simp only [fmMatrix, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hl : 0 < -(A l.1 j)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr l.2)
    have hu : 0 < (A u.1 j)⁻¹ := inv_pos.mpr u.2
    split_ifs <;> linarith
  · simp only [fmMatrix, of_apply, Pi.single_apply]
    split_ifs <;> norm_num

/-- Column `j` of `fmMatrix A j * A` vanishes identically (`main.tex:307`). -/
theorem fmMatrix_mul_col_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (r : FMRow A j) :
    (fmMatrix A j * A) r j = 0 := by
  rcases r with ⟨l, u⟩ | k
  · change (-(A l.1 j)⁻¹ • Pi.single l.1 (1 : ℚ) + (A u.1 j)⁻¹ • Pi.single u.1 1) ⬝ᵥ
        (fun i => A i j) = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
      one_mul, one_mul, smul_eq_mul, smul_eq_mul]
    have hl : A l.1 j ≠ 0 := ne_of_lt l.2
    have hu : A u.1 j ≠ 0 := ne_of_gt u.2
    field_simp [hl, hu]
    ring
  · change Pi.single k.1 (1 : ℚ) ⬝ᵥ (fun i => A i j) = 0
    rw [single_dotProduct, one_mul, k.2]

/-- Card of `FMRow A j` equals `|I_j^-(A)| · |I_j^+(A)| + |I_j^0(A)|` (`main.tex:332`). -/
theorem card_fmRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    Fintype.card (FMRow A j) =
      (lowerBounds A j).card * (upperBounds A j).card + (noBounds A j).card := by
  simp only [FMRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype,
    lowerBounds, upperBounds, noBounds, Finset.card_filter]

/-- Row characterization for a pair `(l, u)` in `fmMatrix A j`. -/
theorem fmMatrix_inl_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (l : { l : Fin m // A l j < 0 }) (u : { u : Fin m // 0 < A u j })
    (α : Fin n → ℝ) :
    evalMat (fmMatrix A j * A) α (.inl (l, u)) ≤ evalRhs (fmMatrix A j *ᵥ b) (.inl (l, u)) ↔
      boundVal A b j l.1 α ≤ boundVal A b j u.1 α := by
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (fmMatrix A j (.inl (l, u)) t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (fmMatrix A j (.inl (l, u)) t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (fmMatrix A j (.inl (l, u)) t : ℝ)) =
      (-((A l.1 j : ℝ)⁻¹) • Pi.single l.1 (1 : ℝ) + (A u.1 j : ℝ)⁻¹ • Pi.single u.1 1) := by
    funext t
    simp only [fmMatrix, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_inv]
    split_ifs <;> simp
  rw [hrow, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, one_mul, one_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : (A l.1 j : ℝ)⁻¹ * evalMat A α l.1 - (A l.1 j : ℝ)⁻¹ * evalRhs b l.1 =
      α j - boundVal A b j l.1 α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div (ne_of_lt l.2)]
  have h2 : (A u.1 j : ℝ)⁻¹ * evalMat A α u.1 - (A u.1 j : ℝ)⁻¹ * evalRhs b u.1 =
      α j - boundVal A b j u.1 α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div (ne_of_gt u.2)]
  constructor <;> intro h <;> linarith

/-- Row characterization for a zero-coefficient row in `fmMatrix A j`. -/
theorem fmMatrix_inr_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (k : { i : Fin m // A i j = 0 }) (α : Fin n → ℝ) :
    evalMat (fmMatrix A j * A) α (.inr k) ≤ evalRhs (fmMatrix A j *ᵥ b) (.inr k) ↔
      evalMat A α k.1 ≤ evalRhs b k.1 := by
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (fmMatrix A j (.inr k) t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (fmMatrix A j (.inr k) t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (fmMatrix A j (.inr k) t : ℝ)) = Pi.single k.1 (1 : ℝ) := by
    funext t
    simp only [fmMatrix, of_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hrow, single_dotProduct, single_dotProduct, one_mul, one_mul]

/-! ### FMplex Restricted Projection (`main.tex`, Definition 3) -/

/-- Order-preserving bijection from `Fin (m - 1)` onto `Fin m \ {i}`, mapping `k` to the
corresponding parent row index in the bounded restricted projection `P_{j,i}`. -/
def projParentRow {m : ℕ} (i : Fin m) (k : Fin (m - 1)) : Fin m :=
  if h : k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩

/-- Explicit evaluation formula for `projParentRow`. -/
theorem projParentRow_eq {m : ℕ} (i : Fin m) (k : Fin (m - 1)) :
    projParentRow i k = if h : k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- Inverse of `projParentRow i` on rows `r ≠ i`. -/
def projRowOfNe {m : ℕ} (i r : Fin m) (hr : r ≠ i) : Fin (m - 1) :=
  if h : r.1 < i.1 then ⟨r.1, by omega⟩ else ⟨r.1 - 1, by omega⟩

/-- `projParentRow i k` is never equal to the pivot row `i`. -/
theorem projParentRow_ne {m : ℕ} (i : Fin m) (k : Fin (m - 1)) :
    projParentRow i k ≠ i := by
  unfold projParentRow
  split_ifs with h <;> intro heq <;> have hval := congr_arg Fin.val heq <;> dsimp at hval <;> omega

/-- `projParentRow i` is injective. -/
theorem projParentRow_injective {m : ℕ} (i : Fin m) :
    Function.Injective (projParentRow i) := by
  intro k₁ k₂ h
  unfold projParentRow at h
  split_ifs at h with h₁ h₂ <;> have hval := congr_arg Fin.val h <;>
    dsimp at hval <;> ext <;> omega

/-- Right inverse identity for `projParentRow` and `projRowOfNe`. -/
@[simp]
theorem projParentRow_projRowOfNe {m : ℕ} (i r : Fin m) (hr : r ≠ i) :
    projParentRow i (projRowOfNe i r hr) = r := by
  unfold projParentRow projRowOfNe
  have hne : r.1 ≠ i.1 := fun h => hr (Fin.ext h)
  by_cases h : r.1 < i.1
  · simp [h]
  · have hge : ¬ r.1 - 1 < i.1 := by omega
    ext
    simp only [dite_eq_right h, dite_eq_right hge]
    omega

/-- Left inverse identity for `projParentRow` and `projRowOfNe`. -/
@[simp]
theorem projRowOfNe_projParentRow {m : ℕ} (i : Fin m) (k : Fin (m - 1)) :
    projRowOfNe i (projParentRow i k) (projParentRow_ne i k) = k := by
  unfold projParentRow projRowOfNe
  by_cases h : k.1 < i.1
  · simp [h]
  · have hge : ¬ k.1 + 1 < i.1 := by omega
    ext
    simp only [dite_eq_right h, dite_eq_right hge]
    omega

/-- Parent row embedding for the unbounded restricted projection `P_{j,⊥}`: enumerates
`noBounds A j` in increasing order. -/
def unboundedParentRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (k : Fin (noBounds A j).card) : Fin m :=
  (noBounds A j).orderEmbOfFin rfl k

/-- `unboundedParentRow A j` is injective. -/
theorem unboundedParentRow_injective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    Function.Injective (unboundedParentRow A j) :=
  ((noBounds A j).orderEmbOfFin rfl).injective

/-- Every row selected by `unboundedParentRow A j` has zero coefficient in column `j`. -/
theorem unboundedParentRow_coeff_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (k : Fin (noBounds A j).card) :
    A (unboundedParentRow A j k) j = 0 :=
  mem_noBounds.mp (Finset.orderEmbOfFin_mem (noBounds A j) rfl k)

/-- Every row `r` with `A r j = 0` lies in the range of `unboundedParentRow A j`. -/
theorem exists_unboundedParentRow_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {r : Fin m} (hr : A r j = 0) :
    ∃ k : Fin (noBounds A j).card, unboundedParentRow A j k = r := by
  have hmem : r ∈ Set.range ((noBounds A j).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_noBounds.mpr hr
  exact hmem

/-- Restricted projection matrix `F ∈ ℚ^{(m-1) × m}` corresponding to `P_{j,i}(A x ≤ b)`
(`main.tex`, Definition 3, lines 451–457). -/
def projMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m) :
    Matrix (Fin (m - 1)) (Fin m) ℚ :=
  Matrix.of fun k =>
    let r := projParentRow i k
    if A r j < 0 then
      (A i j)⁻¹ • Pi.single i 1 - (A r j)⁻¹ • Pi.single r 1
    else if 0 < A r j then
      -(A i j)⁻¹ • Pi.single i 1 + (A r j)⁻¹ • Pi.single r 1
    else
      Pi.single r 1

/-- Unbounded projection matrix `F ∈ ℚ^{|I_j^0(A)| × m}` corresponding to `P_{j,⊥}(A x ≤ b)`
(`main.tex`, Definition 3, line 458). -/
def projMatrixUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    Matrix (Fin (noBounds A j).card) (Fin m) ℚ :=
  Matrix.of fun k => Pi.single (unboundedParentRow A j k) 1

/-- Row formula for `projMatrix` when the parent row `r` is a lower bound (`A r j < 0`). -/
theorem projMatrix_row_of_neg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {k : Fin (m - 1)} (hneg : A (projParentRow i k) j < 0) :
    projMatrix A j i k =
      (A i j)⁻¹ • Pi.single i 1 -
        (A (projParentRow i k) j)⁻¹ • Pi.single (projParentRow i k) 1 := by
  funext t
  simp [projMatrix, hneg]

/-- Row formula for `projMatrix` when the parent row `r` is an upper bound (`0 < A r j`). -/
theorem projMatrix_row_of_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {k : Fin (m - 1)} (hpos : 0 < A (projParentRow i k) j) :
    projMatrix A j i k =
      -(A i j)⁻¹ • Pi.single i 1 +
        (A (projParentRow i k) j)⁻¹ • Pi.single (projParentRow i k) 1 := by
  have hnotneg : ¬ A (projParentRow i k) j < 0 := not_lt.mpr hpos.le
  funext t
  simp [projMatrix, hnotneg, hpos]

/-- Row formula for `projMatrix` when the parent row `r` has zero coefficient (`A r j = 0`). -/
theorem projMatrix_row_of_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {k : Fin (m - 1)} (hzero : A (projParentRow i k) j = 0) :
    projMatrix A j i k = Pi.single (projParentRow i k) 1 := by
  funext t
  simp [projMatrix, hzero]

/-- Entry of `projMatrix A j i` at its own parent column `projParentRow i k` is strictly
positive. -/
theorem projMatrix_self_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    (k : Fin (m - 1)) :
    0 < projMatrix A j i k (projParentRow i k) := by
  have hne : projParentRow i k ≠ i := projParentRow_ne i k
  rcases lt_trichotomy (A (projParentRow i k) j) 0 with hlt | heq | hgt
  · rw [projMatrix_row_of_neg hlt]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
      Pi.single_eq_same, mul_zero, mul_one, zero_sub]
    exact neg_pos.mpr (inv_lt_zero.mpr hlt)
  · rw [projMatrix_row_of_zero heq]
    simp
  · rw [projMatrix_row_of_pos hgt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
      Pi.single_eq_same, mul_zero, mul_one, zero_add]
    exact inv_pos.mpr hgt

/-- Entry of `projMatrix A j i` vanishes at every column other than `i` and
`projParentRow i k`. -/
theorem projMatrix_eq_zero_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    (k : Fin (m - 1)) {t : Fin m} (hti : t ≠ i) (htr : t ≠ projParentRow i k) :
    projMatrix A j i k t = 0 := by
  rcases lt_trichotomy (A (projParentRow i k) j) 0 with hlt | heq | hgt
  · rw [projMatrix_row_of_neg hlt]
    simp [Pi.single_eq_of_ne hti, Pi.single_eq_of_ne htr]
  · rw [projMatrix_row_of_zero heq]
    simp [Pi.single_eq_of_ne htr]
  · rw [projMatrix_row_of_pos hgt]
    simp [Pi.single_eq_of_ne hti, Pi.single_eq_of_ne htr]

/-- Row of `projMatrixUnbounded A j` is a standard basis vector. -/
@[simp]
theorem projMatrixUnbounded_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (k : Fin (noBounds A j).card) :
    projMatrixUnbounded A j k = Pi.single (unboundedParentRow A j k) 1 := by
  funext t
  rfl

/-- Column `j` of `projMatrix A j i * A` vanishes when `A i j ≠ 0`. -/
theorem projMatrix_mul_col_self {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    (hi : A i j ≠ 0) (k : Fin (m - 1)) :
    (projMatrix A j i * A) k j = 0 := by
  set r := projParentRow i k
  rcases lt_trichotomy (A r j) 0 with hlt | heq | hgt
  · change projMatrix A j i k ⬝ᵥ (fun t => A t j) = 0
    rw [projMatrix_row_of_neg hlt, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hi, inv_mul_cancel₀ (ne_of_lt hlt), sub_self]
  · change projMatrix A j i k ⬝ᵥ (fun t => A t j) = 0
    rw [projMatrix_row_of_zero heq, single_dotProduct, one_mul, heq]
  · change projMatrix A j i k ⬝ᵥ (fun t => A t j) = 0
    rw [projMatrix_row_of_pos hgt, add_dotProduct, smul_dotProduct, smul_dotProduct,
      single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul,
      neg_mul, inv_mul_cancel₀ hi, inv_mul_cancel₀ (ne_of_gt hgt), neg_add_cancel]

/-- Any already-zero column of `A` stays zero in `projMatrix A j i * A`. -/
theorem projMatrix_mul_col_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j l : Fin n}
    (i : Fin m) (hl : ∀ r, A r l = 0) (k : Fin (m - 1)) :
    (projMatrix A j i * A) k l = 0 := by
  simp [Matrix.mul_apply, hl]

/-- Column `j` of `projMatrixUnbounded A j * A` vanishes identically. -/
theorem projMatrixUnbounded_mul_col_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (k : Fin (noBounds A j).card) :
    (projMatrixUnbounded A j * A) k j = 0 := by
  change projMatrixUnbounded A j k ⬝ᵥ (fun t => A t j) = 0
  rw [projMatrixUnbounded_row, single_dotProduct, one_mul]
  exact unboundedParentRow_coeff_zero A j k

/-- Any already-zero column of `A` stays zero in `projMatrixUnbounded A j * A`. -/
theorem projMatrixUnbounded_mul_col_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j l : Fin n}
    (hl : ∀ r, A r l = 0) (k : Fin (noBounds A j).card) :
    (projMatrixUnbounded A j * A) k l = 0 := by
  simp [Matrix.mul_apply, hl]

/-- Bundled restricted projection `P_{j,i}(A x ≤ b)` (`main.tex`, Definition 3). -/
@[expose]
def restrictedProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) : LinSys n where
  rows := m - 1
  mat := projMatrix A j i * A
  rhs := projMatrix A j i *ᵥ b

/-- Number of rows of `restrictedProj`. -/
@[simp]
theorem restrictedProj_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) :
    (restrictedProj A b j i).rows = m - 1 := by
  rfl

/-- Coefficient matrix of `restrictedProj`. -/
@[simp]
theorem restrictedProj_mat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) :
    (restrictedProj A b j i).mat = projMatrix A j i * A := by
  rfl

/-- Right-hand side of `restrictedProj`. -/
@[simp]
theorem restrictedProj_rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) :
    (restrictedProj A b j i).rhs = projMatrix A j i *ᵥ b := by
  rfl

/-- Satisfaction of the bundled `restrictedProj` equals satisfaction of its matrix/rhs pair. -/
theorem satisfiesReal_restrictedProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℝ) :
    SatisfiesReal (restrictedProj A b j i).mat (restrictedProj A b j i).rhs α ↔
      SatisfiesReal (projMatrix A j i * A) (projMatrix A j i *ᵥ b) α := by
  rfl

/-- Solution set of the bundled `restrictedProj`. -/
theorem solSet_restrictedProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) :
    solSet (restrictedProj A b j i).mat (restrictedProj A b j i).rhs =
      solSet (projMatrix A j i * A) (projMatrix A j i *ᵥ b) := by
  rfl

/-- Bundled unbounded restricted projection `P_{j,⊥}(A x ≤ b)` (`main.tex`, Definition 3). -/
@[expose]
def restrictedProjUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) : LinSys n where
  rows := (noBounds A j).card
  mat := projMatrixUnbounded A j * A
  rhs := projMatrixUnbounded A j *ᵥ b

/-- Number of rows of `restrictedProjUnbounded`. -/
@[simp]
theorem restrictedProjUnbounded_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) :
    (restrictedProjUnbounded A b j).rows = (noBounds A j).card := by
  rfl

/-- Coefficient matrix of `restrictedProjUnbounded`. -/
@[simp]
theorem restrictedProjUnbounded_mat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) :
    (restrictedProjUnbounded A b j).mat = projMatrixUnbounded A j * A := by
  rfl

/-- Right-hand side of `restrictedProjUnbounded`. -/
@[simp]
theorem restrictedProjUnbounded_rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) :
    (restrictedProjUnbounded A b j).rhs = projMatrixUnbounded A j *ᵥ b := by
  rfl

/-- Satisfaction of the bundled `restrictedProjUnbounded`. -/
theorem satisfiesReal_restrictedProjUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (j : Fin n) (α : Fin n → ℝ) :
    SatisfiesReal (restrictedProjUnbounded A b j).mat (restrictedProjUnbounded A b j).rhs α ↔
      SatisfiesReal (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b) α := by
  rfl

/-- Solution set of the bundled `restrictedProjUnbounded`. -/
theorem solSet_restrictedProjUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (j : Fin n) :
    solSet (restrictedProjUnbounded A b j).mat (restrictedProjUnbounded A b j).rhs =
      solSet (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b) := by
  rfl

/-- FMplex variable elimination `FMP⁻_j(A x ≤ b)` branching on lower bounds (`main.tex:485-493`). -/
def fmpElimNeg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n) :
    Set (LinSys n) :=
  if (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty then
    { S | ∃ i ∈ lowerBounds A j, S = restrictedProj A b j i }
  else
    { restrictedProjUnbounded A b j }

/-- FMplex variable elimination `FMP⁺_j(A x ≤ b)` branching on upper bounds (`main.tex:485-493`). -/
def fmpElimPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n) :
    Set (LinSys n) :=
  if (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty then
    { S | ∃ i ∈ upperBounds A j, S = restrictedProj A b j i }
  else
    { restrictedProjUnbounded A b j }

/-- Membership in `fmpElimNeg` in the bounded case. -/
theorem mem_fmpElimNeg_of_bounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty) {S : LinSys n} :
    S ∈ fmpElimNeg A b j ↔ ∃ i ∈ lowerBounds A j, S = restrictedProj A b j i := by
  simp [fmpElimNeg, hLU]

/-- Membership in `fmpElimNeg` in the unbounded case. -/
theorem mem_fmpElimNeg_of_unbounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hLU : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty))
    {S : LinSys n} :
    S ∈ fmpElimNeg A b j ↔ S = restrictedProjUnbounded A b j := by
  simp [fmpElimNeg, hLU]

/-- Membership in `fmpElimPos` in the bounded case. -/
theorem mem_fmpElimPos_of_bounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty) {S : LinSys n} :
    S ∈ fmpElimPos A b j ↔ ∃ i ∈ upperBounds A j, S = restrictedProj A b j i := by
  simp [fmpElimPos, hLU]

/-- Membership in `fmpElimPos` in the unbounded case. -/
theorem mem_fmpElimPos_of_unbounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hLU : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty))
    {S : LinSys n} :
    S ∈ fmpElimPos A b j ↔ S = restrictedProjUnbounded A b j := by
  simp [fmpElimPos, hLU]

/-- Row `k` of `restrictedProj A b j i` evaluated at `α`, expressed via `boundVal` when
`A (projParentRow i k) j < 0`. -/
theorem restrictedProj_row_le_iff_of_neg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hi : A i j ≠ 0) {k : Fin (m - 1)}
    (hneg : A (projParentRow i k) j < 0) (α : Fin n → ℝ) :
    evalMat (projMatrix A j i * A) α k ≤ evalRhs (projMatrix A j i *ᵥ b) k ↔
      boundVal A b j (projParentRow i k) α ≤ boundVal A b j i α := by
  set r := projParentRow i k
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (projMatrix A j i k t : ℝ)) =
      ((A i j : ℝ)⁻¹ • Pi.single i (1 : ℝ) - (A r j : ℝ)⁻¹ • Pi.single r 1) := by
    funext t
    rw [projMatrix_row_of_neg hneg]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_inv, r]
    split_ifs <;> simp
  rw [hrow, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, one_mul, one_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : (A i j : ℝ)⁻¹ * evalMat A α i - (A i j : ℝ)⁻¹ * evalRhs b i =
      α j - boundVal A b j i α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div hi]
  have h2 : (A r j : ℝ)⁻¹ * evalMat A α r - (A r j : ℝ)⁻¹ * evalRhs b r =
      α j - boundVal A b j r α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div (ne_of_lt hneg)]
  constructor <;> intro h <;> linarith

/-- Row `k` of `restrictedProj A b j i` evaluated at `α`, expressed via `boundVal` when
`0 < A (projParentRow i k) j`. -/
theorem restrictedProj_row_le_iff_of_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hi : A i j ≠ 0) {k : Fin (m - 1)}
    (hpos : 0 < A (projParentRow i k) j) (α : Fin n → ℝ) :
    evalMat (projMatrix A j i * A) α k ≤ evalRhs (projMatrix A j i *ᵥ b) k ↔
      boundVal A b j i α ≤ boundVal A b j (projParentRow i k) α := by
  set r := projParentRow i k
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (projMatrix A j i k t : ℝ)) =
      (-((A i j : ℝ)⁻¹) • Pi.single i (1 : ℝ) + (A r j : ℝ)⁻¹ • Pi.single r 1) := by
    funext t
    rw [projMatrix_row_of_pos hpos]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Rat.cast_add,
      Rat.cast_mul, Rat.cast_neg, Rat.cast_inv, r]
    split_ifs <;> simp
  rw [hrow, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, one_mul, one_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : (A i j : ℝ)⁻¹ * evalMat A α i - (A i j : ℝ)⁻¹ * evalRhs b i =
      α j - boundVal A b j i α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div hi]
  have h2 : (A r j : ℝ)⁻¹ * evalMat A α r - (A r j : ℝ)⁻¹ * evalRhs b r =
      α j - boundVal A b j r α := by
    rw [← mul_sub, inv_mul_eq_div, evalMat_sub_rhs_div (ne_of_gt hpos)]
  constructor <;> intro h <;> linarith

/-- Row `k` of `restrictedProj A b j i` evaluated at `α`, when `A (projParentRow i k) j = 0`. -/
theorem restrictedProj_row_le_iff_of_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} {k : Fin (m - 1)}
    (hzero : A (projParentRow i k) j = 0) (α : Fin n → ℝ) :
    evalMat (projMatrix A j i * A) α k ≤ evalRhs (projMatrix A j i *ᵥ b) k ↔
      evalMat A α (projParentRow i k) ≤ evalRhs b (projParentRow i k) := by
  set r := projParentRow i k
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (projMatrix A j i k t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (projMatrix A j i k t : ℝ)) = Pi.single r (1 : ℝ) := by
    funext t
    rw [projMatrix_row_of_zero hzero]
    simp only [Pi.single_apply, r]
    split_ifs <;> simp
  rw [hrow, single_dotProduct, single_dotProduct, one_mul, one_mul]

/-- Row `k` of `restrictedProjUnbounded A b j` simply evaluates parent row
`unboundedParentRow`. -/
theorem restrictedProjUnbounded_row_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {j : Fin n} (k : Fin (noBounds A j).card) (α : Fin n → ℝ) :
    evalMat (projMatrixUnbounded A j * A) α k ≤ evalRhs (projMatrixUnbounded A j *ᵥ b) k ↔
      evalMat A α (unboundedParentRow A j k) ≤ evalRhs b (unboundedParentRow A j k) := by
  rw [evalMat_mul, evalRhs_mulVec]
  change (fun t => (projMatrixUnbounded A j k t : ℝ)) ⬝ᵥ evalMat A α ≤
      (fun t => (projMatrixUnbounded A j k t : ℝ)) ⬝ᵥ evalRhs b ↔ _
  have hrow : (fun t => (projMatrixUnbounded A j k t : ℝ)) =
      Pi.single (unboundedParentRow A j k) (1 : ℝ) := by
    funext t
    rw [projMatrixUnbounded_row]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  rw [hrow, single_dotProduct, single_dotProduct, one_mul, one_mul]

end Papers.arxiv_2310_00995
