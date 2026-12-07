module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Algebra.NonAssociative.CycleSet.Basic
public import PaperLib.Algebra.NonAssociative.CycleSet.Multipermutation
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Cycle Matrices and Set-Theoretic Yang--Baxter Solutions

Core types, structures, predicates, and `@[simp]`/`@[ext]` accessors for Arpan Kanrar and
Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v2`), scoped inside `Papers.arxiv_2303_09398`.
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Cycle Matrices (`CycleMatrix n`) -/

/-- Predicate that an $n \times n$ matrix $M$ with entries in `Fin n` defines a non-degenerate cycle
set via $i \cdot j = M_{i,j}$. -/
@[expose, nolint defsWithUnderscore]
def IsCycleMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  IsNondegenerateCycleSetMul (fun i j : Fin n ↦ M i j)

lemma isCycleMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsCycleMatrix M = IsNondegenerateCycleSetMul (fun i j : Fin n ↦ M i j) := rfl

@[simp, grind =] lemma isCycleMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsCycleMatrix M ↔ IsNondegenerateCycleSetMul (fun i j : Fin n ↦ M i j) := Iff.rfl

/-- Explicit entrywise characterization of `IsCycleMatrix`: every row is bijective, Rump's cycle
identity $M_{M_{i,j}, M_{i,k}} = M_{M_{j,i}, M_{j,k}}$ holds, and the diagonal map
$i \mapsto M_{i,i}$ is bijective. -/
theorem isCycleMatrix_iff_explicit {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsCycleMatrix M ↔
      (∀ i, Function.Bijective (M i)) ∧
        (∀ i j k, M (M i j) (M i k) = M (M j i) (M j k)) ∧
          Function.Bijective (fun i ↦ M i i) := by
  rw [isCycleMatrix_iff, isNondegenerateCycleSetMul_iff, isCycleSetMul_iff, and_assoc]

/-- Computable `DecidablePred` instance for `IsCycleMatrix`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsCycleMatrix {n : ℕ} : DecidablePred (@IsCycleMatrix n) :=
  fun M ↦ decidable_of_iff
    ((∀ i j₁ j₂ : Fin n, M i j₁ = M i j₂ → j₁ = j₂) ∧
      (∀ i j k : Fin n, M (M i j) (M i k) = M (M j i) (M j k)) ∧
        ∀ i₁ i₂ : Fin n, M i₁ i₁ = M i₂ i₂ → i₁ = i₂) <| by
    rw [isCycleMatrix_iff_explicit]
    exact and_congr
      (forall_congr' fun i ↦ Finite.injective_iff_bijective)
      (and_congr Iff.rfl Finite.injective_iff_bijective)

/-- An $n \times n$ cycle matrix on `Fin n`, encoding a finite non-degenerate cycle set via
$i \cdot j = M_{i,j}$. -/
structure CycleMatrix (n : ℕ) where
  /-- The underlying $n \times n$ matrix with entries in `Fin n`. -/
  toMatrix : Matrix (Fin n) (Fin n) (Fin n)
  /-- Proof that `toMatrix` satisfies `IsCycleMatrix`. -/
  isCycleMatrix' : IsCycleMatrix toMatrix

attribute [nolint defsWithUnderscore] CycleMatrix.toMatrix

namespace CycleMatrix

variable {n : ℕ}

/-- Entry lookup `(i, j) ↦ M.toMatrix i j` of a cycle matrix `M`. -/
@[expose, coe, nolint defsWithUnderscore]
def entry (M : CycleMatrix n) (i j : Fin n) : Fin n :=
  M.toMatrix i j

lemma entry_def (M : CycleMatrix n) (i j : Fin n) : M.entry i j = M.toMatrix i j := rfl

/-- Coercion of a `CycleMatrix n` to its entry function `Fin n → Fin n → Fin n`. -/
@[nolint defsWithUnderscore]
instance instCoeFun : CoeFun (CycleMatrix n) (fun _ ↦ Fin n → Fin n → Fin n) where
  coe := entry

@[simp, grind =] lemma toMatrix_apply (M : CycleMatrix n) (i j : Fin n) :
    M.toMatrix i j = M i j := rfl

@[simp, grind =] lemma mk_apply (M : Matrix (Fin n) (Fin n) (Fin n)) (h : IsCycleMatrix M)
    (i j : Fin n) : (⟨M, h⟩ : CycleMatrix n) i j = M i j := rfl

/-- Two cycle matrices coincide if and only if all of their entries agree. -/
@[ext] lemma ext {M₁ M₂ : CycleMatrix n} (h : ∀ i j, M₁ i j = M₂ i j) : M₁ = M₂ := by
  cases M₁; cases M₂; congr; exact Matrix.ext h

/-- Injectivity of `CycleMatrix.toMatrix`. -/
theorem toMatrix_injective : Function.Injective (@CycleMatrix.toMatrix n) :=
  fun _ _ h ↦ ext fun i j ↦ congr_fun (congr_fun h i) j

/-- Computable `DecidableEq` instance on `CycleMatrix n`. -/
@[nolint defsWithUnderscore]
instance instDecidableEq : DecidableEq (CycleMatrix n) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.toMatrix = M₂.toMatrix) toMatrix_injective.eq_iff

/-- `Fintype` instance on `CycleMatrix n`. -/
@[nolint defsWithUnderscore]
instance instFintype : Fintype (CycleMatrix n) :=
  Fintype.ofEquiv
    {f : Fin n → Fin n → Fin n // IsCycleMatrix (Matrix.of f)}
    { toFun := fun f ↦ ⟨Matrix.of f.1, f.2⟩
      invFun := fun M ↦ ⟨fun i j ↦ M i j, M.isCycleMatrix'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem isCycleMatrix (M : CycleMatrix n) : IsCycleMatrix M.toMatrix := M.isCycleMatrix'

theorem bijective_row (M : CycleMatrix n) (i : Fin n) : Function.Bijective (M i) :=
  ((isCycleMatrix_iff_explicit M.toMatrix).mp M.isCycleMatrix').1 i

theorem cycle_eq (M : CycleMatrix n) (i j k : Fin n) :
    M (M i j) (M i k) = M (M j i) (M j k) :=
  ((isCycleMatrix_iff_explicit M.toMatrix).mp M.isCycleMatrix').2.1 i j k

theorem bijective_diag (M : CycleMatrix n) : Function.Bijective (fun i ↦ M i i) :=
  ((isCycleMatrix_iff_explicit M.toMatrix).mp M.isCycleMatrix').2.2

/-- The $1$-indexed integer matrix $A_{i,j} = M_{i,j} + 1 \in \{1, \ldots, n\}$. -/
@[expose, nolint defsWithUnderscore]
def intMatrix (M : CycleMatrix n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ ((M i j : ℕ) : ℤ) + 1

lemma intMatrix_def (M : CycleMatrix n) :
    M.intMatrix = Matrix.of fun i j ↦ ((M i j : ℕ) : ℤ) + 1 := rfl

@[simp, grind =] lemma intMatrix_apply (M : CycleMatrix n) (i j : Fin n) :
    M.intMatrix i j = ((M i j : ℕ) : ℤ) + 1 := rfl

end CycleMatrix

/-- Predicate that an $n \times n$ integer matrix $A$ is the $1$-indexed representation of some
`CycleMatrix n` with entries in $\{1, \ldots, n\}$. -/
@[expose, nolint defsWithUnderscore]
def IsIntCycleMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ M : CycleMatrix n, M.intMatrix = A

lemma isIntCycleMatrix_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsIntCycleMatrix n A = (∃ M : CycleMatrix n, M.intMatrix = A) := rfl

@[simp, grind =] lemma isIntCycleMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsIntCycleMatrix n A ↔ ∃ M : CycleMatrix n, M.intMatrix = A := Iff.rfl

/-! ### Unitary Right-Left Non-Degenerate QYBE Solutions -/

/-- Bundled unitary right-left non-degenerate set-theoretic solution of the quantum Yang--Baxter
equation $r^{12} r^{13} r^{23} = r^{23} r^{13} r^{12}$ on $X$. -/
structure UnitaryNondegenerateQYBESolution (X : Type*) where
  /-- The underlying map $r : X \times X \to X \times X$. -/
  toFun : X × X → X × X
  /-- Proof that `toFun` satisfies `IsQYBESolution`. -/
  isQYBESolution' : IsQYBESolution toFun
  /-- Proof that `toFun` satisfies `IsUnitary` ($r^{21} \circ r = \mathrm{id}$). -/
  isUnitary' : IsUnitary toFun
  /-- Proof that `toFun` satisfies `IsRightLeftNondegenerate`. -/
  isRightLeftNondegenerate' : IsRightLeftNondegenerate toFun

attribute [nolint defsWithUnderscore] UnitaryNondegenerateQYBESolution.toFun

namespace UnitaryNondegenerateQYBESolution

variable {X : Type*} (q : UnitaryNondegenerateQYBESolution X)

@[nolint defsWithUnderscore]
instance instFunLike : FunLike (UnitaryNondegenerateQYBESolution X) (X × X) (X × X) where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

@[ext] lemma ext {q₁ q₂ : UnitaryNondegenerateQYBESolution X} (h : ∀ p : X × X, q₁ p = q₂ p) :
    q₁ = q₂ := DFunLike.ext q₁ q₂ h

@[simp, grind =] lemma toFun_eq_coe : q.toFun = q := rfl
@[simp, grind =] lemma mk_coe (f : X × X → X × X) (h₁ : IsQYBESolution f) (h₂ : IsUnitary f)
    (h₃ : IsRightLeftNondegenerate f) (p : X × X) :
    (⟨f, h₁, h₂, h₃⟩ : UnitaryNondegenerateQYBESolution X) p = f p := rfl

theorem isQYBESolution : IsQYBESolution q := q.isQYBESolution'
theorem isUnitary : IsUnitary q := q.isUnitary'
theorem isRightLeftNondegenerate : IsRightLeftNondegenerate q := q.isRightLeftNondegenerate'

end UnitaryNondegenerateQYBESolution

/-! ### Interval Partitions -/

/-- A partition of `{0, ..., k₁ - 1}` into `k` contiguous nonempty intervals `[r_c, r_{c+1})`. -/
@[ext] structure IntervalPartition (k₁ k : ℕ) where
  /-- Strictly increasing boundary indices $0 = r_0 < r_1 < \dots < r_k = k_1$. -/
  endpoints : Fin (k + 1) → ℕ
  /-- Left boundary starts at $0$. -/
  endpoints_zero : endpoints 0 = 0
  /-- Right boundary reaches $k_1$. -/
  endpoints_last : endpoints (Fin.last k) = k₁
  /-- Strict monotonicity of the boundary indices. -/
  strictMono : StrictMono endpoints

attribute [nolint defsWithUnderscore] IntervalPartition.endpoints

end Papers.arxiv_2303_09398
