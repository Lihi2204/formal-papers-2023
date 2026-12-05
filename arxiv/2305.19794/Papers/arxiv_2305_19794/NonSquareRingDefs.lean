module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import Papers.arxiv_2305_19794.Defs
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.AlgebraicLaws

/-!
# DK-STP Non-Unital Matrix Rings, Subrings, and Kronecker Multipliers

Formalizes Sections 4.1–4.2 and the Kronecker multiplier preliminaries of Section 4.3 of Daizhan
Cheng, *From DK-STP to Non-square General Linear Algebras and General Linear Groups*,
`arXiv:2305.19794v1` (`DKSTP-2.tex`, lines 753–900), under standard
Lean axioms.

## Main declarations

* `NonSquareRing`, `RightNonSquareRing`, `WeightedNonSquareRing`, `WeightedRightNonSquareRing`:
  non-unital ring wrappers on `m × n` matrices under the four DK-STP multiplications, square-case
  isomorphisms to `Matrix (Fin n) (Fin n) R`, and non-existence of identities when `m ≠ n`.
* `rowZeroSubring`, `colZeroSubring`, `rowColZeroSubring` (and right/weighted counterparts):
  zero-row and zero-column `NonUnitalSubring`s across all four DK-STP ring variants.
* `onesMat_eq_kronecker_col_row`, `onesMat_eq_kronecker_row_col`,
  `avgOnesMat_eq_smul_kronecker_col_row`, `avgOnesMat_sq`, `kroneckerReindex_onesMat_comm`,
  `kroneckerReindex_avgOnesMat_comm`: Kronecker all-ones and averaging matrix identities.

## Source correspondence

* Section 4: `NonSquareRing`,
  `RightNonSquareRing`, `WeightedNonSquareRing`, `WeightedRightNonSquareRing`,
  `equivSquareMatrix`, `not_exists_identity_of_ne`.
* Section 4: `rowZeroSubring`, `colZeroSubring`,
  `rowColZeroSubring` and right/weighted variants.
* Section 4: `onesMat_eq_kronecker_col_row`,
  `onesMat_eq_kronecker_row_col`, `avgOnesMat_sq`, `kroneckerReindex_onesMat_comm`,
  `kroneckerReindex_avgOnesMat_comm`.

## Formalization Notes

* In `DKSTP-2.tex` line 813 (`\label{e4.4}`(iii)), the membership
  predicate prints `\Col_r(A)=0, \Row_s=0` (with row/column transposed relative to the index sets
  `r ∈ \mathbf{r} ⊂ [1, m]` and `s ∈ \mathbf{s} ⊂ [1, n]`).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

/-! ### 1. DK-STP non-unital rings and non-existence of identities -/

section RingTypes

/-- Left unweighted DK-STP non-unital ring `R(m × n, R)` on `m × n` matrices. -/
@[ext] structure NonSquareRing (m n : ℕ) (R : Type*) where
  /-- Underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

/-- Right unweighted DK-STP non-unital ring `R_⋊(m × n, R)` on `m × n` matrices. -/
@[ext] structure RightNonSquareRing (m n : ℕ) (R : Type*) where
  /-- Underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

/-- Left weighted DK-STP non-unital ring `R^w_⋉(m × n, R)` on `m × n` matrices. -/
@[ext] structure WeightedNonSquareRing {R : Type*} [One R] (w : WeightFamily R) (m n : ℕ) where
  /-- Underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

/-- Right weighted DK-STP non-unital ring `R^w_⋊(m × n, R)` on `m × n` matrices. -/
@[ext]
structure WeightedRightNonSquareRing {R : Type*} [One R] (w : WeightFamily R) (m n : ℕ) where
  /-- Underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

section RingInstances
variable {m n : ℕ} {R S : Type*}

instance [Zero R] : Zero (NonSquareRing m n R) := ⟨⟨0⟩⟩
instance [Add R] : Add (NonSquareRing m n R) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance [Neg R] : Neg (NonSquareRing m n R) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance [Sub R] : Sub (NonSquareRing m n R) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance [SMul S R] : SMul S (NonSquareRing m n R) := ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance [Semiring R] : Mul (NonSquareRing m n R) := ⟨fun A B ↦ ⟨dkStp A.toMatrix B.toMatrix⟩⟩

@[simp, grind =] theorem NonSquareRing.toMatrix_zero [Zero R] :
    (0 : NonSquareRing m n R).toMatrix = 0 := by rfl
@[simp, grind =] theorem NonSquareRing.toMatrix_add [Add R] (A B : NonSquareRing m n R) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.toMatrix_neg [Neg R] (A : NonSquareRing m n R) :
    (-A).toMatrix = -A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.toMatrix_sub [Sub R] (A B : NonSquareRing m n R) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.toMatrix_smul [SMul S R] (c : S)
    (A : NonSquareRing m n R) : (c • A).toMatrix = c • A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.toMatrix_mul [Semiring R] (A B : NonSquareRing m n R) :
    (A * B).toMatrix = dkStp A.toMatrix B.toMatrix := by rfl

instance [AddCommMonoid R] : AddCommMonoid (NonSquareRing m n R) :=
  Function.Injective.addCommMonoid NonSquareRing.toMatrix (fun _ _ h ↦ NonSquareRing.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [AddCommGroup R] : AddCommGroup (NonSquareRing m n R) :=
  Function.Injective.addCommGroup NonSquareRing.toMatrix (fun _ _ h ↦ NonSquareRing.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] : NonUnitalRing (NonSquareRing m n R) where
  left_distrib _ _ _ := NonSquareRing.ext (dkStp_add_right _ _ _)
  right_distrib _ _ _ := NonSquareRing.ext (dkStp_add_left _ _ _)
  zero_mul _ := NonSquareRing.ext (dkStp_zero_left _)
  mul_zero _ := NonSquareRing.ext (dkStp_zero_right _)
  mul_assoc _ _ _ := NonSquareRing.ext (dkStp_assoc _ _ _)
instance [CommSemiring R] : Module R (NonSquareRing m n R) :=
  Function.Injective.module R
    { toFun := NonSquareRing.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ NonSquareRing.ext h) (fun _ _ ↦ rfl)
instance [CommRing R] : IsScalarTower R (NonSquareRing m n R) (NonSquareRing m n R) :=
  ⟨fun c A B ↦ NonSquareRing.ext (smul_dkStp A.toMatrix B.toMatrix c)⟩
instance [CommRing R] : SMulCommClass R (NonSquareRing m n R) (NonSquareRing m n R) :=
  ⟨fun c A B ↦ NonSquareRing.ext (dkStp_smul A.toMatrix B.toMatrix c).symm⟩

/-- Additive equivalence `NonSquareRing m n R ≃+ Matrix (Fin m) (Fin n) R`. -/
def NonSquareRing.equivMatrix [AddCommGroup R] :
    NonSquareRing m n R ≃+ Matrix (Fin m) (Fin n) R where
  toFun := NonSquareRing.toMatrix; invFun := NonSquareRing.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
@[simp, grind =] theorem NonSquareRing.equivMatrix_apply [AddCommGroup R]
    (A : NonSquareRing m n R) : A.equivMatrix = A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.equivMatrix_symm_apply [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) : NonSquareRing.equivMatrix.symm A = ⟨A⟩ := by rfl

/-- Square-case ring isomorphism `NonSquareRing n n R ≃+* Matrix (Fin n) (Fin n) R`. -/
def NonSquareRing.equivSquareMatrix [CommRing R] [NeZero n] :
    NonSquareRing n n R ≃+* Matrix (Fin n) (Fin n) R where
  __ := NonSquareRing.equivMatrix; map_mul' A B := dkStp_eq_mul A.toMatrix B.toMatrix
@[simp, grind =] theorem NonSquareRing.equivSquareMatrix_apply [CommRing R] [NeZero n]
    (A : NonSquareRing n n R) : NonSquareRing.equivSquareMatrix A = A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareRing.equivSquareMatrix_symm_apply [CommRing R] [NeZero n]
    (A : Matrix (Fin n) (Fin n) R) : NonSquareRing.equivSquareMatrix.symm A = ⟨A⟩ := by rfl

instance [Zero R] : Zero (RightNonSquareRing m n R) := ⟨⟨0⟩⟩
instance [Add R] : Add (RightNonSquareRing m n R) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance [Neg R] : Neg (RightNonSquareRing m n R) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance [Sub R] : Sub (RightNonSquareRing m n R) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance [SMul S R] : SMul S (RightNonSquareRing m n R) := ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance [Semiring R] : Mul (RightNonSquareRing m n R) :=
  ⟨fun A B ↦ ⟨rightDkStp A.toMatrix B.toMatrix⟩⟩

@[simp, grind =] theorem RightNonSquareRing.toMatrix_zero [Zero R] :
    (0 : RightNonSquareRing m n R).toMatrix = 0 := by rfl
@[simp, grind =] theorem RightNonSquareRing.toMatrix_add [Add R] (A B : RightNonSquareRing m n R) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.toMatrix_neg [Neg R] (A : RightNonSquareRing m n R) :
    (-A).toMatrix = -A.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.toMatrix_sub [Sub R] (A B : RightNonSquareRing m n R) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.toMatrix_smul [SMul S R] (c : S)
    (A : RightNonSquareRing m n R) : (c • A).toMatrix = c • A.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.toMatrix_mul [Semiring R]
    (A B : RightNonSquareRing m n R) : (A * B).toMatrix = rightDkStp A.toMatrix B.toMatrix := by
  rfl

instance [AddCommMonoid R] : AddCommMonoid (RightNonSquareRing m n R) :=
  Function.Injective.addCommMonoid RightNonSquareRing.toMatrix
    (fun _ _ h ↦ RightNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [AddCommGroup R] : AddCommGroup (RightNonSquareRing m n R) :=
  Function.Injective.addCommGroup RightNonSquareRing.toMatrix
    (fun _ _ h ↦ RightNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] : NonUnitalRing (RightNonSquareRing m n R) where
  left_distrib _ _ _ := RightNonSquareRing.ext (rightDkStp_add_right _ _ _)
  right_distrib _ _ _ := RightNonSquareRing.ext (rightDkStp_add_left _ _ _)
  zero_mul _ := RightNonSquareRing.ext (rightDkStp_zero_left _)
  mul_zero _ := RightNonSquareRing.ext (rightDkStp_zero_right _)
  mul_assoc _ _ _ := RightNonSquareRing.ext (rightDkStp_assoc _ _ _)
instance [CommSemiring R] : Module R (RightNonSquareRing m n R) :=
  Function.Injective.module R
    { toFun := RightNonSquareRing.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ RightNonSquareRing.ext h) (fun _ _ ↦ rfl)
instance [CommRing R] : IsScalarTower R (RightNonSquareRing m n R) (RightNonSquareRing m n R) :=
  ⟨fun c A B ↦ RightNonSquareRing.ext (smul_rightDkStp A.toMatrix B.toMatrix c)⟩
instance [CommRing R] : SMulCommClass R (RightNonSquareRing m n R) (RightNonSquareRing m n R) :=
  ⟨fun c A B ↦ RightNonSquareRing.ext (rightDkStp_smul A.toMatrix B.toMatrix c).symm⟩

/-- Additive equivalence `RightNonSquareRing m n R ≃+ Matrix (Fin m) (Fin n) R`. -/
def RightNonSquareRing.equivMatrix [AddCommGroup R] :
    RightNonSquareRing m n R ≃+ Matrix (Fin m) (Fin n) R where
  toFun := RightNonSquareRing.toMatrix; invFun := RightNonSquareRing.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
@[simp, grind =] theorem RightNonSquareRing.equivMatrix_apply [AddCommGroup R]
    (A : RightNonSquareRing m n R) : A.equivMatrix = A.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.equivMatrix_symm_apply [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) : RightNonSquareRing.equivMatrix.symm A = ⟨A⟩ := by rfl

/-- Square-case ring isomorphism `RightNonSquareRing n n R ≃+* Matrix (Fin n) (Fin n) R`. -/
def RightNonSquareRing.equivSquareMatrix [CommRing R] [NeZero n] :
    RightNonSquareRing n n R ≃+* Matrix (Fin n) (Fin n) R where
  __ := RightNonSquareRing.equivMatrix; map_mul' A B := rightDkStp_eq_mul A.toMatrix B.toMatrix
@[simp, grind =] theorem RightNonSquareRing.equivSquareMatrix_apply [CommRing R] [NeZero n]
    (A : RightNonSquareRing n n R) : RightNonSquareRing.equivSquareMatrix A = A.toMatrix := by rfl
@[simp, grind =] theorem RightNonSquareRing.equivSquareMatrix_symm_apply [CommRing R] [NeZero n]
    (A : Matrix (Fin n) (Fin n) R) : RightNonSquareRing.equivSquareMatrix.symm A = ⟨A⟩ := by rfl

instance [One R] [Zero R] {w : WeightFamily R} : Zero (WeightedNonSquareRing w m n) := ⟨⟨0⟩⟩
instance [One R] [Add R] {w : WeightFamily R} : Add (WeightedNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance [One R] [Neg R] {w : WeightFamily R} : Neg (WeightedNonSquareRing w m n) :=
  ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance [One R] [Sub R] {w : WeightFamily R} : Sub (WeightedNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance [One R] [SMul S R] {w : WeightFamily R} : SMul S (WeightedNonSquareRing w m n) :=
  ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance [Semiring R] {w : WeightFamily R} : Mul (WeightedNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨weightedDkStp w A.toMatrix B.toMatrix⟩⟩

@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_zero [One R] [Zero R] {w : WeightFamily R} :
    (0 : WeightedNonSquareRing w m n).toMatrix = 0 := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_add [One R] [Add R] {w : WeightFamily R}
    (A B : WeightedNonSquareRing w m n) : (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_neg [One R] [Neg R] {w : WeightFamily R}
    (A : WeightedNonSquareRing w m n) : (-A).toMatrix = -A.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_sub [One R] [Sub R] {w : WeightFamily R}
    (A B : WeightedNonSquareRing w m n) : (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_smul [One R] [SMul S R] {w : WeightFamily R}
    (c : S) (A : WeightedNonSquareRing w m n) : (c • A).toMatrix = c • A.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.toMatrix_mul [Semiring R] {w : WeightFamily R}
    (A B : WeightedNonSquareRing w m n) :
    (A * B).toMatrix = weightedDkStp w A.toMatrix B.toMatrix := by rfl

instance [One R] [AddCommMonoid R] {w : WeightFamily R} :
    AddCommMonoid (WeightedNonSquareRing w m n) :=
  Function.Injective.addCommMonoid WeightedNonSquareRing.toMatrix
    (fun _ _ h ↦ WeightedNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [One R] [AddCommGroup R] {w : WeightFamily R} :
    AddCommGroup (WeightedNonSquareRing w m n) :=
  Function.Injective.addCommGroup WeightedNonSquareRing.toMatrix
    (fun _ _ h ↦ WeightedNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] {w : WeightFamily R} : NonUnitalRing (WeightedNonSquareRing w m n) where
  left_distrib _ _ _ := WeightedNonSquareRing.ext (weightedDkStp_add_right w _ _ _)
  right_distrib _ _ _ := WeightedNonSquareRing.ext (weightedDkStp_add_left w _ _ _)
  zero_mul _ := WeightedNonSquareRing.ext (weightedDkStp_zero_left w _)
  mul_zero _ := WeightedNonSquareRing.ext (weightedDkStp_zero_right w _)
  mul_assoc _ _ _ := WeightedNonSquareRing.ext (weightedDkStp_assoc w _ _ _)
instance [CommSemiring R] {w : WeightFamily R} : Module R (WeightedNonSquareRing w m n) :=
  Function.Injective.module R
    { toFun := WeightedNonSquareRing.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedNonSquareRing.ext h) (fun _ _ ↦ rfl)
instance [CommRing R] {w : WeightFamily R} :
    IsScalarTower R (WeightedNonSquareRing w m n) (WeightedNonSquareRing w m n) :=
  ⟨fun c A B ↦ WeightedNonSquareRing.ext (smul_weightedDkStp w A.toMatrix B.toMatrix c)⟩
instance [CommRing R] {w : WeightFamily R} :
    SMulCommClass R (WeightedNonSquareRing w m n) (WeightedNonSquareRing w m n) :=
  ⟨fun c A B ↦ WeightedNonSquareRing.ext (weightedDkStp_smul w A.toMatrix B.toMatrix c).symm⟩

/-- Additive equivalence `WeightedNonSquareRing w m n ≃+ Matrix (Fin m) (Fin n) R`. -/
def WeightedNonSquareRing.equivMatrix [One R] [AddCommGroup R] {w : WeightFamily R} :
    WeightedNonSquareRing w m n ≃+ Matrix (Fin m) (Fin n) R where
  toFun := WeightedNonSquareRing.toMatrix; invFun := WeightedNonSquareRing.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
@[simp, grind =] theorem WeightedNonSquareRing.equivMatrix_apply [One R] [AddCommGroup R]
    {w : WeightFamily R} (A : WeightedNonSquareRing w m n) : A.equivMatrix = A.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.equivMatrix_symm_apply [One R] [AddCommGroup R]
    {w : WeightFamily R} (A : Matrix (Fin m) (Fin n) R) :
    (WeightedNonSquareRing.equivMatrix (w := w)).symm A = ⟨A⟩ := by rfl

/-- Square-case ring isomorphism `WeightedNonSquareRing w n n ≃+* Matrix (Fin n) (Fin n) R`. -/
def WeightedNonSquareRing.equivSquareMatrix [CommRing R] [NeZero n] {w : WeightFamily R} :
    WeightedNonSquareRing w n n ≃+* Matrix (Fin n) (Fin n) R where
  __ := WeightedNonSquareRing.equivMatrix
  map_mul' A B := weightedDkStp_eq_mul w A.toMatrix B.toMatrix
@[simp, grind =] theorem WeightedNonSquareRing.equivSquareMatrix_apply [CommRing R] [NeZero n]
    {w : WeightFamily R} (A : WeightedNonSquareRing w n n) :
    WeightedNonSquareRing.equivSquareMatrix A = A.toMatrix := by rfl
@[simp, grind =] theorem WeightedNonSquareRing.equivSquareMatrix_symm_apply [CommRing R] [NeZero n]
    {w : WeightFamily R} (A : Matrix (Fin n) (Fin n) R) :
    (WeightedNonSquareRing.equivSquareMatrix (w := w)).symm A = ⟨A⟩ := by rfl

instance [One R] [Zero R] {w : WeightFamily R} : Zero (WeightedRightNonSquareRing w m n) := ⟨⟨0⟩⟩
instance [One R] [Add R] {w : WeightFamily R} : Add (WeightedRightNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance [One R] [Neg R] {w : WeightFamily R} : Neg (WeightedRightNonSquareRing w m n) :=
  ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance [One R] [Sub R] {w : WeightFamily R} : Sub (WeightedRightNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance [One R] [SMul S R] {w : WeightFamily R} : SMul S (WeightedRightNonSquareRing w m n) :=
  ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance [Semiring R] {w : WeightFamily R} : Mul (WeightedRightNonSquareRing w m n) :=
  ⟨fun A B ↦ ⟨weightedRightDkStp w A.toMatrix B.toMatrix⟩⟩

@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_zero [One R] [Zero R]
    {w : WeightFamily R} : (0 : WeightedRightNonSquareRing w m n).toMatrix = 0 := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_add [One R] [Add R]
    {w : WeightFamily R} (A B : WeightedRightNonSquareRing w m n) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_neg [One R] [Neg R]
    {w : WeightFamily R} (A : WeightedRightNonSquareRing w m n) :
    (-A).toMatrix = -A.toMatrix := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_sub [One R] [Sub R]
    {w : WeightFamily R} (A B : WeightedRightNonSquareRing w m n) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_smul [One R] [SMul S R]
    {w : WeightFamily R} (c : S) (A : WeightedRightNonSquareRing w m n) :
    (c • A).toMatrix = c • A.toMatrix := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.toMatrix_mul [Semiring R]
    {w : WeightFamily R} (A B : WeightedRightNonSquareRing w m n) :
    (A * B).toMatrix = weightedRightDkStp w A.toMatrix B.toMatrix := by rfl

instance [One R] [AddCommMonoid R] {w : WeightFamily R} :
    AddCommMonoid (WeightedRightNonSquareRing w m n) :=
  Function.Injective.addCommMonoid WeightedRightNonSquareRing.toMatrix
    (fun _ _ h ↦ WeightedRightNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [One R] [AddCommGroup R] {w : WeightFamily R} :
    AddCommGroup (WeightedRightNonSquareRing w m n) :=
  Function.Injective.addCommGroup WeightedRightNonSquareRing.toMatrix
    (fun _ _ h ↦ WeightedRightNonSquareRing.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] {w : WeightFamily R} :
    NonUnitalRing (WeightedRightNonSquareRing w m n) where
  left_distrib _ _ _ := WeightedRightNonSquareRing.ext (weightedRightDkStp_add_right w _ _ _)
  right_distrib _ _ _ := WeightedRightNonSquareRing.ext (weightedRightDkStp_add_left w _ _ _)
  zero_mul _ := WeightedRightNonSquareRing.ext (weightedRightDkStp_zero_left w _)
  mul_zero _ := WeightedRightNonSquareRing.ext (weightedRightDkStp_zero_right w _)
  mul_assoc _ _ _ := WeightedRightNonSquareRing.ext (weightedRightDkStp_assoc w _ _ _)
instance [CommSemiring R] {w : WeightFamily R} : Module R (WeightedRightNonSquareRing w m n) :=
  Function.Injective.module R
    { toFun := WeightedRightNonSquareRing.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedRightNonSquareRing.ext h) (fun _ _ ↦ rfl)
instance [CommRing R] {w : WeightFamily R} :
    IsScalarTower R (WeightedRightNonSquareRing w m n) (WeightedRightNonSquareRing w m n) :=
  ⟨fun c A B ↦ WeightedRightNonSquareRing.ext (smul_weightedRightDkStp w A.toMatrix B.toMatrix c)⟩
instance [CommRing R] {w : WeightFamily R} :
    SMulCommClass R (WeightedRightNonSquareRing w m n) (WeightedRightNonSquareRing w m n) :=
  ⟨fun c A B ↦
    WeightedRightNonSquareRing.ext (weightedRightDkStp_smul w A.toMatrix B.toMatrix c).symm⟩

/-- Additive equivalence `WeightedRightNonSquareRing w m n ≃+ Matrix (Fin m) (Fin n) R`. -/
def WeightedRightNonSquareRing.equivMatrix [One R] [AddCommGroup R] {w : WeightFamily R} :
    WeightedRightNonSquareRing w m n ≃+ Matrix (Fin m) (Fin n) R where
  toFun := WeightedRightNonSquareRing.toMatrix; invFun := WeightedRightNonSquareRing.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.equivMatrix_apply [One R] [AddCommGroup R]
    {w : WeightFamily R} (A : WeightedRightNonSquareRing w m n) : A.equivMatrix = A.toMatrix := by
  rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.equivMatrix_symm_apply [One R]
    [AddCommGroup R] {w : WeightFamily R} (A : Matrix (Fin m) (Fin n) R) :
    (WeightedRightNonSquareRing.equivMatrix (w := w)).symm A = ⟨A⟩ := by rfl

/-- Square-case ring isomorphism
`WeightedRightNonSquareRing w n n ≃+* Matrix (Fin n) (Fin n) R`. -/
def WeightedRightNonSquareRing.equivSquareMatrix [CommRing R] [NeZero n] {w : WeightFamily R} :
    WeightedRightNonSquareRing w n n ≃+* Matrix (Fin n) (Fin n) R where
  __ := WeightedRightNonSquareRing.equivMatrix
  map_mul' A B := weightedRightDkStp_eq_mul w A.toMatrix B.toMatrix
@[simp, grind =] theorem WeightedRightNonSquareRing.equivSquareMatrix_apply [CommRing R]
    [NeZero n] {w : WeightFamily R} (A : WeightedRightNonSquareRing w n n) :
    WeightedRightNonSquareRing.equivSquareMatrix A = A.toMatrix := by rfl
@[simp, grind =] theorem WeightedRightNonSquareRing.equivSquareMatrix_symm_apply [CommRing R]
    [NeZero n] {w : WeightFamily R} (A : Matrix (Fin n) (Fin n) R) :
    (WeightedRightNonSquareRing.equivSquareMatrix (w := w)).symm A = ⟨A⟩ := by rfl

end RingInstances

section NonUnitality
private lemma not_exists_identity_bridge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n)
    {F : Type*} [Field F] (Ψ : Matrix (Fin n) (Fin m) F) :
    ¬ ∃ E : Matrix (Fin m) (Fin n) F,
      ∀ X : Matrix (Fin m) (Fin n) F, E * Ψ * X = X ∧ X * Ψ * E = X := by
  rintro ⟨E, hE⟩
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · have hM : Ψ * E = 1 := by
      ext j k
      have hx := congrFun (congrFun (hE (Matrix.single ⟨0, hm⟩ j 1)).2 ⟨0, hm⟩) k
      simpa [Matrix.mul_assoc, Matrix.one_apply, Matrix.single_apply] using hx
    have hr : (Ψ * E).rank = n := by rw [hM, Matrix.rank_one, Fintype.card_fin]
    have hle : (Ψ * E).rank ≤ m := (Matrix.rank_mul_le_left Ψ E).trans (Matrix.rank_le_width Ψ)
    omega
  · have hN : E * Ψ = 1 := by
      ext i k
      have hx := congrFun (congrFun (hE (Matrix.single k ⟨0, hn⟩ 1)).1 i) ⟨0, hn⟩
      simpa [Matrix.mul_assoc, Matrix.one_apply, Matrix.single_apply, eq_comm] using hx
    have hr : (E * Ψ).rank = m := by rw [hN, Matrix.rank_one, Fintype.card_fin]
    have hle : (E * Ψ).rank ≤ n := (Matrix.rank_mul_le_right E Ψ).trans (Matrix.rank_le_height Ψ)
    omega

/-- `NonSquareRing m n F` has no multiplicative identity whenever `1 ≤ m`, `1 ≤ n`, `m ≠ n`. -/
theorem NonSquareRing.not_exists_identity_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) (F : Type*) [Field F] :
    ¬ ∃ E : NonSquareRing m n F, ∀ X : NonSquareRing m n F, E * X = X ∧ X * E = X := by
  rintro ⟨E, hE⟩
  refine not_exists_identity_bridge hm hn hne (bridgeLeft n m F) ⟨E.toMatrix, fun X ↦ ?_⟩
  simpa [dkStp_eq_mul_bridgeLeft_mul, NonSquareRing.ext_iff] using hE ⟨X⟩

/-- `RightNonSquareRing m n F` has no multiplicative identity whenever `1 ≤ m`, `1 ≤ n`, `m ≠ n`.
-/
theorem RightNonSquareRing.not_exists_identity_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) (F : Type*) [Field F] :
    ¬ ∃ E : RightNonSquareRing m n F, ∀ X : RightNonSquareRing m n F, E * X = X ∧ X * E = X := by
  rintro ⟨E, hE⟩
  refine not_exists_identity_bridge hm hn hne (bridgeRight n m F) ⟨E.toMatrix, fun X ↦ ?_⟩
  simpa [rightDkStp_eq_mul_bridgeRight_mul, RightNonSquareRing.ext_iff] using hE ⟨X⟩

/-- `WeightedNonSquareRing w m n` has no multiplicative identity when `1 ≤ m`, `1 ≤ n`, `m ≠ n`. -/
theorem WeightedNonSquareRing.not_exists_identity_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) {F : Type*} [Field F] (w : WeightFamily F) :
    ¬ ∃ E : WeightedNonSquareRing w m n,
      ∀ X : WeightedNonSquareRing w m n, E * X = X ∧ X * E = X := by
  rintro ⟨E, hE⟩
  refine not_exists_identity_bridge hm hn hne (weightedBridgeLeft w n m) ⟨E.toMatrix, fun X ↦ ?_⟩
  simpa [weightedDkStp_eq_mul_weightedBridgeLeft_mul, WeightedNonSquareRing.ext_iff] using hE ⟨X⟩

/-- `WeightedRightNonSquareRing w m n` has no identity when `1 ≤ m`, `1 ≤ n`, `m ≠ n`. -/
theorem WeightedRightNonSquareRing.not_exists_identity_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) {F : Type*} [Field F] (w : WeightFamily F) :
    ¬ ∃ E : WeightedRightNonSquareRing w m n,
      ∀ X : WeightedRightNonSquareRing w m n, E * X = X ∧ X * E = X := by
  rintro ⟨E, hE⟩
  refine not_exists_identity_bridge hm hn hne (weightedBridgeRight w n m) ⟨E.toMatrix, fun X ↦ ?_⟩
  simpa [weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    WeightedRightNonSquareRing.ext_iff] using hE ⟨X⟩

end NonUnitality
end RingTypes

/-! ### 2. Row-zero, column-zero, and mixed subrings -/

section Subrings

private def mkRowZeroSubring {m n : ℕ} {S : Type*} [NonUnitalRing S]
    {R : Type*} [CommRing R] (toM : S → Matrix (Fin m) (Fin n) R)
    (h0 : toM 0 = 0) (hadd : ∀ A B, toM (A + B) = toM A + toM B) (hneg : ∀ A, toM (-A) = -toM A)
    (Ψ : Matrix (Fin n) (Fin m) R) (hmul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B)
    (rows : Set (Fin m)) : NonUnitalSubring S where
  carrier := {A | ∀ i ∈ rows, ∀ j, toM A i j = 0}
  zero_mem' i _ j := by simp [h0]
  add_mem' hA hB i hi j := by simp [hadd, hA i hi j, hB i hi j]
  neg_mem' hA i hi j := by simp [hneg, hA i hi j]
  mul_mem' hA _ i hi j := by rw [hmul]; simp [Matrix.mul_apply, hA i hi]

private def mkColZeroSubring {m n : ℕ} {S : Type*} [NonUnitalRing S]
    {R : Type*} [CommRing R] (toM : S → Matrix (Fin m) (Fin n) R)
    (h0 : toM 0 = 0) (hadd : ∀ A B, toM (A + B) = toM A + toM B) (hneg : ∀ A, toM (-A) = -toM A)
    (Ψ : Matrix (Fin n) (Fin m) R) (hmul : ∀ A B : S, toM (A * B) = toM A * Ψ * toM B)
    (cols : Set (Fin n)) : NonUnitalSubring S where
  carrier := {A | ∀ i, ∀ j ∈ cols, toM A i j = 0}
  zero_mem' i j _ := by simp [h0]
  add_mem' hA hB i j hj := by simp [hadd, hA i j hj, hB i j hj]
  neg_mem' hA i j hj := by simp [hneg, hA i j hj]
  mul_mem' _ hB i j hj := by rw [hmul]; simp [Matrix.mul_apply, hB _ j hj]

variable {m n : ℕ} {R : Type*} [CommRing R] (w : WeightFamily R)

/-- Subring of `NonSquareRing m n R` with prescribed zero rows `rows`. -/
def rowZeroSubring (rows : Set (Fin m)) : NonUnitalSubring (NonSquareRing m n R) :=
  mkRowZeroSubring NonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (bridgeLeft n m R)
    (fun A B ↦ dkStp_eq_mul_bridgeLeft_mul A.toMatrix B.toMatrix) rows
/-- Subring of `NonSquareRing m n R` with prescribed zero columns `cols`. -/
def colZeroSubring (cols : Set (Fin n)) : NonUnitalSubring (NonSquareRing m n R) :=
  mkColZeroSubring NonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (bridgeLeft n m R)
    (fun A B ↦ dkStp_eq_mul_bridgeLeft_mul A.toMatrix B.toMatrix) cols
/-- Subring of `NonSquareRing m n R` with zero rows `rows` and zero columns `cols`. -/
def rowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n)) :
    NonUnitalSubring (NonSquareRing m n R) := rowZeroSubring rows ⊓ colZeroSubring cols

@[simp, grind =] theorem mem_rowZeroSubring (rows : Set (Fin m)) (A : NonSquareRing m n R) :
    A ∈ rowZeroSubring rows ↔ ∀ i ∈ rows, ∀ j, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_colZeroSubring (cols : Set (Fin n)) (A : NonSquareRing m n R) :
    A ∈ colZeroSubring cols ↔ ∀ i, ∀ j ∈ cols, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_rowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n))
    (A : NonSquareRing m n R) :
    A ∈ rowColZeroSubring rows cols ↔
      (∀ i ∈ rows, ∀ j, A.toMatrix i j = 0) ∧ (∀ i, ∀ j ∈ cols, A.toMatrix i j = 0) := Iff.rfl

/-- Subring of `RightNonSquareRing m n R` with prescribed zero rows `rows`. -/
def rightRowZeroSubring (rows : Set (Fin m)) : NonUnitalSubring (RightNonSquareRing m n R) :=
  mkRowZeroSubring RightNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (bridgeRight n m R) (fun A B ↦ rightDkStp_eq_mul_bridgeRight_mul A.toMatrix B.toMatrix) rows
/-- Subring of `RightNonSquareRing m n R` with prescribed zero columns `cols`. -/
def rightColZeroSubring (cols : Set (Fin n)) : NonUnitalSubring (RightNonSquareRing m n R) :=
  mkColZeroSubring RightNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (bridgeRight n m R) (fun A B ↦ rightDkStp_eq_mul_bridgeRight_mul A.toMatrix B.toMatrix) cols
/-- Subring of `RightNonSquareRing m n R` with zero rows `rows` and zero columns `cols`. -/
def rightRowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n)) :
    NonUnitalSubring (RightNonSquareRing m n R) :=
  rightRowZeroSubring rows ⊓ rightColZeroSubring cols

@[simp, grind =] theorem mem_rightRowZeroSubring (rows : Set (Fin m))
    (A : RightNonSquareRing m n R) :
    A ∈ rightRowZeroSubring rows ↔ ∀ i ∈ rows, ∀ j, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_rightColZeroSubring (cols : Set (Fin n))
    (A : RightNonSquareRing m n R) :
    A ∈ rightColZeroSubring cols ↔ ∀ i, ∀ j ∈ cols, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_rightRowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n))
    (A : RightNonSquareRing m n R) :
    A ∈ rightRowColZeroSubring rows cols ↔
      (∀ i ∈ rows, ∀ j, A.toMatrix i j = 0) ∧ (∀ i, ∀ j ∈ cols, A.toMatrix i j = 0) := Iff.rfl

/-- Subring of `WeightedNonSquareRing w m n` with prescribed zero rows `rows`. -/
def weightedRowZeroSubring (rows : Set (Fin m)) :
    NonUnitalSubring (WeightedNonSquareRing w m n) :=
  mkRowZeroSubring WeightedNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (weightedBridgeLeft w n m)
    (fun A B ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w A.toMatrix B.toMatrix) rows
/-- Subring of `WeightedNonSquareRing w m n` with prescribed zero columns `cols`. -/
def weightedColZeroSubring (cols : Set (Fin n)) :
    NonUnitalSubring (WeightedNonSquareRing w m n) :=
  mkColZeroSubring WeightedNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (weightedBridgeLeft w n m)
    (fun A B ↦ weightedDkStp_eq_mul_weightedBridgeLeft_mul w A.toMatrix B.toMatrix) cols
/-- Subring of `WeightedNonSquareRing w m n` with zero rows `rows` and zero columns `cols`. -/
def weightedRowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n)) :
    NonUnitalSubring (WeightedNonSquareRing w m n) :=
  weightedRowZeroSubring w rows ⊓ weightedColZeroSubring w cols

@[simp, grind =] theorem mem_weightedRowZeroSubring (rows : Set (Fin m))
    (A : WeightedNonSquareRing w m n) :
    A ∈ weightedRowZeroSubring w rows ↔ ∀ i ∈ rows, ∀ j, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_weightedColZeroSubring (cols : Set (Fin n))
    (A : WeightedNonSquareRing w m n) :
    A ∈ weightedColZeroSubring w cols ↔ ∀ i, ∀ j ∈ cols, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_weightedRowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n))
    (A : WeightedNonSquareRing w m n) :
    A ∈ weightedRowColZeroSubring w rows cols ↔
      (∀ i ∈ rows, ∀ j, A.toMatrix i j = 0) ∧ (∀ i, ∀ j ∈ cols, A.toMatrix i j = 0) := Iff.rfl

/-- Subring of `WeightedRightNonSquareRing w m n` with prescribed zero rows `rows`. -/
def weightedRightRowZeroSubring (rows : Set (Fin m)) :
    NonUnitalSubring (WeightedRightNonSquareRing w m n) :=
  mkRowZeroSubring WeightedRightNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (weightedBridgeRight w n m)
    (fun A B ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w A.toMatrix B.toMatrix) rows
/-- Subring of `WeightedRightNonSquareRing w m n` with prescribed zero columns `cols`. -/
def weightedRightColZeroSubring (cols : Set (Fin n)) :
    NonUnitalSubring (WeightedRightNonSquareRing w m n) :=
  mkColZeroSubring WeightedRightNonSquareRing.toMatrix rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (weightedBridgeRight w n m)
    (fun A B ↦ weightedRightDkStp_eq_mul_weightedBridgeRight_mul w A.toMatrix B.toMatrix) cols
/-- Subring of `WeightedRightNonSquareRing w m n` with zero rows `rows` and zero columns `cols`.
-/
def weightedRightRowColZeroSubring (rows : Set (Fin m)) (cols : Set (Fin n)) :
    NonUnitalSubring (WeightedRightNonSquareRing w m n) :=
  weightedRightRowZeroSubring w rows ⊓ weightedRightColZeroSubring w cols

@[simp, grind =] theorem mem_weightedRightRowZeroSubring (rows : Set (Fin m))
    (A : WeightedRightNonSquareRing w m n) :
    A ∈ weightedRightRowZeroSubring w rows ↔ ∀ i ∈ rows, ∀ j, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_weightedRightColZeroSubring (cols : Set (Fin n))
    (A : WeightedRightNonSquareRing w m n) :
    A ∈ weightedRightColZeroSubring w cols ↔ ∀ i, ∀ j ∈ cols, A.toMatrix i j = 0 := Iff.rfl
@[simp, grind =] theorem mem_weightedRightRowColZeroSubring (rows : Set (Fin m))
    (cols : Set (Fin n)) (A : WeightedRightNonSquareRing w m n) :
    A ∈ weightedRightRowColZeroSubring w rows cols ↔
      (∀ i ∈ rows, ∀ j, A.toMatrix i j = 0) ∧ (∀ i, ∀ j ∈ cols, A.toMatrix i j = 0) := Iff.rfl

end Subrings

/-! ### 3. Kronecker all-ones and averaging multiplier identities -/

section KroneckerOnes

/-- Outer Kronecker factorization `\mathbf{1}_{p\times q} = \mathbf{1}_p \otimes \mathbf{1}_q^T`.
-/
theorem onesMat_eq_kronecker_col_row (p q : ℕ) (R : Type*) [MulOneClass R] :
    onesMat p q R = reindex (finCongr (mul_one p)) (finCongr (one_mul q))
      (kroneckerReindex (stpColMat (onesVec p R)) (stpRowMat (onesVec q R))) := by
  ext i j; simp [onesMat_apply, kroneckerReindex_apply]

/-- Reversed outer Kronecker factorization
`\mathbf{1}_{p\times q} = \mathbf{1}_q^T \otimes \mathbf{1}_p`. -/
theorem onesMat_eq_kronecker_row_col (p q : ℕ) (R : Type*) [MulOneClass R] :
    onesMat p q R = reindex (finCongr (one_mul p)) (finCongr (mul_one q))
      (kroneckerReindex (stpRowMat (onesVec q R)) (stpColMat (onesVec p R))) := by
  ext i j; simp [onesMat_apply, kroneckerReindex_apply]

/-- Outer Kronecker factorization `J_p = p⁻¹ • (\mathbf{1}_p \otimes \mathbf{1}_p^T)`. -/
theorem avgOnesMat_eq_smul_kronecker_col_row (p : ℕ) (F : Type*) [Field F] :
    avgOnesMat p F = (p : F)⁻¹ • reindex (finCongr (mul_one p)) (finCongr (one_mul p))
      (kroneckerReindex (stpColMat (onesVec p F)) (stpRowMat (onesVec p F))) := by
  rw [← onesMat_eq_kronecker_col_row, avgOnesMat_def]

/-- Reversed outer Kronecker factorization `J_p = p⁻¹ • (\mathbf{1}_p^T \otimes \mathbf{1}_p)`. -/
theorem avgOnesMat_eq_smul_kronecker_row_col (p : ℕ) (F : Type*) [Field F] :
    avgOnesMat p F = (p : F)⁻¹ • reindex (finCongr (one_mul p)) (finCongr (mul_one p))
      (kroneckerReindex (stpRowMat (onesVec p F)) (stpColMat (onesVec p F))) := by
  rw [← onesMat_eq_kronecker_row_col, avgOnesMat_def]

/-- Idempotence `J_s * J_s = J_s` whenever `(s : F) ≠ 0`. -/
theorem avgOnesMat_sq {s : ℕ} {F : Type*} [Field F] (hs : (s : F) ≠ 0) :
    avgOnesMat s F * avgOnesMat s F = avgOnesMat s F := by
  ext i j; simp [Matrix.mul_apply, hs]

/-- Commutation `\mathbf{1}_{p\times q} \otimes \mathbf{1}_s = \mathbf{1}_s \otimes
\mathbf{1}_{p\times q}` up to `finCongr`. -/
theorem kroneckerReindex_onesMat_comm (p q s : ℕ) (R : Type*) [MulOneClass R] :
    reindex (finCongr (Nat.mul_comm p s)) (finCongr (Nat.mul_comm q 1))
      (kroneckerReindex (onesMat p q R) (stpColMat (onesVec s R))) =
      kroneckerReindex (stpColMat (onesVec s R)) (onesMat p q R) := by
  ext i j; simp [kroneckerReindex_apply]

/-- Row-vector commutation `\mathbf{1}_{p\times q} \otimes \mathbf{1}_s^T =
\mathbf{1}_s^T \otimes \mathbf{1}_{p\times q}` up to `finCongr`. -/
theorem kroneckerReindex_onesMat_row_comm (p q s : ℕ) (R : Type*) [MulOneClass R] :
    reindex (finCongr (Nat.mul_comm p 1)) (finCongr (Nat.mul_comm q s))
      (kroneckerReindex (onesMat p q R) (stpRowMat (onesVec s R))) =
      kroneckerReindex (stpRowMat (onesVec s R)) (onesMat p q R) := by
  ext i j; simp [kroneckerReindex_apply]

/-- Averaging matrix commutation `J_p \otimes \mathbf{1}_s = \mathbf{1}_s \otimes J_p` up to
`finCongr`. -/
theorem kroneckerReindex_avgOnesMat_comm (p s : ℕ) (F : Type*) [Field F] :
    reindex (finCongr (Nat.mul_comm p s)) (finCongr (Nat.mul_comm p 1))
      (kroneckerReindex (avgOnesMat p F) (stpColMat (onesVec s F))) =
      kroneckerReindex (stpColMat (onesVec s F)) (avgOnesMat p F) := by
  ext i j; simp [kroneckerReindex_apply]

/-- Averaging matrix row commutation `J_p \otimes \mathbf{1}_s^T = \mathbf{1}_s^T \otimes J_p` up
to `finCongr`. -/
theorem kroneckerReindex_avgOnesMat_row_comm (p s : ℕ) (F : Type*) [Field F] :
    reindex (finCongr (Nat.mul_comm p 1)) (finCongr (Nat.mul_comm p s))
      (kroneckerReindex (avgOnesMat p F) (stpRowMat (onesVec s F))) =
      kroneckerReindex (stpRowMat (onesVec s F)) (avgOnesMat p F) := by
  ext i j; simp [kroneckerReindex_apply]

end KroneckerOnes

end Papers.arxiv_2305_19794
