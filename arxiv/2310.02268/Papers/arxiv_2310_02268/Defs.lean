module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick T. Perkins, Xiang Gao, "Dual
   Dictionaries in Linear Programming", arXiv:2310.02268v1, https://arxiv.org/abs/2310.02268v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Programming Setup, Slack Variables, and Primal/Dual Dictionaries

Canonical data structures and definitions for Section 1 of Patrick T. Perkins and Xiang Gao,
*Dual Dictionaries in Linear Programming* (`arXiv:2310.02268v1`, math.OC, 2023):

1. **Primal and dual linear programs in maximization inequality form** (Equations (1.1)–(1.2))
   bridged to `LinearProgramming.IsIneqDualFeasible` and `LinearProgramming.IsIneqPrimalFeasible`
   from `PaperLib.Optimization.LinearProgramming.StrongDuality`.
2. **Slack-augmented constraint matrix** `slackMatrix A₀ = [A₀  I]` and extended objective
   `extCost c = [c, 0]`, bridged to `LinearProgramming.IsPrimalFeasible` from
   `PaperLib.Optimization.LinearProgramming.StandardForm`.
3. **Ordered basis/nonbasis partitions** `BasisPartition A₀ N` (`m ⊕ N ≃ n ⊕ m` with invertible
   `m × m` basis submatrix `A_B`) and the canonical initial slack partition `initialPartition A₀`.
4. **Primal and dual dictionaries** `PrimalDictionary` and `DualDictionary` (Equations (1.3)–(1.4)),
   their solution predicates, and the explicit dictionary `primalDictOfPartition A₀ b c P`
   associated to any basis partition `P` (Equation (3.2)).

## Main declarations

- `Papers.arxiv_2310_02268.IsMaxPrimalFeasible`, `Papers.arxiv_2310_02268.IsMaxDualFeasible`.
- `Papers.arxiv_2310_02268.slackMatrix`, `Papers.arxiv_2310_02268.extCost`.
- `Papers.arxiv_2310_02268.BasisPartition`, `Papers.arxiv_2310_02268.initialPartition`.
- `Papers.arxiv_2310_02268.PrimalDictionary`, `Papers.arxiv_2310_02268.DualDictionary`,
  `Papers.arxiv_2310_02268.PrimalDictionary.dual`,
  `Papers.arxiv_2310_02268.primalDictOfPartition`.
- `Papers.arxiv_2310_02268.IsPrimalDictSol`, `Papers.arxiv_2310_02268.IsFullPrimalDictSol`,
  `Papers.arxiv_2310_02268.IsDualDictSol`, `Papers.arxiv_2310_02268.IsFullDualDictSol`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2310.02268v1`):
- Section 1 (`main.tex:50–70`), Equations (1.1)–(1.2): `IsMaxPrimalFeasible`,
  `IsMaxDualFeasible`, `slackMatrix`, `extCost`.
- Section 1 (`main.tex:109–125`), Equations (1.3)–(1.4): `BasisPartition`,
  `PrimalDictionary`, `DualDictionary`, `PrimalDictionary.dual`, `IsPrimalDictSol`,
  `IsDualDictSol`.
- Section 3 (`main.tex:187–193`), Equation (3.2): `primalDictOfPartition`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_02268

/-! ### Maximization inequality-form LP and slack augmentation -/

section MaxLP
variable {m n R : Type*}

/-- Primal feasibility for the maximization linear program `max c ⬝ᵥ x` subject to
`A₀ *ᵥ x ≤ b` and `0 ≤ x` (Equation (1.1)). -/
def IsMaxPrimalFeasible [Fintype n] [CommSemiring R] [PartialOrder R]
    (A₀ : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  (∀ i, (A₀ *ᵥ x) i ≤ b i) ∧ ∀ j, 0 ≤ x j

lemma isMaxPrimalFeasible_def [Fintype n] [CommSemiring R] [PartialOrder R]
    (A₀ : Matrix m n R) (b : m → R) (x : n → R) :
    IsMaxPrimalFeasible A₀ b x = ((∀ i, (A₀ *ᵥ x) i ≤ b i) ∧ ∀ j, 0 ≤ x j) := by
  rw [IsMaxPrimalFeasible]

@[simp, grind =] lemma isMaxPrimalFeasible_iff [Fintype n] [CommSemiring R] [PartialOrder R]
    {A₀ : Matrix m n R} {b : m → R} {x : n → R} :
    IsMaxPrimalFeasible A₀ b x ↔ (∀ i, (A₀ *ᵥ x) i ≤ b i) ∧ ∀ j, 0 ≤ x j := by
  rw [IsMaxPrimalFeasible]

/-- Bridge between `IsMaxPrimalFeasible A₀ b x` and `LinearProgramming.IsIneqDualFeasible A₀ᵀ b x`.
-/
theorem isMaxPrimalFeasible_iff_isIneqDualFeasible [Fintype n] [CommSemiring R] [PartialOrder R]
    {A₀ : Matrix m n R} {b : m → R} {x : n → R} :
    IsMaxPrimalFeasible A₀ b x ↔ LinearProgramming.IsIneqDualFeasible A₀ᵀ b x := by
  simp [IsMaxPrimalFeasible, LinearProgramming.isIneqDualFeasible_iff]

/-- Dual feasibility for the dual linear program `max -b ⬝ᵥ y` subject to `-A₀ᵀ *ᵥ y ≤ -c` and
`0 ≤ y` (Equation (1.2)). -/
def IsMaxDualFeasible [Fintype m] [CommRing R] [PartialOrder R]
    (A₀ : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  (∀ j, (-A₀ᵀ *ᵥ y) j ≤ -c j) ∧ ∀ i, 0 ≤ y i

lemma isMaxDualFeasible_def [Fintype m] [CommRing R] [PartialOrder R]
    (A₀ : Matrix m n R) (c : n → R) (y : m → R) :
    IsMaxDualFeasible A₀ c y = ((∀ j, (-A₀ᵀ *ᵥ y) j ≤ -c j) ∧ ∀ i, 0 ≤ y i) := by
  rw [IsMaxDualFeasible]

@[simp, grind =] lemma isMaxDualFeasible_iff [Fintype m] [CommRing R] [PartialOrder R]
    {A₀ : Matrix m n R} {c : n → R} {y : m → R} :
    IsMaxDualFeasible A₀ c y ↔ (∀ j, (-A₀ᵀ *ᵥ y) j ≤ -c j) ∧ ∀ i, 0 ≤ y i := by
  rw [IsMaxDualFeasible]

/-- Bridge between `IsMaxDualFeasible A₀ c y` and `LinearProgramming.IsIneqPrimalFeasible A₀ᵀ c y`.
-/
theorem isMaxDualFeasible_iff_isIneqPrimalFeasible [Fintype m] [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A₀ : Matrix m n R} {c : n → R} {y : m → R} :
    IsMaxDualFeasible A₀ c y ↔ LinearProgramming.IsIneqPrimalFeasible A₀ᵀ c y := by
  simp [IsMaxDualFeasible, LinearProgramming.isIneqPrimalFeasible_iff, Matrix.neg_mulVec]

/-- The slack-augmented constraint matrix `A = [A₀  I]` of size `m × (n ⊕ m)`. -/
def slackMatrix [DecidableEq m] [Zero R] [One R] (A₀ : Matrix m n R) : Matrix m (n ⊕ m) R :=
  Matrix.fromCols A₀ 1

lemma slackMatrix_def [DecidableEq m] [Zero R] [One R] (A₀ : Matrix m n R) :
    slackMatrix A₀ = Matrix.fromCols A₀ 1 := by
  rw [slackMatrix]

@[simp] lemma slackMatrix_apply_inl [DecidableEq m] [Zero R] [One R]
    (A₀ : Matrix m n R) (i : m) (j : n) :
    slackMatrix A₀ i (.inl j) = A₀ i j := by
  rw [slackMatrix, Matrix.fromCols_apply_inl]

@[simp] lemma slackMatrix_apply_inr [DecidableEq m] [Zero R] [One R]
    (A₀ : Matrix m n R) (i k : m) :
    slackMatrix A₀ i (.inr k) = (1 : Matrix m m R) i k := by
  rw [slackMatrix, Matrix.fromCols_apply_inr]

/-- The extended objective vector `c_ext = [c, 0]` in `n ⊕ m → R`. -/
def extCost [Zero R] (c : n → R) : n ⊕ m → R :=
  Sum.elim c 0

lemma extCost_def [Zero R] (c : n → R) : extCost (m := m) c = Sum.elim c 0 := by
  rw [extCost]

@[simp] lemma extCost_inl [Zero R] (c : n → R) (j : n) : extCost (m := m) c (.inl j) = c j := by
  rw [extCost, Sum.elim_inl]

@[simp] lemma extCost_inr [Zero R] (c : n → R) (i : m) : extCost (m := m) c (.inr i) = 0 := by
  rw [extCost, Sum.elim_inr, Pi.zero_apply]

/-- Multiplying `slackMatrix A₀` by `Sum.elim xDec xSlack` yields `A₀ *ᵥ xDec + xSlack`. -/
@[simp] theorem slackMatrix_mulVec_sumElim [Fintype m] [Fintype n] [DecidableEq m]
    [NonAssocSemiring R] (A₀ : Matrix m n R) (xDec : n → R) (xSlack : m → R) :
    slackMatrix A₀ *ᵥ Sum.elim xDec xSlack = A₀ *ᵥ xDec + xSlack := by
  ext i
  simp [slackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Dot product of `extCost c` with `Sum.elim xDec xSlack` equals `c ⬝ᵥ xDec`. -/
@[simp] theorem extCost_dotProduct_sumElim [Fintype m] [Fintype n] [NonAssocSemiring R]
    (c : n → R) (xDec : n → R) (xSlack : m → R) :
    extCost c ⬝ᵥ Sum.elim xDec xSlack = c ⬝ᵥ xDec := by
  simp [extCost, dotProduct, Fintype.sum_sum_type]

/-- Equivalence between inequality-form primal feasibility `IsMaxPrimalFeasible A₀ b x` and
standard-form feasibility `LinearProgramming.IsPrimalFeasible (slackMatrix A₀) b` for the
slack-augmented vector `Sum.elim x (b - A₀ *ᵥ x)`. -/
theorem isMaxPrimalFeasible_iff_isPrimalFeasible_slackMatrix [Fintype m] [Fintype n]
    [DecidableEq m] [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A₀ : Matrix m n R} {b : m → R} {x : n → R} :
    IsMaxPrimalFeasible A₀ b x ↔
      LinearProgramming.IsPrimalFeasible (slackMatrix A₀) b (Sum.elim x (b - A₀ *ᵥ x)) := by
  rw [isMaxPrimalFeasible_iff, LinearProgramming.isPrimalFeasible_iff,
    slackMatrix_mulVec_sumElim]
  refine ⟨fun ⟨hAx, hx⟩ ↦ ⟨add_sub_cancel (A₀ *ᵥ x) b, ?_⟩, fun ⟨_, hxs⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · rintro (j | i)
    · exact hx j
    · exact sub_nonneg.mpr (hAx i)
  · exact sub_nonneg.mp (hxs (.inr i))
  · intro j
    exact hxs (.inl j)

end MaxLP

/-! ### Ordered basis/nonbasis partitions and submatrices -/

section Partitions
variable {m n N R : Type*}

/-- An ordered partition `m ⊕ N ≃ n ⊕ m` of the `n + m` decision and slack variable indices
such that the `m × m` basis submatrix `A_B` of `A = [A₀  I]` is invertible (has unit determinant).
-/
structure BasisPartition [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (N : Type*) where
  /-- Ordered bijection partitioning `n ⊕ m` into `m` basic indices and nonbasic indices `N`. -/
  equiv : m ⊕ N ≃ n ⊕ m
  /-- Invertibility of the `m × m` basis submatrix `A_B`. -/
  isUnit_basis_det :
    IsUnit ((slackMatrix A₀).submatrix id (equiv ∘ Sum.inl)).det

/-- The `m × m` basis submatrix `A_B` of `A = [A₀  I]` associated to `P`. -/
def basisMatrix [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) : Matrix m m R :=
  (slackMatrix A₀).submatrix id (P.equiv ∘ Sum.inl)

lemma basisMatrix_def [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) :
    basisMatrix P = (slackMatrix A₀).submatrix id (P.equiv ∘ Sum.inl) := by
  rw [basisMatrix]

@[simp] lemma basisMatrix_apply [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (i k : m) :
    basisMatrix P i k = slackMatrix A₀ i (P.equiv (.inl k)) := by
  rw [basisMatrix, Matrix.submatrix_apply, id_eq, Function.comp_apply]

/-- The `m × m` basis submatrix `basisMatrix P` has unit determinant. -/
theorem BasisPartition.isUnit_basisMatrix_det [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) :
    IsUnit (basisMatrix P).det := by
  rw [basisMatrix]
  exact P.isUnit_basis_det

/-- The `m × N` nonbasis submatrix `A_N` of `A = [A₀  I]` associated to `P`. -/
def nonbasisMatrix [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) : Matrix m N R :=
  (slackMatrix A₀).submatrix id (P.equiv ∘ Sum.inr)

lemma nonbasisMatrix_def [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) :
    nonbasisMatrix P = (slackMatrix A₀).submatrix id (P.equiv ∘ Sum.inr) := by
  rw [nonbasisMatrix]

@[simp] lemma nonbasisMatrix_apply [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (i : m) (k : N) :
    nonbasisMatrix P i k = slackMatrix A₀ i (P.equiv (.inr k)) := by
  rw [nonbasisMatrix, Matrix.submatrix_apply, id_eq, Function.comp_apply]

/-- The basic components `x_B : m → R` of `x : n ⊕ m → R`. -/
def basicPart [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) : m → R :=
  fun k ↦ x (P.equiv (.inl k))

@[simp] lemma basicPart_apply [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) (k : m) :
    basicPart P x k = x (P.equiv (.inl k)) := by
  rw [basicPart]

/-- The nonbasic components `x_N : N → R` of `x : n ⊕ m → R`. -/
def nonbasicPart [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) : N → R :=
  fun k ↦ x (P.equiv (.inr k))

@[simp] lemma nonbasicPart_apply [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) (k : N) :
    nonbasicPart P x k = x (P.equiv (.inr k)) := by
  rw [nonbasicPart]

/-- Reassemble a full vector `n ⊕ m → R` from basic components `xB : m → R` and nonbasic
components `xN : N → R`. -/
def assemblePart [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (xB : m → R) (xN : N → R) : n ⊕ m → R :=
  fun j ↦ Sum.elim xB xN (P.equiv.symm j)

@[simp] theorem basicPart_assemblePart [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (xB : m → R) (xN : N → R) :
    basicPart P (assemblePart P xB xN) = xB := by
  ext k
  simp [basicPart, assemblePart]

@[simp] theorem nonbasicPart_assemblePart [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (xB : m → R) (xN : N → R) :
    nonbasicPart P (assemblePart P xB xN) = xN := by
  ext k
  simp [nonbasicPart, assemblePart]

@[simp] theorem assemblePart_basic_nonbasic [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) :
    assemblePart P (basicPart P x) (nonbasicPart P x) = x := by
  ext j
  rcases h : P.equiv.symm j with k | k
  · have hj : j = P.equiv (.inl k) := (Equiv.symm_apply_eq P.equiv).mp h
    simp [assemblePart, basicPart, h, ← hj]
  · have hj : j = P.equiv (.inr k) := (Equiv.symm_apply_eq P.equiv).mp h
    simp [assemblePart, nonbasicPart, h, ← hj]

/-- Decomposing `slackMatrix A₀ *ᵥ x` along the partition `P` into `A_B *ᵥ x_B + A_N *ᵥ x_N`. -/
theorem slackMatrix_mulVec_eq_basis_add_nonbasis [Fintype m] [Fintype n] [DecidableEq m]
    [Fintype N] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (x : n ⊕ m → R) :
    slackMatrix A₀ *ᵥ x =
      basisMatrix P *ᵥ basicPart P x + nonbasisMatrix P *ᵥ nonbasicPart P x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, basisMatrix_apply, nonbasisMatrix_apply,
    basicPart_apply, nonbasicPart_apply]
  rw [← Equiv.sum_comp P.equiv, Fintype.sum_sum_type]

/-- Decomposing `c_ext ⬝ᵥ x` along the partition `P` into `c_B ⬝ᵥ x_B + c_N ⬝ᵥ x_N`. -/
theorem extCost_dotProduct_eq_basis_add_nonbasis [Fintype m] [Fintype n] [DecidableEq m]
    [Fintype N] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (c : n → R) (x : n ⊕ m → R) :
    extCost (m := m) c ⬝ᵥ x =
      basicPart P (extCost c) ⬝ᵥ basicPart P x +
        nonbasicPart P (extCost c) ⬝ᵥ nonbasicPart P x := by
  simp only [dotProduct, basicPart_apply, nonbasicPart_apply]
  rw [← Equiv.sum_comp P.equiv, Fintype.sum_sum_type]

/-- The canonical initial partition where the slack variables `m` form the basis and the
decision variables `n` form the nonbasis. -/
def initialPartition [Fintype m] [DecidableEq m] [CommRing R] (A₀ : Matrix m n R) :
    BasisPartition A₀ n where
  equiv := Equiv.sumComm m n
  isUnit_basis_det := by
    have hmat : (slackMatrix A₀).submatrix id (Equiv.sumComm m n ∘ Sum.inl) = 1 := by
      ext i k
      simp [slackMatrix]
    rw [hmat, Matrix.det_one]
    exact isUnit_one

@[simp] lemma basisMatrix_initialPartition [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) :
    basisMatrix (initialPartition A₀) = 1 := by
  ext i k
  simp [basisMatrix, initialPartition]

@[simp] lemma nonbasisMatrix_initialPartition [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) :
    nonbasisMatrix (initialPartition A₀) = A₀ := by
  ext i j
  simp [nonbasisMatrix, initialPartition]

end Partitions

/-! ### Primal and dual dictionaries (Equations (1.3)–(1.4) and (3.2)) -/

section Dictionaries
variable {m n N R : Type*}

/-- A primal linear programming dictionary associated to basic indices `B` and nonbasic indices
`N`: `x_B = p - Q *ᵥ x_N` and `z = zStar + q ⬝ᵥ x_N` (Equation (1.3)). -/
@[ext] structure PrimalDictionary (B N R : Type*) where
  /-- Constant vector `p ∈ R^B` of basic variable values at `x_N = 0`. -/
  p : B → R
  /-- Tableau coefficient matrix `Q ∈ R^{B × N}`. -/
  Q : Matrix B N R
  /-- Reduced cost vector `q ∈ R^N`. -/
  q : N → R
  /-- Current objective value `z* ∈ R` at `x_N = 0`. -/
  zStar : R

/-- A dual linear programming dictionary associated to dual basic indices `N` and dual nonbasic
indices `B`: `y_N = negQ + QT *ᵥ y_B` and `w = negZStar + negP ⬝ᵥ y_B` (Equation (1.4)). -/
@[ext] structure DualDictionary (B N R : Type*) where
  /-- Constant vector `-q ∈ R^N` of dual basic variable values at `y_B = 0`. -/
  negQ : N → R
  /-- Dual tableau coefficient matrix `Qᵀ ∈ R^{N × B}`. -/
  QT : Matrix N B R
  /-- Constant objective term `-z* ∈ R`. -/
  negZStar : R
  /-- Dual reduced cost vector `-p ∈ R^B`. -/
  negP : B → R

/-- The dual dictionary associated to a primal dictionary `D` by negative transposition
(Equation (1.4)): `y_N = -q + Qᵀ *ᵥ y_B` and `w = -z* - p ⬝ᵥ y_B`. -/
def PrimalDictionary.dual [Neg R] {B N : Type*} (D : PrimalDictionary B N R) :
    DualDictionary B N R where
  negQ := -D.q
  QT := D.Qᵀ
  negZStar := -D.zStar
  negP := -D.p

@[simp] lemma PrimalDictionary.dual_negQ [Neg R] {B N : Type*} (D : PrimalDictionary B N R) :
    D.dual.negQ = -D.q := by
  rw [PrimalDictionary.dual]

@[simp] lemma PrimalDictionary.dual_QT [Neg R] {B N : Type*} (D : PrimalDictionary B N R) :
    D.dual.QT = D.Qᵀ := by
  rw [PrimalDictionary.dual]

@[simp] lemma PrimalDictionary.dual_negZStar [Neg R] {B N : Type*} (D : PrimalDictionary B N R) :
    D.dual.negZStar = -D.zStar := by
  rw [PrimalDictionary.dual]

@[simp] lemma PrimalDictionary.dual_negP [Neg R] {B N : Type*} (D : PrimalDictionary B N R) :
    D.dual.negP = -D.p := by
  rw [PrimalDictionary.dual]

/-- Predicate that `(xB, xN, z)` satisfies the primal dictionary equations (1.3):
`xB = D.p - D.Q *ᵥ xN` and `z = D.zStar + D.q ⬝ᵥ xN`. -/
def IsPrimalDictSol [Fintype N] [CommRing R] {B : Type*}
    (D : PrimalDictionary B N R) (xB : B → R) (xN : N → R) (z : R) : Prop :=
  xB = D.p - D.Q *ᵥ xN ∧ z = D.zStar + D.q ⬝ᵥ xN

lemma isPrimalDictSol_def [Fintype N] [CommRing R] {B : Type*}
    (D : PrimalDictionary B N R) (xB : B → R) (xN : N → R) (z : R) :
    IsPrimalDictSol D xB xN z = (xB = D.p - D.Q *ᵥ xN ∧ z = D.zStar + D.q ⬝ᵥ xN) := by
  rw [IsPrimalDictSol]

@[simp, grind =] lemma isPrimalDictSol_iff [Fintype N] [CommRing R] {B : Type*}
    {D : PrimalDictionary B N R} {xB : B → R} {xN : N → R} {z : R} :
    IsPrimalDictSol D xB xN z ↔ xB = D.p - D.Q *ᵥ xN ∧ z = D.zStar + D.q ⬝ᵥ xN := by
  rw [IsPrimalDictSol]

/-- Predicate that full vector `(x, z)` with `x : n ⊕ m → R` solves the primal dictionary `D`
with respect to partition `P`. -/
def IsFullPrimalDictSol [Fintype m] [DecidableEq m] [Fintype N] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N)
    (D : PrimalDictionary m N R) (x : n ⊕ m → R) (z : R) : Prop :=
  IsPrimalDictSol D (basicPart P x) (nonbasicPart P x) z

@[simp, grind =] lemma isFullPrimalDictSol_iff [Fintype m] [DecidableEq m] [Fintype N]
    [CommRing R] {A₀ : Matrix m n R} {P : BasisPartition A₀ N}
    {D : PrimalDictionary m N R} {x : n ⊕ m → R} {z : R} :
    IsFullPrimalDictSol P D x z ↔
      basicPart P x = D.p - D.Q *ᵥ nonbasicPart P x ∧ z = D.zStar + D.q ⬝ᵥ nonbasicPart P x := by
  rw [IsFullPrimalDictSol, isPrimalDictSol_iff]

/-- Predicate that `(yB, yN, w)` satisfies the dual dictionary equations (1.4):
`yN = D'.negQ + D'.QT *ᵥ yB` and `w = D'.negZStar + D'.negP ⬝ᵥ yB`. -/
def IsDualDictSol {B : Type*} [Fintype B] [CommRing R]
    (D' : DualDictionary B N R) (yB : B → R) (yN : N → R) (w : R) : Prop :=
  yN = D'.negQ + D'.QT *ᵥ yB ∧ w = D'.negZStar + D'.negP ⬝ᵥ yB

lemma isDualDictSol_def {B : Type*} [Fintype B] [CommRing R]
    (D' : DualDictionary B N R) (yB : B → R) (yN : N → R) (w : R) :
    IsDualDictSol D' yB yN w =
      (yN = D'.negQ + D'.QT *ᵥ yB ∧ w = D'.negZStar + D'.negP ⬝ᵥ yB) := by
  rw [IsDualDictSol]

@[simp, grind =] lemma isDualDictSol_iff {B : Type*} [Fintype B] [CommRing R]
    {D' : DualDictionary B N R} {yB : B → R} {yN : N → R} {w : R} :
    IsDualDictSol D' yB yN w ↔
      yN = D'.negQ + D'.QT *ᵥ yB ∧ w = D'.negZStar + D'.negP ⬝ᵥ yB := by
  rw [IsDualDictSol]

/-- Specialization of `IsDualDictSol` to `D.dual`, matching Equation (1.4):
`yN = -D.q + D.Qᵀ *ᵥ yB` and `w = -D.zStar - D.p ⬝ᵥ yB`. -/
theorem isDualDictSol_dual_iff {B : Type*} [Fintype B] [CommRing R]
    {D : PrimalDictionary B N R} {yB : B → R} {yN : N → R} {w : R} :
    IsDualDictSol D.dual yB yN w ↔
      yN = -D.q + D.Qᵀ *ᵥ yB ∧ w = -D.zStar - D.p ⬝ᵥ yB := by
  simp [isDualDictSol_iff, sub_eq_add_neg]

/-- Predicate that full vector `(y, w)` with `y : n ⊕ m → R` solves the dual dictionary `D'`
with respect to partition `P`. -/
def IsFullDualDictSol [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N)
    (D' : DualDictionary m N R) (y : n ⊕ m → R) (w : R) : Prop :=
  IsDualDictSol D' (basicPart P y) (nonbasicPart P y) w

@[simp, grind =] lemma isFullDualDictSol_iff [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} {P : BasisPartition A₀ N}
    {D' : DualDictionary m N R} {y : n ⊕ m → R} {w : R} :
    IsFullDualDictSol P D' y w ↔
      nonbasicPart P y = D'.negQ + D'.QT *ᵥ basicPart P y ∧
        w = D'.negZStar + D'.negP ⬝ᵥ basicPart P y := by
  rw [IsFullDualDictSol, isDualDictSol_iff]

/-- The primal dictionary associated to a basis partition `P` via Equation (3.2):
`p = A_B⁻¹ *ᵥ b`, `Q = A_B⁻¹ * A_N`, `z* = c_B ⬝ᵥ (A_B⁻¹ *ᵥ b)`, and
`q = c_N - A_Nᵀ *ᵥ ((A_B⁻¹)ᵀ *ᵥ c_B)`. -/
noncomputable def primalDictOfPartition [Fintype m] [DecidableEq m]
    [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    PrimalDictionary m N R where
  p := (basisMatrix P)⁻¹ *ᵥ b
  Q := (basisMatrix P)⁻¹ * nonbasisMatrix P
  q := nonbasicPart P (extCost c) -
    (nonbasisMatrix P)ᵀ *ᵥ (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c))
  zStar := basicPart P (extCost c) ⬝ᵥ ((basisMatrix P)⁻¹ *ᵥ b)

lemma primalDictOfPartition_p [Fintype m] [DecidableEq m]
    [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    (primalDictOfPartition A₀ b c P).p = (basisMatrix P)⁻¹ *ᵥ b := by
  rw [primalDictOfPartition]

lemma primalDictOfPartition_Q [Fintype m] [DecidableEq m]
    [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    (primalDictOfPartition A₀ b c P).Q = (basisMatrix P)⁻¹ * nonbasisMatrix P := by
  rw [primalDictOfPartition]

lemma primalDictOfPartition_q [Fintype m] [DecidableEq m]
    [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    (primalDictOfPartition A₀ b c P).q =
      nonbasicPart P (extCost c) -
        (nonbasisMatrix P)ᵀ *ᵥ (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) := by
  rw [primalDictOfPartition]

lemma primalDictOfPartition_zStar [Fintype m] [DecidableEq m]
    [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    (primalDictOfPartition A₀ b c P).zStar =
      basicPart P (extCost c) ⬝ᵥ ((basisMatrix P)⁻¹ *ᵥ b) := by
  rw [primalDictOfPartition]

@[simp] lemma basicPart_initialPartition_extCost [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) :
    basicPart (initialPartition A₀) (extCost c) = 0 := by
  ext i
  simp [initialPartition]

@[simp] lemma nonbasicPart_initialPartition_extCost [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) :
    nonbasicPart (initialPartition A₀) (extCost c) = c := by
  ext j
  simp [initialPartition]

/-- At `initialPartition A₀`, `primalDictOfPartition` reduces to the initial primal dictionary
`x_slack = b - A₀ *ᵥ x_dec`, `z = 0 + c ⬝ᵥ x_dec`. -/
theorem primalDictOfPartition_initial [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) :
    primalDictOfPartition A₀ b c (initialPartition A₀) =
      { p := b, Q := A₀, q := c, zStar := 0 } := by
  refine PrimalDictionary.ext ?_ ?_ ?_ ?_
  · ext i
    simp [primalDictOfPartition_p]
  · ext i j
    simp [primalDictOfPartition_Q]
  · ext j
    simp [primalDictOfPartition_q]
  · simp [primalDictOfPartition_zStar]

/-- At `initialPartition A₀`, the dual dictionary `(primalDictOfPartition A₀ b c _).dual` reduces
to the initial dual dictionary `y_dec = -c + A₀ᵀ *ᵥ y_slack`, `w = -0 - b ⬝ᵥ y_slack`. -/
theorem primalDictOfPartition_initial_dual [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) :
    (primalDictOfPartition A₀ b c (initialPartition A₀)).dual =
      { negQ := -c, QT := A₀ᵀ, negZStar := -0, negP := -b } := by
  rw [primalDictOfPartition_initial]
  refine DualDictionary.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private lemma dotProduct_mulVec_transpose {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    (u : ι → R) (M : Matrix ι κ R) (v : κ → R) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, mul_left_comm,
    mul_comm]
  rw [Finset.sum_comm]

/-- Characterization of full primal dictionary solutions: for any basis partition `P`,
`IsFullPrimalDictSol P (primalDictOfPartition A₀ b c P) x z` holds if and only if
`slackMatrix A₀ *ᵥ x = b` and `z = extCost c ⬝ᵥ x`. -/
theorem isFullPrimalDictSol_iff_slack_eq [Fintype m] [Fintype n] [DecidableEq m]
    [Fintype N] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N)
    (x : n ⊕ m → R) (z : R) :
    IsFullPrimalDictSol P (primalDictOfPartition A₀ b c P) x z ↔
      slackMatrix A₀ *ᵥ x = b ∧ z = extCost c ⬝ᵥ x := by
  have hunit : IsUnit (basisMatrix P).det := P.isUnit_basis_det
  rw [isFullPrimalDictSol_iff, slackMatrix_mulVec_eq_basis_add_nonbasis P x,
    extCost_dotProduct_eq_basis_add_nonbasis P c x]
  simp only [primalDictOfPartition_p, primalDictOfPartition_Q, primalDictOfPartition_q,
    primalDictOfPartition_zStar]
  refine ⟨fun ⟨hxB, hz⟩ ↦ ⟨?_, ?_⟩, fun ⟨hAx, hz⟩ ↦ ⟨?_, ?_⟩⟩
  · calc
      basisMatrix P *ᵥ basicPart P x + nonbasisMatrix P *ᵥ nonbasicPart P x
          = basisMatrix P *ᵥ ((basisMatrix P)⁻¹ *ᵥ b -
              ((basisMatrix P)⁻¹ * nonbasisMatrix P) *ᵥ nonbasicPart P x) +
              nonbasisMatrix P *ᵥ nonbasicPart P x := by rw [hxB]
      _ = (basisMatrix P * (basisMatrix P)⁻¹) *ᵥ b -
            (basisMatrix P * (basisMatrix P)⁻¹ * nonbasisMatrix P) *ᵥ nonbasicPart P x +
            nonbasisMatrix P *ᵥ nonbasicPart P x := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      _ = b := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, Matrix.one_mul,
            sub_add_cancel]
  · rw [hz, hxB, dotProduct_sub, dotProduct_mulVec_transpose,
      dotProduct_mulVec_transpose (basicPart P (extCost c)), Matrix.transpose_mul,
      sub_dotProduct, Matrix.mulVec_mulVec]
    ring
  · have h1 : (basisMatrix P)⁻¹ *ᵥ (basisMatrix P *ᵥ basicPart P x +
        nonbasisMatrix P *ᵥ nonbasicPart P x) = (basisMatrix P)⁻¹ *ᵥ b := by rw [hAx]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec, Matrix.mulVec_mulVec] at h1
    exact eq_sub_of_add_eq h1
  · have hxB : basicPart P x = (basisMatrix P)⁻¹ *ᵥ b -
        ((basisMatrix P)⁻¹ * nonbasisMatrix P) *ᵥ nonbasicPart P x := by
      have h1 : (basisMatrix P)⁻¹ *ᵥ (basisMatrix P *ᵥ basicPart P x +
          nonbasisMatrix P *ᵥ nonbasicPart P x) = (basisMatrix P)⁻¹ *ᵥ b := by rw [hAx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
        Matrix.one_mulVec, Matrix.mulVec_mulVec] at h1
      exact eq_sub_of_add_eq h1
    rw [hz, hxB, dotProduct_sub, dotProduct_mulVec_transpose,
      dotProduct_mulVec_transpose (basicPart P (extCost c)), Matrix.transpose_mul,
      sub_dotProduct, Matrix.mulVec_mulVec]
    ring

end Dictionaries

end Papers.arxiv_2310_02268
