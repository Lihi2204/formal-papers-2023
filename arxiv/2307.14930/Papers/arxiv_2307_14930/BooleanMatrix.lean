module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import CslibFrontier.Foundations.Relation.RelatesWithinSteps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Boolean Matrix Algebra, Closures, Restrictions, and Block Decomposition

Formalizes the Boolean matrix algebra of Arroyuelo, Gómez-Brandón, and Navarro
(*Evaluating Regular Path Queries on Compressed Adjacency Matrices*, `arXiv:2307.14930`,
Sections 2.2, 4.1, 4.4, 4.5, 4.6, and Appendix B).

## Main definitions

* `BoolMatrix`: square `V × V` Boolean matrices (`Matrix V V Bool`).
* `bZero`, `bId`, `bAdd`, `bMul`, `bPow`, `bTransClosure`, `bReflTransClosure`:
  the Boolean matrix operations of Section 2.2 (`main.tex:118-129`).
* `rowRestrict`, `colRestrict`, `cellRestrict`, `diagRestrict`:
  row, column, cell, and diagonal restrictions (`main.tex:126-128`).
* `furmanStep`, `furmanIter`: Furman's iterative squaring transitive closure
  (`main.tex:256-258, 467`).
* `sccSetoid`, `Scc`, `sccReach`: strongly connected component condensation (`main.tex:469`).

## Main results

* Semiring, transpose, and closure-idempotence identities (`main.tex:212, 285`).
* Exact characterizations of `bPow`, `bPow (bAdd bId A)`, `bTransClosure`, and
  `bReflTransClosure` via `Relation.RelatesInSteps`, `Relation.RelatesWithinSteps`,
  `Relation.TransGen`, and `Relation.ReflTransGen` (`main.tex:124-125, 453`).
* Exact ring-embedding correctness for integer matrix multiplication (`main.tex:455`).
* Correctness and `⌈log₂ |V|⌉`-iteration stabilization of Furman's algorithm
  (`main.tex:256-258, 467`).
* Algebraic restriction propagation laws for sums and products (`main.tex:266, 270, 311, 313`).
* Block transpose, sum, and multiplication formulas (`main.tex:180, 221-240`).
* Antisymmetry (acyclicity) and reachability equivalence of the SCC condensation (`main.tex:469`).
-/

public section

namespace Papers.arxiv_2307_14930

open scoped Matrix

/-- A square Boolean matrix indexed by vertex type `V` (Section 2.2, `main.tex:118`). -/
public abbrev BoolMatrix (V : Type*) : Type _ := Matrix V V Bool

/-- The binary relation induced by a Boolean matrix: `toRel A i j` holds iff `A i j = true`. -/
@[expose] public def toRel {V : Type*} (A : BoolMatrix V) : V → V → Prop :=
  fun i j ↦ A i j = true

/-- The all-zero (empty) Boolean matrix `E` (`main.tex:274`). -/
public def bZero {V : Type*} : BoolMatrix V :=
  Matrix.of fun _ _ ↦ false

/-- The Boolean identity matrix `I` (`main.tex:125, 152`). -/
public def bId {V : Type*} [DecidableEq V] : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (i = j)

/-- Entrywise Boolean sum `(A + B)_{i,j} = a_{i,j} ∨ b_{i,j}` (Section 2.2, `main.tex:121`). -/
public def bAdd {V : Type*} (A B : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ A i j || B i j

/-- Boolean matrix product `(A × B)_{i,j} = ⋁_k (a_{i,k} ∧ b_{k,j})`
(Section 2.2, `main.tex:122`). -/
public def bMul {V : Type*} [Fintype V] (A B : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (∃ k : V, A i k = true ∧ B k j = true)

/-- Boolean matrix exponentiation `A^k` with `A^0 = I` and `A^{k+1} = A^k × A`
(Section 2.2, `main.tex:123`). -/
public def bPow {V : Type*} [Fintype V] [DecidableEq V] (A : BoolMatrix V) : ℕ → BoolMatrix V
  | 0 => bId
  | k + 1 => bMul (bPow A k) A

/-- Finite Boolean sum of a family of Boolean matrices indexed by a `Finset`. -/
public def bFinsetSum {ι V : Type*} (s : Finset ι) (f : ι → BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (∃ x ∈ s, f x i j = true)

/-- Boolean sum of a list of Boolean matrices. -/
public def listBAdd {V : Type*} : List (BoolMatrix V) → BoolMatrix V
  | [] => bZero
  | A :: As => bAdd A (listBAdd As)

/-- Boolean product of a list of Boolean matrices. -/
public def listBMul {V : Type*} [Fintype V] [DecidableEq V] : List (BoolMatrix V) → BoolMatrix V
  | [] => bId
  | A :: As => bMul A (listBMul As)

/-- Transitive closure `A⁺ = A + A^2 + ⋯ + A^n` where `n = |V|` (Section 2.2, `main.tex:124`). -/
public def bTransClosure {V : Type*} [Fintype V] [DecidableEq V] (A : BoolMatrix V) :
    BoolMatrix V :=
  bFinsetSum (Finset.Icc 1 (Fintype.card V)) (bPow A)

/-- Reflexive-transitive closure `A* = I + A⁺` (Section 2.2, `main.tex:125`). -/
public def bReflTransClosure {V : Type*} [Fintype V] [DecidableEq V] (A : BoolMatrix V) :
    BoolMatrix V :=
  bAdd bId (bTransClosure A)

/-- Row restriction `⟨r⟩A`, keeping only row `r` of `A` (Section 2.2, `main.tex:126`). -/
public def rowRestrict {V : Type*} [DecidableEq V] (r : V) (A : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (i = r) && A i j

/-- Column restriction `A⟨c⟩`, keeping only column `c` of `A` (Section 2.2, `main.tex:127`). -/
public def colRestrict {V : Type*} [DecidableEq V] (c : V) (A : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ A i j && decide (j = c)

/-- Cell restriction `⟨r⟩A⟨c⟩`, keeping only entry `(r, c)` of `A`
(Section 2.2, `main.tex:128`). -/
public def cellRestrict {V : Type*} [DecidableEq V] (r c : V) (A : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (i = r) && A i j && decide (j = c)

/-- Diagonal restriction `I ∧ A`, keeping only diagonal entries `(i, i)` of `A`. -/
public def diagRestrict {V : Type*} [DecidableEq V] (A : BoolMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (i = j) && A i j

/-- Optional row and/or column restriction used by query-plan evaluation
(Sections 4.5–4.6, `main.tex:266, 311-313`). -/
public def optRestrict {V : Type*} [DecidableEq V]
    (r? c? : Option V) (A : BoolMatrix V) : BoolMatrix V :=
  let A₁ := match r? with
    | none => A
    | some r => rowRestrict r A
  match c? with
  | none => A₁
  | some c => colRestrict c A₁

/-- Number of `true` entries `|A|` (support cardinality) in a Boolean matrix
(Section 4, `main.tex:173-174`). -/
public def nnz {V : Type*} [Fintype V] (A : BoolMatrix V) : ℕ :=
  (Finset.univ.filter fun p : V × V ↦ A p.1 p.2 = true).card

/-- Pointwise order `A ≤ B` on Boolean matrices: every `1` of `A` is a `1` of `B`. -/
@[expose] public def bLe {V : Type*} (A B : BoolMatrix V) : Prop :=
  ∀ i j : V, A i j = true → B i j = true

/-! ### Entrywise characterizations and basic semiring laws -/

section BasicLaws

variable {V : Type*}

/-- Entrywise characterization of `toRel`. -/
public theorem toRel_iff (A : BoolMatrix V) (i j : V) : toRel A i j ↔ A i j = true := by rfl

/-- Characterization of `nnz` as the cardinality of the `true`-entry filter. -/
public theorem nnz_eq_card_filter [Fintype V] (A : BoolMatrix V) :
    nnz A = (Finset.univ.filter fun p : V × V ↦ A p.1 p.2 = true).card := by rfl

/-- Entrywise value of `bZero`. -/
@[simp]
public theorem bZero_apply (i j : V) : bZero i j = false := by rfl

/-- Entrywise value of `bId`. -/
public theorem bId_apply [DecidableEq V] (i j : V) : bId i j = decide (i = j) := by rfl

/-- Characterization of `true` entries of `bId`. -/
public theorem bId_eq_true_iff [DecidableEq V] (i j : V) : bId i j = true ↔ i = j := by
  simp [bId_apply]

/-- Entrywise value of `bAdd`. -/
public theorem bAdd_apply (A B : BoolMatrix V) (i j : V) :
    bAdd A B i j = (A i j || B i j) := by rfl

/-- Characterization of `true` entries of `bAdd`. -/
public theorem bAdd_eq_true_iff (A B : BoolMatrix V) (i j : V) :
    bAdd A B i j = true ↔ A i j = true ∨ B i j = true := by
  simp [bAdd_apply]

/-- Entrywise value of `bMul`. -/
public theorem bMul_apply [Fintype V] (A B : BoolMatrix V) (i j : V) :
    bMul A B i j = decide (∃ k : V, A i k = true ∧ B k j = true) := by rfl

/-- Characterization of `true` entries of `bMul`. -/
public theorem bMul_eq_true_iff [Fintype V] (A B : BoolMatrix V) (i j : V) :
    bMul A B i j = true ↔ ∃ k : V, A i k = true ∧ B k j = true := by
  simp [bMul_apply]

/-- Entrywise characterization of `bFinsetSum`. -/
public theorem bFinsetSum_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → BoolMatrix V) (i j : V) :
    bFinsetSum s f i j = true ↔ ∃ x ∈ s, f x i j = true := by
  simp [bFinsetSum]

/-- Entrywise characterization of `rowRestrict`. -/
public theorem rowRestrict_eq_true_iff [DecidableEq V] (r : V) (A : BoolMatrix V) (i j : V) :
    rowRestrict r A i j = true ↔ i = r ∧ A i j = true := by
  simp [rowRestrict]

/-- Entrywise characterization of `colRestrict`. -/
public theorem colRestrict_eq_true_iff [DecidableEq V] (c : V) (A : BoolMatrix V) (i j : V) :
    colRestrict c A i j = true ↔ A i j = true ∧ j = c := by
  simp [colRestrict]

/-- Entrywise characterization of `cellRestrict`. -/
public theorem cellRestrict_eq_true_iff [DecidableEq V] (r c : V) (A : BoolMatrix V) (i j : V) :
    cellRestrict r c A i j = true ↔ i = r ∧ A i j = true ∧ j = c := by
  simp [cellRestrict, and_assoc]

/-- Entrywise characterization of `diagRestrict`. -/
public theorem diagRestrict_eq_true_iff [DecidableEq V] (A : BoolMatrix V) (i j : V) :
    diagRestrict A i j = true ↔ i = j ∧ A i j = true := by
  simp [diagRestrict]

/-- Extensionality for Boolean matrices via `true`-entry equivalence. -/
public theorem boolMatrix_ext_iff {A B : BoolMatrix V} :
    A = B ↔ ∀ i j : V, A i j = true ↔ B i j = true := by
  constructor
  · intro h i j
    rw [h]
  · intro h
    ext i j
    cases hA : A i j <;> cases hB : B i j
    · rfl
    · exact absurd (((h i j).mpr hB).symm.trans hA) (by decide)
    · exact absurd (((h i j).mp hA).symm.trans hB) (by decide)
    · rfl

/-- Boolean matrix addition is commutative (`main.tex:296`). -/
public theorem bAdd_comm (A B : BoolMatrix V) : bAdd A B = bAdd B A := by
  ext i j
  simp [bAdd_apply, Bool.or_comm]

/-- Boolean matrix addition is associative (`main.tex:296`). -/
public theorem bAdd_assoc (A B C : BoolMatrix V) :
    bAdd (bAdd A B) C = bAdd A (bAdd B C) := by
  ext i j
  simp [bAdd_apply, Bool.or_assoc]

/-- Boolean matrix addition is idempotent (`main.tex:413`). -/
@[simp]
public theorem bAdd_self (A : BoolMatrix V) : bAdd A A = A := by
  ext i j
  simp [bAdd_apply]

/-- `bZero` is a right identity for `bAdd` (`main.tex:240, 274`). -/
@[simp]
public theorem bAdd_bZero (A : BoolMatrix V) : bAdd A bZero = A := by
  ext i j
  simp [bAdd_apply]

/-- `bZero` is a left identity for `bAdd` (`main.tex:240, 274`). -/
@[simp]
public theorem bZero_bAdd (A : BoolMatrix V) : bAdd bZero A = A := by
  ext i j
  simp [bAdd_apply]

/-- Boolean matrix multiplication is associative (`main.tex:302`). -/
public theorem bMul_assoc [Fintype V] (A B C : BoolMatrix V) :
    bMul (bMul A B) C = bMul A (bMul B C) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bMul_eq_true_iff]
  constructor
  · rintro ⟨l, ⟨k, hA, hB⟩, hC⟩
    exact ⟨k, hA, l, hB, hC⟩
  · rintro ⟨k, hA, l, hB, hC⟩
    exact ⟨l, ⟨k, hA, hB⟩, hC⟩

/-- `bId` is a left identity for `bMul` (`main.tex:413`). -/
@[simp]
public theorem bId_bMul [Fintype V] [DecidableEq V] (A : BoolMatrix V) : bMul bId A = A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [bMul_eq_true_iff, bId_eq_true_iff]

/-- `bId` is a right identity for `bMul` (`main.tex:413`). -/
@[simp]
public theorem bMul_bId [Fintype V] [DecidableEq V] (A : BoolMatrix V) : bMul A bId = A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [bMul_eq_true_iff, bId_eq_true_iff]

/-- `bZero` is a left absorbing element for `bMul` (`main.tex:240`). -/
@[simp]
public theorem bZero_bMul [Fintype V] (A : BoolMatrix V) : bMul bZero A = bZero := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [bMul_eq_true_iff]

/-- `bZero` is a right absorbing element for `bMul` (`main.tex:240`). -/
@[simp]
public theorem bMul_bZero [Fintype V] (A : BoolMatrix V) : bMul A bZero = bZero := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [bMul_eq_true_iff]

/-- Left distributivity of `bMul` over `bAdd`. -/
public theorem bMul_bAdd [Fintype V] (A B C : BoolMatrix V) :
    bMul A (bAdd B C) = bAdd (bMul A B) (bMul A C) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bMul_eq_true_iff, bAdd_eq_true_iff]
  constructor
  · rintro ⟨k, hA, hB | hC⟩
    · exact Or.inl ⟨k, hA, hB⟩
    · exact Or.inr ⟨k, hA, hC⟩
  · rintro (⟨k, hA, hB⟩ | ⟨k, hA, hC⟩)
    · exact ⟨k, hA, Or.inl hB⟩
    · exact ⟨k, hA, Or.inr hC⟩

/-- Right distributivity of `bMul` over `bAdd`. -/
public theorem bAdd_bMul [Fintype V] (A B C : BoolMatrix V) :
    bMul (bAdd A B) C = bAdd (bMul A C) (bMul B C) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bMul_eq_true_iff, bAdd_eq_true_iff]
  constructor
  · rintro ⟨k, hA | hB, hC⟩
    · exact Or.inl ⟨k, hA, hC⟩
    · exact Or.inr ⟨k, hB, hC⟩
  · rintro (⟨k, hA, hC⟩ | ⟨k, hB, hC⟩)
    · exact ⟨k, Or.inl hA, hC⟩
    · exact ⟨k, Or.inr hB, hC⟩

/-- `bPow A 0 = bId`. -/
@[simp]
public theorem bPow_zero [Fintype V] [DecidableEq V] (A : BoolMatrix V) : bPow A 0 = bId := by rfl

/-- `bPow A 1 = A`. -/
@[simp]
public theorem bPow_one [Fintype V] [DecidableEq V] (A : BoolMatrix V) : bPow A 1 = A := by
  simp [bPow]

/-- `bPow A (k + 1) = bMul (bPow A k) A`. -/
public theorem bPow_succ [Fintype V] [DecidableEq V] (A : BoolMatrix V) (k : ℕ) :
    bPow A (k + 1) = bMul (bPow A k) A := by rfl

/-- Exponent addition law `A^{m + n} = A^m × A^n`. -/
public theorem bPow_add [Fintype V] [DecidableEq V] (A : BoolMatrix V) (m n : ℕ) :
    bPow A (m + n) = bMul (bPow A m) (bPow A n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, bPow_succ, ih, bPow_succ, bMul_assoc]

/-- Left-step recurrence `A^{k + 1} = A × A^k`. -/
public theorem bPow_succ' [Fintype V] [DecidableEq V] (A : BoolMatrix V) (k : ℕ) :
    bPow A (k + 1) = bMul A (bPow A k) := by
  rw [show k + 1 = 1 + k by omega, bPow_add, bPow_one]

/-- `listBAdd` on the empty list is `bZero`. -/
@[simp]
public theorem listBAdd_nil : listBAdd ([] : List (BoolMatrix V)) = bZero := by rfl

/-- `listBAdd` on a cons cell. -/
@[simp]
public theorem listBAdd_cons (A : BoolMatrix V) (As : List (BoolMatrix V)) :
    listBAdd (A :: As) = bAdd A (listBAdd As) := by rfl

/-- `listBAdd` distributes over list append. -/
public theorem listBAdd_append (xs ys : List (BoolMatrix V)) :
    listBAdd (xs ++ ys) = bAdd (listBAdd xs) (listBAdd ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, bAdd_assoc]

/-- `listBMul` on the empty list is `bId`. -/
@[simp]
public theorem listBMul_nil [Fintype V] [DecidableEq V] :
    listBMul ([] : List (BoolMatrix V)) = bId := by rfl

/-- `listBMul` on a cons cell. -/
@[simp]
public theorem listBMul_cons [Fintype V] [DecidableEq V]
    (A : BoolMatrix V) (As : List (BoolMatrix V)) :
    listBMul (A :: As) = bMul A (listBMul As) := by rfl

/-- `listBMul` distributes over list append. -/
public theorem listBMul_append [Fintype V] [DecidableEq V] (xs ys : List (BoolMatrix V)) :
    listBMul (xs ++ ys) = bMul (listBMul xs) (listBMul ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, bMul_assoc]

/-- Pointwise order `A ≤ B` is characterized by `A + B = B`. -/
public theorem bLe_iff_bAdd_eq_right {A B : BoolMatrix V} : bLe A B ↔ bAdd A B = B := by
  rw [boolMatrix_ext_iff]
  constructor
  · intro h i j
    rw [bAdd_eq_true_iff]
    exact ⟨fun hAB ↦ hAB.elim (h i j) id, Or.inr⟩
  · intro h i j hA
    exact (h i j).mp (by rw [bAdd_eq_true_iff]; exact Or.inl hA)

/-- `bLe` is reflexive. -/
public theorem bLe_refl (A : BoolMatrix V) : bLe A A := fun _ _ h ↦ h

/-- `bLe` is transitive. -/
public theorem bLe_trans {A B C : BoolMatrix V} (hAB : bLe A B) (hBC : bLe B C) : bLe A C :=
  fun i j h ↦ hBC i j (hAB i j h)

/-- `bLe` is antisymmetric. -/
public theorem bLe_antisymm {A B : BoolMatrix V} (hAB : bLe A B) (hBA : bLe B A) : A = B := by
  rw [boolMatrix_ext_iff]
  exact fun i j ↦ ⟨hAB i j, hBA i j⟩

/-- `bAdd` is monotone in both arguments. -/
public theorem bAdd_mono {A₁ A₂ B₁ B₂ : BoolMatrix V}
    (hA : bLe A₁ A₂) (hB : bLe B₁ B₂) : bLe (bAdd A₁ B₁) (bAdd A₂ B₂) := by
  intro i j h
  rw [bAdd_eq_true_iff] at h ⊢
  exact h.imp (hA i j) (hB i j)

/-- `bMul` is monotone in both arguments. -/
public theorem bMul_mono [Fintype V] {A₁ A₂ B₁ B₂ : BoolMatrix V}
    (hA : bLe A₁ A₂) (hB : bLe B₁ B₂) : bLe (bMul A₁ B₁) (bMul A₂ B₂) := by
  intro i j h
  rw [bMul_eq_true_iff] at h ⊢
  rcases h with ⟨k, h1, h2⟩
  exact ⟨k, hA i k h1, hB k j h2⟩

/-- `nnz` of the zero matrix is `0`. -/
@[simp]
public theorem nnz_bZero [Fintype V] : nnz (bZero : BoolMatrix V) = 0 := by
  simp [nnz]

/-- Support-size bounds for Boolean sum: `max(|A|, |B|) ≤ |A + B| ≤ |A| + |B|`
(Section 4.6, `main.tex:296`). -/
public theorem nnz_bAdd_bounds [Fintype V] (A B : BoolMatrix V) :
    max (nnz A) (nnz B) ≤ nnz (bAdd A B) ∧ nnz (bAdd A B) ≤ nnz A + nnz B := by
  classical
  have hEq :
      (Finset.univ.filter fun p : V × V ↦ bAdd A B p.1 p.2 = true) =
      (Finset.univ.filter fun p : V × V ↦ A p.1 p.2 = true) ∪
      (Finset.univ.filter fun p : V × V ↦ B p.1 p.2 = true) := by
    ext p
    simp [bAdd_eq_true_iff]
  constructor
  · rw [max_le_iff]
    constructor
    · unfold nnz
      rw [hEq]
      exact Finset.card_le_card Finset.subset_union_left
    · unfold nnz
      rw [hEq]
      exact Finset.card_le_card Finset.subset_union_right
  · unfold nnz
    rw [hEq]
    exact Finset.card_union_le _ _

end BasicLaws

/-! ### Transpose identities -/

section TransposeLaws

variable {V : Type*}

/-- Transpose of `bZero` is `bZero`. -/
@[simp]
public theorem transpose_bZero : (bZero : BoolMatrix V)ᵀ = bZero := by rfl

/-- Transpose of `bId` is `bId`. -/
@[simp]
public theorem transpose_bId [DecidableEq V] : (bId : BoolMatrix V)ᵀ = bId := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [Matrix.transpose_apply, bId_eq_true_iff]
  exact eq_comm

/-- Transpose distributes over Boolean sum (`main.tex:210`). -/
public theorem transpose_bAdd (A B : BoolMatrix V) : (bAdd A B)ᵀ = bAdd Aᵀ Bᵀ := by
  ext i j
  rfl

/-- Mixed-transposition identity `Aᵀ + B = (A + Bᵀ)ᵀ` used to choose the shorter transposed
matrix in Section 4.2 (`main.tex:212`). -/
public theorem bAdd_transpose_left (A B : BoolMatrix V) :
    bAdd Aᵀ B = (bAdd A Bᵀ)ᵀ := by
  rw [transpose_bAdd, Matrix.transpose_transpose]

/-- Transpose reverses Boolean matrix multiplication `(A × B)ᵀ = Bᵀ × Aᵀ`. -/
public theorem transpose_bMul [Fintype V] (A B : BoolMatrix V) :
    (bMul A B)ᵀ = bMul Bᵀ Aᵀ := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [Matrix.transpose_apply, bMul_eq_true_iff]
  exact ⟨fun ⟨k, hA, hB⟩ ↦ ⟨k, hB, hA⟩, fun ⟨k, hB, hA⟩ ↦ ⟨k, hA, hB⟩⟩

/-- Transpose commutes with Boolean exponentiation `(A^k)ᵀ = (Aᵀ)^k`. -/
public theorem transpose_bPow [Fintype V] [DecidableEq V] (A : BoolMatrix V) (k : ℕ) :
    (bPow A k)ᵀ = bPow Aᵀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bPow_succ, transpose_bMul, ih, bPow_succ']

/-- Transpose commutes with transitive closure `(A⁺)ᵀ = (Aᵀ)⁺`. -/
public theorem transpose_bTransClosure [Fintype V] [DecidableEq V] (A : BoolMatrix V) :
    (bTransClosure A)ᵀ = bTransClosure Aᵀ := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [Matrix.transpose_apply, bTransClosure, bFinsetSum_eq_true_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    rw [← transpose_bPow]
    exact h
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    rw [← transpose_bPow] at h
    exact h

/-- Transpose commutes with reflexive-transitive closure `(A*)ᵀ = (Aᵀ)*`. -/
public theorem transpose_bReflTransClosure [Fintype V] [DecidableEq V] (A : BoolMatrix V) :
    (bReflTransClosure A)ᵀ = bReflTransClosure Aᵀ := by
  rw [bReflTransClosure, transpose_bAdd, transpose_bId, transpose_bTransClosure]
  rfl

end TransposeLaws

/-! ### Graph-path semantics and closure identities -/

section RelationBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A^k[i][j] = 1` iff there is a directed path of length exactly `k` from `i` to `j`
(Appendix B, `main.tex:453`). -/
public theorem bPow_eq_true_iff_relatesInSteps (A : BoolMatrix V) (k : ℕ) (i j : V) :
    bPow A k i j = true ↔ Relation.RelatesInSteps (toRel A) i j k := by
  induction k generalizing j with
  | zero =>
    rw [bPow_zero, bId_eq_true_iff, Relation.RelatesInSteps.zero_iff]
  | succ k ih =>
    rw [bPow_succ, bMul_eq_true_iff, Relation.RelatesInSteps.succ_iff]
    exact exists_congr fun m ↦ and_congr (ih m) Iff.rfl

/-- `(I + A)^k[i][j] = 1` iff there is a directed path of length at most `k` from `i` to `j`
(Appendix B, `main.tex:453`). -/
public theorem bPow_bId_bAdd_eq_true_iff_relatesWithinSteps (A : BoolMatrix V) (k : ℕ) (i j : V) :
    bPow (bAdd bId A) k i j = true ↔ Relation.RelatesWithinSteps (toRel A) i j k := by
  rw [bPow_eq_true_iff_relatesInSteps, Relation.relatesWithinSteps_iff_relatesInSteps_reflGen]
  have hRel : toRel (bAdd bId A) = Relation.ReflGen (toRel A) := by
    funext u v
    apply propext
    rw [toRel, bAdd_eq_true_iff, bId_eq_true_iff]
    constructor
    · rintro (rfl | h)
      · exact Relation.ReflGen.refl
      · exact Relation.ReflGen.single h
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | single hA => exact Or.inr hA
  rw [hRel]

omit [DecidableEq V] in
/-- Any positive-length path between vertices of a finite graph can be shortened to length
in `[1, |V|]`. -/
public theorem exists_relatesInSteps_le_card_of_transGen {A : BoolMatrix V} {i j : V}
    (h : Relation.TransGen (toRel A) i j) :
    ∃ k ∈ Finset.Icc 1 (Fintype.card V), Relation.RelatesInSteps (toRel A) i j k := by
  rcases Relation.TransGen.head'_iff.mp h with ⟨m, him, hmj⟩
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hm_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨m⟩
  have hW : Relation.RelatesWithinSteps (toRel A) m j (Fintype.card V - 1) := by
    refine (Relation.reflTransGen_iff_relatesWithinSteps (r := toRel A)
      (N := Fintype.card V - 1) ?_).mp hmj
    omega
  rcases hW with ⟨d, hd, hsteps⟩
  refine ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact Relation.RelatesInSteps.head i m j d him hsteps

/-- Exact graph characterization of transitive closure:
`A⁺[i][j] = 1 ↔ Relation.TransGen (toRel A) i j` (Section 2.2, `main.tex:124`). -/
public theorem bTransClosure_eq_true_iff_transGen (A : BoolMatrix V) (i j : V) :
    bTransClosure A i j = true ↔ Relation.TransGen (toRel A) i j := by
  rw [bTransClosure, bFinsetSum_eq_true_iff]
  constructor
  · rintro ⟨k, hk, hpow⟩
    rw [bPow_eq_true_iff_relatesInSteps] at hpow
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    cases k with
    | zero => omega
    | succ k' =>
      rcases Relation.RelatesInSteps.succ hpow with ⟨m, him, hmj⟩
      exact Relation.TransGen.tail' him.reflTransGen hmj
  · intro h
    rcases exists_relatesInSteps_le_card_of_transGen h with ⟨k, hk, hsteps⟩
    exact ⟨k, hk, (bPow_eq_true_iff_relatesInSteps A k i j).mpr hsteps⟩

/-- Exact graph characterization of reflexive-transitive closure:
`A*[i][j] = 1 ↔ Relation.ReflTransGen (toRel A) i j` (Section 2.2, `main.tex:125`). -/
public theorem bReflTransClosure_eq_true_iff_reflTransGen (A : BoolMatrix V) (i j : V) :
    bReflTransClosure A i j = true ↔ Relation.ReflTransGen (toRel A) i j := by
  rw [bReflTransClosure, bAdd_eq_true_iff, bId_eq_true_iff, bTransClosure_eq_true_iff_transGen]
  constructor
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr h'

/-- Every positive power `A^k` (`k ≥ 1`) is contained in `A⁺`. -/
public theorem bPow_le_bTransClosure (A : BoolMatrix V) {k : ℕ} (hk : 1 ≤ k) :
    bLe (bPow A k) (bTransClosure A) := by
  intro i j h
  rw [bPow_eq_true_iff_relatesInSteps] at h
  rw [bTransClosure_eq_true_iff_transGen]
  cases k with
  | zero => omega
  | succ k' =>
    rcases Relation.RelatesInSteps.succ h with ⟨m, him, hmj⟩
    exact Relation.TransGen.tail' him.reflTransGen hmj

/-- `A ≤ A⁺`. -/
public theorem le_bTransClosure (A : BoolMatrix V) : bLe A (bTransClosure A) := by
  simpa using bPow_le_bTransClosure A (k := 1) le_rfl

/-- `A⁺` is closed under multiplication: `A⁺ × A⁺ ≤ A⁺`. -/
public theorem bMul_bTransClosure_le (A : BoolMatrix V) :
    bLe (bMul (bTransClosure A) (bTransClosure A)) (bTransClosure A) := by
  intro i j h
  rw [bMul_eq_true_iff] at h
  rcases h with ⟨k, h1, h2⟩
  rw [bTransClosure_eq_true_iff_transGen] at h1 h2 ⊢
  exact h1.trans h2

/-- Universal property of `A⁺`: if `A ≤ M` and `M × M ≤ M`, then `A⁺ ≤ M`. -/
public theorem bTransClosure_le_of_closed {A M : BoolMatrix V}
    (hAM : bLe A M) (hMM : bLe (bMul M M) M) : bLe (bTransClosure A) M := by
  intro i j h
  rw [bTransClosure_eq_true_iff_transGen] at h
  induction h with
  | single hA => exact hAM _ _ hA
  | tail _ hA ih =>
    apply hMM
    rw [bMul_eq_true_iff]
    exact ⟨_, ih, hAM _ _ hA⟩

/-- Identity `A⁺ = A* × A` connecting `E⁺ := E* / E` (`main.tex:436`) with
`${\cal M}(E⁺) = {\cal M}(E)⁺` (`main.tex:160`). -/
public theorem bTransClosure_eq_bMul_bReflTransClosure (A : BoolMatrix V) :
    bTransClosure A = bMul (bReflTransClosure A) A := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [bTransClosure_eq_true_iff_transGen, bMul_eq_true_iff]
  constructor
  · intro h
    cases h with
    | single hA =>
      exact ⟨i, (bReflTransClosure_eq_true_iff_reflTransGen A i i).mpr Relation.ReflTransGen.refl,
        hA⟩
    | tail h1 hA =>
      exact ⟨_, (bReflTransClosure_eq_true_iff_reflTransGen A i _).mpr h1.to_reflTransGen, hA⟩
  · rintro ⟨k, hk, hA⟩
    rw [bReflTransClosure_eq_true_iff_reflTransGen] at hk
    exact Relation.TransGen.tail' hk hA

/-- Dual identity `A⁺ = A × A*`. -/
public theorem bTransClosure_eq_bMul_left_bReflTransClosure (A : BoolMatrix V) :
    bTransClosure A = bMul A (bReflTransClosure A) := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [bTransClosure_eq_true_iff_transGen, bMul_eq_true_iff]
  constructor
  · intro h
    rcases Relation.TransGen.head'_iff.mp h with ⟨k, hA, hk⟩
    exact ⟨k, hA, (bReflTransClosure_eq_true_iff_reflTransGen A k j).mpr hk⟩
  · rintro ⟨k, hA, hk⟩
    rw [bReflTransClosure_eq_true_iff_reflTransGen] at hk
    exact Relation.TransGen.head' hA hk

/-- Expansion of `bTransClosure` as a finite power sum (`main.tex:124`). -/
public theorem bTransClosure_eq_bFinsetSum (A : BoolMatrix V) :
    bTransClosure A = bFinsetSum (Finset.Icc 1 (Fintype.card V)) (bPow A) := by rfl

/-- Relation `A* = I + A⁺` (Section 2.2, `main.tex:125`). -/
public theorem bReflTransClosure_eq_bAdd (A : BoolMatrix V) :
    bReflTransClosure A = bAdd bId (bTransClosure A) := by rfl

/-- Closure idempotence `(A*)* = A*` (Section 4.6, `main.tex:285`). -/
@[simp]
public theorem bReflTransClosure_bReflTransClosure (A : BoolMatrix V) :
    bReflTransClosure (bReflTransClosure A) = bReflTransClosure A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bReflTransClosure_eq_true_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.trans ((bReflTransClosure_eq_true_iff_reflTransGen A _ _).mp hstep)
  · intro h
    exact Relation.ReflTransGen.single
      ((bReflTransClosure_eq_true_iff_reflTransGen A i j).mpr h)

/-- Closure idempotence `(A*)⁺ = A*` (Section 4.6, `main.tex:285`). -/
@[simp]
public theorem bTransClosure_bReflTransClosure (A : BoolMatrix V) :
    bTransClosure (bReflTransClosure A) = bReflTransClosure A := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [bTransClosure_eq_true_iff_transGen, bReflTransClosure_eq_true_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | single hstep => exact (bReflTransClosure_eq_true_iff_reflTransGen A _ _).mp hstep
    | tail _ hstep ih =>
      exact ih.trans ((bReflTransClosure_eq_true_iff_reflTransGen A _ _).mp hstep)
  · intro h
    exact Relation.TransGen.single
      ((bReflTransClosure_eq_true_iff_reflTransGen A i j).mpr h)

/-- Closure idempotence `(A⁺)* = A*` (Section 4.6, `main.tex:285`). -/
@[simp]
public theorem bReflTransClosure_bTransClosure (A : BoolMatrix V) :
    bReflTransClosure (bTransClosure A) = bReflTransClosure A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bReflTransClosure_eq_true_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.trans ((bTransClosure_eq_true_iff_transGen A _ _).mp hstep).to_reflTransGen
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h'
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ((bTransClosure_eq_true_iff_transGen A i j).mpr h')

/-- Closure idempotence `(A⁺)⁺ = A⁺` (Section 4.6, `main.tex:285`). -/
@[simp]
public theorem bTransClosure_bTransClosure (A : BoolMatrix V) :
    bTransClosure (bTransClosure A) = bTransClosure A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [bTransClosure_eq_true_iff_transGen]
  constructor
  · intro h
    induction h with
    | single hstep => exact (bTransClosure_eq_true_iff_transGen A _ _).mp hstep
    | tail _ hstep ih =>
      exact ih.trans ((bTransClosure_eq_true_iff_transGen A _ _).mp hstep)
  · intro h
    exact Relation.TransGen.single ((bTransClosure_eq_true_iff_transGen A i j).mpr h)

end RelationBridge

/-! ### Integer ring embedding for Boolean matrix multiplication -/

section RingEmbedding

/-- Embed a Boolean matrix as a `0/1` integer matrix (`main.tex:455`). -/
public def toIntMatrix {V : Type*} (A : BoolMatrix V) : Matrix V V ℤ :=
  Matrix.of fun i j ↦ if A i j then 1 else 0

/-- Ring-embedding correctness: multiplying the `0/1` integer matrices and checking whether
each entry is nonzero computes exact Boolean matrix multiplication (Appendix B, `main.tex:455`). -/
public theorem toIntMatrix_mul_ne_zero_iff {V : Type*} [Fintype V]
    (A B : BoolMatrix V) (i j : V) :
    (toIntMatrix A * toIntMatrix B) i j ≠ 0 ↔ bMul A B i j = true := by
  rw [Matrix.mul_apply, bMul_eq_true_iff]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ toIntMatrix A i k * toIntMatrix B k j := by
    intro k _
    dsimp [toIntMatrix]
    split_ifs <;> decide
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp [toIntMatrix]
    cases hA : A i k
    · simp
    · have hB : B k j = false := Bool.eq_false_of_not_eq_true (hnone k hA)
      simp [hB]
  · rintro ⟨k, hA, hB⟩ hzero
    have hk : toIntMatrix A i k * toIntMatrix B k j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero k (Finset.mem_univ k)
    simp [toIntMatrix, hA, hB] at hk

end RingEmbedding

/-! ### Furman's iterative squaring transitive closure -/

section Furman

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of Furman's iterative squaring algorithm: `A ↦ A + A × A`
(Section 4.4 `main.tex:256-258`, Appendix B `main.tex:467`). -/
public def furmanStep (A : BoolMatrix V) : BoolMatrix V :=
  bAdd A (bMul A A)

/-- `k` iterations of Furman's algorithm starting from `A` (`A_0 = A`, `A_{k+1} = A_k + A_k^2`). -/
public def furmanIter (k : ℕ) (A : BoolMatrix V) : BoolMatrix V :=
  furmanStep^[k] A

/-- Exact power-sum invariant: after `k` steps of Furman's algorithm,
`A_k = ∑_{j=1}^{2^k} A^j` (`main.tex:256-258, 467`). -/
public theorem furmanIter_eq_bFinsetSum (A : BoolMatrix V) (k : ℕ) :
    furmanIter k A = bFinsetSum (Finset.Icc 1 (2 ^ k)) (bPow A) := by
  induction k with
  | zero =>
    rw [boolMatrix_ext_iff]
    intro i j
    simp [furmanIter, bFinsetSum_eq_true_iff]
  | succ k ih =>
    rw [furmanIter, Function.iterate_succ_apply', ← furmanIter, ih, furmanStep]
    rw [boolMatrix_ext_iff]
    intro i j
    rw [bAdd_eq_true_iff, bMul_eq_true_iff, bFinsetSum_eq_true_iff, bFinsetSum_eq_true_iff]
    constructor
    · rintro (⟨m, hm, hpow⟩ | ⟨u, h1, h2⟩)
      · rw [Finset.mem_Icc] at hm
        exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1, le_trans hm.2 (Nat.pow_le_pow_right (by omega)
          (Nat.le_succ k))⟩, hpow⟩
      · rw [bFinsetSum_eq_true_iff] at h1 h2
        rcases h1 with ⟨m₁, hm₁, hpow₁⟩
        rcases h2 with ⟨m₂, hm₂, hpow₂⟩
        rw [Finset.mem_Icc] at hm₁ hm₂
        refine ⟨m₁ + m₂, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · rw [Nat.pow_succ]
          omega
        · rw [bPow_add, bMul_eq_true_iff]
          exact ⟨u, hpow₁, hpow₂⟩
    · rintro ⟨m, hm, hpow⟩
      rw [Finset.mem_Icc] at hm
      by_cases hle : m ≤ 2 ^ k
      · exact Or.inl ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hle⟩, hpow⟩
      · right
        have hsplit : m = 2 ^ k + (m - 2 ^ k) := by omega
        rw [hsplit, bPow_add, bMul_eq_true_iff] at hpow
        rcases hpow with ⟨u, h1, h2⟩
        refine ⟨u, ?_, ?_⟩
        · rw [bFinsetSum_eq_true_iff]
          exact ⟨2 ^ k, Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, le_rfl⟩, h1⟩
        · rw [bFinsetSum_eq_true_iff]
          refine ⟨m - 2 ^ k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, h2⟩
          rw [Nat.pow_succ] at hm
          omega

/-- Correctness and iteration bound of Furman's algorithm: whenever `|V| ≤ 2^k`
(in particular for `k = ⌈log₂ |V|⌉`, and `k = h = log₂ v` when `|V| = 2^h`),
`furmanIter k A = A⁺` (Section 4.4 `main.tex:257`, Appendix B `main.tex:467`). -/
public theorem furmanIter_eq_bTransClosure (A : BoolMatrix V) {k : ℕ}
    (hk : Fintype.card V ≤ 2 ^ k) :
    furmanIter k A = bTransClosure A := by
  rw [furmanIter_eq_bFinsetSum]
  apply bLe_antisymm
  · intro i j h
    rw [bFinsetSum_eq_true_iff] at h
    rcases h with ⟨m, hm, hpow⟩
    exact bPow_le_bTransClosure A (Finset.mem_Icc.mp hm).1 i j hpow
  · intro i j h
    rw [bTransClosure, bFinsetSum_eq_true_iff] at h
    rcases h with ⟨m, hm, hpow⟩
    rw [Finset.mem_Icc] at hm
    rw [bFinsetSum_eq_true_iff]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1, le_trans hm.2 hk⟩, hpow⟩

/-- Specialization of Furman's algorithm to `⌈log₂ |V|⌉` iterations (`main.tex:257, 467`). -/
public theorem furmanIter_clog_eq_bTransClosure (A : BoolMatrix V) :
    furmanIter (Nat.clog 2 (Fintype.card V)) A = bTransClosure A :=
  furmanIter_eq_bTransClosure A (Nat.le_pow_clog (by decide) (Fintype.card V))

/-- Early stopping soundness of Furman's algorithm: as soon as an iteration produces no change
(`A_{k+1} = A_k`), `A_k = A⁺` (Section 4.4, `main.tex:257`). -/
public theorem furmanIter_eq_bTransClosure_of_fixed (A : BoolMatrix V) (k : ℕ)
    (hfix : furmanStep (furmanIter k A) = furmanIter k A) :
    furmanIter k A = bTransClosure A := by
  apply bLe_antisymm
  · rw [furmanIter_eq_bFinsetSum]
    intro i j h
    rw [bFinsetSum_eq_true_iff] at h
    rcases h with ⟨m, hm, hpow⟩
    exact bPow_le_bTransClosure A (Finset.mem_Icc.mp hm).1 i j hpow
  · apply bTransClosure_le_of_closed
    · rw [furmanIter_eq_bFinsetSum]
      intro i j hA
      rw [bFinsetSum_eq_true_iff]
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩, by simpa using hA⟩
    · rw [bLe_iff_bAdd_eq_right, bAdd_comm]
      exact hfix

end Furman

/-! ### Restriction algebra and restricted/fused closure iterations -/

section Restrictions

variable {V : Type*} [DecidableEq V]

/-- Cell restriction equals row restriction followed by column restriction (`main.tex:128`). -/
public theorem cellRestrict_eq_colRestrict_rowRestrict (r c : V) (A : BoolMatrix V) :
    cellRestrict r c A = colRestrict c (rowRestrict r A) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [cellRestrict_eq_true_iff, colRestrict_eq_true_iff, rowRestrict_eq_true_iff, and_assoc]

/-- Row and column restrictions commute. -/
public theorem rowRestrict_colRestrict_comm (r c : V) (A : BoolMatrix V) :
    rowRestrict r (colRestrict c A) = colRestrict c (rowRestrict r A) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [rowRestrict_eq_true_iff, colRestrict_eq_true_iff, and_assoc]

/-- Row restriction is idempotent. -/
@[simp]
public theorem rowRestrict_idem (r : V) (A : BoolMatrix V) :
    rowRestrict r (rowRestrict r A) = rowRestrict r A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [rowRestrict_eq_true_iff]

/-- Column restriction is idempotent. -/
@[simp]
public theorem colRestrict_idem (c : V) (A : BoolMatrix V) :
    colRestrict c (colRestrict c A) = colRestrict c A := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp [colRestrict_eq_true_iff]

/-- Row restriction distributes over Boolean sum (`main.tex:266, 311, 313`). -/
public theorem rowRestrict_bAdd (r : V) (A B : BoolMatrix V) :
    rowRestrict r (bAdd A B) = bAdd (rowRestrict r A) (rowRestrict r B) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [rowRestrict_eq_true_iff, bAdd_eq_true_iff]
  tauto

/-- Column restriction distributes over Boolean sum (`main.tex:266, 311, 313`). -/
public theorem colRestrict_bAdd (c : V) (A B : BoolMatrix V) :
    colRestrict c (bAdd A B) = bAdd (colRestrict c A) (colRestrict c B) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [colRestrict_eq_true_iff, bAdd_eq_true_iff]
  tauto

/-- Cell restriction distributes over Boolean sum:
`⟨r⟩(A + B)⟨c⟩ = ⟨r⟩A⟨c⟩ + ⟨r⟩B⟨c⟩` (`main.tex:266, 311, 313`). -/
public theorem cellRestrict_bAdd (r c : V) (A B : BoolMatrix V) :
    cellRestrict r c (bAdd A B) = bAdd (cellRestrict r c A) (cellRestrict r c B) := by
  rw [cellRestrict_eq_colRestrict_rowRestrict, rowRestrict_bAdd, colRestrict_bAdd,
    ← cellRestrict_eq_colRestrict_rowRestrict, ← cellRestrict_eq_colRestrict_rowRestrict]

/-- Row restriction factors onto the left operand of a Boolean product:
`⟨r⟩(A × B) = (⟨r⟩A) × B` (`main.tex:270, 311, 313`). -/
public theorem rowRestrict_bMul [Fintype V] (r : V) (A B : BoolMatrix V) :
    rowRestrict r (bMul A B) = bMul (rowRestrict r A) B := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [rowRestrict_eq_true_iff, bMul_eq_true_iff]
  constructor
  · rintro ⟨hir, k, hA, hB⟩
    exact ⟨k, ⟨hir, hA⟩, hB⟩
  · rintro ⟨k, ⟨hir, hA⟩, hB⟩
    exact ⟨hir, k, hA, hB⟩

/-- Column restriction factors onto the right operand of a Boolean product:
`(A × B)⟨c⟩ = A × (B⟨c⟩)` (`main.tex:270, 311, 313`). -/
public theorem colRestrict_bMul [Fintype V] (c : V) (A B : BoolMatrix V) :
    colRestrict c (bMul A B) = bMul A (colRestrict c B) := by
  rw [boolMatrix_ext_iff]
  intro i j
  simp only [colRestrict_eq_true_iff, bMul_eq_true_iff]
  constructor
  · rintro ⟨⟨k, hA, hB⟩, hjc⟩
    exact ⟨k, hA, hB, hjc⟩
  · rintro ⟨k, hA, hB, hjc⟩
    exact ⟨⟨k, hA, hB⟩, hjc⟩

/-- Cell restriction factors across a Boolean product:
`⟨r⟩(A × B)⟨c⟩ = (⟨r⟩A) × (B⟨c⟩)` (`main.tex:270, 313`). -/
public theorem cellRestrict_bMul [Fintype V] (r c : V) (A B : BoolMatrix V) :
    cellRestrict r c (bMul A B) = bMul (rowRestrict r A) (colRestrict c B) := by
  rw [cellRestrict_eq_colRestrict_rowRestrict, rowRestrict_bMul, colRestrict_bMul]

/-- `optRestrict` with no restrictions is the identity. -/
@[simp]
public theorem optRestrict_none_none (A : BoolMatrix V) : optRestrict none none A = A := by rfl

/-- `optRestrict` with only a column restriction equals `colRestrict`. -/
@[simp]
public theorem optRestrict_none_some (c : V) (A : BoolMatrix V) :
    optRestrict none (some c) A = colRestrict c A := by rfl

/-- `optRestrict` with only a row restriction equals `rowRestrict`. -/
@[simp]
public theorem optRestrict_some_none (r : V) (A : BoolMatrix V) :
    optRestrict (some r) none A = rowRestrict r A := by rfl

/-- `optRestrict` with both row and column restrictions equals `cellRestrict`. -/
@[simp]
public theorem optRestrict_some_some (r c : V) (A : BoolMatrix V) :
    optRestrict (some r) (some c) A = cellRestrict r c A := by
  rw [cellRestrict_eq_colRestrict_rowRestrict]
  rfl

/-- Optional restriction distributes over Boolean sum (`main.tex:313`). -/
public theorem optRestrict_bAdd (r? c? : Option V) (A B : BoolMatrix V) :
    optRestrict r? c? (bAdd A B) = bAdd (optRestrict r? c? A) (optRestrict r? c? B) := by
  cases r? <;> cases c? <;> simp [optRestrict, rowRestrict_bAdd, colRestrict_bAdd]

/-- Optional restriction factors across a Boolean product: left child inherits row restriction,
right child inherits column restriction (`main.tex:313`). -/
public theorem optRestrict_bMul [Fintype V] (r? c? : Option V) (A B : BoolMatrix V) :
    optRestrict r? c? (bMul A B) = bMul (optRestrict r? none A) (optRestrict none c? B) := by
  cases r? <;> cases c? <;> simp [optRestrict, rowRestrict_bMul, colRestrict_bMul]

end Restrictions

/-! ### Block matrix operations for `k²`-tree quadrant decomposition -/

section BlockMatrices

variable {m : Type*}

/-- Block transpose identity `Aᵀ = [[A₀ᵀ, A₂ᵀ], [A₁ᵀ, A₃ᵀ]]`
(Section 4.1, `main.tex:180`). -/
public theorem fromBlocks_transpose_bool (A₀ A₁ A₂ A₃ : BoolMatrix m) :
    (Matrix.fromBlocks A₀ A₁ A₂ A₃)ᵀ = Matrix.fromBlocks A₀ᵀ A₂ᵀ A₁ᵀ A₃ᵀ :=
  Matrix.fromBlocks_transpose A₀ A₁ A₂ A₃

/-- Block Boolean sum identity (Section 4.2, `main.tex:203-208`). -/
public theorem fromBlocks_bAdd (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : BoolMatrix m) :
    bAdd (Matrix.fromBlocks A₀ A₁ A₂ A₃) (Matrix.fromBlocks B₀ B₁ B₂ B₃) =
      Matrix.fromBlocks (bAdd A₀ B₀) (bAdd A₁ B₁) (bAdd A₂ B₂) (bAdd A₃ B₃) := by
  ext (i | i) (j | j) <;> rfl

/-- Divide-and-conquer Boolean block matrix multiplication identity (Eq. (1), Section 4.3,
`main.tex:221-239`). -/
public theorem fromBlocks_bMul [Fintype m] (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : BoolMatrix m) :
    bMul (Matrix.fromBlocks A₀ A₁ A₂ A₃) (Matrix.fromBlocks B₀ B₁ B₂ B₃) =
      Matrix.fromBlocks
        (bAdd (bMul A₀ B₀) (bMul A₁ B₂))
        (bAdd (bMul A₀ B₁) (bMul A₁ B₃))
        (bAdd (bMul A₂ B₀) (bMul A₃ B₂))
        (bAdd (bMul A₂ B₁) (bMul A₃ B₃)) := by
  rw [boolMatrix_ext_iff]
  rintro (i | i) (j | j) <;>
    simp [bMul_eq_true_iff, bAdd_eq_true_iff, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Sum.exists]

end BlockMatrices

/-! ### Strongly connected component condensation (Appendix B, `main.tex:469`) -/

section SCC

variable {V : Type*}

/-- Mutual reachability equivalence relation defining strongly connected components
(Appendix B, `main.tex:469`). -/
public def sccSetoid (A : BoolMatrix V) : Setoid V where
  r u v := Relation.ReflTransGen (toRel A) u v ∧ Relation.ReflTransGen (toRel A) v u
  iseqv :=
    { refl := fun _ ↦ ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- The set of strongly connected components of the directed graph of `A` (`main.tex:469`). -/
public abbrev Scc (A : BoolMatrix V) : Type _ := Quotient (sccSetoid A)

/-- Induced reachability relation on the SCC condensation graph (`main.tex:469`). -/
public def sccReach (A : BoolMatrix V) : Scc A → Scc A → Prop :=
  Quotient.lift₂ (Relation.ReflTransGen (toRel A)) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩

/-- Reachability in `A` is equivalent to reachability in the SCC condensation
(Appendix B, `main.tex:469`). -/
public theorem sccReach_mk_iff (A : BoolMatrix V) (u v : V) :
    sccReach A (Quotient.mk (sccSetoid A) u) (Quotient.mk (sccSetoid A) v) ↔
      Relation.ReflTransGen (toRel A) u v :=
  Iff.rfl

/-- The SCC condensation reachability relation is reflexive, transitive, and antisymmetric
(the component graph is acyclic, `main.tex:469`). -/
public theorem sccReach_antisymm (A : BoolMatrix V) {c₁ c₂ : Scc A}
    (h₁₂ : sccReach A c₁ c₂) (h₂₁ : sccReach A c₂ c₁) : c₁ = c₂ := by
  induction c₁ using Quotient.inductionOn with
  | h u =>
    induction c₂ using Quotient.inductionOn with
    | h v =>
      exact Quotient.sound ⟨h₁₂, h₂₁⟩

/-- In a finite graph, SCC condensation reachability matches `bReflTransClosure`
(`main.tex:469`). -/
public theorem sccReach_iff_bReflTransClosure [Fintype V] [DecidableEq V]
    (A : BoolMatrix V) (u v : V) :
    sccReach A (Quotient.mk (sccSetoid A) u) (Quotient.mk (sccSetoid A) v) ↔
      bReflTransClosure A u v = true :=
  (bReflTransClosure_eq_true_iff_reflTransGen A u v).symm

end SCC

end Papers.arxiv_2307_14930
