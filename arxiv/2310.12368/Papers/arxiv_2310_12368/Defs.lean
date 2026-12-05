module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Core Definitions for Isomorphism Classes of Idempotent Evolution Algebras

Foundational carriers, group actions, and partition-indexed Burnside quantities for
Yangjiang Wei and Yi Ming Zou, *Isomorphism classes of idempotent evolution algebras*
(`arXiv:2310.12368v1`, Linear Algebra Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Algebraic isomorphism-class carriers**: `ColEvolutionAlgebra`, `ModelAlgebra`,
  `IdempotentEvolutionModel`, `idempotentEvolutionIsoSetoid`, `IdempotentEvolutionIsoClass`,
  `mkIsoClass`, `numIsoClasses`
- **Monomial semidirect group and action on `GL_n(𝔽)`**: `hadamardSq`, `permMatrix`,
  `permGL`, `diagMatrixOfUnits`, `diagGL`, `permActTorus`, `torusPermAut`,
  `MonomialSemidirect`, `monomialElem`, `monomialToGL`, `monomialSubgroup`, `monomialSqGL`,
  `instMulActionMonomialOpGL`
- **Partitions, canonical cycle permutations, and Burnside quantities**: `sortedParts`,
  `cycleOffset`, `permOfLengths`, `permOfPartition`, `cycleCountOfLength`, `partitionDenom`,
  `conjClassOfPartition`, `fixedMatrixCount`, `partitionContribution`, `factorIndicator`
- **Named partitions and dimension-`4` summary terms**: `part11`, `part2`, `part111`,
  `part12`, `part3`, `part1111`, `part112`, `part13`, `part22`, `part4`, `dimFourTermB0`,
  `dimFourTermB1`, `dimFourTermB1'`, `dimFourTermB2`, `dimFourTermB2'`, `dimFourTermB3`,
  `dimFourTermB3'`, `dimFourTermB4`, `dimFourTermB4'`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 1:
    `ColEvolutionAlgebra`, `hadamardSq`, `permMatrix`, `permActTorus`, `torusPermAut`,
    `MonomialSemidirect`, `monomialElem`, `monomialToGL`, `monomialSubgroup`, `monomialSqGL`,
    `instMulActionMonomialOpGL`.
  - Section 2:
    `sortedParts`, `permOfPartition`, `cycleCountOfLength`, `partitionDenom`,
    `conjClassOfPartition`, `fixedMatrixCount`, `partitionContribution`, `numIsoClasses`.
  - Section 3: `cycleOffset`.
  - Section 6 (`\label{e618}`, `\label{e657}`–`\label{e6511}`): `factorIndicator`,
    `dimFourTermB0`–`dimFourTermB4'`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on Equations (6.35)–(6.37),
(6.58)–(6.59), Theorem 6.1, and Example 6.2 (`dimFourTermB1` and `dimFourTermB2'` record the
repaired normalized contributions for `μ = {1, 1, 2}` and `μ = {1, 3}`).
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix NonUnitalAlgEquiv

/-! ### 1. Column-matrix evolution algebras and genuine isomorphism-class carrier -/

/-- Column-convention evolution algebra `\mathcal{E}(A)` over a commutative ring `R`, where column
`j` of `A` records the coordinates of `e_j^2` with respect to the natural basis `(e_1, ..., e_n)`,
corresponding to `EvolutionAlgebra.OfMatrix Aᵀ`. -/
abbrev ColEvolutionAlgebra {n : ℕ} {R : Type u} (A : Matrix (Fin n) (Fin n) R) : Type u :=
  EvolutionAlgebra.OfMatrix Aᵀ

/-- Coordinate carrier `Fin n → F` endowed with the `F`-bilinear multiplication `m`. -/
@[ext]
structure ModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (_m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) : Type u where
  /-- Underlying coordinate vector in `Fin n → F`. -/
  coords : Fin n → F

/-- Additive commutative group structure on `ModelAlgebra m`. -/
instance instAddCommGroupModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    AddCommGroup (ModelAlgebra m) where
  zero := ⟨0⟩
  add x y := ⟨x.coords + y.coords⟩
  neg x := ⟨-x.coords⟩
  sub x y := ⟨x.coords - y.coords⟩
  nsmul k x := ⟨k • x.coords⟩
  zsmul k x := ⟨k • x.coords⟩
  add_assoc _ _ _ := ModelAlgebra.ext (add_assoc _ _ _)
  zero_add _ := ModelAlgebra.ext (zero_add _)
  add_zero _ := ModelAlgebra.ext (add_zero _)
  add_comm _ _ := ModelAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ModelAlgebra.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ModelAlgebra.ext (zero_smul ℕ _)
  nsmul_succ k x := ModelAlgebra.ext (succ_nsmul x.coords k)
  zsmul_zero' _ := ModelAlgebra.ext (zero_smul ℤ _)
  zsmul_succ' k x := ModelAlgebra.ext (SubNegMonoid.zsmul_succ' k x.coords)
  zsmul_neg' k x := ModelAlgebra.ext (SubNegMonoid.zsmul_neg' k x.coords)
  neg_add_cancel _ := ModelAlgebra.ext (neg_add_cancel _)

@[simp, grind =]
theorem modelAlgebra_zero_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    (0 : ModelAlgebra m).coords = 0 := by rfl

@[simp, grind =]
theorem modelAlgebra_add_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (x y : ModelAlgebra m) :
    (x + y).coords = x.coords + y.coords := by rfl

@[simp, grind =]
theorem modelAlgebra_neg_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (x : ModelAlgebra m) :
    (-x).coords = -x.coords := by rfl

@[simp, grind =]
theorem modelAlgebra_sub_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (x y : ModelAlgebra m) :
    (x - y).coords = x.coords - y.coords := by rfl

/-- Coordinatewise `F`-module structure on `ModelAlgebra m`. -/
instance instModuleModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    Module F (ModelAlgebra m) where
  smul r x := ⟨r • x.coords⟩
  one_smul x := ModelAlgebra.ext (one_smul F x.coords)
  mul_smul r s x := ModelAlgebra.ext (mul_smul r s x.coords)
  smul_zero r := ModelAlgebra.ext (smul_zero r)
  smul_add r x y := ModelAlgebra.ext (smul_add r x.coords y.coords)
  add_smul r s x := ModelAlgebra.ext (add_smul r s x.coords)
  zero_smul x := ModelAlgebra.ext (zero_smul F x.coords)

@[simp, grind =]
theorem modelAlgebra_smul_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (r : F) (x : ModelAlgebra m) :
    (r • x).coords = r • x.coords := by rfl

/-- Linear equivalence identifying `ModelAlgebra m` with `Fin n → F`. -/
def modelAlgebraLinearEquiv {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    ModelAlgebra m ≃ₗ[F] (Fin n → F) where
  toFun := ModelAlgebra.coords
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem modelAlgebraLinearEquiv_apply {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (x : ModelAlgebra m) :
    modelAlgebraLinearEquiv m x = x.coords := by rfl

@[simp, grind =]
theorem modelAlgebraLinearEquiv_symm_apply {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (v : Fin n → F) :
    ((modelAlgebraLinearEquiv m).symm v).coords = v := by rfl

/-- Non-unital non-associative ring structure on `ModelAlgebra m` induced by `m`. -/
instance instNonUnitalNonAssocRingModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    NonUnitalNonAssocRing (ModelAlgebra m) where
  mul x y := ⟨m x.coords y.coords⟩
  left_distrib x y z := ModelAlgebra.ext (map_add (m x.coords) y.coords z.coords)
  right_distrib x y z := ModelAlgebra.ext <| by
    change m (x.coords + y.coords) z.coords = m x.coords z.coords + m y.coords z.coords
    rw [map_add, LinearMap.add_apply]
  zero_mul x := ModelAlgebra.ext <| by
    change m 0 x.coords = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := ModelAlgebra.ext (map_zero (m x.coords))

@[simp, grind =]
theorem modelAlgebra_mul_coords {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) (x y : ModelAlgebra m) :
    (x * y).coords = m x.coords y.coords := by rfl

/-- Left scalar-multiplication compatibility on `ModelAlgebra m`. -/
instance instIsScalarTowerModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    IsScalarTower F (ModelAlgebra m) (ModelAlgebra m) where
  smul_assoc r x y := ModelAlgebra.ext <| by
    change m (r • x.coords) y.coords = r • m x.coords y.coords
    rw [map_smul, LinearMap.smul_apply]

/-- Right scalar-multiplication commutativity on `ModelAlgebra m`. -/
instance instSMulCommClassModelAlgebra {n : ℕ} {F : Type u} [CommRing F]
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    SMulCommClass F (ModelAlgebra m) (ModelAlgebra m) where
  smul_comm r x y := ModelAlgebra.ext <| by
    change r • m x.coords y.coords = m x.coords (r • y.coords)
    rw [map_smul]

/-- An `n`-dimensional idempotent (`IsPerfect`) evolution algebra model on `Fin n → F`. -/
@[ext]
structure IdempotentEvolutionModel (n : ℕ) (F : Type u) [Field F] : Type u where
  /-- Underlying `F`-bilinear multiplication on `Fin n → F`. -/
  mulMap : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)
  /-- Witness that `ModelAlgebra mulMap` admits a natural basis. -/
  isEvolution : EvolutionAlgebra.IsEvolutionAlgebra F (ModelAlgebra mulMap)
  /-- Witness that `ModelAlgebra mulMap` is idempotent (`E^2 = E`). -/
  isPerfect : NonAssocAlgebra.IsPerfect F (ModelAlgebra mulMap)

/-- Equivalence relation of non-unital `F`-algebra isomorphism (`≃ₙₐ[F]`) on
`IdempotentEvolutionModel n F`. -/
def idempotentEvolutionIsoSetoid (n : ℕ) (F : Type u) [Field F] :
    Setoid (IdempotentEvolutionModel n F) where
  r M₁ M₂ := Nonempty (ModelAlgebra M₁.mulMap ≃ₙₐ[F] ModelAlgebra M₂.mulMap)
  iseqv := {
    refl := fun M ↦ ⟨NonUnitalAlgEquiv.refl F (ModelAlgebra M.mulMap)⟩
    symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
    trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩
  }

@[simp, grind =]
theorem idempotentEvolutionIsoSetoid_rel {n : ℕ} {F : Type u} [Field F]
    (M₁ M₂ : IdempotentEvolutionModel n F) :
    (idempotentEvolutionIsoSetoid n F).r M₁ M₂ ↔
      Nonempty (ModelAlgebra M₁.mulMap ≃ₙₐ[F] ModelAlgebra M₂.mulMap) := Iff.rfl

/-- The type of isomorphism classes of `n`-dimensional idempotent evolution algebras over `F`. -/
abbrev IdempotentEvolutionIsoClass (n : ℕ) (F : Type u) [Field F] : Type u :=
  Quotient (idempotentEvolutionIsoSetoid n F)

/-- Projection of an `n`-dimensional idempotent evolution algebra model to its isomorphism
class. -/
def mkIsoClass {n : ℕ} {F : Type u} [Field F] (M : IdempotentEvolutionModel n F) :
    IdempotentEvolutionIsoClass n F :=
  Quotient.mk (idempotentEvolutionIsoSetoid n F) M

theorem mkIsoClass_def {n : ℕ} {F : Type u} [Field F] (M : IdempotentEvolutionModel n F) :
    mkIsoClass M = Quotient.mk (idempotentEvolutionIsoSetoid n F) M := by rfl

theorem mkIsoClass_eq_iff {n : ℕ} {F : Type u} [Field F]
    (M₁ M₂ : IdempotentEvolutionModel n F) :
    mkIsoClass M₁ = mkIsoClass M₂ ↔
      Nonempty (ModelAlgebra M₁.mulMap ≃ₙₐ[F] ModelAlgebra M₂.mulMap) := by
  rw [mkIsoClass_def, mkIsoClass_def, Quotient.eq (r := idempotentEvolutionIsoSetoid n F)]
  rfl

theorem mkIsoClass_surjective {n : ℕ} {F : Type u} [Field F] :
    Function.Surjective (@mkIsoClass n F _) :=
  Quotient.mk_surjective

/-- The number `\mathcal{N}(n, F)` of isomorphism classes of `n`-dimensional idempotent
evolution algebras over a field `F`, defined directly as the cardinality of
`IdempotentEvolutionIsoClass n F`. -/
noncomputable def numIsoClasses (n : ℕ) (F : Type u) [Field F] : ℕ :=
  Nat.card (IdempotentEvolutionIsoClass n F)

theorem numIsoClasses_def (n : ℕ) (F : Type u) [Field F] :
    numIsoClasses n F = Nat.card (IdempotentEvolutionIsoClass n F) := by rfl

/-! ### 2. Hadamard square, permutation & torus matrices, and the `G = S_n ⋊ T_n` action -/

/-- Entrywise (Hadamard) square `M^{(2)} = (m_{ij}^2)` of a matrix `M`. -/
def hadamardSq {m n R : Type*} [Monoid R] (M : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j ↦ M i j ^ 2

theorem hadamardSq_def {m n R : Type*} [Monoid R] (M : Matrix m n R) :
    hadamardSq M = Matrix.of fun i j ↦ M i j ^ 2 := by rfl

@[simp, grind =]
theorem hadamardSq_apply {m n R : Type*} [Monoid R] (M : Matrix m n R) (i : m) (j : n) :
    hadamardSq M i j = M i j ^ 2 := by rfl

/-- Column permutation matrix `P_σ` satisfying `(e_{σ(1)}, ..., e_{σ(n)}) = (e_1, ..., e_n) P_σ`,
with `(P_σ) i j = 1` if `i = σ j` and `0` otherwise. -/
def permMatrix (n : ℕ) (R : Type u) [Zero R] [One R] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem permMatrix_def (n : ℕ) (R : Type u) [Zero R] [One R] (σ : Equiv.Perm (Fin n)) :
    permMatrix n R σ = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := by rfl

@[simp, grind =]
theorem permMatrix_apply {n : ℕ} {R : Type u} [Zero R] [One R]
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix n R σ i j = if i = σ j then 1 else 0 := by rfl

@[simp, grind =]
theorem permMatrix_one (n : ℕ) (R : Type u) [Zero R] [One R] :
    permMatrix n R 1 = 1 := by
  ext i j
  rw [permMatrix_apply, Equiv.Perm.one_apply, Matrix.one_apply]

@[simp, grind =]
theorem permMatrix_mul {n : ℕ} {R : Type u} [Semiring R] (σ τ : Equiv.Perm (Fin n)) :
    permMatrix n R (σ * τ) = permMatrix n R σ * permMatrix n R τ := by
  ext i j
  rw [permMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [permMatrix_apply, Equiv.Perm.mul_apply, h]
  · intro k _ hk
    simp [permMatrix_apply, hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Embedding `S_n →* GL_n(R)` sending `σ` to `P_σ`. -/
def permGL (n : ℕ) (R : Type u) [CommRing R] : Equiv.Perm (Fin n) →* GL (Fin n) R where
  toFun σ := {
    val := permMatrix n R σ
    inv := permMatrix n R σ⁻¹
    val_inv := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
    inv_val := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  }
  map_one' := Units.ext (permMatrix_one n R)
  map_mul' σ τ := Units.ext (permMatrix_mul σ τ)

@[simp, grind =]
theorem permGL_val {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permGL n R σ : Matrix (Fin n) (Fin n) R) = permMatrix n R σ := by rfl

theorem permGL_inv_val {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    ((permGL n R σ)⁻¹ : GL (Fin n) R).val = permMatrix n R σ⁻¹ := by rfl

/-- Diagonal matrix `diag(t_1, ..., t_n)` associated to a tuple of units `t : Fin n → Rˣ`. -/
def diagMatrixOfUnits {n : ℕ} {R : Type u} [Semiring R] (t : Fin n → Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i ↦ (t i : R)

theorem diagMatrixOfUnits_def {n : ℕ} {R : Type u} [Semiring R] (t : Fin n → Rˣ) :
    diagMatrixOfUnits t = Matrix.diagonal fun i ↦ (t i : R) := by rfl

@[simp, grind =]
theorem diagMatrixOfUnits_apply {n : ℕ} {R : Type u} [Semiring R]
    (t : Fin n → Rˣ) (i j : Fin n) :
    diagMatrixOfUnits t i j = if i = j then (t i : R) else 0 :=
  Matrix.diagonal_apply (fun k ↦ (t k : R)) i j

/-- Embedding of the algebraic torus `T_n = (Fin n → Rˣ)` into `GL_n(R)`. -/
def diagGL (n : ℕ) (R : Type u) [CommRing R] : (Fin n → Rˣ) →* GL (Fin n) R where
  toFun t := {
    val := diagMatrixOfUnits t
    inv := diagMatrixOfUnits t⁻¹
    val_inv := by
      rw [diagMatrixOfUnits_def, diagMatrixOfUnits_def, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    inv_val := by
      rw [diagMatrixOfUnits_def, diagMatrixOfUnits_def, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  }
  map_one' := by
    ext i j
    simp [diagMatrixOfUnits_apply, Matrix.one_apply]
  map_mul' s t := by
    ext i j
    simp only [Units.val_mul, diagMatrixOfUnits_apply, Pi.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp, grind =]
theorem diagGL_val {n : ℕ} {R : Type u} [CommRing R] (t : Fin n → Rˣ) :
    (diagGL n R t : Matrix (Fin n) (Fin n) R) = diagMatrixOfUnits t := by rfl

theorem diagGL_inv_val {n : ℕ} {R : Type u} [CommRing R] (t : Fin n → Rˣ) :
    ((diagGL n R t)⁻¹ : GL (Fin n) R).val = diagMatrixOfUnits t⁻¹ := by rfl

/-- Right-conjugation action `σ(t) := (t_{σ(1)}, ..., t_{σ(n)})` of `S_n` on `T_n`, satisfying
`P_σ⁻¹ * diag(t) * P_σ = diag(permActTorus σ t)`. -/
def permActTorus {n : ℕ} {R : Type u} [Monoid R] (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    Fin n → Rˣ :=
  fun i ↦ t (σ i)

theorem permActTorus_def {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    permActTorus σ t = fun i ↦ t (σ i) := by rfl

@[simp, grind =]
theorem permActTorus_apply {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) (i : Fin n) :
    permActTorus σ t i = t (σ i) := by rfl

/-- Left automorphism homomorphism `S_n →* MulAut T_n` (`σ ↦ (t ↦ t ∘ σ⁻¹)`) corresponding to
matrix conjugation `P_σ * diag(t) * P_σ⁻¹ = diag(t ∘ σ⁻¹)` so that `(T_n) ⋊ S_n` embeds into
`GL_n(R)` via `(t, σ) ↦ diag(t) * P_σ`. -/
def torusPermAut (n : ℕ) (R : Type u) [Monoid R] :
    Equiv.Perm (Fin n) →* MulAut (Fin n → Rˣ) where
  toFun σ := {
    toFun := fun t i ↦ t (σ⁻¹ i)
    invFun := fun t i ↦ t (σ i)
    left_inv := fun t ↦ funext fun i ↦ by simp
    right_inv := fun t ↦ funext fun i ↦ by simp
    map_mul' := fun _ _ ↦ rfl
  }
  map_one' := by ext t i; simp
  map_mul' σ τ := by ext t i; simp [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp, grind =]
theorem torusPermAut_apply {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) (i : Fin n) :
    torusPermAut n R σ t i = t (σ⁻¹ i) := by rfl

@[simp, grind =]
theorem torusPermAut_symm_apply {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) (i : Fin n) :
    (torusPermAut n R σ).symm t i = t (σ i) := by rfl

/-- The semidirect product group `G = S_n ⋊ T_n` (`(Fin n → Rˣ) ⋊[torusPermAut n R] Perm (Fin n)`).
An element written `σ t` in the source paper corresponds to `monomialElem σ t`. -/
abbrev MonomialSemidirect (n : ℕ) (R : Type u) [Monoid R] : Type u :=
  (Fin n → Rˣ) ⋊[torusPermAut n R] Equiv.Perm (Fin n)

/-- The group element `σ t ∈ G = S_n ⋊ T_n` (`SemidirectProduct.inr σ * SemidirectProduct.inl t`).
Its image in `GL_n(R)` is `P_σ * diag(t)`. -/
def monomialElem {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) : MonomialSemidirect n R :=
  SemidirectProduct.inr σ * SemidirectProduct.inl t

theorem monomialElem_def {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    monomialElem σ t = SemidirectProduct.inr σ * SemidirectProduct.inl t := by rfl

@[simp, grind =]
theorem monomialElem_right {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    (monomialElem σ t).right = σ := by
  simp [monomialElem_def]

@[simp, grind =]
theorem monomialElem_left {n : ℕ} {R : Type u} [Monoid R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    (monomialElem σ t).left = torusPermAut n R σ t := by
  simp [monomialElem_def]

@[simp]
theorem monomialElem_one_one {n : ℕ} {R : Type u} [Monoid R] :
    monomialElem (1 : Equiv.Perm (Fin n)) (1 : Fin n → Rˣ) = 1 := by
  simp [monomialElem_def]

/-- Canonical homomorphism `G = S_n ⋊ T_n →* GL_n(R)` sending `monomialElem σ t` to
`P_σ * diag(t)`. -/
def monomialToGL (n : ℕ) (R : Type u) [CommRing R] :
    MonomialSemidirect n R →* GL (Fin n) R :=
  SemidirectProduct.lift (diagGL n R) (permGL n R) fun σ ↦ by
    ext t i j
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.conj_apply,
      diagGL_val, permGL_val, permGL_inv_val, Units.val_mul, Matrix.mul_apply,
      diagMatrixOfUnits_apply, permMatrix_apply, torusPermAut_apply, Equiv.Perm.inv_def]
    rw [Finset.sum_eq_single (σ.symm j)]
    · rw [Finset.sum_eq_single (σ.symm j)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk
        have hk' : (if k = σ.symm j then (t k : R) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hk h).elim
        rw [hk', mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk
      have hk' : (if k = σ.symm j then (1 : R) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim
      rw [hk', mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp, grind =]
theorem monomialToGL_monomialElem {n : ℕ} {R : Type u} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    monomialToGL n R (monomialElem σ t) = permGL n R σ * diagGL n R t := by
  simp [monomialElem_def, monomialToGL]

@[simp, grind =]
theorem monomialToGL_val_apply {n : ℕ} {R : Type u} [CommRing R]
    (g : MonomialSemidirect n R) (i j : Fin n) :
    (monomialToGL n R g : Matrix (Fin n) (Fin n) R) i j =
      if i = g.right j then (g.left i : R) else 0 := by
  have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    (SemidirectProduct.inl_left_mul_inr_right g).symm
  conv_lhs => rw [hg]
  simp only [map_mul, monomialToGL, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
    Units.val_mul, diagGL_val, permGL_val, Matrix.mul_apply, diagMatrixOfUnits_apply,
    permMatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Subgroup `G ≤ GL_n(R)` of monomial matrices `{P_σ * diag(t) | σ ∈ S_n, t ∈ T_n}`. -/
def monomialSubgroup (n : ℕ) (R : Type u) [CommRing R] : Subgroup (GL (Fin n) R) :=
  (monomialToGL n R).range

theorem monomialSubgroup_def (n : ℕ) (R : Type u) [CommRing R] :
    monomialSubgroup n R = (monomialToGL n R).range := by rfl

theorem mem_monomialSubgroup_iff {n : ℕ} {R : Type u} [CommRing R] (P : GL (Fin n) R) :
    P ∈ monomialSubgroup n R ↔
      ∃ (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ), P = permGL n R σ * diagGL n R t := by
  rw [monomialSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.right, (torusPermAut n R g.right).symm g.left, ?_⟩
    have hg : monomialElem g.right ((torusPermAut n R g.right).symm g.left) = g := by
      ext <;> simp
    rw [← monomialToGL_monomialElem, hg]
  · rintro ⟨σ, t, rfl⟩
    exact ⟨monomialElem σ t, monomialToGL_monomialElem σ t⟩

/-- Entrywise square of `monomialToGL n R g` as an element of `GL_n(R)`, satisfying
`(σ t)^{(2)} = σ t^2`. -/
def monomialSqGL {n : ℕ} {R : Type u} [CommRing R] (g : MonomialSemidirect n R) : GL (Fin n) R :=
  diagGL n R (g.left ^ 2) * permGL n R g.right

theorem monomialSqGL_def {n : ℕ} {R : Type u} [CommRing R] (g : MonomialSemidirect n R) :
    monomialSqGL g = diagGL n R (g.left ^ 2) * permGL n R g.right := by rfl

@[simp, grind =]
theorem monomialSqGL_val {n : ℕ} {R : Type u} [CommRing R] (g : MonomialSemidirect n R) :
    (monomialSqGL g : Matrix (Fin n) (Fin n) R) =
      hadamardSq (monomialToGL n R g : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp only [monomialSqGL_def, Units.val_mul, diagGL_val, permGL_val, Matrix.mul_apply,
    diagMatrixOfUnits_apply, permMatrix_apply, hadamardSq_apply, monomialToGL_val_apply,
    Pi.pow_apply, Units.val_pow_eq_pow_val]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = g.right j <;> simp [h]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem monomialSqGL_mul {n : ℕ} {R : Type u} [CommRing R]
    (g₁ g₂ : MonomialSemidirect n R) :
    monomialSqGL (g₁ * g₂) = monomialSqGL g₁ * monomialSqGL g₂ := by
  ext i j
  simp only [monomialSqGL_val, Units.val_mul, hadamardSq_apply, monomialToGL_val_apply,
    SemidirectProduct.mul_right, SemidirectProduct.mul_left, Equiv.Perm.mul_apply,
    Pi.mul_apply, Units.val_mul, torusPermAut_apply, Equiv.Perm.inv_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (g₂.right j)]
  · by_cases h : i = g₁.right (g₂.right j)
    · subst h; simp [mul_pow]
    · simp [h]
  · intro k _ hk
    simp [hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp]
theorem monomialSqGL_one {n : ℕ} {R : Type u} [CommRing R] :
    monomialSqGL (1 : MonomialSemidirect n R) = 1 := by
  ext i j
  simp [monomialSqGL_val, Matrix.one_apply]

@[simp, grind =]
theorem monomialSqGL_monomialElem {n : ℕ} {R : Type u} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    monomialSqGL (monomialElem σ t) = permGL n R σ * diagGL n R (t ^ 2) := by
  ext i j
  simp only [monomialSqGL_val, hadamardSq_apply, monomialToGL_val_apply, monomialElem_right,
    monomialElem_left, torusPermAut_apply, Equiv.Perm.inv_def, Units.val_mul, permGL_val,
    diagGL_val, Matrix.mul_apply, permMatrix_apply, diagMatrixOfUnits_apply, Pi.pow_apply,
    Units.val_pow_eq_pow_val]
  rw [Finset.sum_eq_single j]
  · by_cases h : i = σ j
    · subst h; simp
    · simp [h]
  · intro k _ hk
    have hkj : (if k = j then (t k : R) ^ 2 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    rw [hkj, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Right action `A ↦ (σ t)⁻¹ A (σ t)^{(2)}` of `G = S_n ⋊ T_n` on `GL_n(R)`, represented as
`MulAction (MonomialSemidirect n R)ᵐᵒᵖ (GL (Fin n) R)`. -/
instance instMulActionMonomialOpGL {n : ℕ} {R : Type u} [CommRing R] :
    MulAction (MonomialSemidirect n R)ᵐᵒᵖ (GL (Fin n) R) where
  smul g A := (monomialToGL n R g.unop)⁻¹ * A * monomialSqGL g.unop
  one_smul A := by
    change (monomialToGL n R 1)⁻¹ * A * monomialSqGL 1 = A
    simp
  mul_smul g₁ g₂ A := by
    change (monomialToGL n R (g₂.unop * g₁.unop))⁻¹ * A * monomialSqGL (g₂.unop * g₁.unop) =
      (monomialToGL n R g₁.unop)⁻¹ * ((monomialToGL n R g₂.unop)⁻¹ * A * monomialSqGL g₂.unop) *
        monomialSqGL g₁.unop
    rw [map_mul, mul_inv_rev, monomialSqGL_mul]
    simp [mul_assoc]

@[simp, grind =]
theorem op_smul_gl_eq {n : ℕ} {R : Type u} [CommRing R]
    (g : MonomialSemidirect n R) (A : GL (Fin n) R) :
    MulOpposite.op g • A = (monomialToGL n R g)⁻¹ * A * monomialSqGL g := by rfl

theorem op_smul_gl_val {n : ℕ} {R : Type u} [CommRing R]
    (g : MonomialSemidirect n R) (A : GL (Fin n) R) :
    ((MulOpposite.op g • A : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ((monomialToGL n R g)⁻¹ : GL (Fin n) R).val * A.val *
        hadamardSq (monomialToGL n R g : Matrix (Fin n) (Fin n) R) := by
  rw [op_smul_gl_eq]
  simp [Units.val_mul, mul_assoc]

theorem op_monomialElem_smul_apply {n : ℕ} {R : Type u} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) (A : GL (Fin n) R) (i j : Fin n) :
    ((MulOpposite.op (monomialElem σ t) • A : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      ((t i)⁻¹ : Rˣ) * A.val (σ i) (σ j) * (t j : R) ^ 2 := by
  let L : Matrix (Fin n) (Fin n) R := diagMatrixOfUnits t⁻¹ * permMatrix n R σ⁻¹
  let C : Matrix (Fin n) (Fin n) R := permMatrix n R σ * diagMatrixOfUnits (t ^ 2 : Fin n → Rˣ)
  have hval : ((MulOpposite.op (monomialElem σ t) • A : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = L * (A.val * C) := by
    rw [op_smul_gl_eq, monomialToGL_monomialElem, monomialSqGL_monomialElem, mul_inv_rev]
    simp only [Units.val_mul, diagGL_inv_val, permGL_inv_val, permGL_val, diagGL_val]
    simp only [L, C, Matrix.mul_assoc]
  rw [hval]
  have hL : ∀ k, L i k = if k = σ i then (((t i)⁻¹ : Rˣ) : R) else 0 := fun k ↦ by
    dsimp only [L]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [diagMatrixOfUnits_apply, ↓reduceIte, Pi.inv_apply, permMatrix_apply,
        Equiv.Perm.inv_def]
      by_cases hk : k = σ i
      · subst hk; simp
      · have hne : i ≠ σ.symm k := fun h ↦ hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk, hne]
    · intro l _ hl; simp [Ne.symm hl]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hC : ∀ u, C u j = if u = σ j then (t j : R) ^ 2 else 0 := fun u ↦ by
    dsimp only [C]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Pi.pow_apply, Units.val_pow_eq_pow_val]
    · intro l _ hl
      rw [diagMatrixOfUnits_apply]
      have hlj : (if l = j then ((t ^ 2 : Fin n → Rˣ) l : R) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hl h).elim
      rw [hlj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · rw [hL (σ i), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Matrix.mul_apply,
      Finset.sum_eq_single (σ j)]
    · rw [hC (σ j), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_assoc]
    · intro u _ hu; rw [hC u]; simp [hu]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro k _ hk; rw [hL k]; simp [hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Entrywise fixed-point criterion: `A ∈ GL_n(R)` is fixed by `monomialElem σ t` if and only if
`t_i A_{ij} = A_{σ(i), σ(j)} t_j^2` for all `i, j : Fin n`. -/
theorem mem_fixedBy_monomialElem_iff {n : ℕ} {R : Type u} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) (A : GL (Fin n) R) :
    A ∈ MulAction.fixedBy (GL (Fin n) R) (MulOpposite.op (monomialElem σ t)) ↔
      ∀ i j : Fin n, (t i : R) * A.val i j = A.val (σ i) (σ j) * (t j : R) ^ 2 := by
  rw [MulAction.mem_fixedBy, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [op_monomialElem_smul_apply]
  set a : R := A.val i j
  set b : R := A.val (σ i) (σ j)
  constructor
  · intro h
    calc (t i : R) * a
        = (t i : R) * (((t i)⁻¹ : Rˣ) * b * (t j : R) ^ 2) := by rw [h]
      _ = ((t i : R) * ((t i)⁻¹ : Rˣ)) * b * (t j : R) ^ 2 := by ring
      _ = b * (t j : R) ^ 2 := by simp
  · intro h
    calc ((t i)⁻¹ : Rˣ) * b * (t j : R) ^ 2
        = ((t i)⁻¹ : Rˣ) * (b * (t j : R) ^ 2) := by ring
      _ = ((t i)⁻¹ : Rˣ) * ((t i : R) * a) := by rw [← h]
      _ = (((t i)⁻¹ : Rˣ) * (t i : R)) * a := by ring
      _ = a := by simp

/-! ### 3. Partitions, canonical cycle permutations, and Burnside quantities -/

/-- Nondecreasingly sorted parts `[μ_1, μ_2, ..., μ_r]` of a partition `μ` of `n`
(`0 < μ_1 ≤ μ_2 ≤ ⋯ ≤ μ_r` with `∑ μ_i = n`). -/
noncomputable def sortedParts {n : ℕ} (μ : n.Partition) : List ℕ :=
  μ.parts.sort (· ≤ ·)

theorem sortedParts_def {n : ℕ} (μ : n.Partition) :
    sortedParts μ = μ.parts.sort (· ≤ ·) := by rfl

@[simp]
theorem ofList_sortedParts {n : ℕ} (μ : n.Partition) :
    Multiset.ofList (sortedParts μ) = μ.parts := by
  rw [sortedParts_def]
  exact Multiset.sort_eq μ.parts (· ≤ ·)

@[simp]
theorem sum_sortedParts {n : ℕ} (μ : n.Partition) :
    (sortedParts μ).sum = n := by
  rw [← Multiset.sum_coe, ofList_sortedParts, μ.parts_sum]

theorem pos_of_mem_sortedParts {n : ℕ} (μ : n.Partition) {m : ℕ} (hm : m ∈ sortedParts μ) :
    0 < m :=
  μ.parts_pos (by
    rw [← ofList_sortedParts μ]
    exact Multiset.mem_coe.mpr hm)

theorem pairwise_le_sortedParts {n : ℕ} (μ : n.Partition) :
    (sortedParts μ).Pairwise (· ≤ ·) := by
  rw [sortedParts_def]
  exact Multiset.pairwise_sort μ.parts (· ≤ ·)

/-- Prefix sum `k_i = ∑_{s < i} μ_s` of the first `i` nondecreasingly sorted parts of `μ`. -/
noncomputable def cycleOffset {n : ℕ} (μ : n.Partition) (i : ℕ) : ℕ :=
  ((sortedParts μ).take i).sum

theorem cycleOffset_def {n : ℕ} (μ : n.Partition) (i : ℕ) :
    cycleOffset μ i = ((sortedParts μ).take i).sum := by rfl

@[simp]
theorem cycleOffset_zero {n : ℕ} (μ : n.Partition) :
    cycleOffset μ 0 = 0 := by
  simp [cycleOffset_def]

/-- Disjoint-cycle permutation on `Fin l.sum` built from contiguous cycles of lengths in `l`. -/
def permOfLengths : (l : List ℕ) → Equiv.Perm (Fin l.sum)
  | [] => 1
  | m :: ms => finSumFinEquiv.permCongr ((finRotate m).sumCongr (permOfLengths ms))

@[simp]
theorem permOfLengths_nil : permOfLengths [] = 1 := by rfl

theorem permOfLengths_cons (m : ℕ) (ms : List ℕ) :
    permOfLengths (m :: ms) =
      finSumFinEquiv.permCongr ((finRotate m).sumCongr (permOfLengths ms)) := by rfl

/-- Canonical disjoint-cycle permutation `μ ∈ S_n` associated to a partition `μ : n.Partition`
by partitioning `(0, 1, ..., n - 1)` into contiguous cycles of lengths `sortedParts μ`. -/
noncomputable def permOfPartition {n : ℕ} (μ : n.Partition) : Equiv.Perm (Fin n) :=
  (finCongr (sum_sortedParts μ)).permCongr (permOfLengths (sortedParts μ))

theorem permOfPartition_def {n : ℕ} (μ : n.Partition) :
    permOfPartition μ =
      (finCongr (sum_sortedParts μ)).permCongr (permOfLengths (sortedParts μ)) := by rfl

/-- Helper expressing `permOfPartition μ` whenever `sortedParts μ = l`. -/
theorem permOfPartition_eq_of_sortedParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hl : sortedParts μ = l) :
    permOfPartition μ =
      (finCongr (hl ▸ sum_sortedParts μ)).permCongr (permOfLengths l) := by
  subst hl
  exact permOfPartition_def μ

/-- Number `m_k(σ)` of cycles of length `k` in the full disjoint-cycle decomposition of
`σ ∈ S_n` (including `1`-cycles when `k = 1`). -/
def cycleCountOfLength {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  σ.fullCycleType.count k

theorem cycleCountOfLength_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    cycleCountOfLength σ k = σ.fullCycleType.count k := by rfl

/-- Centralizer-size denominator `d(μ) = ∏_{k=1}^n m_k(μ)! * k^{m_k(μ)}` of a partition `μ`. -/
def partitionDenom {n : ℕ} (μ : n.Partition) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, (μ.parts.count k).factorial * k ^ (μ.parts.count k)

theorem partitionDenom_def {n : ℕ} (μ : n.Partition) :
    partitionDenom μ =
      ∏ k ∈ Finset.Icc 1 n, (μ.parts.count k).factorial * k ^ (μ.parts.count k) := by rfl

theorem partitionDenom_pos {n : ℕ} (μ : n.Partition) : 0 < partitionDenom μ := by
  rw [partitionDenom_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by omega))

/-- Conjugacy class `C(μ) ⊆ S_n` of permutations whose full cycle type has parts `μ.parts`. -/
noncomputable def conjClassOfPartition {n : ℕ} (μ : n.Partition) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ σ.fullCycleType = μ.parts

theorem conjClassOfPartition_def {n : ℕ} (μ : n.Partition) :
    conjClassOfPartition μ = Finset.univ.filter fun σ ↦ σ.fullCycleType = μ.parts := by rfl

@[simp, grind =]
theorem mem_conjClassOfPartition_iff {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    σ ∈ conjClassOfPartition μ ↔ σ.fullCycleType = μ.parts := by
  simp [conjClassOfPartition_def]

/-- Fixed-point count `b(μ, t) = |X^{μ t}|` of `GL_n(F)` under
`monomialElem (permOfPartition μ) t`. -/
noncomputable def fixedMatrixCount (F : Type u) [Field F] {n : ℕ}
    (μ : n.Partition) (t : Fin n → Fˣ) : ℕ :=
  Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem (permOfPartition μ) t)))

theorem fixedMatrixCount_def (F : Type u) [Field F] {n : ℕ}
    (μ : n.Partition) (t : Fin n → Fˣ) :
    fixedMatrixCount F μ t =
      Nat.card (MulAction.fixedBy (GL (Fin n) F)
        (MulOpposite.op (monomialElem (permOfPartition μ) t))) := by rfl

/-- Partition contribution `B(μ) := (∑_{t ∈ T_n} b(μ, t)) / d(μ)` in `ℚ`. -/
noncomputable def partitionContribution (F : Type u) [Field F] {n : ℕ}
    (μ : n.Partition) : ℚ :=
  (∑ᶠ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) / (partitionDenom μ : ℚ)

theorem partitionContribution_def (F : Type u) [Field F] {n : ℕ}
    (μ : n.Partition) :
    partitionContribution F μ =
      (∑ᶠ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) / (partitionDenom μ : ℚ) := by rfl

theorem partitionContribution_eq_sum (F : Type u) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (μ : n.Partition) :
    partitionContribution F μ =
      (∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) / (partitionDenom μ : ℚ) := by
  rw [partitionContribution_def, finsum_eq_sum_of_fintype]

/-- Divisibility indicator `P_m(k)`, equal to `1` if `m ∣ k` and `0` otherwise. -/
def factorIndicator (m k : ℕ) : ℚ :=
  if m ∣ k then 1 else 0

theorem factorIndicator_def (m k : ℕ) :
    factorIndicator m k = if m ∣ k then 1 else 0 := by rfl

@[simp, grind =]
theorem factorIndicator_of_dvd {m k : ℕ} (h : m ∣ k) :
    factorIndicator m k = 1 := by
  rw [factorIndicator_def]
  exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

@[simp, grind =]
theorem factorIndicator_of_not_dvd {m k : ℕ} (h : ¬ m ∣ k) :
    factorIndicator m k = 0 := by
  rw [factorIndicator_def]
  exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-! ### 4. Concrete partitions for `n = 2`, `3`, and `4` and dimension-`4` summary terms -/

/-- Partition `{1, 1}` of `2`. -/
def part11 : (2 : ℕ).Partition where
  parts := {1, 1}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{2}` of `2`. -/
def part2 : (2 : ℕ).Partition where
  parts := {2}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{1, 1, 1}` of `3`. -/
def part111 : (3 : ℕ).Partition where
  parts := {1, 1, 1}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{1, 2}` of `3`. -/
def part12 : (3 : ℕ).Partition where
  parts := {1, 2}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{3}` of `3`. -/
def part3 : (3 : ℕ).Partition where
  parts := {3}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{1, 1, 1, 1}` of `4`. -/
def part1111 : (4 : ℕ).Partition where
  parts := {1, 1, 1, 1}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{1, 1, 2}` of `4`. -/
def part112 : (4 : ℕ).Partition where
  parts := {1, 1, 2}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{1, 3}` of `4`. -/
def part13 : (4 : ℕ).Partition where
  parts := {1, 3}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{2, 2}` of `4`. -/
def part22 : (4 : ℕ).Partition where
  parts := {2, 2}
  parts_pos := by decide
  parts_sum := rfl

/-- Partition `{4}` of `4`. -/
def part4 : (4 : ℕ).Partition where
  parts := {4}
  parts_pos := by decide
  parts_sum := rfl

@[simp] theorem part11_parts : part11.parts = {1, 1} := by rfl
@[simp] theorem part2_parts : part2.parts = {2} := by rfl
@[simp] theorem part111_parts : part111.parts = {1, 1, 1} := by rfl
@[simp] theorem part12_parts : part12.parts = {1, 2} := by rfl
@[simp] theorem part3_parts : part3.parts = {3} := by rfl
@[simp] theorem part1111_parts : part1111.parts = {1, 1, 1, 1} := by rfl
@[simp] theorem part112_parts : part112.parts = {1, 1, 2} := by rfl
@[simp] theorem part13_parts : part13.parts = {1, 3} := by rfl
@[simp] theorem part22_parts : part22.parts = {2, 2} := by rfl
@[simp] theorem part4_parts : part4.parts = {4} := by rfl

private lemma sortedParts_eq_of_parts {n : ℕ} (μ : n.Partition) (l : List ℕ)
    (hl : l.Pairwise (· ≤ ·)) (hperm : Multiset.ofList l = μ.parts) :
    sortedParts μ = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (pairwise_le_sortedParts μ) hl
    (Multiset.coe_eq_coe.mp ((ofList_sortedParts μ).trans hperm.symm))

@[simp]
theorem sortedParts_part11 : sortedParts part11 = [1, 1] :=
  sortedParts_eq_of_parts part11 [1, 1] (by decide) rfl

@[simp]
theorem sortedParts_part2 : sortedParts part2 = [2] :=
  sortedParts_eq_of_parts part2 [2] (by decide) rfl

@[simp]
theorem sortedParts_part111 : sortedParts part111 = [1, 1, 1] :=
  sortedParts_eq_of_parts part111 [1, 1, 1] (by decide) rfl

@[simp]
theorem sortedParts_part12 : sortedParts part12 = [1, 2] :=
  sortedParts_eq_of_parts part12 [1, 2] (by decide) rfl

@[simp]
theorem sortedParts_part3 : sortedParts part3 = [3] :=
  sortedParts_eq_of_parts part3 [3] (by decide) rfl

@[simp]
theorem sortedParts_part1111 : sortedParts part1111 = [1, 1, 1, 1] :=
  sortedParts_eq_of_parts part1111 [1, 1, 1, 1] (by decide) rfl

@[simp]
theorem sortedParts_part112 : sortedParts part112 = [1, 1, 2] :=
  sortedParts_eq_of_parts part112 [1, 1, 2] (by decide) rfl

@[simp]
theorem sortedParts_part13 : sortedParts part13 = [1, 3] :=
  sortedParts_eq_of_parts part13 [1, 3] (by decide) rfl

@[simp]
theorem sortedParts_part22 : sortedParts part22 = [2, 2] :=
  sortedParts_eq_of_parts part22 [2, 2] (by decide) rfl

@[simp]
theorem sortedParts_part4 : sortedParts part4 = [4] :=
  sortedParts_eq_of_parts part4 [4] (by decide) rfl

@[simp] theorem partitionDenom_part11 : partitionDenom part11 = 2 := by decide
@[simp] theorem partitionDenom_part2 : partitionDenom part2 = 2 := by decide
@[simp] theorem partitionDenom_part111 : partitionDenom part111 = 6 := by decide
@[simp] theorem partitionDenom_part12 : partitionDenom part12 = 2 := by decide
@[simp] theorem partitionDenom_part3 : partitionDenom part3 = 3 := by decide
@[simp] theorem partitionDenom_part1111 : partitionDenom part1111 = 24 := by decide
@[simp] theorem partitionDenom_part112 : partitionDenom part112 = 4 := by decide
@[simp] theorem partitionDenom_part13 : partitionDenom part13 = 3 := by decide
@[simp] theorem partitionDenom_part22 : partitionDenom part22 = 8 := by decide
@[simp] theorem partitionDenom_part4 : partitionDenom part4 = 4 := by decide

@[simp]
theorem permOfPartition_part11 : permOfPartition part11 = 1 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part11]
  decide

@[simp]
theorem permOfPartition_part2 : permOfPartition part2 = Equiv.swap 0 1 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part2]
  decide

@[simp]
theorem permOfPartition_part111 : permOfPartition part111 = 1 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part111]
  decide

@[simp]
theorem permOfPartition_part12 : permOfPartition part12 = Equiv.swap 1 2 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part12]
  decide

@[simp]
theorem permOfPartition_part3 : permOfPartition part3 = finRotate 3 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part3]
  decide

@[simp]
theorem permOfPartition_part1111 : permOfPartition part1111 = 1 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part1111]
  decide

@[simp]
theorem permOfPartition_part112 : permOfPartition part112 = Equiv.swap 2 3 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part112]
  decide

@[simp]
theorem permOfPartition_part13_apply :
    (permOfPartition part13 0 = 0) ∧
      (permOfPartition part13 1 = 2) ∧
      (permOfPartition part13 2 = 3) ∧
      (permOfPartition part13 3 = 1) ∧
      ((permOfPartition part13)⁻¹ 0 = 0) ∧
      ((permOfPartition part13)⁻¹ 1 = 3) ∧
      ((permOfPartition part13)⁻¹ 2 = 1) ∧
      ((permOfPartition part13)⁻¹ 3 = 2) := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part13]
  decide

@[simp]
theorem permOfPartition_part22 :
    permOfPartition part22 = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part22]
  decide

@[simp]
theorem permOfPartition_part4 : permOfPartition part4 = finRotate 4 := by
  rw [permOfPartition_eq_of_sortedParts sortedParts_part4]
  decide

/-- Normalized Burnside contribution `b_0 = B({1, 1, 1, 1}) / (q - 1)^4` in dimension `4`. -/
def dimFourTermB0 (q : ℕ) : ℚ :=
  ((q : ℚ) ^ 6 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) +
      factorIndicator 3 (q - 1) * (12 * (q : ℚ) * (q + 1) + 6 * (q : ℚ) ^ 2 * (q + 1) ^ 2) +
      48 * (factorIndicator 7 (q - 1) + factorIndicator 15 (q - 1)) +
      24 * factorIndicator 5 (q - 1)) / 24

theorem dimFourTermB0_def (q : ℕ) :
    dimFourTermB0 q =
      ((q : ℚ) ^ 6 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) +
        factorIndicator 3 (q - 1) * (12 * (q : ℚ) * (q + 1) + 6 * (q : ℚ) ^ 2 * (q + 1) ^ 2) +
        48 * (factorIndicator 7 (q - 1) + factorIndicator 15 (q - 1)) +
        24 * factorIndicator 5 (q - 1)) / 24 := by rfl

/-- Normalized Burnside contribution `b_1 = B({1, 1, 2}) / (q - 1)^4` in characteristic `2`. -/
def dimFourTermB1 (q : ℕ) : ℚ :=
  (q : ℚ) * ((q : ℚ) ^ 6 + (q : ℚ) ^ 5 + 2 * factorIndicator 3 (q - 1)) / 4

theorem dimFourTermB1_def (q : ℕ) :
    dimFourTermB1 q =
      (q : ℚ) * ((q : ℚ) ^ 6 + (q : ℚ) ^ 5 + 2 * factorIndicator 3 (q - 1)) / 4 := by rfl

/-- Normalized Burnside contribution `b_1' = B({1, 1, 2}) / (q - 1)^4` outside
characteristic `2`. -/
def dimFourTermB1' (q : ℕ) : ℚ :=
  ((q : ℚ) - 1) *
    (((q : ℚ) ^ 4 + (q : ℚ) ^ 3) * ((q : ℚ) ^ 2 + q + 1) + 2 * factorIndicator 3 (q - 1)) / 4

theorem dimFourTermB1'_def (q : ℕ) :
    dimFourTermB1' q =
      ((q : ℚ) - 1) *
        (((q : ℚ) ^ 4 + (q : ℚ) ^ 3) * ((q : ℚ) ^ 2 + q + 1) +
          2 * factorIndicator 3 (q - 1)) / 4 := by rfl

/-- Normalized Burnside contribution `b_2 = B({1, 3}) / (q - 1)^4` in characteristic `3`. -/
def dimFourTermB2 (q : ℕ) : ℚ :=
  (q : ℚ) ^ 4 / 3

theorem dimFourTermB2_def (q : ℕ) :
    dimFourTermB2 q = (q : ℚ) ^ 4 / 3 := by rfl

/-- Normalized Burnside contribution `b_2' = B({1, 3}) / (q - 1)^4` outside characteristic `3`,
equal to `(P_3 q (q + 1) (q - 1)^2 + (1 - P_3) q (q - 1) (q + 1)^2) / 3`. -/
def dimFourTermB2' (q : ℕ) : ℚ :=
  (factorIndicator 3 (q - 1) * (q : ℚ) * (q + 1) * ((q : ℚ) - 1) ^ 2 +
      (1 - factorIndicator 3 (q - 1)) * (q : ℚ) * ((q : ℚ) - 1) * (q + 1) ^ 2) / 3

theorem dimFourTermB2'_def (q : ℕ) :
    dimFourTermB2' q =
      (factorIndicator 3 (q - 1) * (q : ℚ) * (q + 1) * ((q : ℚ) - 1) ^ 2 +
        (1 - factorIndicator 3 (q - 1)) * (q : ℚ) * ((q : ℚ) - 1) * (q + 1) ^ 2) / 3 := by rfl

/-- Normalized Burnside contribution `b_3 = B({2, 2}) / (q - 1)^4` in characteristic `2`. -/
def dimFourTermB3 (q : ℕ) : ℚ :=
  ((q : ℚ) ^ 5 * (q + 1) + 2 * factorIndicator 3 (q - 1) * (q : ℚ) ^ 2) / 8

theorem dimFourTermB3_def (q : ℕ) :
    dimFourTermB3 q =
      ((q : ℚ) ^ 5 * (q + 1) + 2 * factorIndicator 3 (q - 1) * (q : ℚ) ^ 2) / 8 := by rfl

/-- Normalized Burnside contribution `b_3' = B({2, 2}) / (q - 1)^4` outside characteristic `2`. -/
def dimFourTermB3' (q : ℕ) : ℚ :=
  ((q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - 1) ^ 2 +
      2 * factorIndicator 3 (q - 1) * ((q : ℚ) - 1) ^ 2) / 8

theorem dimFourTermB3'_def (q : ℕ) :
    dimFourTermB3' q =
      ((q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - 1) ^ 2 +
        2 * factorIndicator 3 (q - 1) * ((q : ℚ) - 1) ^ 2) / 8 := by rfl

/-- Normalized Burnside contribution `b_4 = B({4}) / (q - 1)^4` in characteristic `2`. -/
def dimFourTermB4 (q : ℕ) : ℚ :=
  (q : ℚ) ^ 3 / 4

theorem dimFourTermB4_def (q : ℕ) :
    dimFourTermB4 q = (q : ℚ) ^ 3 / 4 := by rfl

/-- Normalized Burnside contribution `b_4' = B({4}) / (q - 1)^4` outside characteristic `2`. -/
def dimFourTermB4' (q : ℕ) : ℚ :=
  (factorIndicator 4 (q - 1) * ((q : ℚ) - 1) ^ 3 +
      (1 - factorIndicator 4 (q - 1)) * ((q : ℚ) - 1) ^ 2 * (q + 1)) / 4

theorem dimFourTermB4'_def (q : ℕ) :
    dimFourTermB4' q =
      (factorIndicator 4 (q - 1) * ((q : ℚ) - 1) ^ 3 +
        (1 - factorIndicator 4 (q - 1)) * ((q : ℚ) - 1) ^ 2 * (q + 1)) / 4 := by rfl

end Papers.arxiv_2310_12368
