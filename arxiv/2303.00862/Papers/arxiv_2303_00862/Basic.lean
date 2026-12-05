module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Evolution Algebras: Foundations and Standard Decompositions

Formalization of Section 1 ("Definitions and preliminary results") of Calderón Martín, Fernández
Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862`).

## Main declarations

- **Column-convention structure matrices and canonical models**: `colStructureMatrix`,
  `colOfMatrix`, `colStdBasis`, `equivColOfMatrix`, `zeroAlgMatrix`, `matZeroAlg`, `eAlgMatrix`,
  `matEAlg`, `iAlgMatrix`, `matIAlg`
- **Natural vectors, natural sets, and extending evolution subspaces**: `IsNaturalVector`,
  `IsNaturalSet`, `IsExtendingNaturalBasis`, `IsExtendingEvolutionSubspace`,
  `IsNaturalVector.mul_self_ne_zero`, `colStructureMatrix_col_ne_zero`
- **Change of natural basis**: `hadamardSq`, `toMatrix_mul_colStructureMatrix`,
  `colStructureMatrix_changeBasis`
- **Standard extending evolution subspace decomposition**: `IsStandardDecompConditions`,
  `IsStandardDecomp`, `exists_isStandardDecomp_general`, `exists_isStandardDecomp`,
  `isStandardDecomp_unique`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 1, lines 161–260):
  - Lines 165–172: `colStructureMatrix`, `colOfMatrix`, `colStdBasis`, `equivColOfMatrix`.
  - Lines 179–198: `IsNaturalVector`, `IsNaturalSet`, `IsExtendingNaturalBasis`,
    `IsExtendingEvolutionSubspace`, `IsNaturalVector.mul_self_ne_zero`,
    `colStructureMatrix_col_ne_zero`.
  - `\label{conb}` (lines 202–208): `hadamardSq`, `colStructureMatrix_changeBasis`.
  - `\label{nym}` (lines 237–260): `IsStandardDecompConditions`, `IsStandardDecomp`,
    `exists_isStandardDecomp_general`, `exists_isStandardDecomp`, `isStandardDecomp_unique`.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Column-convention structure matrices and canonical models -/

section ColumnModel

variable {ι R A : Type*}

/-- Column-convention structure matrix `M` of a basis `b`, where the `i`-th column stores the
coordinates of `b i * b i` so that `b i * b i = ∑ k, M k i • b k`. -/
noncomputable def colStructureMatrix [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (b : Module.Basis ι R A) : Matrix ι ι R :=
  (EvolutionAlgebra.structureMatrix b).transpose

theorem colStructureMatrix_def [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (b : Module.Basis ι R A) :
    colStructureMatrix b = (EvolutionAlgebra.structureMatrix b).transpose := (rfl)

@[simp, grind =] theorem colStructureMatrix_apply [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (b : Module.Basis ι R A) (k i : ι) :
    colStructureMatrix b k i = b.repr (b i * b i) k := (rfl)

/-- Expansion of `b i * b i` along the `i`-th column of `colStructureMatrix b`. -/
theorem mul_self_eq_sum_colStructureMatrix [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (b : Module.Basis ι R A) (i : ι) :
    b i * b i = ∑ k : ι, colStructureMatrix b k i • b k := by
  simp [colStructureMatrix_apply]

/-- The evolution algebra attached to a column-convention structure matrix `M`, defined as
`EvolutionAlgebra.OfMatrix Mᵀ`. -/
@[expose] def colOfMatrix (M : Matrix ι ι R) : Type _ := EvolutionAlgebra.OfMatrix M.transpose

theorem colOfMatrix_def (M : Matrix ι ι R) :
    colOfMatrix M = EvolutionAlgebra.OfMatrix M.transpose := rfl

instance instAddCommMonoidColOfMatrix [AddCommMonoid R] (M : Matrix ι ι R) :
    AddCommMonoid (colOfMatrix M) :=
  inferInstanceAs (AddCommMonoid (EvolutionAlgebra.OfMatrix M.transpose))

instance instAddCommGroupColOfMatrix [AddCommGroup R] (M : Matrix ι ι R) :
    AddCommGroup (colOfMatrix M) :=
  inferInstanceAs (AddCommGroup (EvolutionAlgebra.OfMatrix M.transpose))

instance instModuleColOfMatrix [Semiring R] (M : Matrix ι ι R) :
    Module R (colOfMatrix M) :=
  inferInstanceAs (Module R (EvolutionAlgebra.OfMatrix M.transpose))

instance instMulColOfMatrix [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) :
    Mul (colOfMatrix M) :=
  inferInstanceAs (Mul (EvolutionAlgebra.OfMatrix M.transpose))

instance instNonUnitalNonAssocCommRingColOfMatrix [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    NonUnitalNonAssocCommRing (colOfMatrix M) :=
  inferInstanceAs (NonUnitalNonAssocCommRing (EvolutionAlgebra.OfMatrix M.transpose))

instance instIsScalarTowerColOfMatrix [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    IsScalarTower R (colOfMatrix M) (colOfMatrix M) :=
  inferInstanceAs (IsScalarTower R (EvolutionAlgebra.OfMatrix M.transpose)
    (EvolutionAlgebra.OfMatrix M.transpose))

instance instSMulCommClassColOfMatrix [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    SMulCommClass R (colOfMatrix M) (colOfMatrix M) :=
  inferInstanceAs (SMulCommClass R (EvolutionAlgebra.OfMatrix M.transpose)
    (EvolutionAlgebra.OfMatrix M.transpose))

/-- Canonical `R`-algebra isomorphism identifying `colOfMatrix M` with
`EvolutionAlgebra.OfMatrix Mᵀ`. -/
def colOfMatrixEquiv [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    colOfMatrix M ≃ₙₐ[R] EvolutionAlgebra.OfMatrix M.transpose :=
  NonUnitalAlgEquiv.refl R (EvolutionAlgebra.OfMatrix M.transpose)

@[simp, grind =] theorem colOfMatrix_mul_apply [Fintype ι] [CommSemiring R] (M : Matrix ι ι R)
    (x y : colOfMatrix M) (k : ι) :
    (x * y) k = ∑ i : ι, M k i * (x i * y i) := rfl

/-- The standard natural basis of `colOfMatrix M`. -/
noncomputable def colStdBasis [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    Module.Basis ι R (colOfMatrix M) :=
  EvolutionAlgebra.stdBasis M.transpose

@[simp, grind =] theorem colStdBasis_apply [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (i k : ι) : colStdBasis M i k = if k = i then 1 else 0 :=
  EvolutionAlgebra.stdBasis_apply M.transpose i k

/-- The standard basis of `colOfMatrix M` is a natural basis. -/
theorem isNaturalBasis_colStdBasis [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    EvolutionAlgebra.IsNaturalBasis (colStdBasis M) :=
  EvolutionAlgebra.isNaturalBasis_stdBasis M.transpose

/-- In `colOfMatrix M`, the square of the `i`-th standard basis vector equals the `i`-th column of
`M`. -/
@[grind =] theorem colStdBasis_mul_self_apply [Fintype ι] [CommRing R] (M : Matrix ι ι R)
    (i k : ι) : (colStdBasis M i * colStdBasis M i) k = M k i :=
  EvolutionAlgebra.stdBasis_mul_self M.transpose i k

/-- The column-convention structure matrix of `colStdBasis M` is `M`. -/
@[simp, grind =] theorem colStructureMatrix_stdBasis [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    colStructureMatrix (colStdBasis M) = M := by
  ext k i
  exact colStdBasis_mul_self_apply M i k

/-- Every `colOfMatrix M` is an evolution algebra. -/
theorem isEvolutionAlgebra_colOfMatrix [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    EvolutionAlgebra.IsEvolutionAlgebra R (colOfMatrix M) :=
  EvolutionAlgebra.isEvolutionAlgebra_ofMatrix M.transpose

/-- The `R`-rank of `colOfMatrix M` over a strong-rank-condition ring is `Fintype.card ι`. -/
theorem finrank_colOfMatrix [Fintype ι] [CommRing R] [StrongRankCondition R] (M : Matrix ι ι R) :
    Module.finrank R (colOfMatrix M) = Fintype.card ι :=
  EvolutionAlgebra.finrank_ofMatrix M.transpose

/-- Any finite-dimensional evolution algebra with natural basis `b` is isomorphic to
`colOfMatrix (colStructureMatrix b)`. -/
noncomputable def equivColOfMatrix [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    A ≃ₙₐ[R] colOfMatrix (colStructureMatrix b) :=
  EvolutionAlgebra.equivOfMatrix b hb

@[simp, grind =] theorem equivColOfMatrix_apply [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : EvolutionAlgebra.IsNaturalBasis b) (x : A) (k : ι) :
    equivColOfMatrix b hb x k = b.repr x k := (rfl)

@[simp, grind =] theorem equivColOfMatrix_basis [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : EvolutionAlgebra.IsNaturalBasis b) (i : ι) :
    equivColOfMatrix b hb (b i) = colStdBasis (colStructureMatrix b) i :=
  EvolutionAlgebra.equivOfMatrix_basis b hb i

/-- Characterization of non-degeneracy of `colOfMatrix M` by absence of zero columns. -/
theorem isNonDegenerate_colOfMatrix_iff [Fintype ι] {F : Type*} [Field F] (M : Matrix ι ι F) :
    NonAssocAlgebra.IsNonDegenerate F (colOfMatrix M) ↔ ∀ j : ι, ∃ i : ι, M i j ≠ 0 := by
  rw [EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero
    (colStdBasis M) (isNaturalBasis_colStdBasis M)]
  refine ⟨fun h j ↦ ?_, fun h j h0 ↦ ?_⟩
  · by_contra hall
    push Not at hall
    exact h j (funext fun i ↦ by rw [colStdBasis_mul_self_apply]; exact hall i)
  · obtain ⟨i, hi⟩ := h j
    have hi0 := congrFun h0 i
    rw [colStdBasis_mul_self_apply] at hi0
    exact hi hi0

end ColumnModel

section CanonicalAlgebras

variable {R : Type*}

/-- The `n × n` zero structure matrix of the zero-product algebra `O_n`. -/
def zeroAlgMatrix (R : Type*) [Zero R] (n : ℕ) : Matrix (Fin n) (Fin n) R := 0

theorem zeroAlgMatrix_def (R : Type*) [Zero R] (n : ℕ) :
    zeroAlgMatrix R n = (0 : Matrix (Fin n) (Fin n) R) := (rfl)

@[simp, grind =] theorem zeroAlgMatrix_apply [Zero R] (n : ℕ) (i j : Fin n) :
    zeroAlgMatrix R n i j = 0 := (rfl)

/-- The `n`-dimensional zero-product evolution algebra `O_n`. -/
abbrev matZeroAlg (R : Type*) [Zero R] (n : ℕ) : Type _ := colOfMatrix (zeroAlgMatrix R n)

/-- Multiplication in `matZeroAlg R n` is identically zero. -/
@[simp] theorem mul_eq_zero_matZeroAlg [CommRing R] (n : ℕ) (x y : matZeroAlg R n) :
    x * y = 0 := funext fun k ↦ by
  change ∑ i : Fin n, zeroAlgMatrix R n k i * (x i * y i) = 0
  simp

/-- For `0 < n`, `matZeroAlg F n` is degenerate. -/
theorem not_isNonDegenerate_matZeroAlg {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) :
    ¬ NonAssocAlgebra.IsNonDegenerate F (matZeroAlg F n) := by
  rw [isNonDegenerate_colOfMatrix_iff]
  push Not
  exact ⟨⟨0, hn⟩, fun i ↦ zeroAlgMatrix_apply n i ⟨0, hn⟩⟩

/-- Structure matrix of the canonical algebra `E_n` with `e_j² = e₀` for all `j`. -/
def eAlgMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0

theorem eAlgMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    eAlgMatrix R n = Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0 := (rfl)

@[simp, grind =] theorem eAlgMatrix_apply [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    eAlgMatrix R n i j = if i.val = 0 then 1 else 0 := (rfl)

/-- The canonical `n`-dimensional evolution algebra `E_n` with `e_j² = e₀`. -/
abbrev matEAlg (R : Type*) [Zero R] [One R] (n : ℕ) : Type _ := colOfMatrix (eAlgMatrix R n)

/-- In `matEAlg R n` (`0 < n`), every standard basis vector squares to the `0`-th basis
vector. -/
theorem colStdBasis_mul_self_matEAlg [CommRing R] {n : ℕ} (hn : 0 < n) (j : Fin n) :
    colStdBasis (eAlgMatrix R n) j * colStdBasis (eAlgMatrix R n) j =
      colStdBasis (eAlgMatrix R n) ⟨0, hn⟩ := by
  funext k
  rw [colStdBasis_mul_self_apply, eAlgMatrix_apply, colStdBasis_apply]
  by_cases hk : k.val = 0
  · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
    simp [hk0]
  · have hk0 : k ≠ ⟨0, hn⟩ := fun h ↦ hk (congrArg Fin.val h)
    simp [hk, hk0]

/-- For `0 < n`, `matEAlg F n` is non-degenerate. -/
theorem isNonDegenerate_matEAlg {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) :
    NonAssocAlgebra.IsNonDegenerate F (matEAlg F n) := by
  rw [isNonDegenerate_colOfMatrix_iff]
  intro j
  exact ⟨⟨0, hn⟩, by simp⟩

/-- Structure matrix of the canonical algebra `I_n` parameterized by `iRoot` (with `iRoot² = -1`)
satisfying `e_j² = e₀ + iRoot • e₁` for `n ≥ 2`. -/
def iAlgMatrix (R : Type*) [Zero R] [One R] (n : ℕ) (iRoot : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i _ ↦ if i.val = 0 then 1 else if i.val = 1 then iRoot else 0

theorem iAlgMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) (iRoot : R) :
    iAlgMatrix R n iRoot =
      Matrix.of fun i _ ↦ if i.val = 0 then 1 else if i.val = 1 then iRoot else 0 := (rfl)

@[simp, grind =] theorem iAlgMatrix_apply [Zero R] [One R] (n : ℕ) (iRoot : R) (i j : Fin n) :
    iAlgMatrix R n iRoot i j = if i.val = 0 then 1 else if i.val = 1 then iRoot else 0 := (rfl)

/-- The canonical `n`-dimensional evolution algebra `I_n` parameterized by `iRoot : R`. -/
abbrev matIAlg (R : Type*) [Zero R] [One R] (n : ℕ) (iRoot : R) : Type _ :=
  colOfMatrix (iAlgMatrix R n iRoot)

/-- In `matIAlg R n iRoot` (`2 ≤ n`), every standard basis vector squares to
`e₀ + iRoot • e₁`. -/
theorem colStdBasis_mul_self_matIAlg [CommRing R] {n : ℕ} (hn : 2 ≤ n) (iRoot : R) (j : Fin n) :
    colStdBasis (iAlgMatrix R n iRoot) j * colStdBasis (iAlgMatrix R n iRoot) j =
      colStdBasis (iAlgMatrix R n iRoot) ⟨0, by omega⟩ +
        iRoot • colStdBasis (iAlgMatrix R n iRoot) ⟨1, by omega⟩ := by
  funext k
  change (colStdBasis (iAlgMatrix R n iRoot) j * colStdBasis (iAlgMatrix R n iRoot) j) k =
    (colStdBasis (iAlgMatrix R n iRoot) ⟨0, by omega⟩) k +
      iRoot * (colStdBasis (iAlgMatrix R n iRoot) ⟨1, by omega⟩) k
  rw [colStdBasis_mul_self_apply, iAlgMatrix_apply, colStdBasis_apply, colStdBasis_apply]
  by_cases hk0 : k.val = 0
  · have h0 : k = ⟨0, by omega⟩ := Fin.ext hk0
    simp [h0]
  · by_cases hk1 : k.val = 1
    · have h1 : k = ⟨1, by omega⟩ := Fin.ext hk1
      simp [h1]
    · have h0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      have h1 : k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (congrArg Fin.val h)
      simp [hk0, hk1, h0, h1]

/-- For `0 < n`, `matIAlg F n iRoot` is non-degenerate. -/
theorem isNonDegenerate_matIAlg {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (iRoot : F) :
    NonAssocAlgebra.IsNonDegenerate F (matIAlg F n iRoot) := by
  rw [isNonDegenerate_colOfMatrix_iff]
  intro j
  exact ⟨⟨0, hn⟩, by simp⟩

end CanonicalAlgebras

/-! ### 2. Natural vectors, natural sets, extending subspaces, and change of basis -/

section NaturalSubspaces

variable {F A : Type*}

/-- A vector `v : A` is a natural vector if it belongs to some natural basis of `A`. -/
def IsNaturalVector (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (v : A) : Prop :=
  ∃ (s : Set A) (b : Module.Basis s F A),
    EvolutionAlgebra.IsNaturalBasis b ∧ ∃ i : s, b i = v

theorem isNaturalVector_def [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A] (v : A) :
    IsNaturalVector F A v =
      (∃ (s : Set A) (b : Module.Basis s F A),
        EvolutionAlgebra.IsNaturalBasis b ∧ ∃ i : s, b i = v) := (rfl)

@[simp, grind =] theorem isNaturalVector_iff [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (v : A) :
    IsNaturalVector F A v ↔
      ∃ (s : Set A) (b : Module.Basis s F A),
        EvolutionAlgebra.IsNaturalBasis b ∧ ∃ i : s, b i = v := (Iff.rfl)

/-- Any basis element of an arbitrarily indexed natural basis is a natural vector. -/
theorem IsNaturalVector.of_basis {ι : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [Module F A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) (i : ι) :
    IsNaturalVector F A (b i) := by
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  refine ⟨Set.range b, b.reindex e, fun x y hxy ↦ ?_, ⟨e i, by simp [e]⟩⟩
  simp only [Module.Basis.reindex_apply]
  exact hb _ _ fun h ↦ hxy (e.symm.injective h)

/-- Every natural vector over a nontrivial semiring is nonzero. -/
theorem IsNaturalVector.ne_zero [CommSemiring F] [Nontrivial F] [NonUnitalNonAssocSemiring A]
    [Module F A] {v : A} (hv : IsNaturalVector F A v) : v ≠ 0 := by
  rw [isNaturalVector_iff] at hv
  rcases hv with ⟨_, b, _, i, rfl⟩
  exact b.ne_zero i

/-- Multiplying any element `y` by a natural vector `u` produces a scalar multiple of `u * u`. -/
theorem IsNaturalVector.mul_mem_span_mul_self [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {u : A} (hu : IsNaturalVector F A u) (y : A) :
    u * y ∈ Submodule.span F {u * u} := by
  rw [isNaturalVector_iff] at hu
  rcases hu with ⟨_, b, hb, i, rfl⟩
  rw [hb.comm (b i) y, EvolutionAlgebra.IsNaturalBasis.mul_basis_eq_smul_mul_self hb y i]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Natural vectors transport along non-unital algebra equivalences. -/
theorem IsNaturalVector.map {B : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module F A] [Module F B]
    {v : A} (hv : IsNaturalVector F A v) (φ : A ≃ₙₐ[F] B) :
    IsNaturalVector F B (φ v) := by
  rw [isNaturalVector_iff] at hv
  rcases hv with ⟨_, b, hb, i, rfl⟩
  exact IsNaturalVector.of_basis (b.map (NonAssocAlgebra.toLinearEquiv φ)) (hb.map φ) i

/-- In a non-degenerate evolution algebra, every natural vector has nonzero square. -/
theorem IsNaturalVector.mul_self_ne_zero [CommRing F] [NoZeroDivisors F] [Nontrivial F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {v : A} (hv : IsNaturalVector F A v) :
    v * v ≠ 0 := by
  rw [isNaturalVector_iff] at hv
  rcases hv with ⟨_, b, hb, i, rfl⟩
  exact (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd i

/-- In a non-degenerate evolution algebra, no column of `colStructureMatrix b` vanishes. -/
theorem colStructureMatrix_col_ne_zero {ι : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (b : Module.Basis ι F A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (j : ι) :
    ∃ k : ι, colStructureMatrix b k j ≠ 0 := by
  have hsq : b j * b j ≠ 0 :=
    (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd j
  by_contra h
  push Not at h
  exact hsq (b.repr.injective (Finsupp.ext fun k ↦ by simpa using h k))

/-- A set `S : Set A` is a natural set if it is linearly independent and contained in some
natural basis of `A`. -/
def IsNaturalSet (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (S : Set A) : Prop :=
  LinearIndependent F (Subtype.val : S → A) ∧
    ∃ (s : Set A) (b : Module.Basis s F A),
      EvolutionAlgebra.IsNaturalBasis b ∧ S ⊆ Set.range b

theorem isNaturalSet_def [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A] (S : Set A) :
    IsNaturalSet F A S =
      (LinearIndependent F (Subtype.val : S → A) ∧
        ∃ (s : Set A) (b : Module.Basis s F A),
          EvolutionAlgebra.IsNaturalBasis b ∧ S ⊆ Set.range b) := (rfl)

@[simp, grind =] theorem isNaturalSet_iff [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (S : Set A) :
    IsNaturalSet F A S ↔
      LinearIndependent F (Subtype.val : S → A) ∧
        ∃ (s : Set A) (b : Module.Basis s F A),
          EvolutionAlgebra.IsNaturalBasis b ∧ S ⊆ Set.range b := (Iff.rfl)

/-- Every element of a natural set is a natural vector. -/
theorem IsNaturalSet.isNaturalVector_of_mem [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [Module F A] {S : Set A} (hS : IsNaturalSet F A S) {v : A}
    (hv : v ∈ S) : IsNaturalVector F A v := by
  rw [isNaturalSet_iff] at hS
  rcases hS.2 with ⟨_, b, hb, hsub⟩
  obtain ⟨i, rfl⟩ := hsub hv
  exact IsNaturalVector.of_basis b hb i

/-- Distinct elements of a natural set multiply to `0`. -/
theorem IsNaturalSet.mul_eq_zero_of_ne [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {S : Set A} (hS : IsNaturalSet F A S) {u v : A} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    u * v = 0 := by
  rw [isNaturalSet_iff] at hS
  rcases hS.2 with ⟨_, b, hb, hsub⟩
  obtain ⟨i, rfl⟩ := hsub hu
  obtain ⟨j, rfl⟩ := hsub hv
  exact hb i j (fun hij ↦ hne (congrArg b hij))

/-- Any image of a subset of an arbitrarily indexed natural basis is a natural set. -/
theorem IsNaturalSet.of_basis_image {ι : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [Module F A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) (T : Set ι) :
    IsNaturalSet F A (b '' T) := by
  classical
  rw [isNaturalSet_iff]
  have hex : ∀ x : b '' T, ∃ i : ι, b i = x.1 := fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun x y hxy ↦ Subtype.ext <| by
    rw [← hidx x, ← hidx y, hxy]
  have hli : LinearIndependent F (Subtype.val : (b '' T) → A) := by
    have hcomp : (Subtype.val : (b '' T) → A) = b ∘ idx := funext fun x ↦ (hidx x).symm
    rw [hcomp]
    exact b.linearIndependent.comp idx hinj
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  refine ⟨hli, Set.range b, b.reindex e, fun x y hxy ↦ ?_, ?_⟩
  · simp only [Module.Basis.reindex_apply]
    exact hb _ _ fun h ↦ hxy (e.symm.injective h)
  · rintro _ ⟨i, _, rfl⟩
    exact ⟨e i, by simp [e]⟩

/-- Natural sets transport along non-unital algebra equivalences. -/
theorem IsNaturalSet.map {B : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module F A] [Module F B]
    {S : Set A} (hS : IsNaturalSet F A S) (φ : A ≃ₙₐ[F] B) :
    IsNaturalSet F B (φ '' S) := by
  rw [isNaturalSet_iff] at hS
  rcases hS.2 with ⟨_, b, hb, hsub⟩
  let b' := b.map (NonAssocAlgebra.toLinearEquiv φ)
  have hS' : IsNaturalSet F B (b' '' {i | b i ∈ S}) :=
    IsNaturalSet.of_basis_image b' (hb.map φ) {i | b i ∈ S}
  have himg : b' '' {i | b i ∈ S} = φ '' S := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, b', Module.Basis.map_apply,
      NonAssocAlgebra.toLinearEquiv_apply]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨b i, hi, h⟩, fun ⟨x, hx, h⟩ ↦
      let ⟨i, hi⟩ := hsub hx
      ⟨i, hi.symm ▸ hx, hi ▸ h⟩⟩
  rwa [himg] at hS'

/-- A set `S : Set A` is an extending natural basis of `E` if it is a natural set spanning
`E`. -/
def IsExtendingNaturalBasis (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (E : Submodule F A) (S : Set A) : Prop :=
  IsNaturalSet F A S ∧ Submodule.span F S = E

theorem isExtendingNaturalBasis_def [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (E : Submodule F A) (S : Set A) :
    IsExtendingNaturalBasis F A E S = (IsNaturalSet F A S ∧ Submodule.span F S = E) := (rfl)

@[simp, grind =] theorem isExtendingNaturalBasis_iff [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (E : Submodule F A) (S : Set A) :
    IsExtendingNaturalBasis F A E S ↔ IsNaturalSet F A S ∧ Submodule.span F S = E := (Iff.rfl)

/-- An extending natural basis of a nonzero subspace is nonempty. -/
theorem IsExtendingNaturalBasis.nonempty_of_ne_bot [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {E : Submodule F A} {S : Set A} (hS : IsExtendingNaturalBasis F A E S)
    (hE : E ≠ ⊥) : S.Nonempty := by
  rw [isExtendingNaturalBasis_iff] at hS
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hE (by rw [← hS.2, hemp, Submodule.span_empty])

/-- A subspace `E` of `A` is an extending evolution subspace if it is spanned by some natural
set. -/
def IsExtendingEvolutionSubspace (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (E : Submodule F A) : Prop :=
  ∃ S : Set A, IsExtendingNaturalBasis F A E S

theorem isExtendingEvolutionSubspace_def [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (E : Submodule F A) :
    IsExtendingEvolutionSubspace F A E = ∃ S : Set A, IsExtendingNaturalBasis F A E S := (rfl)

@[simp, grind =] theorem isExtendingEvolutionSubspace_iff [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (E : Submodule F A) :
    IsExtendingEvolutionSubspace F A E ↔ ∃ S : Set A, IsExtendingNaturalBasis F A E S := (Iff.rfl)

/-- Any subspace spanned by a subset of a natural basis is an extending evolution subspace. -/
theorem IsExtendingEvolutionSubspace.of_basis_image {ι : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [Module F A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) (T : Set ι) :
    IsExtendingEvolutionSubspace F A (Submodule.span F (b '' T)) := by
  rw [isExtendingEvolutionSubspace_iff]
  refine ⟨b '' T, ?_⟩
  rw [isExtendingNaturalBasis_iff]
  exact ⟨IsNaturalSet.of_basis_image b hb T, rfl⟩

/-- Extending evolution subspaces transport along non-unital algebra equivalences. -/
theorem IsExtendingEvolutionSubspace.map {B : Type*} [CommSemiring F] [Nontrivial F]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module F A] [Module F B]
    {E : Submodule F A} (hE : IsExtendingEvolutionSubspace F A E) (φ : A ≃ₙₐ[F] B) :
    IsExtendingEvolutionSubspace F B (E.map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap) := by
  rw [isExtendingEvolutionSubspace_iff] at hE ⊢
  rcases hE with ⟨S, hS⟩
  rw [isExtendingNaturalBasis_iff] at hS
  rcases hS with ⟨hS, rfl⟩
  refine ⟨φ '' S, ?_⟩
  rw [isExtendingNaturalBasis_iff]
  refine ⟨hS.map φ, ?_⟩
  exact (Submodule.map_span (NonAssocAlgebra.toLinearEquiv φ).toLinearMap S).symm

end NaturalSubspaces

section ChangeOfBasis

private theorem finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset β) (f : β → α →₀ M) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  change Finsupp.applyAddHom a (∑ x ∈ s, f x) = ∑ x ∈ s, Finsupp.applyAddHom a (f x)
  exact map_sum (Finsupp.applyAddHom a) f s

/-- Entrywise square `C^{(2)} = (C_{ij}²)` of a matrix `C`. -/
def hadamardSq {ι R : Type*} [Monoid R] (C : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ (C i j) ^ 2

theorem hadamardSq_def {ι R : Type*} [Monoid R] (C : Matrix ι ι R) :
    hadamardSq C = Matrix.of fun i j ↦ (C i j) ^ 2 := (rfl)

@[simp, grind =] theorem hadamardSq_apply {ι R : Type*} [Monoid R] (C : Matrix ι ι R) (i j : ι) :
    hadamardSq C i j = (C i j) ^ 2 := (rfl)

/-- Ring-general change-of-natural-basis identity: if `b` is a natural basis and `b'` is a basis
with `C = b.toMatrix b'`, then `C * colStructureMatrix b' = colStructureMatrix b * hadamardSq C`. -/
theorem toMatrix_mul_colStructureMatrix {ι R A : Type*} [Fintype ι]
    [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (b b' : Module.Basis ι R A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    b.toMatrix b' * colStructureMatrix b' = colStructureMatrix b * hadamardSq (b.toMatrix b') := by
  let C := b.toMatrix b'
  have hcol : ∀ k j : ι,
      b.repr (b' j * b' j) k = (C * colStructureMatrix b') k j := fun k j ↦ by
    rw [mul_self_eq_sum_colStructureMatrix b' j, map_sum, finsupp_sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, C,
      Module.Basis.toMatrix_apply]
    ring
  have hrhs : ∀ k j : ι,
      b.repr (b' j * b' j) k = (colStructureMatrix b * hadamardSq C) k j := fun k j ↦ by
    classical
    have hj : b' j = ∑ i : ι, C i j • b i := (b.sum_toMatrix_smul_self b' j).symm
    have hsq : b' j * b' j = ∑ i : ι, (C i j) ^ 2 • (b i * b i) := by
      conv_lhs => rw [hj]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      · intro i' _ hi'i
        rw [smul_mul_assoc, mul_smul_comm, hb i i' hi'i.symm, smul_zero, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsq, map_sum, finsupp_sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, colStructureMatrix_apply,
      hadamardSq_apply]
    ring
  ext k j
  exact (hcol k j).symm.trans (hrhs k j)

/-- Change of basis formula: if `b` is a natural basis and `b'` is a basis with `C = b.toMatrix b'`
(in particular when `b'` is also a natural basis), then
`colStructureMatrix b' = C⁻¹ * colStructureMatrix b * hadamardSq C`. -/
theorem colStructureMatrix_changeBasis {ι F A : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] (b b' : Module.Basis ι F A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    colStructureMatrix b' =
      (b.toMatrix b')⁻¹ * colStructureMatrix b * hadamardSq (b.toMatrix b') := by
  have hinv : b'.toMatrix b * b.toMatrix b' = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip b' b
  have hmul : (b.toMatrix b')⁻¹ = b'.toMatrix b := Matrix.inv_eq_left_inv hinv
  have hid := congrArg ((b.toMatrix b')⁻¹ * ·) (toMatrix_mul_colStructureMatrix b b' hb)
  rw [← Matrix.mul_assoc, hmul, hinv, Matrix.one_mul, ← Matrix.mul_assoc, ← hmul] at hid
  exact hid

end ChangeOfBasis

/-! ### 3. Standard extending evolution subspaces decomposition -/

section StandardDecomposition

variable {F A : Type*}

private theorem mulSubmodule_bot_bot [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    NonAssocAlgebra.mulSubmodule F (⊥ : Submodule F A) ⊥ = ⊥ := by
  rw [NonAssocAlgebra.mulSubmodule_def, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, _, _, rfl⟩
  rw [(Submodule.mem_bot F).mp hx, zero_mul]

/-- Structural conditions on a family `E : Fin r → Submodule F A` of subspaces in an evolution
algebra: each `E i` is an extending evolution subspace, `dim(Eᵢ²) = 1`, `Eᵢ Eⱼ = 0`, and
`dim(Eᵢ² + Eⱼ²) = 2` for `i ≠ j`. -/
structure IsStandardDecompConditions (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {r : ℕ} (E : Fin r → Submodule F A) : Prop where
  /-- Each summand `E i` is an extending evolution subspace of `A`. -/
  isExtending : ∀ i : Fin r, IsExtendingEvolutionSubspace F A (E i)
  /-- Each summand square `E i * E i` has dimension `1`. -/
  finrank_sq_eq_one :
    ∀ i : Fin r, Module.finrank F (NonAssocAlgebra.mulSubmodule F (E i) (E i)) = 1
  /-- Distinct summands multiply to `0`. -/
  mul_eq_bot :
    ∀ i j : Fin r, i ≠ j → NonAssocAlgebra.mulSubmodule F (E i) (E j) = ⊥
  /-- For `i ≠ j`, the sum `E i² + E j²` has dimension `2`. -/
  finrank_sq_sup_eq_two :
    ∀ i j : Fin r, i ≠ j →
      Module.finrank F
        ↥(NonAssocAlgebra.mulSubmodule F (E i) (E i) ⊔
          NonAssocAlgebra.mulSubmodule F (E j) (E j)) = 2

@[simp, grind =] theorem isStandardDecompConditions_iff [CommSemiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] {r : ℕ} (E : Fin r → Submodule F A) :
    IsStandardDecompConditions F A E ↔
      (∀ i : Fin r, IsExtendingEvolutionSubspace F A (E i)) ∧
      (∀ i : Fin r, Module.finrank F (NonAssocAlgebra.mulSubmodule F (E i) (E i)) = 1) ∧
      (∀ i j : Fin r, i ≠ j → NonAssocAlgebra.mulSubmodule F (E i) (E j) = ⊥) ∧
      (∀ i j : Fin r, i ≠ j →
        Module.finrank F
          ↥(NonAssocAlgebra.mulSubmodule F (E i) (E i) ⊔
            NonAssocAlgebra.mulSubmodule F (E j) (E j)) = 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A standard extending evolution subspaces decomposition of a non-degenerate evolution algebra
`A` is an internal direct sum `A = ⨁ᵢ Eᵢ` satisfying `IsStandardDecompConditions`. -/
def IsStandardDecomp (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {r : ℕ} (E : Fin r → Submodule F A) : Prop :=
  DirectSum.IsInternal E ∧ IsStandardDecompConditions F A E

theorem isStandardDecomp_def [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {r : ℕ} (E : Fin r → Submodule F A) :
    IsStandardDecomp F A E = (DirectSum.IsInternal E ∧ IsStandardDecompConditions F A E) := (rfl)

@[simp, grind =] theorem isStandardDecomp_iff [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {r : ℕ} (E : Fin r → Submodule F A) :
    IsStandardDecomp F A E ↔ DirectSum.IsInternal E ∧ IsStandardDecompConditions F A E := (Iff.rfl)

private theorem annihilator_eq_span_mul_self_zero {ι F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    NonAssocAlgebra.annihilator F A = Submodule.span F (b '' {i : ι | b i * b i = 0}) := by
  ext x
  rw [NonAssocAlgebra.mem_annihilator_iff, EvolutionAlgebra.mem_span_image_iff_support_subset]
  constructor
  · intro hx i hi
    rw [Finset.mem_coe, EvolutionAlgebra.mem_support_iff] at hi
    have hmul0 : b.repr x i • (b i * b i) = 0 := by
      rw [← hb.mul_basis_eq_smul_mul_self x i]
      exact (hx (b i)).1
    exact (smul_eq_zero.mp hmul0).resolve_left hi
  · intro hsub y
    have hxy : x * y = 0 := by
      rw [hb.mul_eq_sum_support]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [show b i * b i = 0 from hsub hi, smul_zero]
    exact ⟨hxy, by rw [hb.comm, hxy]⟩

private theorem iSupIndep_span_basis_partition {ι κ F A : Type*} [DecidableEq κ] [Field F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) (P : κ → Set ι)
    (hdisj : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hcover : ∀ i : ι, ∃ k : κ, i ∈ P k) :
    DirectSum.IsInternal (fun k : κ ↦ Submodule.span F (b '' P k)) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro k
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    have h1 : (EvolutionAlgebra.support b x : Set ι) ⊆ P k :=
      (EvolutionAlgebra.mem_span_image_iff_support_subset b (P k) x).mp hx.1
    have hle : (⨆ l ≠ k, Submodule.span F (b '' P l)) ≤
        Submodule.span F (b '' (⋃ l ≠ k, P l)) :=
      iSup₂_le fun l hlk ↦ Submodule.span_mono (Set.image_mono fun _ hx ↦
        Set.mem_iUnion₂.mpr ⟨l, hlk, hx⟩)
    have h2 : (EvolutionAlgebra.support b x : Set ι) ⊆ ⋃ l ≠ k, P l :=
      (EvolutionAlgebra.mem_span_image_iff_support_subset b _ x).mp (hle hx.2)
    rw [← EvolutionAlgebra.support_eq_empty_iff (b := b), Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨l, hlk, hil⟩ := Set.mem_iUnion₂.mp (h2 hi)
    exact Set.disjoint_left.mp (hdisj l k hlk) hil (h1 hi)
  · rw [eq_top_iff]
    intro x _
    rw [← EvolutionAlgebra.sum_support_smul_basis b x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨k, hik⟩ := hcover i
    exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨i, hik, rfl⟩)

/-- Existence of the standard decomposition for any finite-dimensional evolution algebra over an
arbitrary field `F`. -/
theorem exists_isStandardDecomp_general [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A) :
    ∃ (r : ℕ) (E : Fin r → Submodule F A),
      DirectSum.IsInternal (fun o ↦ Option.elim o (NonAssocAlgebra.annihilator F A) E) ∧
        IsStandardDecompConditions F A E := by
  classical
  rcases hEvo with ⟨s, b, hb⟩
  have hfin : Finite s := Module.Finite.finite_basis b
  have := Fintype.ofFinite s
  let zeroSet : Set s := {i | b i * b i = 0}
  let posIdx := {i : s // b i * b i ≠ 0}
  let rEq : Setoid posIdx :=
    { r := fun i j ↦ Submodule.span F {b i.1 * b i.1} = Submodule.span F {b j.1 * b j.1}
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
  let Q := Quotient rEq
  have := Fintype.ofFinite Q
  let r := Fintype.card Q
  let eQ : Q ≃ Fin r := Fintype.equivFin Q
  let classSet : Fin r → Set s := fun k ↦ {i | ∃ hi : b i * b i ≠ 0, eQ ⟦⟨i, hi⟩⟧ = k}
  let E : Fin r → Submodule F A := fun k ↦ Submodule.span F (b '' classSet k)
  let sets : Option (Fin r) → Set s := fun o ↦ Option.elim o zeroSet classSet
  have hpart_disj : ∀ o₁ o₂ : Option (Fin r), o₁ ≠ o₂ → Disjoint (sets o₁) (sets o₂) := by
    intro o₁ o₂ hne
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    rcases o₁ with _ | k₁ <;> rcases o₂ with _ | k₂
    · exact hne rfl
    · rcases hi₂ with ⟨hi, _⟩; exact hi hi₁
    · rcases hi₁ with ⟨hi, _⟩; exact hi hi₂
    · rcases hi₁ with ⟨hi₁, hk₁⟩; rcases hi₂ with ⟨hi₂, hk₂⟩
      exact hne (congrArg some (hk₁.symm.trans hk₂))
  have hpart_cover : ∀ i : s, ∃ o : Option (Fin r), i ∈ sets o := fun i ↦ by
    by_cases hi : b i * b i = 0
    · exact ⟨none, hi⟩
    · exact ⟨some (eQ ⟦⟨i, hi⟩⟧), hi, rfl⟩
  have hInt0 := iSupIndep_span_basis_partition b sets hpart_disj hpart_cover
  have hAnn : NonAssocAlgebra.annihilator F A = Submodule.span F (b '' zeroSet) :=
    annihilator_eq_span_mul_self_zero b hb
  have hfun : (fun o : Option (Fin r) ↦ Submodule.span F (b '' sets o)) =
      fun o ↦ Option.elim o (NonAssocAlgebra.annihilator F A) E := by
    funext o
    rcases o with _ | k <;> simp [sets, hAnn, E]
  rw [hfun] at hInt0
  refine ⟨r, E, hInt0, ?_⟩
  have hrep : ∀ k : Fin r, ∃ i₀ ∈ classSet k,
      NonAssocAlgebra.mulSubmodule F (E k) (E k) = Submodule.span F {b i₀ * b i₀} := fun k ↦ by
    obtain ⟨q, hq⟩ := eQ.surjective k
    obtain ⟨⟨i₀, hi₀⟩, rfl⟩ := Quotient.exists_rep q
    have hi₀_mem : i₀ ∈ classSet k := ⟨hi₀, hq⟩
    refine ⟨i₀, hi₀_mem, le_antisymm ?_ ?_⟩
    · rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      rw [hb.mul_eq_sum_support x y]
      refine Submodule.sum_mem (Submodule.span F {b i₀ * b i₀})
        fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hxsupp : i ∈ classSet k :=
        (EvolutionAlgebra.mem_span_image_iff_support_subset b (classSet k) x).mp hx hi
      rcases hxsupp with ⟨hi_nz, hik⟩
      have heq_span : Submodule.span F {b i * b i} = Submodule.span F {b i₀ * b i₀} :=
        Quotient.exact (eQ.injective (hik.trans hq.symm))
      rw [← heq_span]
      exact Submodule.mem_span_singleton_self _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact NonAssocAlgebra.mul_mem_mulSubmodule
        (Submodule.subset_span ⟨i₀, hi₀_mem, rfl⟩) (Submodule.subset_span ⟨i₀, hi₀_mem, rfl⟩)
  refine ⟨fun k ↦ IsExtendingEvolutionSubspace.of_basis_image b hb (classSet k),
      fun k ↦ ?_, fun k l hkl ↦ ?_, fun k l hkl ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hsq⟩ := hrep k
    rw [hsq]
    exact finrank_span_singleton hi₀.1
  · rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    rw [Submodule.mem_bot]
    refine hb.mul_eq_zero_of_disjoint_support (Finset.disjoint_left.mpr fun i hix hiy ↦ ?_)
    have hxk : i ∈ classSet k :=
      (EvolutionAlgebra.mem_span_image_iff_support_subset b (classSet k) x).mp hx hix
    have hyl : i ∈ classSet l :=
      (EvolutionAlgebra.mem_span_image_iff_support_subset b (classSet l) y).mp hy hiy
    exact Set.disjoint_left.mp (hpart_disj (some k) (some l) (by simp [hkl])) hxk hyl
  · obtain ⟨i₀, hi₀, hsq_k⟩ := hrep k
    obtain ⟨j₀, hj₀, hsq_l⟩ := hrep l
    have hne_span : Submodule.span F {b i₀ * b i₀} ≠ Submodule.span F {b j₀ * b j₀} := fun heq ↦
      hkl (hi₀.2.symm.trans ((congrArg eQ
        (@Quotient.sound posIdx rEq ⟨i₀, hi₀.1⟩ ⟨j₀, hj₀.1⟩ heq)).trans hj₀.2))
    have hinf : Submodule.span F {b i₀ * b i₀} ⊓ Submodule.span F {b j₀ * b j₀} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_inf] at hz
      by_contra hz0
      have h1 : Submodule.span F {b i₀ * b i₀} = Submodule.span F {z} :=
        eq_span_singleton_of_mem_of_finrank_eq_one (finrank_span_singleton hi₀.1) hz.1 hz0
      have h2 : Submodule.span F {b j₀ * b j₀} = Submodule.span F {z} :=
        eq_span_singleton_of_mem_of_finrank_eq_one (finrank_span_singleton hj₀.1) hz.2 hz0
      exact hne_span (h1.trans h2.symm)
    rw [hsq_k, hsq_l]
    have : FiniteDimensional F (Submodule.span F {b i₀ * b i₀}) :=
      Module.finite_of_finrank_pos (by rw [finrank_span_singleton hi₀.1]; omega)
    have : FiniteDimensional F (Submodule.span F {b j₀ * b j₀}) :=
      Module.finite_of_finrank_pos (by rw [finrank_span_singleton hj₀.1]; omega)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F {b i₀ * b i₀}) (Submodule.span F {b j₀ * b j₀})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hi₀.1,
      finrank_span_singleton hj₀.1] at hsum
    exact hsum

/-- Existence of the standard decomposition for any finite-dimensional non-degenerate evolution
algebra over an arbitrary field `F`. -/
theorem exists_isStandardDecomp [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) :
    ∃ (r : ℕ) (E : Fin r → Submodule F A), IsStandardDecomp F A E := by
  obtain ⟨r, E, hInt, hcond⟩ := exists_isStandardDecomp_general hEvo
  refine ⟨r, E, ?_, hcond⟩
  rw [(NonAssocAlgebra.isNonDegenerate_iff F A).mp hnd] at hInt
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt ⊢
  refine ⟨?_, ?_⟩
  · exact hInt.1.comp (@Option.some_injective (Fin r))
  · have hsup := hInt.2
    rw [iSup_option] at hsup
    simpa [Option.elim] using hsup

private theorem coeLinearMap_eq_sum [Field F] [AddCommGroup A] [Module F A] {r : ℕ}
    (E : Fin r → Submodule F A) (x : DirectSum (Fin r) (fun i ↦ ↥(E i))) :
    DirectSum.coeLinearMap E x = ∑ i : Fin r, ((x i : E i) : A) := by
  classical
  have hx : x = ∑ i : Fin r, DirectSum.of (fun i ↦ ↥(E i)) i (x i) := by
    ext j
    rw [DirectSum.sum_apply]
    simp [DirectSum.of_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeLinearMap_of E i (x i)

private theorem isStandardDecomp_unique_vec [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    {u : A} (hu : IsNaturalVector F A u) :
    ∃ i : Fin r, u ∈ E i ∧
      Submodule.span F {u * u} = NonAssocAlgebra.mulSubmodule F (E i) (E i) := by
  classical
  have hcomm : ∀ x y : A, x * y = y * x := by
    rcases hEvo with ⟨_, b, hb⟩; exact hb.comm
  have hu2 : u * u ≠ 0 := hu.mul_self_ne_zero hnd
  let decomp := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE.1
  let c : Fin r → A := fun i ↦ ((decomp.symm u i : E i) : A)
  have hcu : ∀ i, c i ∈ E i := fun i ↦ (decomp.symm u i).2
  have hsum_u : ∑ i : Fin r, c i = u := by
    have h : DirectSum.coeLinearMap E (decomp.symm u) = u := decomp.apply_symm_apply u
    rwa [coeLinearMap_eq_sum] at h
  have hcomp_sq : ∀ i : Fin r, c i ≠ 0 →
      Submodule.span F {u * u} = NonAssocAlgebra.mulSubmodule F (E i) (E i) := fun i hci ↦ by
    have hnot_ann : c i ∉ NonAssocAlgebra.annihilator F A := by
      rw [(NonAssocAlgebra.isNonDegenerate_iff F A).mp hnd, Submodule.mem_bot]
      exact hci
    rw [NonAssocAlgebra.mem_annihilator_iff] at hnot_ann
    push Not at hnot_ann
    obtain ⟨y, hy⟩ := hnot_ann
    have hci_y : c i * y ≠ 0 := by
      by_cases h0 : c i * y = 0
      · rw [hcomm]
        exact hy h0
      · exact h0
    let cy : Fin r → A := fun j ↦ ((decomp.symm y j : E j) : A)
    have hcy : ∀ j, cy j ∈ E j := fun j ↦ (decomp.symm y j).2
    have hsum_y : ∑ j : Fin r, cy j = y := by
      have h : DirectSum.coeLinearMap E (decomp.symm y) = y := decomp.apply_symm_apply y
      rwa [coeLinearMap_eq_sum] at h
    have hmul_ci : c i * y = c i * cy i := by
      conv_lhs => rw [← hsum_y]
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · intro j _ hji
        have hmem : c i * cy j ∈ NonAssocAlgebra.mulSubmodule F (E i) (E j) :=
          NonAssocAlgebra.mul_mem_mulSubmodule (hcu i) (hcy j)
        rwa [hE.2.mul_eq_bot i j hji.symm, Submodule.mem_bot] at hmem
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hmul_u : u * cy i = c i * cy i := by
      conv_lhs => rw [← hsum_u]
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · intro j _ hji
        have hmem : c j * cy i ∈ NonAssocAlgebra.mulSubmodule F (E j) (E i) :=
          NonAssocAlgebra.mul_mem_mulSubmodule (hcu j) (hcy i)
        rwa [hE.2.mul_eq_bot j i hji, Submodule.mem_bot] at hmem
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hnz : c i * cy i ≠ 0 := hmul_ci ▸ hci_y
    have hmem_span : c i * cy i ∈ Submodule.span F {u * u} :=
      hmul_u ▸ hu.mul_mem_span_mul_self (cy i)
    have hmem_sq : c i * cy i ∈ NonAssocAlgebra.mulSubmodule F (E i) (E i) :=
      NonAssocAlgebra.mul_mem_mulSubmodule (hcu i) (hcy i)
    have h1 := eq_span_singleton_of_mem_of_finrank_eq_one
      (finrank_span_singleton hu2) hmem_span hnz
    have h2 := eq_span_singleton_of_mem_of_finrank_eq_one
      (hE.2.finrank_sq_eq_one i) hmem_sq hnz
    exact h1.trans h2.symm
  have hex : ∃ i : Fin r, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [← hsum_u, Finset.sum_eq_zero fun i _ ↦ hall i, zero_mul] at hu2
    exact hu2 rfl
  obtain ⟨i, hci⟩ := hex
  have hunique : ∀ j : Fin r, j ≠ i → c j = 0 := fun j hji ↦ by
    by_contra hcj
    have heq_sq : NonAssocAlgebra.mulSubmodule F (E i) (E i) =
        NonAssocAlgebra.mulSubmodule F (E j) (E j) := (hcomp_sq i hci).symm.trans (hcomp_sq j hcj)
    have hdim := hE.2.finrank_sq_sup_eq_two i j hji.symm
    rw [← heq_sq, sup_idem, hE.2.finrank_sq_eq_one i] at hdim
    omega
  have hui : u = c i := by
    rw [← hsum_u, Finset.sum_eq_single i]
    · intro j _ hji; exact hunique j hji
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact ⟨i, hui ▸ hcu i, hcomp_sq i hci⟩

private theorem isStandardDecomp_le_of_extending [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r : ℕ} {E : Fin r → Submodule F A} (hE : IsStandardDecomp F A E)
    {E' : Submodule F A} (hExt : IsExtendingEvolutionSubspace F A E')
    (hdim : Module.finrank F (NonAssocAlgebra.mulSubmodule F E' E') = 1) :
    ∃ i : Fin r, E' ≤ E i := by
  rcases hExt with ⟨S, hS, rfl⟩
  have hne : (Submodule.span F S) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, mulSubmodule_bot_bot, finrank_bot] at hdim
    omega
  obtain ⟨u₀, hu₀⟩ := IsExtendingNaturalBasis.nonempty_of_ne_bot ⟨hS, rfl⟩ hne
  obtain ⟨i₀, _, hi₀_sq⟩ :=
    isStandardDecomp_unique_vec hEvo hnd hE (hS.isNaturalVector_of_mem hu₀)
  have hu₀_mem : u₀ * u₀ ∈ NonAssocAlgebra.mulSubmodule F (Submodule.span F S)
      (Submodule.span F S) :=
    NonAssocAlgebra.mul_mem_mulSubmodule
      (Submodule.subset_span hu₀) (Submodule.subset_span hu₀)
  have hE'_sq : NonAssocAlgebra.mulSubmodule F (Submodule.span F S) (Submodule.span F S) =
      Submodule.span F {u₀ * u₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim hu₀_mem
      ((hS.isNaturalVector_of_mem hu₀).mul_self_ne_zero hnd)
  refine ⟨i₀, Submodule.span_le.mpr fun u hu ↦ ?_⟩
  obtain ⟨i, hui, hi_sq⟩ :=
    isStandardDecomp_unique_vec hEvo hnd hE (hS.isNaturalVector_of_mem hu)
  have hu_mem : u * u ∈ NonAssocAlgebra.mulSubmodule F (Submodule.span F S)
      (Submodule.span F S) :=
    NonAssocAlgebra.mul_mem_mulSubmodule
      (Submodule.subset_span hu) (Submodule.subset_span hu)
  have hu_sq : NonAssocAlgebra.mulSubmodule F (Submodule.span F S) (Submodule.span F S) =
      Submodule.span F {u * u} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim hu_mem
      ((hS.isNaturalVector_of_mem hu).mul_self_ne_zero hnd)
  have hsq_eq : NonAssocAlgebra.mulSubmodule F (E i) (E i) =
      NonAssocAlgebra.mulSubmodule F (E i₀) (E i₀) := by
    rw [← hi_sq, ← hu_sq, hE'_sq, hi₀_sq]
  by_cases hii₀ : i = i₀
  · exact hii₀ ▸ hui
  · have h2 := hE.2.finrank_sq_sup_eq_two i i₀ hii₀
    rw [hsq_eq, sup_idem, hE.2.finrank_sq_eq_one i₀] at h2
    omega

/-- Uniqueness of the standard decomposition for any non-degenerate evolution algebra over an
arbitrary field `F`: any two standard decompositions agree up to permutation of the summands. -/
theorem isStandardDecomp_unique [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {r s : ℕ} {E : Fin r → Submodule F A} {E' : Fin s → Submodule F A}
    (hE : IsStandardDecomp F A E) (hE' : IsStandardDecomp F A E') :
    ∃ σ : Fin r ≃ Fin s, ∀ i : Fin r, E i = E' (σ i) := by
  classical
  have hf : ∀ i : Fin r, ∃ j : Fin s, E i ≤ E' j := fun i ↦
    isStandardDecomp_le_of_extending hEvo hnd hE'
      (hE.2.isExtending i) (hE.2.finrank_sq_eq_one i)
  have hg : ∀ j : Fin s, ∃ i : Fin r, E' j ≤ E i := fun j ↦
    isStandardDecomp_le_of_extending hEvo hnd hE
      (hE'.2.isExtending j) (hE'.2.finrank_sq_eq_one j)
  choose f hf_le using hf
  choose g hg_le using hg
  have hE_ne_bot : ∀ i : Fin r, E i ≠ ⊥ := fun i hbot ↦ by
    have hdim := hE.2.finrank_sq_eq_one i
    rw [hbot, mulSubmodule_bot_bot, finrank_bot] at hdim
    omega
  have hE'_ne_bot : ∀ j : Fin s, E' j ≠ ⊥ := fun j hbot ↦ by
    have hdim := hE'.2.finrank_sq_eq_one j
    rw [hbot, mulSubmodule_bot_bot, finrank_bot] at hdim
    omega
  have hgf : ∀ i : Fin r, g (f i) = i := fun i ↦ by
    by_contra hne
    have hle : E i ≤ E i ⊓ E (g (f i)) := le_inf le_rfl (le_trans (hf_le i) (hg_le (f i)))
    have hdisj : E i ⊓ E (g (f i)) = ⊥ :=
      (hE.1.submodule_iSupIndep.pairwiseDisjoint (Ne.symm hne)).eq_bot
    exact hE_ne_bot i (le_bot_iff.mp (hle.trans hdisj.le))
  have hfg : ∀ j : Fin s, f (g j) = j := fun j ↦ by
    by_contra hne
    have hle : E' j ≤ E' j ⊓ E' (f (g j)) := le_inf le_rfl (le_trans (hg_le j) (hf_le (g j)))
    have hdisj : E' j ⊓ E' (f (g j)) = ⊥ :=
      (hE'.1.submodule_iSupIndep.pairwiseDisjoint (Ne.symm hne)).eq_bot
    exact hE'_ne_bot j (le_bot_iff.mp (hle.trans hdisj.le))
  let σ : Fin r ≃ Fin s := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, fun i ↦ le_antisymm (hf_le i) ?_⟩
  change E' (f i) ≤ E i
  simpa only [hgf i] using hg_le (f i)

end StandardDecomposition

end Papers.arxiv_2303_00862
