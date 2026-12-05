module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Kantor Algebras $S_2$, $W_2$, and $W(2)$ and the Affine Group $\mathrm{Aff}_2$

Canonical definitions of the $4$-dimensional algebra $S_2(R)$, the $6$-dimensional algebra
$W_2(R)$, and the $8$-dimensional algebra $W(2)_R$ over an arbitrary commutative unital ring
`R`, their subalgebra inclusions, the isomorphism `W2Full R ≃ₙₐ[R] KantorAlg R (Fin 2 → R) e₁`
when `2` and `3` are invertible in `R`, non-unital automorphism groups `NonUnitalAlgAut R A`,
and the affine group `Aff2Subgroup R ≃* TauCeti.AffineGroup R` together with its Lie algebra
and group functor $\mathbf{Aff}_2$.

## Main declarations

- `Papers.arxiv_2301_00388.NonUnitalAlgAut`: automorphism group of a non-unital `R`-algebra
  with composition multiplication `(φ * ψ) x = φ (ψ x)` and row-matrix representation
  `NonUnitalAlgAut.rowMat`.
- `Papers.arxiv_2301_00388.S2`, `Papers.arxiv_2301_00388.s2Basis`, multiplication table.
- `Papers.arxiv_2301_00388.W2`, `Papers.arxiv_2301_00388.w2Basis`, multiplication table.
- `Papers.arxiv_2301_00388.W2Full`, `Papers.arxiv_2301_00388.w2FullBasis`, multiplication
  table, and `Papers.arxiv_2301_00388.w2FullEquivKantorAlg`.
- `Papers.arxiv_2301_00388.s2ToW2`, `Papers.arxiv_2301_00388.s2ToW2Full`,
  `Papers.arxiv_2301_00388.w2ToW2Full`: canonical embeddings `S2 R ↪ W2 R ↪ W2Full R`.
- `Papers.arxiv_2301_00388.aff2Subgroup`,
  `Papers.arxiv_2301_00388.aff2SubgroupEquivAffineGroup`,
  `Papers.arxiv_2301_00388.aff2Functor`, `Papers.arxiv_2301_00388.aff2LieSubalgebra`.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra Matrix

/-! ### 1. Non-unital automorphism group and row matrices -/

section NonUnitalAut

/-- The group of `R`-algebra automorphisms of a non-unital non-associative `R`-algebra `A`,
with multiplication given by composition `(φ * ψ) x = φ (ψ x)`. -/
@[ext]
structure NonUnitalAlgAut (R A : Type*) [Add A] [Mul A] [SMul R A] where
  /-- The underlying `R`-algebra equivalence `A ≃ₙₐ[R] A`. -/
  toEquiv : A ≃ₙₐ[R] A

namespace NonUnitalAlgAut

variable {R A : Type*} [Add A] [Mul A] [SMul R A]

instance : FunLike (NonUnitalAlgAut R A) A A where
  coe φ x := φ.toEquiv x
  coe_injective φ ψ h := by
    ext x
    exact congrFun h x

@[simp]
theorem coe_mk (e : A ≃ₙₐ[R] A) : ⇑(⟨e⟩ : NonUnitalAlgAut R A) = e := (rfl)

@[simp]
theorem coe_toEquiv (φ : NonUnitalAlgAut R A) : ⇑φ.toEquiv = φ := (rfl)

instance : Group (NonUnitalAlgAut R A) where
  mul φ ψ := ⟨ψ.toEquiv.trans φ.toEquiv⟩
  one := ⟨NonUnitalAlgEquiv.refl R A⟩
  inv φ := ⟨φ.toEquiv.symm⟩
  mul_assoc φ ψ χ := by ext x; rfl
  one_mul φ := by ext x; rfl
  mul_one φ := by ext x; rfl
  inv_mul_cancel φ := by ext x; exact φ.toEquiv.symm_apply_apply x

@[simp]
theorem one_apply (x : A) : (1 : NonUnitalAlgAut R A) x = x := (rfl)

@[simp]
theorem mul_apply (φ ψ : NonUnitalAlgAut R A) (x : A) : (φ * ψ) x = φ (ψ x) := (rfl)

theorem inv_apply (φ : NonUnitalAlgAut R A) (x : A) : φ⁻¹ x = φ.toEquiv.symm x := (rfl)

@[simp]
theorem apply_inv_apply (φ : NonUnitalAlgAut R A) (x : A) : φ (φ⁻¹ x) = x :=
  φ.toEquiv.apply_symm_apply x

@[simp]
theorem inv_apply_apply (φ : NonUnitalAlgAut R A) (x : A) : φ⁻¹ (φ x) = x :=
  φ.toEquiv.symm_apply_apply x

end NonUnitalAlgAut

section RowMat

variable {R A ι : Type*} [CommRing R] [AddCommGroup A] [Mul A] [Module R A]

/-- The row-convention matrix `M` of an automorphism `φ : NonUnitalAlgAut R A` relative to a
basis `b : Module.Basis ι R A`, where row `i` holds the coordinates of `φ (b i)` so
`φ (b i) = ∑ j, rowMat b φ i j • b j`. -/
noncomputable def NonUnitalAlgAut.rowMat (b : Module.Basis ι R A) (φ : NonUnitalAlgAut R A) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ b.repr (φ (b i)) j

@[simp]
theorem NonUnitalAlgAut.rowMat_apply (b : Module.Basis ι R A) (φ : NonUnitalAlgAut R A)
    (i j : ι) :
    φ.rowMat b i j = b.repr (φ (b i)) j := (rfl)

theorem NonUnitalAlgAut.apply_basis_eq_sum_rowMat [Fintype ι] (b : Module.Basis ι R A)
    (φ : NonUnitalAlgAut R A) (i : ι) :
    φ (b i) = ∑ j : ι, φ.rowMat b i j • b j :=
  (b.sum_repr (φ (b i))).symm

theorem NonUnitalAlgAut.rowMat_inj (b : Module.Basis ι R A) :
    Function.Injective (NonUnitalAlgAut.rowMat (R := R) (A := A) b) := by
  intro φ ψ h
  ext x
  have hbasis : ∀ i : ι, φ (b i) = ψ (b i) := fun i ↦ b.repr.injective <| by
    ext j
    exact congrFun (congrFun h i) j
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  change φ.toEquiv (∑ i ∈ (b.repr x).support, b.repr x i • b i) =
    ψ.toEquiv (∑ i ∈ (b.repr x).support, b.repr x i • b i)
  simp only [map_sum, map_smul, NonUnitalAlgAut.coe_toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbasis i]

theorem NonUnitalAlgAut.rowMat_one [DecidableEq ι] (b : Module.Basis ι R A) :
    (1 : NonUnitalAlgAut R A).rowMat b = 1 := by
  ext i j
  simp [Matrix.one_apply, b.repr_self, Finsupp.single_apply]

theorem NonUnitalAlgAut.rowMat_mul [Fintype ι] (b : Module.Basis ι R A)
    (φ ψ : NonUnitalAlgAut R A) :
    (φ * ψ).rowMat b = ψ.rowMat b * φ.rowMat b := by
  ext i j
  rw [NonUnitalAlgAut.rowMat_apply, NonUnitalAlgAut.mul_apply, Matrix.mul_apply,
    ψ.apply_basis_eq_sum_rowMat b i]
  have hmap : φ (∑ k : ι, ψ.rowMat b i k • b k) = ∑ k : ι, ψ.rowMat b i k • φ (b k) := by
    change φ.toEquiv (∑ k : ι, ψ.rowMat b i k • b k) =
      ∑ k : ι, ψ.rowMat b i k • φ.toEquiv (b k)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul φ.toEquiv _ _
  rw [hmap, ← b.coord_apply j, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, b.coord_apply, NonUnitalAlgAut.rowMat_apply]
  rfl

/-- A basis-preserving `NonUnitalAlgAut R A` has invertible row matrix. -/
theorem NonUnitalAlgAut.rowMat_mul_inv [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    (φ : NonUnitalAlgAut R A) :
    φ.rowMat b * φ⁻¹.rowMat b = 1 := by
  rw [← NonUnitalAlgAut.rowMat_mul, inv_mul_cancel, NonUnitalAlgAut.rowMat_one]

/-- `φ⁻¹.rowMat b * φ.rowMat b = 1`. -/
theorem NonUnitalAlgAut.rowMat_inv_mul [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    (φ : NonUnitalAlgAut R A) :
    φ⁻¹.rowMat b * φ.rowMat b = 1 := by
  rw [← NonUnitalAlgAut.rowMat_mul, mul_inv_cancel, NonUnitalAlgAut.rowMat_one]

end RowMat

end NonUnitalAut

/-! ### 2. The $4$-dimensional conservative algebra $S_2(R)$ -/

/-- The $4$-dimensional non-associative algebra $S_2(R)$ over a commutative ring `R` with basis
`e₁, e₂, e₃, e₄` indexed by `0, 1, 2, 3 : Fin 4`. -/
@[ext]
structure S2 (R : Type*) [CommRing R] where
  /-- Coordinate vector relative to the canonical basis `(e₁, e₂, e₃, e₄)`. -/
  toFun : Fin 4 → R

namespace S2

variable {R : Type*} [CommRing R]

instance : Zero (S2 R) where zero := ⟨0⟩
instance : Add (S2 R) where add a b := ⟨a.toFun + b.toFun⟩
instance : Neg (S2 R) where neg a := ⟨-a.toFun⟩
instance : Sub (S2 R) where sub a b := ⟨a.toFun - b.toFun⟩
instance : SMul ℕ (S2 R) where smul n a := ⟨n • a.toFun⟩
instance : SMul ℤ (S2 R) where smul z a := ⟨z • a.toFun⟩
instance : SMul R (S2 R) where smul r a := ⟨r • a.toFun⟩

@[simp] theorem zero_toFun (i : Fin 4) : (0 : S2 R).toFun i = 0 := (rfl)
@[simp] theorem add_toFun (a b : S2 R) (i : Fin 4) :
    (a + b).toFun i = a.toFun i + b.toFun i := (rfl)
@[simp] theorem neg_toFun (a : S2 R) (i : Fin 4) : (-a).toFun i = -a.toFun i := (rfl)
@[simp] theorem sub_toFun (a b : S2 R) (i : Fin 4) :
    (a - b).toFun i = a.toFun i - b.toFun i := (rfl)
@[simp] theorem smul_toFun (r : R) (a : S2 R) (i : Fin 4) :
    (r • a).toFun i = r * a.toFun i := (rfl)

instance : AddCommGroup (S2 R) where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext i; exact zero_nsmul (a.toFun i)
  nsmul_succ n a := by ext i; exact succ_nsmul (a.toFun i) n
  zsmul := (· • ·)
  zsmul_zero' a := by ext i; exact zero_zsmul (a.toFun i)
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.toFun i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.toFun i)
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance : Module R (S2 R) where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

instance [Nontrivial R] : Nontrivial (S2 R) := by
  refine ⟨⟨⟨Pi.single 0 1⟩, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : S2 R ↦ x.toFun 0) h
  simp at h0

instance : Mul (S2 R) where
  mul a b :=
    ⟨fun
      | ⟨0, _⟩ => -(a.toFun 0 * b.toFun 0) + 2 * (a.toFun 1 * b.toFun 2) - a.toFun 2 * b.toFun 1
      | ⟨1, _⟩ => -(3 * (a.toFun 0 * b.toFun 1)) + 3 * (a.toFun 1 * b.toFun 0)
      | ⟨2, _⟩ => a.toFun 0 * b.toFun 2 + a.toFun 1 * b.toFun 3 - 2 * (a.toFun 2 * b.toFun 0)
      | ⟨3, _⟩ => 3 * (a.toFun 0 * b.toFun 3) - 3 * (a.toFun 2 * b.toFun 2)⟩

@[simp]
theorem mul_toFun_zero (a b : S2 R) :
    (a * b).toFun 0 = -(a.toFun 0 * b.toFun 0) + 2 * (a.toFun 1 * b.toFun 2) -
      a.toFun 2 * b.toFun 1 := (rfl)

@[simp]
theorem mul_toFun_one (a b : S2 R) :
    (a * b).toFun 1 = -(3 * (a.toFun 0 * b.toFun 1)) + 3 * (a.toFun 1 * b.toFun 0) := (rfl)

@[simp]
theorem mul_toFun_two (a b : S2 R) :
    (a * b).toFun 2 = a.toFun 0 * b.toFun 2 + a.toFun 1 * b.toFun 3 -
      2 * (a.toFun 2 * b.toFun 0) := (rfl)

@[simp]
theorem mul_toFun_three (a b : S2 R) :
    (a * b).toFun 3 = 3 * (a.toFun 0 * b.toFun 3) - 3 * (a.toFun 2 * b.toFun 2) := (rfl)

instance : NonUnitalNonAssocRing (S2 R) where
  left_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  right_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp

instance : SMulCommClass R (S2 R) (S2 R) where
  smul_comm r a b := by ext i; fin_cases i <;> simp <;> ring

instance : IsScalarTower R (S2 R) (S2 R) where
  smul_assoc r a b := by ext i; fin_cases i <;> simp <;> ring

variable (R) in
/-- Coordinate linear equivalence `S2 R ≃ₗ[R] (Fin 4 → R)`. -/
def coordEquiv : S2 R ≃ₗ[R] (Fin 4 → R) where
  toFun := S2.toFun
  invFun := S2.mk
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordEquiv_apply (x : S2 R) : coordEquiv R x = x.toFun := (rfl)
@[simp] theorem coordEquiv_symm_apply (f : Fin 4 → R) :
    (coordEquiv R).symm f = S2.mk f := (rfl)

end S2

/-- The canonical `R`-basis `(e₁, e₂, e₃, e₄)` (indexed by `0, 1, 2, 3 : Fin 4`) of `S2 R`. -/
noncomputable def s2Basis (R : Type*) [CommRing R] : Module.Basis (Fin 4) R (S2 R) :=
  Module.Basis.ofEquivFun (S2.coordEquiv R)

@[simp]
theorem s2Basis_toFun {R : Type*} [CommRing R] (i j : Fin 4) :
    (s2Basis R i).toFun j = if i = j then 1 else 0 := by
  simp [s2Basis, S2.coordEquiv, Pi.single_apply, eq_comm]

@[simp]
theorem s2Basis_repr {R : Type*} [CommRing R] (x : S2 R) (i : Fin 4) :
    (s2Basis R).repr x i = x.toFun i := by
  simp [s2Basis, Module.Basis.ofEquivFun_repr_apply]

section S2Table

variable {R : Type*} [CommRing R]

theorem s2_e0_mul_e0 : s2Basis R 0 * s2Basis R 0 = -s2Basis R 0 := by
  ext i; fin_cases i <;> simp
theorem s2_e0_mul_e1 : s2Basis R 0 * s2Basis R 1 = (-3 : R) • s2Basis R 1 := by
  ext i; fin_cases i <;> simp
theorem s2_e0_mul_e2 : s2Basis R 0 * s2Basis R 2 = s2Basis R 2 := by
  ext i; fin_cases i <;> simp
theorem s2_e0_mul_e3 : s2Basis R 0 * s2Basis R 3 = (3 : R) • s2Basis R 3 := by
  ext i; fin_cases i <;> simp
theorem s2_e1_mul_e0 : s2Basis R 1 * s2Basis R 0 = (3 : R) • s2Basis R 1 := by
  ext i; fin_cases i <;> simp
theorem s2_e1_mul_e1 : s2Basis R 1 * s2Basis R 1 = 0 := by
  ext i; fin_cases i <;> simp
theorem s2_e1_mul_e2 : s2Basis R 1 * s2Basis R 2 = (2 : R) • s2Basis R 0 := by
  ext i; fin_cases i <;> simp
theorem s2_e1_mul_e3 : s2Basis R 1 * s2Basis R 3 = s2Basis R 2 := by
  ext i; fin_cases i <;> simp
theorem s2_e2_mul_e0 : s2Basis R 2 * s2Basis R 0 = (-2 : R) • s2Basis R 2 := by
  ext i; fin_cases i <;> simp
theorem s2_e2_mul_e1 : s2Basis R 2 * s2Basis R 1 = -s2Basis R 0 := by
  ext i; fin_cases i <;> simp
theorem s2_e2_mul_e2 : s2Basis R 2 * s2Basis R 2 = (-3 : R) • s2Basis R 3 := by
  ext i; fin_cases i <;> simp
theorem s2_e2_mul_e3 : s2Basis R 2 * s2Basis R 3 = 0 := by
  ext i; fin_cases i <;> simp
theorem s2_e3_mul_all (j : Fin 4) : s2Basis R 3 * s2Basis R j = 0 := by
  ext i; fin_cases i <;> fin_cases j <;> simp

end S2Table

/-! ### 3. The $6$-dimensional conservative algebra $W_2(R)$ -/

/-- The $6$-dimensional non-associative algebra $W_2(R)$ over a commutative ring `R` with basis
`e₁, …, e₆` indexed by `0, …, 5 : Fin 6`. -/
@[ext]
structure W2 (R : Type*) [CommRing R] where
  /-- Coordinate vector relative to the canonical basis `(e₁, …, e₆)`. -/
  toFun : Fin 6 → R

namespace W2

variable {R : Type*} [CommRing R]

instance : Zero (W2 R) where zero := ⟨0⟩
instance : Add (W2 R) where add a b := ⟨a.toFun + b.toFun⟩
instance : Neg (W2 R) where neg a := ⟨-a.toFun⟩
instance : Sub (W2 R) where sub a b := ⟨a.toFun - b.toFun⟩
instance : SMul ℕ (W2 R) where smul n a := ⟨n • a.toFun⟩
instance : SMul ℤ (W2 R) where smul z a := ⟨z • a.toFun⟩
instance : SMul R (W2 R) where smul r a := ⟨r • a.toFun⟩

@[simp] theorem zero_toFun (i : Fin 6) : (0 : W2 R).toFun i = 0 := (rfl)
@[simp] theorem add_toFun (a b : W2 R) (i : Fin 6) :
    (a + b).toFun i = a.toFun i + b.toFun i := (rfl)
@[simp] theorem neg_toFun (a : W2 R) (i : Fin 6) : (-a).toFun i = -a.toFun i := (rfl)
@[simp] theorem sub_toFun (a b : W2 R) (i : Fin 6) :
    (a - b).toFun i = a.toFun i - b.toFun i := (rfl)
@[simp] theorem smul_toFun (r : R) (a : W2 R) (i : Fin 6) :
    (r • a).toFun i = r * a.toFun i := (rfl)

instance : AddCommGroup (W2 R) where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext i; exact zero_nsmul (a.toFun i)
  nsmul_succ n a := by ext i; exact succ_nsmul (a.toFun i) n
  zsmul := (· • ·)
  zsmul_zero' a := by ext i; exact zero_zsmul (a.toFun i)
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.toFun i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.toFun i)
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance : Module R (W2 R) where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

instance [Nontrivial R] : Nontrivial (W2 R) := by
  refine ⟨⟨⟨Pi.single 0 1⟩, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : W2 R ↦ x.toFun 0) h
  simp at h0

instance : Mul (W2 R) where
  mul x y :=
    let a := x.toFun; let b := y.toFun
    ⟨fun
      | ⟨0, _⟩ => -(a 0 * b 0) + 2 * (a 1 * b 2) - a 2 * b 1 - 2 * (a 4 * b 0) + a 5 * b 1
      | ⟨1, _⟩ => -(3 * (a 0 * b 1)) + 3 * (a 1 * b 0) - 3 * (a 4 * b 1)
      | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 3 - 2 * (a 2 * b 0) - a 4 * b 2 + 2 * (a 5 * b 0)
      | ⟨3, _⟩ => 3 * (a 0 * b 3) - 3 * (a 2 * b 2) + 3 * (a 5 * b 2)
      | ⟨4, _⟩ => -(a 0 * b 4) - a 1 * b 5 - 2 * (a 4 * b 4)
      | ⟨5, _⟩ => a 0 * b 5 + a 2 * b 4 - a 4 * b 5 - a 5 * b 4⟩

@[simp]
theorem mul_toFun_zero (x y : W2 R) :
    (x * y).toFun 0 = -(x.toFun 0 * y.toFun 0) + 2 * (x.toFun 1 * y.toFun 2) -
      x.toFun 2 * y.toFun 1 - 2 * (x.toFun 4 * y.toFun 0) + x.toFun 5 * y.toFun 1 := (rfl)

@[simp]
theorem mul_toFun_one (x y : W2 R) :
    (x * y).toFun 1 = -(3 * (x.toFun 0 * y.toFun 1)) + 3 * (x.toFun 1 * y.toFun 0) -
      3 * (x.toFun 4 * y.toFun 1) := (rfl)

@[simp]
theorem mul_toFun_two (x y : W2 R) :
    (x * y).toFun 2 = x.toFun 0 * y.toFun 2 + x.toFun 1 * y.toFun 3 -
      2 * (x.toFun 2 * y.toFun 0) - x.toFun 4 * y.toFun 2 + 2 * (x.toFun 5 * y.toFun 0) := (rfl)

@[simp]
theorem mul_toFun_three (x y : W2 R) :
    (x * y).toFun 3 = 3 * (x.toFun 0 * y.toFun 3) - 3 * (x.toFun 2 * y.toFun 2) +
      3 * (x.toFun 5 * y.toFun 2) := (rfl)

@[simp]
theorem mul_toFun_four (x y : W2 R) :
    (x * y).toFun 4 = -(x.toFun 0 * y.toFun 4) - x.toFun 1 * y.toFun 5 -
      2 * (x.toFun 4 * y.toFun 4) := (rfl)

@[simp]
theorem mul_toFun_five (x y : W2 R) :
    (x * y).toFun 5 = x.toFun 0 * y.toFun 5 + x.toFun 2 * y.toFun 4 -
      x.toFun 4 * y.toFun 5 - x.toFun 5 * y.toFun 4 := (rfl)

instance : NonUnitalNonAssocRing (W2 R) where
  left_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  right_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp

instance : SMulCommClass R (W2 R) (W2 R) where
  smul_comm r a b := by ext i; fin_cases i <;> simp <;> ring

instance : IsScalarTower R (W2 R) (W2 R) where
  smul_assoc r a b := by ext i; fin_cases i <;> simp <;> ring

variable (R) in
/-- Coordinate linear equivalence `W2 R ≃ₗ[R] (Fin 6 → R)`. -/
def coordEquiv : W2 R ≃ₗ[R] (Fin 6 → R) where
  toFun := W2.toFun
  invFun := W2.mk
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordEquiv_apply (x : W2 R) : coordEquiv R x = x.toFun := (rfl)
@[simp] theorem coordEquiv_symm_apply (f : Fin 6 → R) :
    (coordEquiv R).symm f = W2.mk f := (rfl)

end W2

/-- The canonical `R`-basis `(e₁, …, e₆)` (indexed by `0, …, 5 : Fin 6`) of `W2 R`. -/
noncomputable def w2Basis (R : Type*) [CommRing R] : Module.Basis (Fin 6) R (W2 R) :=
  Module.Basis.ofEquivFun (W2.coordEquiv R)

@[simp]
theorem w2Basis_toFun {R : Type*} [CommRing R] (i j : Fin 6) :
    (w2Basis R i).toFun j = if i = j then 1 else 0 := by
  simp [w2Basis, W2.coordEquiv, Pi.single_apply, eq_comm]

@[simp]
theorem w2Basis_repr {R : Type*} [CommRing R] (x : W2 R) (i : Fin 6) :
    (w2Basis R).repr x i = x.toFun i := by
  simp [w2Basis, Module.Basis.ofEquivFun_repr_apply]

/-! ### 4. The $8$-dimensional universal conservative algebra $W(2)_R$ -/

/-- The $8$-dimensional non-associative algebra $W(2)_R$ over a commutative ring `R` with basis
`e₁, …, e₈` indexed by `0, …, 7 : Fin 8`. -/
@[ext]
structure W2Full (R : Type*) [CommRing R] where
  /-- Coordinate vector relative to the canonical basis `(e₁, …, e₈)`. -/
  toFun : Fin 8 → R

namespace W2Full

variable {R : Type*} [CommRing R]

instance : Zero (W2Full R) where zero := ⟨0⟩
instance : Add (W2Full R) where add a b := ⟨a.toFun + b.toFun⟩
instance : Neg (W2Full R) where neg a := ⟨-a.toFun⟩
instance : Sub (W2Full R) where sub a b := ⟨a.toFun - b.toFun⟩
instance : SMul ℕ (W2Full R) where smul n a := ⟨n • a.toFun⟩
instance : SMul ℤ (W2Full R) where smul z a := ⟨z • a.toFun⟩
instance : SMul R (W2Full R) where smul r a := ⟨r • a.toFun⟩

@[simp] theorem zero_toFun (i : Fin 8) : (0 : W2Full R).toFun i = 0 := (rfl)
@[simp] theorem add_toFun (a b : W2Full R) (i : Fin 8) :
    (a + b).toFun i = a.toFun i + b.toFun i := (rfl)
@[simp] theorem neg_toFun (a : W2Full R) (i : Fin 8) : (-a).toFun i = -a.toFun i := (rfl)
@[simp] theorem sub_toFun (a b : W2Full R) (i : Fin 8) :
    (a - b).toFun i = a.toFun i - b.toFun i := (rfl)
@[simp] theorem smul_toFun (r : R) (a : W2Full R) (i : Fin 8) :
    (r • a).toFun i = r * a.toFun i := (rfl)

instance : AddCommGroup (W2Full R) where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext i; exact zero_nsmul (a.toFun i)
  nsmul_succ n a := by ext i; exact succ_nsmul (a.toFun i) n
  zsmul := (· • ·)
  zsmul_zero' a := by ext i; exact zero_zsmul (a.toFun i)
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.toFun i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.toFun i)
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance : Module R (W2Full R) where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

instance [Nontrivial R] : Nontrivial (W2Full R) := by
  refine ⟨⟨⟨Pi.single 0 1⟩, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : W2Full R ↦ x.toFun 0) h
  simp at h0

instance : Mul (W2Full R) where
  mul x y :=
    let a := x.toFun; let b := y.toFun
    ⟨fun
      | ⟨0, _⟩ => -(a 0 * b 0) + 2 * (a 1 * b 2) - a 2 * b 1 - 2 * (a 4 * b 0) +
          (a 5 + a 6) * b 1
      | ⟨1, _⟩ => -(3 * (a 0 * b 1)) + 3 * (a 1 * b 0) - 3 * (a 4 * b 1) + a 7 * b 1
      | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 3 - 2 * (a 2 * b 0) - a 4 * b 2 +
          2 * ((a 5 + a 6) * b 0) - a 7 * b 2
      | ⟨3, _⟩ => 3 * (a 0 * b 3) - 3 * (a 2 * b 2) + 3 * ((a 5 + a 6) * b 2) - 2 * (a 7 * b 3)
      | ⟨4, _⟩ => -(a 0 * b 4) - a 1 * b 5 - 2 * (a 4 * b 4)
      | ⟨5, _⟩ => a 0 * b 5 + a 2 * b 4 - a 4 * b 5 - (a 5 + a 6) * b 4 - a 7 * b 5
      | ⟨6, _⟩ => a 0 * b 6 - a 2 * b 7 - a 4 * b 6 + (a 5 + a 6) * b 7 - a 7 * b 6
      | ⟨7, _⟩ => -(a 0 * b 7) + a 1 * b 6 - 2 * (a 4 * b 7)⟩

@[simp]
theorem mul_toFun_zero (x y : W2Full R) :
    (x * y).toFun 0 = -(x.toFun 0 * y.toFun 0) + 2 * (x.toFun 1 * y.toFun 2) -
      x.toFun 2 * y.toFun 1 - 2 * (x.toFun 4 * y.toFun 0) +
      (x.toFun 5 + x.toFun 6) * y.toFun 1 := (rfl)

@[simp]
theorem mul_toFun_one (x y : W2Full R) :
    (x * y).toFun 1 = -(3 * (x.toFun 0 * y.toFun 1)) + 3 * (x.toFun 1 * y.toFun 0) -
      3 * (x.toFun 4 * y.toFun 1) + x.toFun 7 * y.toFun 1 := (rfl)

@[simp]
theorem mul_toFun_two (x y : W2Full R) :
    (x * y).toFun 2 = x.toFun 0 * y.toFun 2 + x.toFun 1 * y.toFun 3 -
      2 * (x.toFun 2 * y.toFun 0) - x.toFun 4 * y.toFun 2 +
      2 * ((x.toFun 5 + x.toFun 6) * y.toFun 0) - x.toFun 7 * y.toFun 2 := (rfl)

@[simp]
theorem mul_toFun_three (x y : W2Full R) :
    (x * y).toFun 3 = 3 * (x.toFun 0 * y.toFun 3) - 3 * (x.toFun 2 * y.toFun 2) +
      3 * ((x.toFun 5 + x.toFun 6) * y.toFun 2) - 2 * (x.toFun 7 * y.toFun 3) := (rfl)

@[simp]
theorem mul_toFun_four (x y : W2Full R) :
    (x * y).toFun 4 = -(x.toFun 0 * y.toFun 4) - x.toFun 1 * y.toFun 5 -
      2 * (x.toFun 4 * y.toFun 4) := (rfl)

@[simp]
theorem mul_toFun_five (x y : W2Full R) :
    (x * y).toFun 5 = x.toFun 0 * y.toFun 5 + x.toFun 2 * y.toFun 4 -
      x.toFun 4 * y.toFun 5 - (x.toFun 5 + x.toFun 6) * y.toFun 4 - x.toFun 7 * y.toFun 5 := (rfl)

@[simp]
theorem mul_toFun_six (x y : W2Full R) :
    (x * y).toFun 6 = x.toFun 0 * y.toFun 6 - x.toFun 2 * y.toFun 7 -
      x.toFun 4 * y.toFun 6 + (x.toFun 5 + x.toFun 6) * y.toFun 7 - x.toFun 7 * y.toFun 6 := (rfl)

@[simp]
theorem mul_toFun_seven (x y : W2Full R) :
    (x * y).toFun 7 = -(x.toFun 0 * y.toFun 7) + x.toFun 1 * y.toFun 6 -
      2 * (x.toFun 4 * y.toFun 7) := (rfl)

instance : NonUnitalNonAssocRing (W2Full R) where
  left_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  right_distrib a b c := by ext i; fin_cases i <;> simp <;> ring
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp

instance : SMulCommClass R (W2Full R) (W2Full R) where
  smul_comm r a b := by ext i; fin_cases i <;> simp <;> ring

instance : IsScalarTower R (W2Full R) (W2Full R) where
  smul_assoc r a b := by ext i; fin_cases i <;> simp <;> ring

variable (R) in
/-- Coordinate linear equivalence `W2Full R ≃ₗ[R] (Fin 8 → R)`. -/
def coordEquiv : W2Full R ≃ₗ[R] (Fin 8 → R) where
  toFun := W2Full.toFun
  invFun := W2Full.mk
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordEquiv_apply (x : W2Full R) : coordEquiv R x = x.toFun := (rfl)
@[simp] theorem coordEquiv_symm_apply (f : Fin 8 → R) :
    (coordEquiv R).symm f = W2Full.mk f := (rfl)

end W2Full

/-- The canonical `R`-basis `(e₁, …, e₈)` (indexed by `0, …, 7 : Fin 8`) of `W2Full R`. -/
noncomputable def w2FullBasis (R : Type*) [CommRing R] : Module.Basis (Fin 8) R (W2Full R) :=
  Module.Basis.ofEquivFun (W2Full.coordEquiv R)

@[simp]
theorem w2FullBasis_toFun {R : Type*} [CommRing R] (i j : Fin 8) :
    (w2FullBasis R i).toFun j = if i = j then 1 else 0 := by
  simp [w2FullBasis, W2Full.coordEquiv, Pi.single_apply, eq_comm]

@[simp]
theorem w2FullBasis_repr {R : Type*} [CommRing R] (x : W2Full R) (i : Fin 8) :
    (w2FullBasis R).repr x i = x.toFun i := by
  simp [w2FullBasis, Module.Basis.ofEquivFun_repr_apply]

/-! ### 5. Inclusions $S_2 \hookrightarrow W_2 \hookrightarrow W(2)$ and Kantor realization -/

section Subalgebras

variable (R : Type*) [CommRing R]

/-- Canonical non-unital `R`-algebra embedding `S2 R →ₙₐ[R] W2 R` onto the first four basis
vectors. -/
def s2ToW2 : S2 R →ₙₐ[R] W2 R where
  toFun x :=
    ⟨fun
      | ⟨0, _⟩ => x.toFun 0
      | ⟨1, _⟩ => x.toFun 1
      | ⟨2, _⟩ => x.toFun 2
      | ⟨3, _⟩ => x.toFun 3
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => 0⟩
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  map_mul' x y := by ext i; fin_cases i <;> simp

theorem s2ToW2_inj : Function.Injective (s2ToW2 R) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg (fun z : W2 R ↦ z.toFun 0) h
  · exact congrArg (fun z : W2 R ↦ z.toFun 1) h
  · exact congrArg (fun z : W2 R ↦ z.toFun 2) h
  · exact congrArg (fun z : W2 R ↦ z.toFun 3) h

@[simp]
theorem s2ToW2_basis (i : Fin 4) :
    s2ToW2 R (s2Basis R i) = w2Basis R (Fin.castAdd 2 i) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [s2ToW2]

/-- Canonical non-unital `R`-algebra embedding `W2 R →ₙₐ[R] W2Full R` onto the first six basis
vectors. -/
def w2ToW2Full : W2 R →ₙₐ[R] W2Full R where
  toFun x :=
    ⟨fun
      | ⟨0, _⟩ => x.toFun 0
      | ⟨1, _⟩ => x.toFun 1
      | ⟨2, _⟩ => x.toFun 2
      | ⟨3, _⟩ => x.toFun 3
      | ⟨4, _⟩ => x.toFun 4
      | ⟨5, _⟩ => x.toFun 5
      | ⟨6, _⟩ => 0
      | ⟨7, _⟩ => 0⟩
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  map_mul' x y := by ext i; fin_cases i <;> simp

theorem w2ToW2Full_inj : Function.Injective (w2ToW2Full R) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg (fun z : W2Full R ↦ z.toFun 0) h
  · exact congrArg (fun z : W2Full R ↦ z.toFun 1) h
  · exact congrArg (fun z : W2Full R ↦ z.toFun 2) h
  · exact congrArg (fun z : W2Full R ↦ z.toFun 3) h
  · exact congrArg (fun z : W2Full R ↦ z.toFun 4) h
  · exact congrArg (fun z : W2Full R ↦ z.toFun 5) h

@[simp]
theorem w2ToW2Full_basis (i : Fin 6) :
    w2ToW2Full R (w2Basis R i) = w2FullBasis R (Fin.castAdd 2 i) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [w2ToW2Full]

/-- Canonical non-unital `R`-algebra embedding `S2 R →ₙₐ[R] W2Full R`. -/
def s2ToW2Full : S2 R →ₙₐ[R] W2Full R :=
  (w2ToW2Full R).comp (s2ToW2 R)

theorem s2ToW2Full_inj : Function.Injective (s2ToW2Full R) :=
  (w2ToW2Full_inj R).comp (s2ToW2_inj R)

@[simp]
theorem s2ToW2Full_basis (i : Fin 4) :
    s2ToW2Full R (s2Basis R i) = w2FullBasis R (Fin.castAdd 4 i) := by
  have hcast : Fin.castAdd 2 (Fin.castAdd 2 i) = Fin.castAdd 4 i := by
    ext; simp
  simp [s2ToW2Full, hcast]

end Subalgebras

section KantorIso

private def bilinUnit (R : Type*) [CommRing R] (i j k : Fin 2) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y m ↦ if m = k then x i * y j else 0
      map_add' := fun y₁ y₂ ↦ by
        ext m; simp only [Pi.add_apply]; by_cases h : m = k <;> simp [h, mul_add]
      map_smul' := fun r y ↦ by
        ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases h : m = k <;> simp [h, mul_left_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext m; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    by_cases h : m = k <;> simp [h, add_mul]
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext m
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    by_cases h : m = k <;> simp [h, mul_assoc]

private lemma bilinUnit_apply (R : Type*) [CommRing R] (i j k : Fin 2)
    (x y : Fin 2 → R) (m : Fin 2) :
    bilinUnit R i j k x y m = if m = k then x i * y j else 0 := rfl

private def w2FullToKantorMap (R : Type*) [CommRing R] (x : W2Full R) :
    KantorAlg R (Fin 2 → R) (Pi.single 0 1) where
  toBilin :=
    x.toFun 0 • (bilinUnit R 0 0 0 - bilinUnit R 0 1 1 - bilinUnit R 1 0 1) +
    x.toFun 1 • bilinUnit R 0 0 1 +
    x.toFun 2 • (bilinUnit R 1 1 1 - bilinUnit R 0 1 0 - bilinUnit R 1 0 0) +
    x.toFun 3 • bilinUnit R 1 1 0 +
    x.toFun 4 • ((2 : R) • bilinUnit R 0 0 0 + bilinUnit R 0 1 1 + bilinUnit R 1 0 1) +
    x.toFun 5 • ((2 : R) • bilinUnit R 1 1 1 + bilinUnit R 0 1 0 + bilinUnit R 1 0 0) +
    x.toFun 6 • (bilinUnit R 0 1 0 - bilinUnit R 1 0 0) +
    x.toFun 7 • (bilinUnit R 0 1 1 - bilinUnit R 1 0 1)

private def kantorToW2FullMap (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (B : KantorAlg R (Fin 2 → R) (Pi.single 0 1)) : W2Full R :=
  let v₀ : Fin 2 → R := Pi.single 0 1
  let v₁ : Fin 2 → R := Pi.single 1 1
  let a000 := B.toBilin v₀ v₀ 0
  let a001 := B.toBilin v₀ v₀ 1
  let a010 := B.toBilin v₀ v₁ 0
  let a011 := B.toBilin v₀ v₁ 1
  let a100 := B.toBilin v₁ v₀ 0
  let a101 := B.toBilin v₁ v₀ 1
  let a110 := B.toBilin v₁ v₁ 0
  let a111 := B.toBilin v₁ v₁ 1
  let i3 : R := ⅟3
  ⟨fun
    | ⟨0, _⟩ => i3 * (a000 - (a011 + a101))
    | ⟨1, _⟩ => a001
    | ⟨2, _⟩ => i3 * (a111 - (a010 + a100))
    | ⟨3, _⟩ => a110
    | ⟨4, _⟩ => ⅟2 * (i3 * (2 * a000 + a011 + a101))
    | ⟨5, _⟩ => ⅟2 * (i3 * (2 * a111 + a010 + a100))
    | ⟨6, _⟩ => ⅟2 * (a010 - a100)
    | ⟨7, _⟩ => ⅟2 * (a011 - a101)⟩

private lemma w2FullToKantorMap_apply {R : Type*} [CommRing R] (z : W2Full R)
    (p q : Fin 2 → R) (m : Fin 2) :
    (w2FullToKantorMap R z).toBilin p q m =
      if m = 0 then
        (z.toFun 0 + 2 * z.toFun 4) * (p 0 * q 0) +
        (-z.toFun 2 + z.toFun 5 + z.toFun 6) * (p 0 * q 1) +
        (-z.toFun 2 + z.toFun 5 - z.toFun 6) * (p 1 * q 0) +
        z.toFun 3 * (p 1 * q 1)
      else
        z.toFun 1 * (p 0 * q 0) +
        (-z.toFun 0 + z.toFun 4 + z.toFun 7) * (p 0 * q 1) +
        (-z.toFun 0 + z.toFun 4 - z.toFun 7) * (p 1 * q 0) +
        (z.toFun 2 + 2 * z.toFun 5) * (p 1 * q 1) := by
  fin_cases m <;> dsimp [w2FullToKantorMap] <;> simp [bilinUnit_apply] <;> ring

/-- When `2` and `3` are invertible in `R`, `W2Full R` is canonically isomorphic to Kantor's
universal conservative algebra `KantorAlg R (Fin 2 → R) (Pi.single 0 1)` via the basis
$\{e_1,\dots,e_8\}$ expressed in matrix units $\alpha_{ij}^k$. -/
noncomputable def w2FullEquivKantorAlg (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    W2Full R ≃ₙₐ[R] KantorAlg R (Fin 2 → R) (Pi.single 0 1) where
  toFun := w2FullToKantorMap R
  invFun := kantorToW2FullMap R
  left_inv x := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    have h3 : (3 : R) * ⅟(3 : R) = 1 := mul_invOf_self 3
    ext i
    fin_cases i <;>
      dsimp [kantorToW2FullMap] <;>
      simp only [w2FullToKantorMap_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    · trans x.toFun 0
      · linear_combination x.toFun 0 * h3
      · rfl
    · trans x.toFun 1
      · ring
      · rfl
    · trans x.toFun 2
      · linear_combination x.toFun 2 * h3
      · rfl
    · trans x.toFun 3
      · ring
      · rfl
    · trans x.toFun 4
      · linear_combination (2 * ⅟(2 : R) * x.toFun 4) * h3 + x.toFun 4 * h2
      · rfl
    · trans x.toFun 5
      · linear_combination (2 * ⅟(2 : R) * x.toFun 5) * h3 + x.toFun 5 * h2
      · rfl
    · trans x.toFun 6
      · linear_combination x.toFun 6 * h2
      · rfl
    · trans x.toFun 7
      · linear_combination x.toFun 7 * h2
      · rfl
  right_inv B := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    have h3 : (3 : R) * ⅟(3 : R) = 1 := mul_invOf_self 3
    have hbasis : ∀ a b m : Fin 2,
        (w2FullToKantorMap R (kantorToW2FullMap R B)).toBilin
          (Pi.single a 1) (Pi.single b 1) m =
          B.toBilin (Pi.single a 1) (Pi.single b 1) m := by
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
        intro x
        rcases x with ⟨_ | _ | _, hx⟩
        · left; rfl
        · right; rfl
        · omega
      intro a b m
      rcases hfin2 a with rfl | rfl <;>
        rcases hfin2 b with rfl | rfl <;>
        rcases hfin2 m with rfl | rfl <;>
        simp [w2FullToKantorMap_apply, kantorToW2FullMap]
      · linear_combination
          (B.toBilin (Pi.single 0 1) (Pi.single 0 1) 0) * h3
      · linear_combination
          ((1 - ⅟(2 : R)) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 0 +
            ⅟(2 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 0) * h3 +
          (⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 1 1) 1 +
            2 * ⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 0 -
            ⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 0) * h2
      · linear_combination
          ((1 - ⅟(2 : R)) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 1 +
            ⅟(2 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 1) * h3 +
          (⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 0 1) 0 +
            2 * ⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 1 -
            ⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 1) * h2
      · linear_combination
          ((1 - ⅟(2 : R)) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 0 +
            ⅟(2 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 0) * h3 +
          (⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 1 1) 1 +
            2 * ⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 0 -
            ⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 0) * h2
      · linear_combination
          ((1 - ⅟(2 : R)) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 1 +
            ⅟(2 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 1) * h3 +
          (⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 0 1) 0 +
            2 * ⅟(3 : R) * B.toBilin (Pi.single 1 1) (Pi.single 0 1) 1 -
            ⅟(3 : R) * B.toBilin (Pi.single 0 1) (Pi.single 1 1) 1) * h2
      · linear_combination
          (B.toBilin (Pi.single 1 1) (Pi.single 1 1) 1) * h3
    apply KantorAlg.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    ext m
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [hx, hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis]
  map_mul' x y := by
    have hbasis : ∀ a b m : Fin 2,
        (w2FullToKantorMap R (x * y)).toBilin (Pi.single a 1) (Pi.single b 1) m =
          (w2FullToKantorMap R x * w2FullToKantorMap R y).toBilin
            (Pi.single a 1) (Pi.single b 1) m := by
      intro a b m
      rw [KantorAlg.mul_toBilin, kantorProd_apply]
      fin_cases a <;> fin_cases b <;> fin_cases m <;>
        simp [w2FullToKantorMap_apply] <;>
        ring
    apply KantorAlg.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    ext m
    have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [hu, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis]
  map_add' x y := by
    apply KantorAlg.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    ext m
    rw [KantorAlg.add_toBilin]
    fin_cases m <;> simp [w2FullToKantorMap_apply] <;> ring
  map_smul' r x := by
    apply KantorAlg.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    ext m
    rw [KantorAlg.smul_toBilin]
    fin_cases m <;> simp [w2FullToKantorMap_apply] <;> ring

end KantorIso

/-! ### 6. The affine group $\mathrm{Aff}_2(R)$, its Lie algebra, and group functors -/

section Aff2

/-- The $2 \times 2$ affine subgroup $\mathrm{Aff}_2(R) = \{\begin{pmatrix} 1 & x \\ 0 & t
\end{pmatrix} \mid x \in R, t \in R^\times\} \le \mathrm{GL}_2(R)$. -/
def aff2Subgroup (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    constructor <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2] <;>
      ring
  one_mem' := by simp
  inv_mem' {g} hg := by
    have hmem : g ∈ TauCeti.GL2Borel R := TauCeti.GL2Borel.mem_iff.mpr hg.2
    have h10 : ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
      TauCeti.GL2Borel.mem_iff.mp ((TauCeti.GL2Borel R).inv_mem hmem)
    have hinv := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) g.val_inv
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hinv
    have h00 : (g : Matrix (Fin 2) (Fin 2) R) 0 0 * ((g⁻¹ : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) R) 0 1 * ((g⁻¹ : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := hinv
    rw [hg.1, one_mul, h10, mul_zero, add_zero] at h00
    exact ⟨h00, h10⟩

@[simp]
theorem mem_aff2Subgroup_iff {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    g ∈ aff2Subgroup R ↔
      (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  Iff.rfl

/-- Constructor `!![1, x; 0, t]` inside `aff2Subgroup R`. -/
def aff2Mk {R : Type*} [CommRing R] (x : R) (t : Rˣ) : aff2Subgroup R :=
  ⟨TauCeti.GL2Borel.mk 1 t x, by simp⟩

@[simp]
theorem aff2Mk_apply {R : Type*} [CommRing R] (x : R) (t : Rˣ) (i j : Fin 2) :
    ((aff2Mk x t : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 else x) else (if j = 0 then 0 else (t : R)) := by
  fin_cases i <;> fin_cases j <;> simp [aff2Mk]

theorem aff2Mk_mul {R : Type*} [CommRing R] (x x' : R) (t t' : Rˣ) :
    aff2Mk x t * aff2Mk x' t' = aff2Mk (x' + x * (t' : R)) (t * t') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every element of `aff2Subgroup R` has the form `aff2Mk x t`. -/
theorem eq_aff2Mk {R : Type*} [CommRing R] (g : aff2Subgroup R) :
    ∃ (x : R) (t : Rˣ), g = aff2Mk x t := by
  let t : Rˣ := (TauCeti.GL2Borel.diag ⟨g.1, TauCeti.GL2Borel.mem_iff.mpr g.2.2⟩).2
  refine ⟨(g.1 : Matrix (Fin 2) (Fin 2) R) 0 1, t, ?_⟩
  ext i j
  have ht : (t : R) = (g.1 : Matrix (Fin 2) (Fin 2) R) 1 1 :=
    TauCeti.GL2Borel.diag_snd_val ⟨g.1, TauCeti.GL2Borel.mem_iff.mpr g.2.2⟩
  fin_cases i <;> fin_cases j <;> simp [g.2.1, g.2.2, ht]

/-- Equivalence between `aff2Subgroup R` and `TauCeti.AffineGroup R` (`Multiplicative R ⋊ Rˣ`). -/
def aff2SubgroupEquivAffineGroup (R : Type*) [CommRing R] :
    aff2Subgroup R ≃* TauCeti.AffineGroup R where
  toFun g :=
    let t := ((TauCeti.GL2Borel.diag ⟨g.1, TauCeti.GL2Borel.mem_iff.mpr g.2.2⟩).2)⁻¹
    ⟨Multiplicative.ofAdd ((t : R) * (g.1 : Matrix (Fin 2) (Fin 2) R) 0 1), t⟩
  invFun a := aff2Mk ((a.right⁻¹ : Rˣ) * a.left.toAdd) a.right⁻¹
  left_inv g := by
    rcases eq_aff2Mk g with ⟨x, t, rfl⟩
    ext i j
    have hdiag : (TauCeti.GL2Borel.diag ⟨(aff2Mk x t).1,
        TauCeti.GL2Borel.mem_iff.mpr (aff2Mk x t).2.2⟩).2 = t := by
      have hm : (aff2Mk x t).1 = TauCeti.GL2Borel.mk 1 t x := rfl
      simp [hm]
    have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast Units.mul_inv t
    fin_cases i <;> fin_cases j <;> simp [hdiag, ← mul_assoc, ht]
  right_inv a := by
    have hdiag : (TauCeti.GL2Borel.diag
        ⟨(aff2Mk ((a.right⁻¹ : Rˣ) * a.left.toAdd) a.right⁻¹).1,
        TauCeti.GL2Borel.mem_iff.mpr (aff2Mk _ _).2.2⟩).2 = a.right⁻¹ := by
      have hm : (aff2Mk ((a.right⁻¹ : Rˣ) * a.left.toAdd) a.right⁻¹).1 =
          TauCeti.GL2Borel.mk 1 a.right⁻¹ ((a.right⁻¹ : Rˣ) * a.left.toAdd) := rfl
      simp [hm]
    have ha : (a.right : R) * ((a.right⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast Units.mul_inv a.right
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      simp [hdiag, ← mul_assoc, ha]
    · apply Units.ext
      simp [hdiag]
  map_mul' g₁ g₂ := by
    rcases eq_aff2Mk g₁ with ⟨x₁, t₁, rfl⟩
    rcases eq_aff2Mk g₂ with ⟨x₂, t₂, rfl⟩
    rw [aff2Mk_mul]
    have hd : ∀ (x : R) (t : Rˣ), (TauCeti.GL2Borel.diag ⟨(aff2Mk x t).1,
        TauCeti.GL2Borel.mem_iff.mpr (aff2Mk x t).2.2⟩).2 = t := fun x t ↦ by
      have hm : (aff2Mk x t).1 = TauCeti.GL2Borel.mk 1 t x := rfl
      simp [hm]
    have hinv₂ : ((t₂⁻¹ : Rˣ) : R) * (t₂ : R) = 1 := by exact_mod_cast Units.inv_mul t₂
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      simp only [hd, aff2Mk_apply, Fin.reduceEq, ↓reduceIte, SemidirectProduct.mul_left,
        toAdd_mul, TauCeti.affineAction_apply_toAdd, _root_.mul_inv_rev, Units.val_mul,
        toAdd_ofAdd]
      linear_combination (t₁⁻¹ : Rˣ) * x₁ * hinv₂
    · apply Units.ext
      simp only [hd, SemidirectProduct.mul_right, _root_.mul_inv_rev, Units.val_mul]
      ring

private def aff2Map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    aff2Subgroup R →* aff2Subgroup S where
  toFun g := ⟨Matrix.GeneralLinearGroup.map φ g.1,
    by simp [g.2.1], by simp [g.2.2]⟩
  map_one' := by ext i j; simp
  map_mul' g₁ g₂ := by ext i j; simp

open CategoryTheory in
/-- The group functor $\mathbf{Aff}_2 : \mathbf{Alg}_F \to \mathbf{Grp}$ sending a commutative
`F`-algebra `R` to `aff2Subgroup R`. -/
def aff2Functor.{v, u} (F : Type u) [Field F] : CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (aff2Subgroup R)
  map {R S} φ := GrpCat.ofHom (aff2Map φ.hom.toRingHom)
  map_id R := by
    apply GrpCat.ext
    intro g
    ext i j
    simp [aff2Map]
  map_comp {R S T} φ ψ := by
    apply GrpCat.ext
    intro g
    ext i j
    simp [aff2Map]

section LieAlg

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The $2$-dimensional affine Lie subalgebra $\mathfrak{aff}_2(F) \le \mathfrak{gl}_2(F)$ of
matrices $\begin{pmatrix} 0 & \mu \\ 0 & \lambda \end{pmatrix}$. -/
def aff2LieSubalgebra (F : Type*) [CommRing F] : LieSubalgebra F (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' r {A} ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  lie_mem' {A B} ha hb := by
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

end LieAlg

end Aff2

end Papers.arxiv_2301_00388
