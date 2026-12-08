module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov, "A
   Complete classification of two-dimensional endo-commutative algebras over an arbitrary
   field", arXiv:2304.00491, https://arxiv.org/abs/2304.00491v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Endo-Commutative, Curled, and Zeropotent Algebras and Two-Dimensional Structure Constants

Foundational definitions and coordinate theory for two-dimensional nonassociative algebras over
arbitrary rings and fields, together with isomorphism-invariant predicates for endo-commutative,
curled, and zeropotent algebras.

1. **Algebras defined by identities**: `NonAssocRing.IsEndoCommutative`,
   `NonAssocRing.IsCurled`, and `NonAssocRing.IsZeropotent` for arbitrary nonassociative algebras,
   with transfer lemmas across multiplicative and non-unital algebra equivalences.
2. **Two-dimensional structure constants**: `NonAssocRing.StructConst2` and its coordinate
   realization `NonAssocRing.StructConst2Alg M` equipped with `NonUnitalNonAssocRing`, `Module R`,
   `IsScalarTower R`, and `SMulCommClass R` instances, basis-representation equivalence
   `StructConst2Alg.exists_iso_of_finrank_eq_two`, and the $\mathrm{GL}_2(F)$ change-of-basis
   criterion `StructConst2Alg.nonempty_iso_iff_exists_gl2`.
3. **Coordinate polynomial criteria**: the eight-equation polynomial system characterizing
   endo-commutativity (`StructConst2Alg.isEndoCommutative_iff_poly`), together with the structure
   constant criteria for curled algebras (`StructConst2Alg.isCurled_iff_of_exists_ne_zero_one` and
   `StructConst2Alg.isCurled_iff_zmod2`) and zeropotent algebras
   (`StructConst2Alg.isZeropotent_iff`).

## Main declarations

- `NonAssocRing.IsEndoCommutative`, `NonAssocRing.isEndoCommutative_iff`,
  `NonAssocRing.IsEndoCommutative.of_mulEquiv`,
  `NonAssocRing.isEndoCommutative_iff_of_mulEquiv`, `NonAssocRing.IsEndoCommutative.of_comm`
- `NonAssocRing.IsCurled`, `NonAssocRing.isCurled_iff`,
  `NonAssocRing.IsCurled.of_nonUnitalAlgEquiv`,
  `NonAssocRing.isCurled_iff_of_nonUnitalAlgEquiv`
- `NonAssocRing.IsZeropotent`, `NonAssocRing.isZeropotent_iff`,
  `NonAssocRing.IsZeropotent.isCurled`, `NonAssocRing.IsZeropotent.isEndoCommutative`,
  `NonAssocRing.IsZeropotent.of_mulEquiv`, `NonAssocRing.isZeropotent_iff_of_mulEquiv`
- `NonAssocRing.StructConst2`, `NonAssocRing.StructConst2Alg`,
  `NonAssocRing.StructConst2Alg.linearEquiv`, `NonAssocRing.StructConst2Alg.nontrivialMul_iff`,
  `NonAssocRing.StructConst2Alg.exists_iso_of_finrank_eq_two`,
  `NonAssocRing.StructConst2Alg.nonempty_iso_iff_exists_gl2`,
  `NonAssocRing.StructConst2Alg.isEndoCommutative_iff_poly`,
  `NonAssocRing.StructConst2Alg.isCurled_iff_of_exists_ne_zero_one`,
  `NonAssocRing.StructConst2Alg.isCurled_iff_zmod2`,
  `NonAssocRing.StructConst2Alg.isZeropotent_iff`
-/

public section

namespace NonAssocRing

/-! ### 1. Endo-commutative, curled, and zeropotent algebras -/

section Identities

/-- A magma or nonassociative algebra `A` is *endo-commutative* if squaring preserves products,
that is, `(x * x) * (y * y) = (x * y) * (x * y)` for all `x, y : A`. -/
def IsEndoCommutative (A : Type*) [Mul A] : Prop :=
  ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y)

@[simp, grind =]
theorem isEndoCommutative_iff {A : Type*} [Mul A] :
    IsEndoCommutative A ↔ ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y) :=
  Iff.rfl

/-- Endo-commutativity transfers along a multiplicative equivalence. -/
theorem IsEndoCommutative.of_mulEquiv {A B : Type*} [Mul A] [Mul B]
    (e : A ≃* B) (h : IsEndoCommutative A) : IsEndoCommutative B := by
  intro x y
  have h1 := congrArg e (h (e.symm x) (e.symm y))
  simp only [map_mul, MulEquiv.apply_symm_apply] at h1
  exact h1

/-- Endo-commutativity is invariant under multiplicative equivalences. -/
theorem isEndoCommutative_iff_of_mulEquiv {A B : Type*} [Mul A] [Mul B] (e : A ≃* B) :
    IsEndoCommutative A ↔ IsEndoCommutative B :=
  ⟨IsEndoCommutative.of_mulEquiv e, IsEndoCommutative.of_mulEquiv e.symm⟩

/-- Every commutative semigroup is endo-commutative. -/
theorem IsEndoCommutative.of_comm {A : Type*} [CommSemigroup A] : IsEndoCommutative A := by
  intro x y
  calc
    (x * x) * (y * y) = x * (x * (y * y)) := by rw [mul_assoc]
    _ = x * ((x * y) * y) := by rw [← mul_assoc x y y]
    _ = x * (y * (x * y)) := by rw [mul_comm (x * y) y]
    _ = (x * y) * (x * y) := by rw [← mul_assoc]

/-- An `R`-algebra `A` is *curled* if every element `x : A` is a scalar multiple of itself
under squaring, that is, `∃ r : R, x * x = r • x`. -/
def IsCurled (R A : Type*) [Mul A] [SMul R A] : Prop :=
  ∀ x : A, ∃ r : R, x * x = r • x

@[simp, grind =]
theorem isCurled_iff {R A : Type*} [Mul A] [SMul R A] :
    IsCurled R A ↔ ∀ x : A, ∃ r : R, x * x = r • x :=
  Iff.rfl

/-- Being curled transfers along a non-unital algebra equivalence. -/
theorem IsCurled.of_nonUnitalAlgEquiv {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
    [Module R A] [Module R B] (e : NonUnitalAlgEquiv R A B) (h : IsCurled R A) :
    IsCurled R B := by
  intro y
  obtain ⟨r, hr⟩ := h (e.symm y)
  refine ⟨r, ?_⟩
  have h1 := congrArg e hr
  simp only [map_mul, map_smul, NonUnitalAlgEquiv.apply_symm_apply] at h1
  exact h1

/-- Being curled is invariant under non-unital algebra equivalences. -/
theorem isCurled_iff_of_nonUnitalAlgEquiv {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
    [Module R A] [Module R B] (e : NonUnitalAlgEquiv R A B) :
    IsCurled R A ↔ IsCurled R B :=
  ⟨IsCurled.of_nonUnitalAlgEquiv e, IsCurled.of_nonUnitalAlgEquiv e.symm⟩

/-- A pointed magma `A` is *zeropotent* if `x * x = 0` for every `x : A`. -/
def IsZeropotent (A : Type*) [Zero A] [Mul A] : Prop :=
  ∀ x : A, x * x = 0

@[simp, grind =]
theorem isZeropotent_iff {A : Type*} [Zero A] [Mul A] :
    IsZeropotent A ↔ ∀ x : A, x * x = 0 :=
  Iff.rfl

/-- Every zeropotent algebra over a semiring is curled. -/
theorem IsZeropotent.isCurled {R A : Type*} [Semiring R] [AddCommMonoid A] [Mul A] [Module R A]
    (h : IsZeropotent A) : IsCurled R A :=
  fun x ↦ ⟨0, by rw [h x, zero_smul]⟩

/-- Every zeropotent non-unital nonassociative semiring is endo-commutative. -/
theorem IsZeropotent.isEndoCommutative {A : Type*} [NonUnitalNonAssocSemiring A]
    (h : IsZeropotent A) : IsEndoCommutative A := by
  intro x y
  rw [h x, h y, h (x * y), mul_zero]

/-- Zeropotency transfers along a multiplicative equivalence of pointed magmas. -/
theorem IsZeropotent.of_mulEquiv {A B : Type*} [MulZeroClass A] [MulZeroClass B]
    (e : A ≃* B) (h : IsZeropotent A) : IsZeropotent B := by
  intro y
  have h1 := congrArg e (h (e.symm y))
  simp only [map_mul, map_zero, MulEquiv.apply_symm_apply] at h1
  exact h1

/-- Zeropotency is invariant under multiplicative equivalences. -/
theorem isZeropotent_iff_of_mulEquiv {A B : Type*} [MulZeroClass A] [MulZeroClass B]
    (e : A ≃* B) : IsZeropotent A ↔ IsZeropotent B :=
  ⟨IsZeropotent.of_mulEquiv e, IsZeropotent.of_mulEquiv e.symm⟩

end Identities

/-! ### 2. Two-dimensional structure constant matrices and coordinate algebras -/

section StructConst2

/-- A $2 \times 4$ matrix of structure constants
$\begin{pmatrix} a_1 & a_2 & a_3 & a_4 \\ b_1 & b_2 & b_3 & b_4 \end{pmatrix}$
over a ring `R`, defining a multiplication on a rank-two free `R`-module with basis
$\{e_1, e_2\}$ by $e_1^2 = a_1 e_1 + b_1 e_2$, $e_1 e_2 = a_2 e_1 + b_2 e_2$,
$e_2 e_1 = a_3 e_1 + b_3 e_2$, and $e_2^2 = a_4 e_1 + b_4 e_2$. -/
@[ext]
structure StructConst2 (R : Type*) where
  /-- Structure constant $a_{11}^1$. -/
  a₁ : R
  /-- Structure constant $a_{12}^1$. -/
  a₂ : R
  /-- Structure constant $a_{21}^1$. -/
  a₃ : R
  /-- Structure constant $a_{22}^1$. -/
  a₄ : R
  /-- Structure constant $a_{11}^2$. -/
  b₁ : R
  /-- Structure constant $a_{12}^2$. -/
  b₂ : R
  /-- Structure constant $a_{21}^2$. -/
  b₃ : R
  /-- Structure constant $a_{22}^2$. -/
  b₄ : R

/-- The zero structure constant matrix over `R`. -/
instance {R : Type*} [Zero R] : Zero (StructConst2 R) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] theorem StructConst2.zero_a₁ {R : Type*} [Zero R] : (0 : StructConst2 R).a₁ = 0 := rfl

@[simp] theorem StructConst2.zero_a₂ {R : Type*} [Zero R] : (0 : StructConst2 R).a₂ = 0 := rfl

@[simp] theorem StructConst2.zero_a₃ {R : Type*} [Zero R] : (0 : StructConst2 R).a₃ = 0 := rfl

@[simp] theorem StructConst2.zero_a₄ {R : Type*} [Zero R] : (0 : StructConst2 R).a₄ = 0 := rfl

@[simp] theorem StructConst2.zero_b₁ {R : Type*} [Zero R] : (0 : StructConst2 R).b₁ = 0 := rfl

@[simp] theorem StructConst2.zero_b₂ {R : Type*} [Zero R] : (0 : StructConst2 R).b₂ = 0 := rfl

@[simp] theorem StructConst2.zero_b₃ {R : Type*} [Zero R] : (0 : StructConst2 R).b₃ = 0 := rfl

@[simp] theorem StructConst2.zero_b₄ {R : Type*} [Zero R] : (0 : StructConst2 R).b₄ = 0 := rfl

/-- The coordinate two-dimensional `R`-algebra determined by a $2 \times 4$ structure constant
matrix `M : StructConst2 R`. -/
@[ext]
structure StructConst2Alg {R : Type*} (_M : StructConst2 R) where
  /-- First coordinate with respect to the canonical basis $\{e_1, e_2\}$. -/
  fst : R
  /-- Second coordinate with respect to the canonical basis $\{e_1, e_2\}$. -/
  snd : R

namespace StructConst2Alg

section RingOps

variable {R : Type*} [CommRing R] {M : StructConst2 R}

instance : Zero (StructConst2Alg M) where
  zero := ⟨0, 0⟩

instance : Inhabited (StructConst2Alg M) where
  default := 0

instance : Add (StructConst2Alg M) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

instance : Neg (StructConst2Alg M) where
  neg x := ⟨-x.fst, -x.snd⟩

instance : Sub (StructConst2Alg M) where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩

instance : SMul ℕ (StructConst2Alg M) where
  smul n x := ⟨n • x.fst, n • x.snd⟩

instance : SMul ℤ (StructConst2Alg M) where
  smul n x := ⟨n • x.fst, n • x.snd⟩

instance : SMul R (StructConst2Alg M) where
  smul r x := ⟨r * x.fst, r * x.snd⟩

instance : Mul (StructConst2Alg M) where
  mul x y :=
    ⟨M.a₁ * x.fst * y.fst + M.a₂ * x.fst * y.snd + M.a₃ * x.snd * y.fst + M.a₄ * x.snd * y.snd,
     M.b₁ * x.fst * y.fst + M.b₂ * x.fst * y.snd + M.b₃ * x.snd * y.fst + M.b₄ * x.snd * y.snd⟩

@[simp] theorem zero_fst : (0 : StructConst2Alg M).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : StructConst2Alg M).snd = 0 := rfl

@[simp] theorem add_fst (x y : StructConst2Alg M) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd (x y : StructConst2Alg M) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem neg_fst (x : StructConst2Alg M) : (-x).fst = -x.fst := rfl

@[simp] theorem neg_snd (x : StructConst2Alg M) : (-x).snd = -x.snd := rfl

@[simp] theorem sub_fst (x y : StructConst2Alg M) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd (x y : StructConst2Alg M) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem smul_fst (r : R) (x : StructConst2Alg M) : (r • x).fst = r * x.fst := rfl

@[simp] theorem smul_snd (r : R) (x : StructConst2Alg M) : (r • x).snd = r * x.snd := rfl

@[simp]
theorem mul_fst (x y : StructConst2Alg M) :
    (x * y).fst = M.a₁ * x.fst * y.fst + M.a₂ * x.fst * y.snd +
      M.a₃ * x.snd * y.fst + M.a₄ * x.snd * y.snd :=
  rfl

@[simp]
theorem mul_snd (x y : StructConst2Alg M) :
    (x * y).snd = M.b₁ * x.fst * y.fst + M.b₂ * x.fst * y.snd +
      M.b₃ * x.snd * y.fst + M.b₄ * x.snd * y.snd :=
  rfl

@[simp] theorem nsmul_fst (n : ℕ) (x : StructConst2Alg M) : (n • x).fst = n • x.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (x : StructConst2Alg M) : (n • x).snd = n • x.snd := rfl

@[simp] theorem zsmul_fst (n : ℤ) (x : StructConst2Alg M) : (n • x).fst = n • x.fst := rfl

@[simp] theorem zsmul_snd (n : ℤ) (x : StructConst2Alg M) : (n • x).snd = n • x.snd := rfl

instance instAddCommGroup : AddCommGroup (StructConst2Alg M) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance instModule : Module R (StructConst2Alg M) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (StructConst2Alg M) where
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

instance instIsScalarTower : IsScalarTower R (StructConst2Alg M) (StructConst2Alg M) where
  smul_assoc r a b := by ext <;> simp <;> ring

instance instSMulCommClass : SMulCommClass R (StructConst2Alg M) (StructConst2Alg M) where
  smul_comm r a b := by ext <;> simp <;> ring

/-- Canonical `R`-linear equivalence between `R × R` and `StructConst2Alg M`. -/
@[expose]
def linearEquiv : (R × R) ≃ₗ[R] StructConst2Alg M where
  toFun p := ⟨p.1, p.2⟩
  invFun x := (x.fst, x.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem linearEquiv_apply (p : R × R) : linearEquiv (M := M) p = ⟨p.1, p.2⟩ :=
  rfl

@[simp]
theorem linearEquiv_symm_apply (x : StructConst2Alg M) :
    (linearEquiv (M := M)).symm x = (x.fst, x.snd) :=
  rfl

/-- `StructConst2Alg M` has non-zero multiplication if and only if `M ≠ 0`. -/
theorem nontrivialMul_iff : (∃ x y : StructConst2Alg M, x * y ≠ 0) ↔ M ≠ 0 := by
  constructor
  · rintro ⟨x, y, hxy⟩ hM
    apply hxy
    subst hM
    ext <;> simp
  · intro hM
    by_contra! hall
    apply hM
    have h11 := hall ⟨1, 0⟩ ⟨1, 0⟩
    have h12 := hall ⟨1, 0⟩ ⟨0, 1⟩
    have h21 := hall ⟨0, 1⟩ ⟨1, 0⟩
    have h22 := hall ⟨0, 1⟩ ⟨0, 1⟩
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd, zero_fst, zero_snd,
      mul_one, mul_zero, add_zero, zero_add] at h11 h12 h21 h22
    ext <;> simp [h11.1, h12.1, h21.1, h22.1, h11.2, h12.2, h21.2, h22.2]

end RingOps

/-! ### 3. Basis representation and $\mathrm{GL}_2(F)$ equivalence over a field -/

section FieldTheory

variable {F : Type*} [Field F]

/-- Every two-dimensional nonassociative `F`-algebra is isomorphic to `StructConst2Alg M`
for some $2 \times 4$ structure constant matrix `M : StructConst2 F`. -/
theorem exists_iso_of_finrank_eq_two {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2) :
    ∃ (M : StructConst2 F), Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg M)) := by
  let b : Module.Basis (Fin 2) F A := Module.finBasisOfFinrankEq F A hdim
  let M : StructConst2 F :=
    { a₁ := b.repr (b 0 * b 0) 0
      a₂ := b.repr (b 0 * b 1) 0
      a₃ := b.repr (b 1 * b 0) 0
      a₄ := b.repr (b 1 * b 1) 0
      b₁ := b.repr (b 0 * b 0) 1
      b₂ := b.repr (b 0 * b 1) 1
      b₃ := b.repr (b 1 * b 0) 1
      b₄ := b.repr (b 1 * b 1) 1 }
  refine ⟨M, ⟨?_⟩⟩
  have hcoord : ∀ x : A, x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
    intro x
    have hx := b.sum_repr x
    rw [Fin.sum_univ_two] at hx
    exact hx.symm
  refine
    { toFun := fun x ↦ ⟨b.repr x 0, b.repr x 1⟩
      invFun := fun p ↦ p.fst • b 0 + p.snd • b 1
      left_inv := fun x ↦ (hcoord x).symm
      right_inv := fun p ↦ by
        ext <;> simp [map_add, map_smul, b.repr_self]
      map_mul' := fun x y ↦ by
        have hxy : x * y =
            (b.repr x 0 * b.repr y 0) • (b 0 * b 0) +
            (b.repr x 0 * b.repr y 1) • (b 0 * b 1) +
            (b.repr x 1 * b.repr y 0) • (b 1 * b 0) +
            (b.repr x 1 * b.repr y 1) • (b 1 * b 1) := by
          conv_lhs => rw [hcoord x, hcoord y]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          simp only [mul_comm (b.repr y _)]
          abel
        ext <;>
        · rw [hxy]
          simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            mul_fst, mul_snd, M]
          ring
      map_add' := fun x y ↦ by ext <;> simp [map_add]
      map_smul' := fun r x ↦ by ext <;> simp [map_smul] }

/-- Explicit $\mathrm{GL}_2(F)$ change-of-basis criterion for isomorphism between two
two-dimensional coordinate algebras `StructConst2Alg M` and `StructConst2Alg M'`.
Here `p, q, r, s` are the coordinates of the new basis vectors `e₁' = ⟨p, q⟩` and
`e₂' = ⟨r, s⟩` in `StructConst2Alg M`. -/
theorem nonempty_iso_iff_exists_gl2 (M M' : StructConst2 F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M')) ↔
      ∃ p q r s : F, p * s - q * r ≠ 0 ∧
        M'.a₁ * p + M'.b₁ * r =
          M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q ∧
        M'.a₁ * q + M'.b₁ * s =
          M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q ∧
        M'.a₂ * p + M'.b₂ * r =
          M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s ∧
        M'.a₂ * q + M'.b₂ * s =
          M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s ∧
        M'.a₃ * p + M'.b₃ * r =
          M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q ∧
        M'.a₃ * q + M'.b₃ * s =
          M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q ∧
        M'.a₄ * p + M'.b₄ * r =
          M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s ∧
        M'.a₄ * q + M'.b₄ * s =
          M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨p, q, r, s, hpq, hrs⟩ :
        ∃ p q r s : F, e.symm ⟨1, 0⟩ = ⟨p, q⟩ ∧ e.symm ⟨0, 1⟩ = ⟨r, s⟩ :=
      ⟨(e.symm ⟨1, 0⟩).fst, (e.symm ⟨1, 0⟩).snd, (e.symm ⟨0, 1⟩).fst, (e.symm ⟨0, 1⟩).snd,
        rfl, rfl⟩
    refine ⟨p, q, r, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hdet
      have hpq0 : p = 0 ∧ q = 0 := by
        have hcomb1 : e.symm (s • (⟨1, 0⟩ : StructConst2Alg M') - q • ⟨0, 1⟩) = 0 := by
          simp only [map_sub, map_smul, hpq, hrs]
          ext
          · simp only [sub_fst, smul_fst, zero_fst]
            linear_combination hdet
          · simp only [sub_snd, smul_snd, zero_snd]
            ring
        have hcomb1' := congrArg e hcomb1
        simp only [NonUnitalAlgEquiv.apply_symm_apply, map_zero, StructConst2Alg.ext_iff,
          sub_fst, sub_snd, smul_fst, smul_snd, mul_one, mul_zero, sub_zero, zero_sub,
          neg_eq_zero, zero_fst, zero_snd] at hcomb1'
        have hcomb2 : e.symm (r • (⟨1, 0⟩ : StructConst2Alg M') - p • ⟨0, 1⟩) = 0 := by
          simp only [map_sub, map_smul, hpq, hrs]
          ext
          · simp only [sub_fst, smul_fst, zero_fst]
            ring
          · simp only [sub_snd, smul_snd, zero_snd]
            linear_combination -hdet
        have hcomb2' := congrArg e hcomb2
        simp only [NonUnitalAlgEquiv.apply_symm_apply, map_zero, StructConst2Alg.ext_iff,
          sub_fst, sub_snd, smul_fst, smul_snd, mul_one, mul_zero, sub_zero, zero_sub,
          neg_eq_zero, zero_fst, zero_snd] at hcomb2'
        exact ⟨hcomb2'.2, hcomb1'.2⟩
      have hv1 : e.symm ⟨1, 0⟩ = 0 := by
        rw [hpq]
        ext <;> simp [hpq0.1, hpq0.2]
      have h0 := congrArg e hv1
      simp only [NonUnitalAlgEquiv.apply_symm_apply, map_zero,
        StructConst2Alg.ext_iff, zero_fst] at h0
      exact one_ne_zero h0.1
    all_goals
      have h11 := congrArg e.symm
        (show (⟨1, 0⟩ : StructConst2Alg M') * ⟨1, 0⟩ = ⟨M'.a₁, M'.b₁⟩ by ext <;> simp)
      have h12 := congrArg e.symm
        (show (⟨1, 0⟩ : StructConst2Alg M') * ⟨0, 1⟩ = ⟨M'.a₂, M'.b₂⟩ by ext <;> simp)
      have h21 := congrArg e.symm
        (show (⟨0, 1⟩ : StructConst2Alg M') * ⟨1, 0⟩ = ⟨M'.a₃, M'.b₃⟩ by ext <;> simp)
      have h22 := congrArg e.symm
        (show (⟨0, 1⟩ : StructConst2Alg M') * ⟨0, 1⟩ = ⟨M'.a₄, M'.b₄⟩ by ext <;> simp)
      have hbasis : ∀ u : StructConst2Alg M',
          e.symm u = ⟨p * u.fst + r * u.snd, q * u.fst + s * u.snd⟩ := by
        intro u
        have hu : u = u.fst • (⟨1, 0⟩ : StructConst2Alg M') + u.snd • ⟨0, 1⟩ := by
          ext <;> simp
        conv_lhs => rw [hu]
        simp only [map_add, map_smul, hpq, hrs]
        ext <;> simp <;> ring
      simp only [map_mul] at h11 h12 h21 h22
      simp only [hbasis] at h11 h12 h21 h22
      have h11f := congrArg StructConst2Alg.fst h11
      have h11s := congrArg StructConst2Alg.snd h11
      have h12f := congrArg StructConst2Alg.fst h12
      have h12s := congrArg StructConst2Alg.snd h12
      have h21f := congrArg StructConst2Alg.fst h21
      have h21s := congrArg StructConst2Alg.snd h21
      have h22f := congrArg StructConst2Alg.fst h22
      have h22s := congrArg StructConst2Alg.snd h22
      simp only [mul_fst, mul_snd] at h11f h11s h12f h12s h21f h21s h22f h22s
      first
      | linear_combination h11f.symm
      | linear_combination h11s.symm
      | linear_combination h12f.symm
      | linear_combination h12s.symm
      | linear_combination h21f.symm
      | linear_combination h21s.symm
      | linear_combination h22f.symm
      | linear_combination h22s.symm
  · rintro ⟨p, q, r, s, hdet, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩
    obtain ⟨d, hd⟩ : ∃ d : F, d * (p * s - q * r) = 1 :=
      ⟨(p * s - q * r)⁻¹, inv_mul_cancel₀ hdet⟩
    refine ⟨
      { toFun := fun x ↦ ⟨d * (s * x.fst - r * x.snd), d * (-q * x.fst + p * x.snd)⟩
        invFun := fun u ↦ ⟨p * u.fst + r * u.snd, q * u.fst + s * u.snd⟩
        left_inv := fun x ↦ by
          ext
          · simp only
            linear_combination x.fst * hd
          · simp only
            linear_combination x.snd * hd
        right_inv := fun u ↦ by
          ext
          · simp only
            linear_combination u.fst * hd
          · simp only
            linear_combination u.snd * hd
        map_mul' := fun x y ↦ by
          have hinv_inj : Function.Injective
              (fun u : StructConst2Alg M' ↦
                (⟨p * u.fst + r * u.snd, q * u.fst + s * u.snd⟩ : StructConst2Alg M)) := by
            intro u₁ u₂ hu
            have h1 := congrArg StructConst2Alg.fst hu
            have h2 := congrArg StructConst2Alg.snd hu
            simp only at h1 h2
            ext
            · linear_combination d * s * h1 - d * r * h2 - (u₁.fst - u₂.fst) * hd
            · linear_combination -d * q * h1 + d * p * h2 - (u₁.snd - u₂.snd) * hd
          apply hinv_inj
          ext
          · simp only [mul_fst, mul_snd]
            have h0 : (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₁ * p + M'.b₁ * r -
                    (M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q)) +
                (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₂ * p + M'.b₂ * r -
                    (M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s)) +
                (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₃ * p + M'.b₃ * r -
                    (M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q)) +
                (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₄ * p + M'.b₄ * r -
                    (M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s)) = 0 := by
              rw [h11f, h12f, h21f, h22f]
              ring
            have h1 : (p * (M'.a₁ * (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.a₂ * (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) +
                  M'.a₃ * (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.a₄ * (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd))) +
                r * (M'.b₁ * (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.b₂ * (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) +
                  M'.b₃ * (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.b₄ * (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)))) -
                (M.a₁ * x.fst * y.fst + M.a₂ * x.fst * y.snd +
                  M.a₃ * x.snd * y.fst + M.a₄ * x.snd * y.snd) =
                (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₁ * p + M'.b₁ * r) +
                (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₂ * p + M'.b₂ * r) +
                (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₃ * p + M'.b₃ * r) +
                (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₄ * p + M'.b₄ * r) -
                (M.a₁ * x.fst * y.fst + M.a₂ * x.fst * y.snd +
                  M.a₃ * x.snd * y.fst + M.a₄ * x.snd * y.snd) := by ring
            linear_combination h1 - h0 -
              (M.a₁ * x.fst * y.fst + M.a₂ * x.fst * y.snd +
                M.a₃ * x.snd * y.fst + M.a₄ * x.snd * y.snd) *
              (d * (p * s - q * r) * hd)
          · simp only [mul_fst, mul_snd]
            have h0 : (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₁ * q + M'.b₁ * s -
                    (M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q)) +
                (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₂ * q + M'.b₂ * s -
                    (M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s)) +
                (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₃ * q + M'.b₃ * s -
                    (M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q)) +
                (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₄ * q + M'.b₄ * s -
                    (M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s)) = 0 := by
              rw [h11s, h12s, h21s, h22s]
              ring
            have h1 : (q * (M'.a₁ * (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.a₂ * (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) +
                  M'.a₃ * (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.a₄ * (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd))) +
                s * (M'.b₁ * (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.b₂ * (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) +
                  M'.b₃ * (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) +
                  M'.b₄ * (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)))) -
                (M.b₁ * x.fst * y.fst + M.b₂ * x.fst * y.snd +
                  M.b₃ * x.snd * y.fst + M.b₄ * x.snd * y.snd) =
                (d * (s * x.fst - r * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₁ * q + M'.b₁ * s) +
                (d * (s * x.fst - r * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₂ * q + M'.b₂ * s) +
                (d * (-q * x.fst + p * x.snd)) * (d * (s * y.fst - r * y.snd)) *
                  (M'.a₃ * q + M'.b₃ * s) +
                (d * (-q * x.fst + p * x.snd)) * (d * (-q * y.fst + p * y.snd)) *
                  (M'.a₄ * q + M'.b₄ * s) -
                (M.b₁ * x.fst * y.fst + M.b₂ * x.fst * y.snd +
                  M.b₃ * x.snd * y.fst + M.b₄ * x.snd * y.snd) := by ring
            linear_combination h1 - h0 -
              (M.b₁ * x.fst * y.fst + M.b₂ * x.fst * y.snd +
                M.b₃ * x.snd * y.fst + M.b₄ * x.snd * y.snd) *
              (d * (p * s - q * r) * hd)
        map_add' := fun x y ↦ by ext <;> simp <;> ring
        map_smul' := fun c x ↦ by ext <;> simp <;> ring }⟩

/-! ### 4. Polynomial criteria for endo-commutativity, curled, and zeropotent algebras -/

/-- Eight-equation polynomial criterion characterizing endo-commutativity of
`StructConst2Alg M` over any field `F`. -/
theorem isEndoCommutative_iff_poly (M : StructConst2 F) :
    IsEndoCommutative (StructConst2Alg M) ↔
      (M.a₁ ^ 2 * M.a₃ + M.a₁ * M.a₂ * M.b₃ + M.a₃ ^ 2 * M.b₁ + M.a₄ * M.b₁ * M.b₃) -
        (M.a₁ ^ 2 * M.a₂ + M.a₂ ^ 2 * M.b₁ + M.a₁ * M.a₃ * M.b₂ + M.a₄ * M.b₁ * M.b₂) = 0 ∧
      (M.a₁ ^ 2 * M.a₄ + M.a₁ * M.a₂ * M.b₄ + M.a₃ * M.a₄ * M.b₁ + M.a₄ * M.b₁ * M.b₄) -
        (M.a₁ * M.a₂ ^ 2 + M.a₂ ^ 2 * M.b₂ + M.a₂ * M.a₃ * M.b₂ + M.a₄ * M.b₂ ^ 2) = 0 ∧
      (M.a₁ * M.a₃ * M.a₄ + M.a₂ * M.a₃ * M.b₄ + M.a₃ * M.a₄ * M.b₃ + M.a₄ * M.b₃ * M.b₄) -
        (M.a₁ * M.a₂ * M.a₄ + M.a₂ * M.a₄ * M.b₂ + M.a₂ * M.a₃ * M.b₄ + M.a₄ * M.b₂ * M.b₄) = 0 ∧
      (M.a₁ ^ 2 * M.a₄ + M.a₂ * M.a₄ * M.b₁ + M.a₁ * M.a₃ * M.b₄ + M.a₄ * M.b₁ * M.b₄) -
        (M.a₁ * M.a₃ ^ 2 + M.a₂ * M.a₃ * M.b₃ + M.a₃ ^ 2 * M.b₃ + M.a₄ * M.b₃ ^ 2) = 0 ∧
      (M.a₁ * M.a₃ * M.b₁ + M.a₁ * M.b₂ * M.b₃ + M.a₃ * M.b₁ * M.b₃ + M.b₁ * M.b₃ * M.b₄) -
        (M.a₁ * M.a₂ * M.b₁ + M.a₂ * M.b₁ * M.b₂ + M.a₁ * M.b₂ * M.b₃ + M.b₁ * M.b₂ * M.b₄) = 0 ∧
      (M.a₁ * M.a₄ * M.b₁ + M.a₁ * M.b₂ * M.b₄ + M.a₄ * M.b₁ * M.b₃ + M.b₁ * M.b₄ ^ 2) -
        (M.a₂ ^ 2 * M.b₁ + M.a₂ * M.b₂ ^ 2 + M.a₂ * M.b₂ * M.b₃ + M.b₂ ^ 2 * M.b₄) = 0 ∧
      (M.a₃ * M.a₄ * M.b₁ + M.a₃ * M.b₂ * M.b₄ + M.a₄ * M.b₃ ^ 2 + M.b₃ * M.b₄ ^ 2) -
        (M.a₂ * M.a₄ * M.b₁ + M.a₄ * M.b₂ ^ 2 + M.a₂ * M.b₃ * M.b₄ + M.b₂ * M.b₄ ^ 2) = 0 ∧
      (M.a₁ * M.a₄ * M.b₁ + M.a₄ * M.b₁ * M.b₂ + M.a₁ * M.b₃ * M.b₄ + M.b₁ * M.b₄ ^ 2) -
        (M.a₃ ^ 2 * M.b₁ + M.a₃ * M.b₂ * M.b₃ + M.a₃ * M.b₃ ^ 2 + M.b₃ ^ 2 * M.b₄) = 0 := by
  constructor
  · intro h
    have h1001 := h ⟨1, 0⟩ ⟨0, 1⟩
    have h0110 := h ⟨0, 1⟩ ⟨1, 0⟩
    have h1110 := h ⟨1, 1⟩ ⟨1, 0⟩
    have h1101 := h ⟨1, 1⟩ ⟨0, 1⟩
    have h1011 := h ⟨1, 0⟩ ⟨1, 1⟩
    have h0111 := h ⟨0, 1⟩ ⟨1, 1⟩
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd] at h1001 h0110 h1110
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd] at h1101 h1011 h0111
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h1011.1 - h1001.1
    · linear_combination h1001.1
    · linear_combination h1101.1 - h1001.1
    · linear_combination h0110.1
    · linear_combination h0110.2 - h1110.2
    · linear_combination h1001.2
    · linear_combination h0110.2 - h0111.2
    · linear_combination h0110.2
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ x y
    ext
    · simp only [mul_fst, mul_snd]
      linear_combination
        (x.fst ^ 2 * y.fst * y.snd - x.fst * x.snd * y.fst ^ 2) * e1 +
        (x.fst ^ 2 * y.snd ^ 2 - x.fst * x.snd * y.fst * y.snd) * e2 +
        (x.fst * x.snd * y.snd ^ 2 - x.snd ^ 2 * y.fst * y.snd) * e3 +
        (x.snd ^ 2 * y.fst ^ 2 - x.fst * x.snd * y.fst * y.snd) * e4
    · simp only [mul_fst, mul_snd]
      linear_combination
        (x.fst ^ 2 * y.fst * y.snd - x.fst * x.snd * y.fst ^ 2) * e5 +
        (x.fst ^ 2 * y.snd ^ 2 - x.fst * x.snd * y.fst * y.snd) * e6 +
        (x.fst * x.snd * y.snd ^ 2 - x.snd ^ 2 * y.fst * y.snd) * e7 +
        (x.snd ^ 2 * y.fst ^ 2 - x.fst * x.snd * y.fst * y.snd) * e8

/-- Structure constant characterization of curled two-dimensional algebras over any field
`F` containing an element `c ∉ {0, 1}` (i.e., `F ≄ ZMod 2`). -/
theorem isCurled_iff_of_exists_ne_zero_one (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1) (M : StructConst2 F) :
    IsCurled F (StructConst2Alg M) ↔
      M.a₄ = 0 ∧ M.b₁ = 0 ∧ M.a₁ = M.b₂ + M.b₃ ∧ M.b₄ = M.a₂ + M.a₃ := by
  constructor
  · intro h
    obtain ⟨c, hc0, hc1⟩ := hc
    obtain ⟨l10, hl10⟩ := h ⟨1, 0⟩
    obtain ⟨l01, hl01⟩ := h ⟨0, 1⟩
    obtain ⟨l11, hl11⟩ := h ⟨1, 1⟩
    obtain ⟨l1c, hl1c⟩ := h ⟨1, c⟩
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd, smul_fst, smul_snd] at hl10 hl01
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd, smul_fst, smul_snd] at hl11 hl1c
    have hb1 : M.b₁ = 0 := by linear_combination hl10.2
    have ha4 : M.a₄ = 0 := by linear_combination hl01.1
    have hdiff1 : (M.a₁ - (M.b₂ + M.b₃)) + ((M.a₂ + M.a₃) - M.b₄) = 0 := by
      linear_combination hl11.1 - hl11.2 - ha4 + hb1
    have hdiffc : c * (((M.a₁ - (M.b₂ + M.b₃)) + c * ((M.a₂ + M.a₃) - M.b₄))) = 0 := by
      linear_combination c * hl1c.1 - hl1c.2 - c ^ 3 * ha4 + hb1
    have hdiffc' : (M.a₁ - (M.b₂ + M.b₃)) + c * ((M.a₂ + M.a₃) - M.b₄) = 0 :=
      (mul_eq_zero.mp hdiffc).resolve_left hc0
    have hsub : (c - 1) * ((M.a₂ + M.a₃) - M.b₄) = 0 := by
      linear_combination hdiffc' - hdiff1
    have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hb4 : M.b₄ = M.a₂ + M.a₃ := by
      have h0 := (mul_eq_zero.mp hsub).resolve_left hc1'
      linear_combination -h0
    have ha1 : M.a₁ = M.b₂ + M.b₃ := by
      linear_combination hdiff1 + hb4
    exact ⟨ha4, hb1, ha1, hb4⟩
  · rintro ⟨ha4, hb1, ha1, hb4⟩ x
    refine ⟨M.a₁ * x.fst + M.b₄ * x.snd, ?_⟩
    ext
    · simp only [mul_fst, smul_fst, ha4, hb4]
      ring
    · simp only [mul_snd, smul_snd, hb1, ha1]
      ring

/-- Structure constant characterization of curled two-dimensional algebras over `ZMod 2`. -/
theorem isCurled_iff_zmod2 (M : StructConst2 (ZMod 2)) :
    IsCurled (ZMod 2) (StructConst2Alg M) ↔
      M.a₄ = 0 ∧ M.b₁ = 0 ∧ M.a₁ + M.a₂ + M.a₃ = M.b₂ + M.b₃ + M.b₄ := by
  constructor
  · intro h
    obtain ⟨l10, hl10⟩ := h ⟨1, 0⟩
    obtain ⟨l01, hl01⟩ := h ⟨0, 1⟩
    obtain ⟨l11, hl11⟩ := h ⟨1, 1⟩
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd, smul_fst, smul_snd] at hl10 hl01 hl11
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hl01.1
    · linear_combination hl10.2
    · linear_combination hl11.1 - hl11.2 - hl01.1 + hl10.2
  · rintro ⟨ha4, hb1, hsum⟩ x
    rcases x with ⟨x₁, x₂⟩
    have hx1 : x₁ ^ 2 = x₁ := by fin_cases x₁ <;> rfl
    have hx2 : x₂ ^ 2 = x₂ := by fin_cases x₂ <;> rfl
    refine ⟨M.a₁ * x₁ + M.b₄ * x₂ + (M.a₂ + M.a₃ - M.b₄) * x₁ * x₂, ?_⟩
    ext
    · simp only [mul_fst, smul_fst, ha4]
      linear_combination -(M.a₂ + M.a₃ - M.b₄) * x₂ * hx1
    · simp only [mul_snd, smul_snd, hb1]
      linear_combination -(M.a₂ + M.a₃ - M.b₄) * x₁ * hx2 - x₁ * x₂ * hsum

/-- Structure constant characterization of zeropotent two-dimensional algebras over any
field `F`. -/
theorem isZeropotent_iff (M : StructConst2 F) :
    IsZeropotent (StructConst2Alg M) ↔
      M.a₁ = 0 ∧ M.a₂ + M.a₃ = 0 ∧ M.a₄ = 0 ∧
      M.b₁ = 0 ∧ M.b₂ + M.b₃ = 0 ∧ M.b₄ = 0 := by
  constructor
  · intro h
    have h10 := h ⟨1, 0⟩
    have h01 := h ⟨0, 1⟩
    have h11 := h ⟨1, 1⟩
    simp only [StructConst2Alg.ext_iff, mul_fst, mul_snd, zero_fst, zero_snd] at h10 h01 h11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h10.1
    · linear_combination h11.1 - h10.1 - h01.1
    · linear_combination h01.1
    · linear_combination h10.2
    · linear_combination h11.2 - h10.2 - h01.2
    · linear_combination h01.2
  · rintro ⟨ha1, ha23, ha4, hb1, hb23, hb4⟩ x
    ext
    · simp only [mul_fst, zero_fst, ha1, ha4]
      linear_combination x.fst * x.snd * ha23
    · simp only [mul_snd, zero_snd, hb1, hb4]
      linear_combination x.fst * x.snd * hb23

end FieldTheory

end StructConst2Alg

end StructConst2

end NonAssocRing
