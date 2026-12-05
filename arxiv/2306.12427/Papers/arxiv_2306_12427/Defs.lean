module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Denis Zelent,
"Transitivity of implicative aBE algebras", arXiv:2306.12427 (v1),
https://arxiv.org/abs/2306.12427v1 (DOI: 10.17951/a.2022.76.2.55-58;
Ann. Univ. Mariae Curie-Sklodowska Sect. A 76(2), 55-58, 2023).
Original paper copyright (c) 2023 Denis Zelent, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra

/-!
# Implicative aBE Algebras and the Transitivity Property

This module formalizes antisymmetric BE algebras (`Papers.arxiv_2306_12427.ABEAlgebra`),
implicative aBE algebras (`Papers.arxiv_2306_12427.ImplicativeABEAlgebra`), the implicativity
predicate (`Papers.arxiv_2306_12427.BEAlgebra.IsImplicative`), and the implication-transitivity
property (`Papers.arxiv_2306_12427.BEAlgebra.IsImpTransitive`) on BE algebras. It establishes
the exact six-axiom characterization of implicative aBE algebras
(`Papers.arxiv_2306_12427.ImplicativeABEAlgebra.equivImpAxioms`), the partial order induced on an
aBE algebra by implication transitivity
(`Papers.arxiv_2306_12427.ABEAlgebra.toPartialOrderOfIsImpTransitive`), and canonical models
arising from Boolean algebras
(`Papers.arxiv_2306_12427.BooleanAlgebra.toImplicativeABEAlgebra`) and `Bool`
(`Papers.arxiv_2306_12427.Bool.instABEAlgebra`,
`Papers.arxiv_2306_12427.Bool.instImplicativeABEAlgebra`).

## Main declarations

- `Papers.arxiv_2306_12427.BEAlgebra.ofImp`: constructor building a `_root_.BEAlgebra` structure
  directly from a designated element `1` and binary implication satisfying the four BE axioms,
  equipping the carrier with `x ≤ y ↔ imp x y = 1`.
- `Papers.arxiv_2306_12427.BEAlgebra.IsImplicative`,
  `Papers.arxiv_2306_12427.BEAlgebra.isImplicative_iff`: contraction (implicativity) predicate
  `∀ x y, (x → y) → x = x` on a BE algebra.
- `Papers.arxiv_2306_12427.BEAlgebra.IsImpTransitive`,
  `Papers.arxiv_2306_12427.BEAlgebra.isImpTransitive_iff`,
  `Papers.arxiv_2306_12427.BEAlgebra.isImpTransitive_iff_le_trans`: implication-transitivity
  property `∀ x y z, x → y = 1 → y → z = 1 → x → z = 1` and its equivalence with transitivity of
  `≤`.
- `Papers.arxiv_2306_12427.ABEAlgebra`, `Papers.arxiv_2306_12427.ABEAlgebra.le_antisymm`,
  `Papers.arxiv_2306_12427.ABEAlgebra.eq_or_imp_ne_one_or_imp_ne_one`,
  `Papers.arxiv_2306_12427.ABEAlgebra.toPartialOrderOfIsImpTransitive`,
  `Papers.arxiv_2306_12427.ABEAlgebra.ofImp`: antisymmetric BE algebras, order antisymmetry,
  contrapositive three-way disjunction, induced `PartialOrder` under implication transitivity, and
  direct constructor from `(1, →)`.
- `Papers.arxiv_2306_12427.ImplicativeABEAlgebra`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.imp_contraction`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.isImplicative`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.nonempty`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.ofImp`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.equivImpAxioms`: implicative aBE algebras and
  their bundled equivalence with six-axiom `(1, →)` structures.
- `Papers.arxiv_2306_12427.BooleanAlgebra.toImplicativeABEAlgebra`,
  `Papers.arxiv_2306_12427.Bool.instABEAlgebra`,
  `Papers.arxiv_2306_12427.Bool.instImplicativeABEAlgebra`: canonical Boolean algebra bridge and
  scoped `Bool` instances.

## Source correspondence

Corresponds to Denis Zelent, *"Transitivity of implicative aBE algebras"*, `arXiv:2306.12427v1`
(`main.tex`, lines 68–96):

- Definition 1 (`\label{bckdef}`, with axioms `\label{bckdef1}`–`\label{bckdef6}`):
  `Papers.arxiv_2306_12427.BEAlgebra.ofImp` (`\label{bckdef1}`–`\label{bckdef4}`),
  `Papers.arxiv_2306_12427.BEAlgebra.IsImplicative`,
  `ABEAlgebra` and `ABEAlgebra.imp_antisymm`, `ABEAlgebra.eq_or_imp_ne_one_or_imp_ne_one`
  (contrapositive of `\label{bckdef5}`, `main.tex` lines 110–111),
  `Papers.arxiv_2306_12427.ABEAlgebra.ofImp` (`\label{bckdef1}`–`\label{bckdef5}`),
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra` and
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.imp_contraction`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.nonempty`,
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.ofImp`, and
  `Papers.arxiv_2306_12427.ImplicativeABEAlgebra.equivImpAxioms`
  (`\label{bckdef1}`–`\label{bckdef6}`).
- Definition 2 (`main.tex`, lines 90–95, transitivity property):
  `Papers.arxiv_2306_12427.BEAlgebra.IsImpTransitive`,
  `Papers.arxiv_2306_12427.BEAlgebra.isImpTransitive_iff_le_trans`, and
  `Papers.arxiv_2306_12427.ABEAlgebra.toPartialOrderOfIsImpTransitive`.
- Canonical models: `Papers.arxiv_2306_12427.BooleanAlgebra.toImplicativeABEAlgebra`,
  `Papers.arxiv_2306_12427.Bool.instABEAlgebra`, and
  `Papers.arxiv_2306_12427.Bool.instImplicativeABEAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12427

open _root_.BEAlgebra

namespace BEAlgebra

/-- Construct a `_root_.BEAlgebra` structure on `X` directly from a designated element `one : X` and
a binary operation `imp : X → X → X` satisfying left unit, right top absorption, reflexivity, and
exchange, with induced relation `x ≤ y ↔ imp x y = one`. -/
@[instance_reducible]
def ofImp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z)) :
    _root_.BEAlgebra X where
  toOne := ⟨one⟩
  toLE := ⟨fun x y ↦ imp x y = one⟩
  imp := imp
  imp_self := imp_self
  imp_one := imp_one
  one_imp := one_imp
  imp_left_comm := imp_left_comm
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- Evaluation of `1` in `BEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_one {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z)) :
    @One.one X (ofImp one imp one_imp imp_one imp_self imp_left_comm).toOne = one :=
  rfl

/-- Evaluation of `imp` in `BEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_imp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z)) (x y : X) :
    @_root_.BEAlgebra.imp X (ofImp one imp one_imp imp_one imp_self imp_left_comm) x y = imp x y :=
  rfl

/-- Characterization of `≤` in `BEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_le_iff {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z)) (x y : X) :
    @LE.le X (ofImp one imp one_imp imp_one imp_self imp_left_comm).toLE x y ↔
      imp x y = one :=
  Iff.rfl

/-- A BE algebra is *implicative* if it satisfies the contraction identity $(x \to y) \to x = x$
for all $x, y$. -/
def IsImplicative (X : Type*) [_root_.BEAlgebra X] : Prop :=
  ∀ x y : X, imp (imp x y) x = x

/-- Definitional unfolding of `BEAlgebra.IsImplicative`. -/
theorem isImplicative_def (X : Type*) [_root_.BEAlgebra X] :
    IsImplicative X = ∀ x y : X, imp (imp x y) x = x :=
  rfl

/-- Equivalence unfolding `BEAlgebra.IsImplicative`. -/
@[simp, grind =]
theorem isImplicative_iff {X : Type*} [_root_.BEAlgebra X] :
    IsImplicative X ↔ ∀ x y : X, imp (imp x y) x = x :=
  Iff.rfl

/-- A BE algebra satisfies the *transitivity property* if $x \to y = 1$ and $y \to z = 1$ imply
$x \to z = 1$ for all $x, y, z$. -/
def IsImpTransitive (X : Type*) [_root_.BEAlgebra X] : Prop :=
  ∀ x y z : X, imp x y = 1 → imp y z = 1 → imp x z = 1

/-- Definitional unfolding of `BEAlgebra.IsImpTransitive`. -/
theorem isImpTransitive_def (X : Type*) [_root_.BEAlgebra X] :
    IsImpTransitive X = ∀ x y z : X, imp x y = 1 → imp y z = 1 → imp x z = 1 :=
  rfl

/-- Equivalence unfolding `BEAlgebra.IsImpTransitive`. -/
@[simp, grind =]
theorem isImpTransitive_iff {X : Type*} [_root_.BEAlgebra X] :
    IsImpTransitive X ↔ ∀ x y z : X, imp x y = 1 → imp y z = 1 → imp x z = 1 :=
  Iff.rfl

/-- A BE algebra satisfies the implication-transitivity property if and only if its induced
relation `≤` is transitive. -/
theorem isImpTransitive_iff_le_trans {X : Type*} [_root_.BEAlgebra X] :
    IsImpTransitive X ↔ ∀ x y z : X, x ≤ y → y ≤ z → x ≤ z := by
  simp only [isImpTransitive_iff, _root_.BEAlgebra.le_iff_imp_eq_one]

end BEAlgebra

/-- An *antisymmetric BE algebra* (*aBE algebra*) is a BE algebra $(X, \to, 1)$ satisfying
implication antisymmetry: if $x \to y = 1$ and $y \to x = 1$, then $x = y$. -/
class ABEAlgebra (X : Type*) extends _root_.BEAlgebra X where
  /-- Antisymmetry of implication: if $x \to y = 1$ and $y \to x = 1$, then $x = y$. -/
  imp_antisymm {x y : X} : imp x y = 1 → imp y x = 1 → x = y

namespace ABEAlgebra

open _root_.BEAlgebra

/-- Extensionality for `ABEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ABEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact _root_.BEAlgebra.ext h1 himp

/-- Antisymmetry of the induced relation `≤` in an aBE algebra: $x \le y$ and $y \le x$ imply
$x = y$. -/
theorem le_antisymm {X : Type*} [ABEAlgebra X] {x y : X} (hxy : x ≤ y) (hyx : y ≤ x) :
    x = y :=
  imp_antisymm ((le_iff_imp_eq_one x y).1 hxy) ((le_iff_imp_eq_one y x).1 hyx)

/-- Contrapositive disjunction of implication antisymmetry in an aBE algebra: for any $x, y$,
either $x = y$, or $x \to y \neq 1$, or $y \to x \neq 1$. -/
theorem eq_or_imp_ne_one_or_imp_ne_one {X : Type*} [ABEAlgebra X] (x y : X) :
    x = y ∨ imp x y ≠ 1 ∨ imp y x ≠ 1 := by
  by_cases hxy : imp x y = 1
  · by_cases hyx : imp y x = 1
    · exact Or.inl (imp_antisymm hxy hyx)
    · exact Or.inr (Or.inr hyx)
  · exact Or.inr (Or.inl hxy)

/-- Canonical `PartialOrder` on an aBE algebra satisfying the transitivity property, sharing `LE`
definitionally with the underlying BE algebra. -/
@[instance_reducible]
def toPartialOrderOfIsImpTransitive {X : Type*} [A : ABEAlgebra X]
    (h : BEAlgebra.IsImpTransitive X) : PartialOrder X where
  toLE := A.toLE
  le_refl := _root_.BEAlgebra.le_refl
  le_trans x y z := (BEAlgebra.isImpTransitive_iff_le_trans.1 h) x y z
  le_antisymm _ _ := ABEAlgebra.le_antisymm

/-- Construct an `ABEAlgebra` structure on `X` directly from a designated element `one : X` and a
binary operation `imp : X → X → X` satisfying left unit, right top absorption, reflexivity,
exchange, and implication antisymmetry. -/
@[instance_reducible]
def ofImp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y) :
    ABEAlgebra X where
  toBEAlgebra := BEAlgebra.ofImp one imp one_imp imp_one imp_self imp_left_comm
  imp_antisymm {x y} := imp_antisymm x y

/-- Evaluation of `1` in `ABEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_one {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y) :
    @One.one X (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm).toOne =
      one :=
  rfl

/-- Evaluation of `imp` in `ABEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_imp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y) (x y : X) :
    @_root_.BEAlgebra.imp X
      (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm).toBEAlgebra x y =
      imp x y :=
  rfl

/-- Characterization of `≤` in `ABEAlgebra.ofImp`. -/
theorem ofImp_le_iff {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y) (x y : X) :
    @LE.le X (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm).toLE x y ↔
      imp x y = one :=
  Iff.rfl

end ABEAlgebra

/-- An *implicative aBE algebra* $(X, \to, 1)$ is an antisymmetric BE algebra satisfying the
contraction law $(x \to y) \to x = x$ for all $x, y \in X$. -/
class ImplicativeABEAlgebra (X : Type*) extends ABEAlgebra X where
  /-- Contraction (implicativity) law: $(x \to y) \to x = x$. -/
  imp_contraction (x y : X) : imp (imp x y) x = x

attribute [scoped simp, scoped grind =] ImplicativeABEAlgebra.imp_contraction

namespace ImplicativeABEAlgebra

open _root_.BEAlgebra

/-- Extensionality for `ImplicativeABEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeABEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact ABEAlgebra.ext h1 himp

/-- Every implicative aBE algebra satisfies `BEAlgebra.IsImplicative`. -/
theorem isImplicative (X : Type*) [ImplicativeABEAlgebra X] : BEAlgebra.IsImplicative X :=
  BEAlgebra.isImplicative_iff.2 imp_contraction

/-- The carrier of any implicative aBE algebra is nonempty, witnessed by `1`. -/
theorem nonempty (X : Type*) [ImplicativeABEAlgebra X] : Nonempty X :=
  ⟨1⟩

/-- Construct an `ImplicativeABEAlgebra` structure on `X` directly from a designated element
`one : X` and a binary operation `imp : X → X → X` satisfying left unit, right top absorption,
reflexivity, exchange, implication antisymmetry, and contraction. -/
@[instance_reducible]
def ofImp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y)
    (imp_contraction : ∀ x y, imp (imp x y) x = x) :
    ImplicativeABEAlgebra X where
  toABEAlgebra := ABEAlgebra.ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm
  imp_contraction := imp_contraction

/-- Evaluation of `1` in `ImplicativeABEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_one {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y)
    (imp_contraction : ∀ x y, imp (imp x y) x = x) :
    @One.one X
      (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm imp_contraction).toOne =
      one :=
  rfl

/-- Evaluation of `imp` in `ImplicativeABEAlgebra.ofImp`. -/
@[simp]
theorem ofImp_imp {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y)
    (imp_contraction : ∀ x y, imp (imp x y) x = x) (x y : X) :
    @_root_.BEAlgebra.imp X
      (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm
        imp_contraction).toBEAlgebra x y = imp x y :=
  rfl

/-- Characterization of `≤` in `ImplicativeABEAlgebra.ofImp`. -/
theorem ofImp_le_iff {X : Type*} (one : X) (imp : X → X → X)
    (one_imp : ∀ x, imp one x = x)
    (imp_one : ∀ x, imp x one = one)
    (imp_self : ∀ x, imp x x = one)
    (imp_left_comm : ∀ x y z, imp x (imp y z) = imp y (imp x z))
    (imp_antisymm : ∀ x y, imp x y = one → imp y x = one → x = y)
    (imp_contraction : ∀ x y, imp (imp x y) x = x) (x y : X) :
    @LE.le X
      (ofImp one imp one_imp imp_one imp_self imp_left_comm imp_antisymm imp_contraction).toLE
      x y ↔ imp x y = one :=
  Iff.rfl

/-- Bundled equivalence between `ImplicativeABEAlgebra X` structures and pairs `(1, →)` on `X`
satisfying left unit, right top absorption, reflexivity, exchange, implication antisymmetry, and
contraction. -/
def equivImpAxioms (X : Type*) :
    ImplicativeABEAlgebra X ≃
      { d : X × (X → X → X) //
        (∀ x, d.2 d.1 x = x) ∧
        (∀ x, d.2 x d.1 = d.1) ∧
        (∀ x, d.2 x x = d.1) ∧
        (∀ x y z, d.2 x (d.2 y z) = d.2 y (d.2 x z)) ∧
        (∀ x y, d.2 x y = d.1 → d.2 y x = d.1 → x = y) ∧
        (∀ x y, d.2 (d.2 x y) x = x) } where
  toFun A :=
    ⟨(@One.one X A.toOne, @_root_.BEAlgebra.imp X A.toBEAlgebra),
      @_root_.BEAlgebra.one_imp X A.toBEAlgebra,
      @_root_.BEAlgebra.imp_one X A.toBEAlgebra,
      @_root_.BEAlgebra.imp_self X A.toBEAlgebra,
      @_root_.BEAlgebra.imp_left_comm X A.toBEAlgebra,
      fun x y ↦ @ABEAlgebra.imp_antisymm X A.toABEAlgebra x y,
      @ImplicativeABEAlgebra.imp_contraction X A⟩
  invFun d :=
    ofImp d.1.1 d.1.2 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2
  left_inv A := ext rfl (fun _ _ ↦ rfl)
  right_inv d := by
    ext : 1
    exact Prod.ext rfl rfl

/-- Evaluation of `ImplicativeABEAlgebra.equivImpAxioms` on an `ImplicativeABEAlgebra` instance. -/
@[simp]
theorem equivImpAxioms_apply {X : Type*} (A : ImplicativeABEAlgebra X) :
    equivImpAxioms X A =
      ⟨(@One.one X A.toOne, @_root_.BEAlgebra.imp X A.toBEAlgebra),
        @_root_.BEAlgebra.one_imp X A.toBEAlgebra,
        @_root_.BEAlgebra.imp_one X A.toBEAlgebra,
        @_root_.BEAlgebra.imp_self X A.toBEAlgebra,
        @_root_.BEAlgebra.imp_left_comm X A.toBEAlgebra,
        fun x y ↦ @ABEAlgebra.imp_antisymm X A.toABEAlgebra x y,
        @ImplicativeABEAlgebra.imp_contraction X A⟩ :=
  rfl

/-- Evaluation of `(ImplicativeABEAlgebra.equivImpAxioms X).symm` on a six-axiom tuple. -/
@[simp]
theorem equivImpAxioms_symm_apply {X : Type*}
    (d : { d : X × (X → X → X) //
      (∀ x, d.2 d.1 x = x) ∧
      (∀ x, d.2 x d.1 = d.1) ∧
      (∀ x, d.2 x x = d.1) ∧
      (∀ x y z, d.2 x (d.2 y z) = d.2 y (d.2 x z)) ∧
      (∀ x y, d.2 x y = d.1 → d.2 y x = d.1 → x = y) ∧
      (∀ x y, d.2 (d.2 x y) x = x) }) :
    (equivImpAxioms X).symm d =
      ofImp d.1.1 d.1.2 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2 :=
  rfl

end ImplicativeABEAlgebra

namespace BooleanAlgebra

/-- Every Boolean algebra `B` canonically forms an implicative aBE algebra with top element `⊤`,
the Boolean partial order `≤`, and Heyting implication `· ⇨ ·`. -/
@[instance_reducible]
def toImplicativeABEAlgebra (B : Type*) [_root_.BooleanAlgebra B] : ImplicativeABEAlgebra B where
  toOne := ⟨⊤⟩
  toLE := inferInstance
  imp x y := x ⇨ y
  imp_self _ := himp_self
  imp_one _ := himp_top
  one_imp _ := top_himp
  imp_left_comm x y z := by
    simp only [himp_eq]
    rw [sup_assoc, sup_comm yᶜ xᶜ, ← sup_assoc]
  le_iff_imp_eq_one x y := himp_eq_top_iff.symm
  imp_antisymm {x y} hxy hyx :=
    le_antisymm (himp_eq_top_iff.1 hxy) (himp_eq_top_iff.1 hyx)
  imp_contraction x y := by
    simp only [himp_eq, compl_sup, compl_compl, inf_comm yᶜ x, sup_inf_self]

/-- Evaluation of `1` in `BooleanAlgebra.toImplicativeABEAlgebra`. -/
@[simp]
theorem toImplicativeABEAlgebra_one (B : Type*) [_root_.BooleanAlgebra B] :
    @One.one B (toImplicativeABEAlgebra B).toOne = (⊤ : B) :=
  rfl

/-- Evaluation of `imp` in `BooleanAlgebra.toImplicativeABEAlgebra`. -/
@[simp]
theorem toImplicativeABEAlgebra_imp {B : Type*} [_root_.BooleanAlgebra B] (x y : B) :
    @_root_.BEAlgebra.imp B (toImplicativeABEAlgebra B).toBEAlgebra x y = (x ⇨ y) :=
  rfl

/-- Characterization of `≤` in `BooleanAlgebra.toImplicativeABEAlgebra`. -/
@[simp]
theorem toImplicativeABEAlgebra_le_iff {B : Type*} [_root_.BooleanAlgebra B] (x y : B) :
    @LE.le B (toImplicativeABEAlgebra B).toLE x y ↔ x ≤ y :=
  Iff.rfl

end BooleanAlgebra

/-- Canonical antisymmetric BE algebra structure on `_root_.Bool`, extending
`Bool.instBEAlgebra`. -/
scoped instance Bool.instABEAlgebra : ABEAlgebra _root_.Bool where
  toBEAlgebra := inferInstance
  imp_antisymm {a b} := by
    simp only [_root_.Bool.imp_eq]
    cases a <;> cases b <;> decide

/-- Canonical implicative aBE algebra structure on `_root_.Bool`, extending
`Papers.arxiv_2306_12427.Bool.instABEAlgebra`. -/
scoped instance Bool.instImplicativeABEAlgebra :
    ImplicativeABEAlgebra _root_.Bool where
  toABEAlgebra := inferInstance
  imp_contraction a b := by
    simp only [_root_.Bool.imp_eq]
    cases a <;> cases b <;> rfl

end Papers.arxiv_2306_12427

end
