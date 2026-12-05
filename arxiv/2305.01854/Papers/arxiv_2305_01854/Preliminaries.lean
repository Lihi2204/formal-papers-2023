module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Haak, "The free Eggert-operad and an
   operadic description of groups", arXiv:2305.01854 (v1), https://arxiv.org/abs/2305.01854v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_01854/README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Preliminaries on Biindexed Sets, Preoperads, and Eggert-Operads

This module formalizes the foundational definitions, examples, and structural properties of
biindexed sets, set-preoperads, Eggert-operads, morphisms, and operad algebras in Lean with
standard axioms, following Section 1 of Roman Haak, *"The free Eggert-operad and an operadic
description of groups"* (`arXiv:2305.01854v1`).

Composition in categories, preoperads, and morphism spaces is written in left-to-right diagram
order `f · g` (`comp f g`, `seq f g`), matching the conventions of Eggert and Haak. Morphisms of
biindexed sets, preoperads, and Eggert-operads are universe-polymorphic across two universes `u`
and `v` so that small operads (such as `map0Op` in `Type 0`) map natively into `end0Operad M` for
any carrier `M : Type v` without universe lifting.

## Main declarations

- `Papers.arxiv_2305_01854.Tuple`, `Papers.arxiv_2305_01854.tupleAppend`,
  `Papers.arxiv_2305_01854.tupleOneEquiv`: finite tuples `Fin m → M`, concatenation, and
  canonical identifications for arities `0` and `1`.
- `Papers.arxiv_2305_01854.BiindexedSet`, `Papers.arxiv_2305_01854.BiindexedHom`: biindexed
  sets `(X, s_X, t_X)`, fibers, fibered product `btimes` and square `btimesSq`, indexed family
  construction `ofIndexed`, and source- and target-preserving maps.
- `Papers.arxiv_2305_01854.Preoperad`: set-preoperads as strict monoidal categories on object
  monoid `(ℕ, +)`, together with genuine `CategoryTheory.Category` and
  `CategoryTheory.MonoidalCategory` instances on `Preoperad.Obj` and a strict `Monoid` instance on
  the total biindexed carrier `Preoperad.toBiindexedSet.Carrier`.
- `Papers.arxiv_2305_01854.map0`, `Papers.arxiv_2305_01854.Preoperad.op`,
  `Papers.arxiv_2305_01854.map0Op`, `Papers.arxiv_2305_01854.end0`: finite-map preoperad,
  opposite preoperad, and endomorphism preoperad of a type `M`.
- `Papers.arxiv_2305_01854.PreoperadHom`: morphisms of preoperads (identity-on-objects strict
  monoidal functors), inducing `CategoryTheory.Functor.Monoidal` instances.
- `Papers.arxiv_2305_01854.seMap`, `Papers.arxiv_2305_01854.sePerm`,
  `Papers.arxiv_2305_01854.heMap`, `Papers.arxiv_2305_01854.Preoperad.tensorPow`: block-swap
  maps, modular reduction maps, and iterated monoidal powers.
- `Papers.arxiv_2305_01854.EggertOperad`, `Papers.arxiv_2305_01854.end0Operad`,
  `Papers.arxiv_2305_01854.EggertOperadHom`, `Papers.arxiv_2305_01854.OperadAlgebra`:
  Eggert-operads (with braiding and branching axioms and uniqueness of target-zero operations),
  the endomorphism Eggert-operad, operad morphisms, and operad algebras.

## Source correspondence

- Subsection 1.1, Notation 1.1: `Tuple`, `tupleAppend`, `tupleZeroUnique`, `tupleOneEquiv`.
- Subsection 1.1, Definition 1.2: `BiindexedSet`,
  `BiindexedSet.fiber`, `BiindexedSet.Fiber`, `BiindexedSet.btimes`, `BiindexedSet.btimesSq`,
  `BiindexedHom`, `BiindexedSet.ofIndexed`.
- Subsection 1.1, Definition 1.3: `Preoperad`, `Preoperad.Obj`,
  `Preoperad.instCategoryObj`, `Preoperad.instMonoidalCategoryObj`,
  `Preoperad.instMonoidToBiindexedSetCarrier`.
- Subsection 1.1, Example 1.4: `map0`.
- Subsection 1.1, Example 1.5: `Preoperad.OpHom`, `Preoperad.op`,
  `map0Op`.
- Subsection 1.1, Example 1.6: `end0`.
- Subsection 1.1, Definition 1.7: `PreoperadHom`,
  `PreoperadHom.toBiindexedHom`, `PreoperadHom.toFunctor`, `PreoperadHom.instMonoidalToFunctor`.
- Subsection 1.2, Definition 1.8: `seMap`, `sePerm`, `heMap`,
  `Preoperad.tensorPow`.
- Subsection 1.2, Definition 1.9: `EggertOperad`,
  `EggertOperad.hom_zero_unique`.
- Subsection 1.2, Remark 1.10: prose
  comparison with Mac Lane PROPs covered structurally by `EggertOperad.braiding`, `sePerm`, and
  `Preoperad.instMonoidalCategoryObj`.
- Subsection 1.2, Example 1.11: `end0StructHom`,
  `end0Operad`.
- Subsection 1.2, Definition 1.12: `EggertOperadHom`.
- Subsection 1.2, Definition 1.13: `OperadAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u v w z

/-! ### Finite tuples -/

/-- An `m`-tuple of elements of `M`, represented as a function `Fin m → M`. -/
abbrev Tuple (M : Type u) (m : ℕ) : Type u := Fin m → M

theorem Tuple_def (M : Type u) (m : ℕ) : Tuple M m = (Fin m → M) := rfl

/-- The unique `0`-tuple on `M`. -/
def emptyTuple (M : Type u) : Fin 0 → M := Fin.elim0

theorem emptyTuple_def (M : Type u) : emptyTuple M = Fin.elim0 := rfl

/-- Witness of uniqueness for `0`-tuples `Fin 0 → M`. -/
@[instance_reducible]
def tupleZeroUnique (M : Type u) : Unique (Fin 0 → M) := inferInstance

theorem tupleZeroUnique_def (M : Type u) :
    tupleZeroUnique M = (inferInstance : Unique (Fin 0 → M)) := rfl

/-- Canonical equivalence identifying `1`-tuples `Fin 1 → M` with elements of `M`. -/
def tupleOneEquiv (M : Type u) : (Fin 1 → M) ≃ M where
  toFun x := x 0
  invFun m _ := m
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

@[simp] theorem tupleOneEquiv_apply {M : Type u} (x : Fin 1 → M) : tupleOneEquiv M x = x 0 := rfl
@[simp] theorem tupleOneEquiv_symm_apply {M : Type u} (m : M) (i : Fin 1) :
    (tupleOneEquiv M).symm m i = m := rfl

/-- Concatenation `(x₁, …, xₘ) × (y₁, …, yₙ)` of an `m`-tuple and an `n`-tuple. -/
def tupleAppend {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M) : Fin (m + n) → M :=
  Fin.addCases x y

theorem tupleAppend_def {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M) :
    tupleAppend x y = Fin.addCases x y := rfl

@[simp] theorem tupleAppend_castAdd {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M)
    (i : Fin m) : tupleAppend x y (Fin.castAdd n i) = x i := Fin.addCases_left i
@[simp] theorem tupleAppend_natAdd {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M)
    (j : Fin n) : tupleAppend x y (Fin.natAdd m j) = y j := Fin.addCases_right j
@[simp] theorem tupleAppend_eta {M : Type u} {m n : ℕ} (z : Fin (m + n) → M) :
    tupleAppend (fun i ↦ z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd m j)) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
@[simp] theorem tupleAppend_empty_right {M : Type u} {m : ℕ} (x : Fin m → M) (y : Fin 0 → M) :
    tupleAppend x y = x := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) k
  rw [tupleAppend_castAdd]; exact congrArg x (Fin.ext rfl)

private lemma tupleAppend_val_of_lt {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M)
    (k : Fin (m + n)) (hk : k.val < m) : tupleAppend x y k = x ⟨k.val, hk⟩ := by
  have hkeq : k = Fin.castAdd n ⟨k.val, hk⟩ := Fin.ext rfl
  conv_lhs => rw [hkeq]
  exact tupleAppend_castAdd x y ⟨k.val, hk⟩

private lemma tupleAppend_val_of_ge {M : Type u} {m n : ℕ} (x : Fin m → M) (y : Fin n → M)
    (k : Fin (m + n)) (hk : m ≤ k.val) : tupleAppend x y k = y ⟨k.val - m, by omega⟩ := by
  have hkeq : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp [Nat.add_sub_cancel' hk])
  conv_lhs => rw [hkeq]
  exact tupleAppend_natAdd x y ⟨k.val - m, by omega⟩

private lemma fin_heq_iff_val_eq {a b : ℕ} (hab : a = b) (i : Fin a) (j : Fin b) :
    HEq i j ↔ i.val = j.val := by subst hab; simp [Fin.ext_iff]

/-- Heterogeneous associativity of `tupleAppend` across `(m₁ + m₂) + m₃ = m₁ + (m₂ + m₃)`. -/
theorem tupleAppend_assoc_heq {M : Type u} {m₁ m₂ m₃ : ℕ}
    (x : Fin m₁ → M) (y : Fin m₂ → M) (z : Fin m₃ → M) :
    HEq (tupleAppend (tupleAppend x y) z) (tupleAppend x (tupleAppend y z)) := by
  refine Function.hfunext (congrArg Fin (Nat.add_assoc m₁ m₂ m₃)) fun k₁ k₂ hk ↦ heq_of_eq ?_
  have hval : k₁.val = k₂.val := (fin_heq_iff_val_eq (Nat.add_assoc m₁ m₂ m₃) k₁ k₂).mp hk
  by_cases h1 : k₁.val < m₁
  · rw [tupleAppend_val_of_lt _ _ k₁ (by omega), tupleAppend_val_of_lt _ _ _ h1,
      tupleAppend_val_of_lt _ _ k₂ (by omega)]
    exact congrArg x (Fin.ext hval)
  · by_cases h2 : k₁.val < m₁ + m₂
    · rw [tupleAppend_val_of_lt _ _ k₁ h2, tupleAppend_val_of_ge _ _ _ (by dsimp; omega),
        tupleAppend_val_of_ge _ _ k₂ (by omega), tupleAppend_val_of_lt _ _ _ (by dsimp; omega)]
      exact congrArg y (Fin.ext (by simp [hval]))
    · rw [tupleAppend_val_of_ge _ _ k₁ (by omega), tupleAppend_val_of_ge _ _ k₂ (by omega),
        tupleAppend_val_of_ge _ _ _ (by dsimp; omega)]
      exact congrArg z (Fin.ext (by dsimp; omega))

/-- Heterogeneous left neutrality of `tupleAppend` with a `0`-tuple across `0 + m = m`. -/
theorem tupleAppend_empty_left_heq {M : Type u} {m : ℕ} (x : Fin 0 → M) (y : Fin m → M) :
    HEq (tupleAppend x y) y := by
  refine Function.hfunext (congrArg Fin (Nat.zero_add m)) fun k₁ k₂ hk ↦ heq_of_eq ?_
  have hval : k₁.val = k₂.val := (fin_heq_iff_val_eq (Nat.zero_add m) k₁ k₂).mp hk
  rw [tupleAppend_val_of_ge x y k₁ (Nat.zero_le _)]
  exact congrArg y (Fin.ext (by simp [hval]))

/-! ### Biindexed sets and morphisms -/

/-- A biindexed set `X = (X, s_X, t_X)` consisting of a carrier type with source and target maps. -/
@[ext]
structure BiindexedSet : Type (u + 1) where
  /-- The underlying carrier type of the biindexed set. -/
  Carrier : Type u
  /-- The source arity map `s_X : X → ℕ`. -/
  src : Carrier → ℕ
  /-- The target arity map `t_X : X → ℕ`. -/
  tgt : Carrier → ℕ

namespace BiindexedSet

/-- The `(m, n)`-fiber subset `{x ∈ X | s_X(x) = m ∧ t_X(x) = n}` of a biindexed set `X`. -/
def fiber (X : BiindexedSet.{u}) (m n : ℕ) : Set X.Carrier := {x | X.src x = m ∧ X.tgt x = n}

theorem fiber_def (X : BiindexedSet.{u}) (m n : ℕ) :
    X.fiber m n = {x | X.src x = m ∧ X.tgt x = n} := rfl
@[simp] theorem mem_fiber {X : BiindexedSet.{u}} {m n : ℕ} {x : X.Carrier} :
    x ∈ X.fiber m n ↔ X.src x = m ∧ X.tgt x = n := Iff.rfl

/-- The `(m, n)`-fiber subtype `{x : X.Carrier // s_X(x) = m ∧ t_X(x) = n}`. -/
def Fiber (X : BiindexedSet.{u}) (m n : ℕ) : Type u := {x : X.Carrier // X.src x = m ∧ X.tgt x = n}

theorem Fiber_def (X : BiindexedSet.{u}) (m n : ℕ) :
    X.Fiber m n = {x : X.Carrier // X.src x = m ∧ X.tgt x = n} := rfl
@[simp] theorem fiber_coe_src {X : BiindexedSet.{u}} {m n : ℕ} (x : X.Fiber m n) :
    X.src x.1 = m := x.2.1
@[simp] theorem fiber_coe_tgt {X : BiindexedSet.{u}} {m n : ℕ} (x : X.Fiber m n) :
    X.tgt x.1 = n := x.2.2

/-- The fibered product `X ⊠_bii Y` (`X \btimes Y`) of two biindexed sets, whose `(m, n)`-fiber is
`X(m, n) × Y(m, n)`. -/
def btimes (X : BiindexedSet.{u}) (Y : BiindexedSet.{v}) : BiindexedSet.{max u v} where
  Carrier := {p : X.Carrier × Y.Carrier // X.src p.1 = Y.src p.2 ∧ X.tgt p.1 = Y.tgt p.2}
  src p := X.src p.1.1
  tgt p := X.tgt p.1.1

theorem btimes_def (X : BiindexedSet.{u}) (Y : BiindexedSet.{v}) :
    X.btimes Y = ⟨{p : X.Carrier × Y.Carrier // X.src p.1 = Y.src p.2 ∧ X.tgt p.1 = Y.tgt p.2},
      fun p ↦ X.src p.1.1, fun p ↦ X.tgt p.1.1⟩ := rfl
@[simp] theorem btimes_src {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}}
    (p : (X.btimes Y).Carrier) : (X.btimes Y).src p = X.src p.1.1 := rfl
@[simp] theorem btimes_tgt {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}}
    (p : (X.btimes Y).Carrier) : (X.btimes Y).tgt p = X.tgt p.1.1 := rfl

/-- Right-factor formula for the source map on `X.btimes Y`. -/
theorem btimes_src_right {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}}
    (p : (X.btimes Y).Carrier) : (X.btimes Y).src p = Y.src p.1.2 := p.2.1

/-- Right-factor formula for the target map on `X.btimes Y`. -/
theorem btimes_tgt_right {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}}
    (p : (X.btimes Y).Carrier) : (X.btimes Y).tgt p = Y.tgt p.1.2 := p.2.2

/-- Constructor for elements of `(X.btimes Y).Carrier`. -/
def btimesMk {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (x : X.Carrier) (y : Y.Carrier)
    (hs : X.src x = Y.src y) (ht : X.tgt x = Y.tgt y) : (X.btimes Y).Carrier := ⟨(x, y), ⟨hs, ht⟩⟩

theorem btimesMk_def {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (x : X.Carrier) (y : Y.Carrier)
    (hs : X.src x = Y.src y) (ht : X.tgt x = Y.tgt y) :
    btimesMk x y hs ht = ⟨(x, y), ⟨hs, ht⟩⟩ := rfl
@[simp] theorem btimesMk_fst {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (x : X.Carrier)
    (y : Y.Carrier) (hs : X.src x = Y.src y) (ht : X.tgt x = Y.tgt y) :
    (btimesMk x y hs ht).1.1 = x := rfl
@[simp] theorem btimesMk_snd {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (x : X.Carrier)
    (y : Y.Carrier) (hs : X.src x = Y.src y) (ht : X.tgt x = Y.tgt y) :
    (btimesMk x y hs ht).1.2 = y := rfl

/-- Canonical equivalence `(X.btimes Y).Fiber m n ≃ X.Fiber m n × Y.Fiber m n`. -/
def btimesFiberEquiv (X : BiindexedSet.{u}) (Y : BiindexedSet.{v}) (m n : ℕ) :
    (X.btimes Y).Fiber m n ≃ X.Fiber m n × Y.Fiber m n where
  toFun p := (⟨p.1.1.1, p.2.1, p.2.2⟩, ⟨p.1.1.2, p.1.2.1.symm.trans p.2.1,
    p.1.2.2.symm.trans p.2.2⟩)
  invFun q := ⟨⟨(q.1.1, q.2.1), ⟨q.1.2.1.trans q.2.2.1.symm, q.1.2.2.trans q.2.2.2.symm⟩⟩,
    q.1.2.1, q.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem btimesFiberEquiv_fst_coe {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {m n : ℕ}
    (p : (X.btimes Y).Fiber m n) : (btimesFiberEquiv X Y m n p).1.1 = p.1.1.1 := rfl
@[simp] theorem btimesFiberEquiv_snd_coe {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {m n : ℕ}
    (p : (X.btimes Y).Fiber m n) : (btimesFiberEquiv X Y m n p).2.1 = p.1.1.2 := rfl
@[simp] theorem btimesFiberEquiv_symm_coe {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {m n : ℕ}
    (q : X.Fiber m n × Y.Fiber m n) :
    ((btimesFiberEquiv X Y m n).symm q).1.1 = (q.1.1, q.2.1) := rfl

/-- Fibered square `X^{\btimes 2} := X.btimes X` of a biindexed set `X`. -/
def btimesSq (X : BiindexedSet.{u}) : BiindexedSet.{u} := X.btimes X

theorem btimesSq_def (X : BiindexedSet.{u}) : X.btimesSq = X.btimes X := rfl
@[simp] theorem btimesSq_src {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    X.btimesSq.src p = X.src p.1.1 := rfl
@[simp] theorem btimesSq_tgt {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    X.btimesSq.tgt p = X.tgt p.1.1 := rfl

/-- Biindexed set assembled as the dependent disjoint union `Σ m n : ℕ, F m n`. -/
def ofIndexed (F : ℕ → ℕ → Type u) : BiindexedSet.{u} where
  Carrier := Σ m n : ℕ, F m n
  src p := p.1
  tgt p := p.2.1

theorem ofIndexed_def (F : ℕ → ℕ → Type u) :
    ofIndexed F = ⟨Σ m n : ℕ, F m n, fun p ↦ p.1, fun p ↦ p.2.1⟩ := rfl

/-- Constructor injecting `x : F m n` into `(ofIndexed F).Carrier`. -/
def ofIndexedMk {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) : (ofIndexed F).Carrier := ⟨m, n, x⟩

theorem ofIndexedMk_def {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) :
    ofIndexedMk x = ⟨m, n, x⟩ := rfl
@[simp] theorem ofIndexed_src_mk {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) :
    (ofIndexed F).src (ofIndexedMk x) = m := rfl
@[simp] theorem ofIndexed_tgt_mk {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) :
    (ofIndexed F).tgt (ofIndexedMk x) = n := rfl
@[simp] theorem ofIndexedMk_inj {F : ℕ → ℕ → Type u} {m n : ℕ} {x y : F m n} :
    ofIndexedMk x = ofIndexedMk y ↔ x = y := ⟨fun h ↦ by cases h; rfl, fun h ↦ by rw [h]⟩

/-- Canonical equivalence identifying `(ofIndexed F).Fiber m n` with `F m n`. -/
def ofIndexedFiberEquiv (F : ℕ → ℕ → Type u) (m n : ℕ) : (ofIndexed F).Fiber m n ≃ F m n where
  toFun | ⟨⟨_, _, x⟩, rfl, rfl⟩ => x
  invFun x := ⟨ofIndexedMk x, rfl, rfl⟩
  left_inv | ⟨⟨_, _, _⟩, rfl, rfl⟩ => rfl
  right_inv _ := rfl

@[simp] theorem ofIndexedFiberEquiv_mk {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) :
    ofIndexedFiberEquiv F m n ⟨ofIndexedMk x, rfl, rfl⟩ = x := rfl
@[simp] theorem ofIndexedFiberEquiv_symm_coe {F : ℕ → ℕ → Type u} {m n : ℕ} (x : F m n) :
    ((ofIndexedFiberEquiv F m n).symm x).1 = ofIndexedMk x := rfl

end BiindexedSet

/-- A morphism of biindexed sets `g : X → Y`, preserving source and target arities. -/
structure BiindexedHom (X : BiindexedSet.{u}) (Y : BiindexedSet.{v}) : Type (max u v) where
  /-- The underlying map on carrier types. -/
  toFun : X.Carrier → Y.Carrier
  /-- Preservation of the source arity map. -/
  map_src : ∀ x, Y.src (toFun x) = X.src x
  /-- Preservation of the target arity map. -/
  map_tgt : ∀ x, Y.tgt (toFun x) = X.tgt x

namespace BiindexedHom

section
variable {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}}

/-- Function-like coercion for morphisms of biindexed sets. -/
instance instFunLike : FunLike (BiindexedHom X Y) X.Carrier Y.Carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : BiindexedHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem toFun_eq_coe (f : BiindexedHom X Y) : f.toFun = (f : X.Carrier → Y.Carrier) := rfl
@[simp] theorem mk_apply (f : X.Carrier → Y.Carrier) (hs : ∀ x, Y.src (f x) = X.src x)
    (ht : ∀ x, Y.tgt (f x) = X.tgt x) (x : X.Carrier) : (⟨f, hs, ht⟩ : BiindexedHom X Y) x = f x :=
  rfl
@[simp] theorem src_apply (f : BiindexedHom X Y) (x : X.Carrier) : Y.src (f x) = X.src x :=
  f.map_src x
@[simp] theorem tgt_apply (f : BiindexedHom X Y) (x : X.Carrier) : Y.tgt (f x) = X.tgt x :=
  f.map_tgt x

/-- Restriction of a biindexed morphism `f : X → Y` to `(m, n)`-fibers. -/
def mapFiber (f : BiindexedHom X Y) (m n : ℕ) (x : X.Fiber m n) : Y.Fiber m n :=
  ⟨f x.1, by simp [x.2.1], by simp [x.2.2]⟩

@[simp] theorem coe_mapFiber (f : BiindexedHom X Y) (m n : ℕ) (x : X.Fiber m n) :
    (f.mapFiber m n x).1 = f x.1 := rfl

end

/-- Identity morphism of a biindexed set `X`. -/
def id (X : BiindexedSet.{u}) : BiindexedHom X X where
  toFun x := x
  map_src _ := rfl
  map_tgt _ := rfl

theorem id_def (X : BiindexedSet.{u}) : BiindexedHom.id X = ⟨fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl
@[simp] theorem id_apply {X : BiindexedSet.{u}} (x : X.Carrier) : BiindexedHom.id X x = x := rfl

/-- Left-to-right composition `f · g` (`seq f g`) of biindexed morphisms: `(x)(f · g) = g (f x)`. -/
def seq {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {Z : BiindexedSet.{w}}
    (f : BiindexedHom X Y) (g : BiindexedHom Y Z) : BiindexedHom X Z where
  toFun x := g (f x)
  map_src x := by simp
  map_tgt x := by simp

@[simp] theorem seq_apply {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {Z : BiindexedSet.{w}}
    (f : BiindexedHom X Y) (g : BiindexedHom Y Z) (x : X.Carrier) : f.seq g x = g (f x) := rfl
@[simp] theorem id_seq {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (f : BiindexedHom X Y) :
    (BiindexedHom.id X).seq f = f := by ext; rfl
@[simp] theorem seq_id {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (f : BiindexedHom X Y) :
    f.seq (BiindexedHom.id Y) = f := by ext; rfl
@[simp] theorem seq_assoc {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} {Z : BiindexedSet.{w}}
    {W : BiindexedSet.{z}} (f : BiindexedHom X Y) (g : BiindexedHom Y Z) (h : BiindexedHom Z W) :
    (f.seq g).seq h = f.seq (g.seq h) := by ext; rfl

/-- Induced morphism on fibered products `X₁.btimes X₂ → Y₁.btimes Y₂`. -/
def btimesMap {X₁ : BiindexedSet.{u}} {Y₁ : BiindexedSet.{v}} {X₂ : BiindexedSet.{w}}
    {Y₂ : BiindexedSet.{z}} (f : BiindexedHom X₁ Y₁) (g : BiindexedHom X₂ Y₂) :
    BiindexedHom (X₁.btimes X₂) (Y₁.btimes Y₂) where
  toFun p := ⟨(f p.1.1, g p.1.2), by simp [p.2.1], by simp [p.2.2]⟩
  map_src p := by exact f.map_src p.1.1
  map_tgt p := by exact f.map_tgt p.1.1

@[simp] theorem btimesMap_fst {X₁ : BiindexedSet.{u}} {Y₁ : BiindexedSet.{v}}
    {X₂ : BiindexedSet.{w}} {Y₂ : BiindexedSet.{z}} (f : BiindexedHom X₁ Y₁)
    (g : BiindexedHom X₂ Y₂) (p : (X₁.btimes X₂).Carrier) : (btimesMap f g p).1.1 = f p.1.1 := rfl
@[simp] theorem btimesMap_snd {X₁ : BiindexedSet.{u}} {Y₁ : BiindexedSet.{v}}
    {X₂ : BiindexedSet.{w}} {Y₂ : BiindexedSet.{z}} (f : BiindexedHom X₁ Y₁)
    (g : BiindexedHom X₂ Y₂) (p : (X₁.btimes X₂).Carrier) : (btimesMap f g p).1.2 = g p.1.2 := rfl

/-- Induced morphism `X.btimesSq → Y.btimesSq` on fibered squares. -/
def btimesSqMap {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (f : BiindexedHom X Y) :
    BiindexedHom X.btimesSq Y.btimesSq := btimesMap f f

theorem btimesSqMap_def {X : BiindexedSet.{u}} {Y : BiindexedSet.{v}} (f : BiindexedHom X Y) :
    btimesSqMap f = btimesMap f f := rfl

end BiindexedHom

/-! ### Preoperads -/

/-- A set-preoperad: a strict monoidal category with object monoid `(ℕ, +)`, left-to-right
composition `comp`, and monoidal product `boxtimes` (`⊠`). -/
structure Preoperad : Type (u + 1) where
  /-- Morphism spaces `P(m, n)` indexed by source arity `m` and target arity `n`. -/
  Hom : ℕ → ℕ → Type u
  /-- Identity morphism `id_m ∈ P(m, m)`. -/
  id : (m : ℕ) → Hom m m
  /-- Left-to-right categorical composition `x · y` (`comp x y : P(m, o)`). -/
  comp : {m n o : ℕ} → Hom m n → Hom n o → Hom m o
  /-- Horizontal monoidal product `x ⊠ x' : P(m + m', n + n')`. -/
  boxtimes : {m n m' n' : ℕ} → Hom m n → Hom m' n' → Hom (m + m') (n + n')
  /-- Left identity law `id_m · f = f`. -/
  id_comp : ∀ {m n : ℕ} (f : Hom m n), comp (id m) f = f
  /-- Right identity law `f · id_n = f`. -/
  comp_id : ∀ {m n : ℕ} (f : Hom m n), comp f (id n) = f
  /-- Associativity of composition `(f · g) · h = f · (g · h)`. -/
  comp_assoc : ∀ {m n o p : ℕ} (f : Hom m n) (g : Hom n o) (h : Hom o p),
    comp (comp f g) h = comp f (comp g h)
  /-- Functoriality of `⊠` on identities: `id_m ⊠ id_{m'} = id_{m + m'}`. -/
  id_boxtimes_id : ∀ (m m' : ℕ), boxtimes (id m) (id m') = id (m + m')
  /-- Interchange law `(u ⊠ u') · (v ⊠ v') = (u · v) ⊠ (u' · v')`. -/
  boxtimes_comp : ∀ {m n o m' n' o' : ℕ} (u : Hom m n) (v : Hom n o)
    (u' : Hom m' n') (v' : Hom n' o'),
    comp (boxtimes u u') (boxtimes v v') = boxtimes (comp u v) (comp u' v')
  /-- Strict associativity `(x₁ ⊠ x₂) ⊠ x₃ = x₁ ⊠ (x₂ ⊠ x₃)` over `Nat.add_assoc`. -/
  boxtimes_assoc_heq : ∀ {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (x₁ : Hom m₁ n₁) (x₂ : Hom m₂ n₂)
    (x₃ : Hom m₃ n₃), HEq (boxtimes (boxtimes x₁ x₂) x₃) (boxtimes x₁ (boxtimes x₂ x₃))
  /-- Strict left unitality `id_0 ⊠ x = x` over `Nat.zero_add`. -/
  id_zero_boxtimes_heq : ∀ {m n : ℕ} (x : Hom m n), HEq (boxtimes (id 0) x) x
  /-- Strict right unitality `x ⊠ id_0 = x` (propositional equality since `m + 0 = m` is `rfl`). -/
  boxtimes_id_zero : ∀ {m n : ℕ} (x : Hom m n), boxtimes x (id 0) = x

namespace Preoperad

attribute [simp] id_comp comp_id comp_assoc id_boxtimes_id boxtimes_id_zero

/-- Equality criterion for preoperads with equal `Hom` families and heterogeneously equal
operations. -/
theorem ext_of_hom_eq {P Q : Preoperad.{u}} (hHom : P.Hom = Q.Hom)
    (hid : ∀ m, HEq (P.id m) (Q.id m))
    (hcomp : ∀ {m n o} (f : P.Hom m n) (g : P.Hom n o),
      HEq (P.comp f g) (Q.comp (hHom ▸ f) (hHom ▸ g)))
    (hbox : ∀ {m n m' n'} (f : P.Hom m n) (f' : P.Hom m' n'),
      HEq (P.boxtimes f f') (Q.boxtimes (hHom ▸ f) (hHom ▸ f'))) : P = Q := by
  cases P; cases Q; dsimp at hHom; subst hHom
  congr
  · funext m; exact eq_of_heq (hid m)
  · funext m n o f g; exact eq_of_heq (hcomp f g)
  · funext m n m' n' f f'; exact eq_of_heq (hbox f f')

/-- Transport a preoperad morphism along source and target arity equalities. -/
def castHom (P : Preoperad.{u}) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : P.Hom m n) : P.Hom m' n' := hm ▸ hn ▸ x

theorem castHom_def (P : Preoperad.{u}) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : P.Hom m n) : P.castHom hm hn x = (hm ▸ hn ▸ x) := rfl
@[simp] theorem castHom_self (P : Preoperad.{u}) {m n : ℕ} (hm : m = m) (hn : n = n)
    (x : P.Hom m n) : P.castHom hm hn x = x := rfl
@[simp] theorem castHom_castHom (P : Preoperad.{u}) {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (x : P.Hom m₁ n₁) :
    P.castHom hm₂ hn₂ (P.castHom hm₁ hn₁ x) = P.castHom (hm₁.trans hm₂) (hn₁.trans hn₂) x := by
  subst hm₁ hm₂ hn₁ hn₂; rfl
@[simp] theorem castHom_id (P : Preoperad.{u}) {m m' : ℕ} (hm : m = m') :
    P.castHom hm hm (P.id m) = P.id m' := by subst hm; rfl

/-- `P.castHom hm hn x` is heterogeneously equal to `x`. -/
theorem castHom_heq (P : Preoperad.{u}) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : P.Hom m n) : HEq (P.castHom hm hn x) x := by subst hm hn; rfl

theorem eq_castHom_iff_heq (P : Preoperad.{u}) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : P.Hom m n) (y : P.Hom m' n') : y = P.castHom hm hn x ↔ HEq y x := by subst hm hn; simp

/-- Compatibility of `castHom` with composition. -/
theorem castHom_comp (P : Preoperad.{u}) {m m' n n' o o' : ℕ} (hm : m = m') (hn : n = n')
    (ho : o = o') (f : P.Hom m n) (g : P.Hom n o) :
    P.comp (P.castHom hm hn f) (P.castHom hn ho g) = P.castHom hm ho (P.comp f g) := by
  subst hm hn ho; rfl

/-- Associativity of `boxtimes` expressed via `castHom`. -/
theorem boxtimes_assoc_cast (P : Preoperad.{u}) {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (x₁ : P.Hom m₁ n₁) (x₂ : P.Hom m₂ n₂) (x₃ : P.Hom m₃ n₃) :
    P.boxtimes (P.boxtimes x₁ x₂) x₃ =
      P.castHom (Nat.add_assoc m₁ m₂ m₃).symm (Nat.add_assoc n₁ n₂ n₃).symm
        (P.boxtimes x₁ (P.boxtimes x₂ x₃)) :=
  (P.eq_castHom_iff_heq _ _ _ _).mpr (P.boxtimes_assoc_heq x₁ x₂ x₃)

/-- Left unitality `id_0 ⊠ x` expressed via `castHom`. -/
theorem id_zero_boxtimes_cast (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    P.boxtimes (P.id 0) x = P.castHom (Nat.zero_add m).symm (Nat.zero_add n).symm x :=
  (P.eq_castHom_iff_heq _ _ _ _).mpr (P.id_zero_boxtimes_heq x)

/-- Cast-free associativity `(x₁ ⊠ x₂) ⊠ x₃ = rhs` when `x₁ ⊠ (x₂ ⊠ x₃) ≍ rhs`. -/
theorem boxtimes_assoc_eq (P : Preoperad.{u}) {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (x₁ : P.Hom m₁ n₁) (x₂ : P.Hom m₂ n₂) (x₃ : P.Hom m₃ n₃)
    {rhs : P.Hom ((m₁ + m₂) + m₃) ((n₁ + n₂) + n₃)}
    (h : HEq (P.boxtimes x₁ (P.boxtimes x₂ x₃)) rhs := by rfl) :
    P.boxtimes (P.boxtimes x₁ x₂) x₃ = rhs :=
  eq_of_heq ((P.boxtimes_assoc_heq x₁ x₂ x₃).trans h)

/-- Cast-free left unitality `id_0 ⊠ x = rhs` when `x ≍ rhs`. -/
theorem id_zero_boxtimes_eq (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n)
    {rhs : P.Hom (0 + m) (0 + n)} (h : HEq x rhs := by rfl) :
    P.boxtimes (P.id 0) x = rhs :=
  eq_of_heq ((P.id_zero_boxtimes_heq x).trans h)

/-- Interchange decomposition `(u ⊠ id_{m'}) · (id_n ⊠ u') = u ⊠ u'`. -/
theorem comp_boxtimes_id_id_boxtimes (P : Preoperad.{u}) {m n m' n' : ℕ}
    (u : P.Hom m n) (u' : P.Hom m' n') :
    P.comp (P.boxtimes u (P.id m')) (P.boxtimes (P.id n) u') = P.boxtimes u u' := by
  rw [P.boxtimes_comp, P.comp_id, P.id_comp]

/-- Opposite interchange decomposition `(id_m ⊠ u') · (u ⊠ id_{n'}) = u ⊠ u'`. -/
theorem comp_id_boxtimes_boxtimes_id (P : Preoperad.{u}) {m n m' n' : ℕ}
    (u : P.Hom m n) (u' : P.Hom m' n') :
    P.comp (P.boxtimes (P.id m) u') (P.boxtimes u (P.id n')) = P.boxtimes u u' := by
  rw [P.boxtimes_comp, P.id_comp, P.comp_id]

/-- Wrapper type for the objects `ℕ` of a preoperad `P`, carrying categorical and monoidal
instances without polluting `ℕ`. -/
@[ext]
structure Obj (P : Preoperad.{u}) : Type where
  /-- The underlying natural-number arity of the object. -/
  val : ℕ

/-- Categorical structure on `P.Obj` with left-to-right composition `P.comp`. -/
instance instCategoryObj (P : Preoperad.{u}) : CategoryTheory.Category.{u} P.Obj where
  Hom a b := P.Hom a.val b.val
  id a := P.id a.val
  comp f g := P.comp f g
  id_comp f := by exact P.id_comp f
  comp_id f := by exact P.comp_id f
  assoc f g h := by exact P.comp_assoc f g h

/-- Monoidal data on `P.Obj` with object addition, unit `0`, and morphism product `P.boxtimes`. -/
instance instMonoidalCategoryStructObj (P : Preoperad.{u}) :
    CategoryTheory.MonoidalCategoryStruct P.Obj where
  tensorObj a b := ⟨a.val + b.val⟩
  whiskerLeft a _ _ f := P.boxtimes (P.id a.val) f
  whiskerRight f b := P.boxtimes f (P.id b.val)
  tensorHom f g := P.boxtimes f g
  tensorUnit := ⟨0⟩
  associator a b c := CategoryTheory.eqToIso (congrArg Obj.mk (Nat.add_assoc a.val b.val c.val))
  leftUnitor a := CategoryTheory.eqToIso (congrArg Obj.mk (Nat.zero_add a.val))
  rightUnitor a := CategoryTheory.eqToIso (congrArg Obj.mk (Nat.add_zero a.val))

private lemma obj_comp_eqToHom_heq (P : Preoperad.{u}) {a b b' : P.Obj} (f : a ⟶ b) (h : b = b') :
    HEq (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom h)) f := by cases h; simp
private lemma obj_eqToHom_comp_heq (P : Preoperad.{u}) {a a' b : P.Obj} (h : a = a') (f : a' ⟶ b) :
    HEq (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom h) f) f := by cases h; simp
private lemma obj_whiskerLeft_eqToHom (P : Preoperad.{u}) (w : P.Obj) {a b : P.Obj} (h : a = b) :
    CategoryTheory.MonoidalCategoryStruct.whiskerLeft w (CategoryTheory.eqToHom h) =
      CategoryTheory.eqToHom (congrArg (fun x : P.Obj ↦ (⟨w.val + x.val⟩ : P.Obj)) h) := by
  cases h; exact P.id_boxtimes_id w.val a.val
private lemma obj_whiskerRight_eqToHom (P : Preoperad.{u}) {a b : P.Obj} (h : a = b) (z : P.Obj) :
    CategoryTheory.MonoidalCategoryStruct.whiskerRight (CategoryTheory.eqToHom h) z =
      CategoryTheory.eqToHom (congrArg (fun x : P.Obj ↦ (⟨x.val + z.val⟩ : P.Obj)) h) := by
  cases h; exact P.id_boxtimes_id a.val z.val
private lemma obj_associator_hom (P : Preoperad.{u}) (a b c : P.Obj) :
    (CategoryTheory.MonoidalCategoryStruct.associator a b c).hom =
      CategoryTheory.eqToHom (congrArg Obj.mk (Nat.add_assoc a.val b.val c.val)) := rfl
private lemma obj_leftUnitor_hom (P : Preoperad.{u}) (a : P.Obj) :
    (CategoryTheory.MonoidalCategoryStruct.leftUnitor a).hom =
      CategoryTheory.eqToHom (congrArg Obj.mk (Nat.zero_add a.val)) := rfl
private lemma obj_rightUnitor_hom (P : Preoperad.{u}) (a : P.Obj) :
    (CategoryTheory.MonoidalCategoryStruct.rightUnitor a).hom =
      CategoryTheory.eqToHom (congrArg Obj.mk (Nat.add_zero a.val)) := rfl

/-- Monoidal category instance on `P.Obj` reflecting the preoperad axioms. -/
instance instMonoidalCategoryObj (P : Preoperad.{u}) : CategoryTheory.MonoidalCategory P.Obj where
  tensorHom_def f g := by exact (P.comp_boxtimes_id_id_boxtimes f g).symm
  id_tensorHom_id a b := by exact P.id_boxtimes_id a.val b.val
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by exact P.boxtimes_comp f₁ g₁ f₂ g₂
  whiskerLeft_id a b := by exact P.id_boxtimes_id a.val b.val
  id_whiskerRight a b := by exact P.id_boxtimes_id a.val b.val
  associator_naturality f₁ f₂ f₃ := by
    rw [P.obj_associator_hom, P.obj_associator_hom]
    exact eq_of_heq ((P.obj_comp_eqToHom_heq _ _).trans
      ((P.boxtimes_assoc_heq f₁ f₂ f₃).trans (P.obj_eqToHom_comp_heq _ _).symm))
  leftUnitor_naturality f := by
    rw [P.obj_leftUnitor_hom, P.obj_leftUnitor_hom]
    exact eq_of_heq ((P.obj_comp_eqToHom_heq _ _).trans
      ((P.id_zero_boxtimes_heq f).trans (P.obj_eqToHom_comp_heq _ _).symm))
  rightUnitor_naturality f := by
    rw [P.obj_rightUnitor_hom, P.obj_rightUnitor_hom]
    exact eq_of_heq ((P.obj_comp_eqToHom_heq _ _).trans
      ((heq_of_eq (P.boxtimes_id_zero f)).trans (P.obj_eqToHom_comp_heq _ _).symm))
  pentagon w x y z := by
    rw [P.obj_associator_hom, P.obj_associator_hom, P.obj_associator_hom, P.obj_associator_hom,
      P.obj_associator_hom, P.obj_whiskerRight_eqToHom, P.obj_whiskerLeft_eqToHom]; simp
  triangle x y := by
    rw [P.obj_associator_hom, P.obj_leftUnitor_hom, P.obj_rightUnitor_hom,
      P.obj_whiskerLeft_eqToHom, P.obj_whiskerRight_eqToHom]; simp; rfl

/-- Total biindexed set `Σ m n : ℕ, P.Hom m n` associated to a preoperad `P`. -/
def toBiindexedSet (P : Preoperad.{u}) : BiindexedSet.{u} := BiindexedSet.ofIndexed P.Hom

theorem toBiindexedSet_def (P : Preoperad.{u}) :
    P.toBiindexedSet = BiindexedSet.ofIndexed P.Hom := rfl

/-- Package a morphism `x : P.Hom m n` as an element of `P.toBiindexedSet.Carrier`. -/
def biiMk (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) : P.toBiindexedSet.Carrier := ⟨m, n, x⟩

theorem biiMk_def (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) : P.biiMk x = ⟨m, n, x⟩ := rfl
@[simp] theorem toBiindexedSet_src_biiMk (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    P.toBiindexedSet.src (P.biiMk x) = m := rfl
@[simp] theorem toBiindexedSet_tgt_biiMk (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    P.toBiindexedSet.tgt (P.biiMk x) = n := rfl
@[simp] theorem biiMk_inj (P : Preoperad.{u}) {m n : ℕ} {x y : P.Hom m n} :
    P.biiMk x = P.biiMk y ↔ x = y := ⟨fun h ↦ by cases h; rfl, fun h ↦ by rw [h]⟩

theorem biiMk_eq_iff (P : Preoperad.{u}) {m₁ n₁ m₂ n₂ : ℕ} {x : P.Hom m₁ n₁} {y : P.Hom m₂ n₂} :
    P.biiMk x = P.biiMk y ↔ m₁ = m₂ ∧ n₁ = n₂ ∧ HEq x y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h; exact ⟨rfl, rfl, HEq.rfl⟩
  · rintro ⟨rfl, rfl, hxy⟩; cases hxy; rfl

/-- Package a parallel pair `a, b : P.Hom m n` in `P.toBiindexedSet.btimesSq.Carrier`. -/
def biiPair (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    P.toBiindexedSet.btimesSq.Carrier := ⟨(P.biiMk a, P.biiMk b), ⟨rfl, rfl⟩⟩

theorem biiPair_def (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    P.biiPair a b = ⟨(P.biiMk a, P.biiMk b), ⟨rfl, rfl⟩⟩ := rfl
@[simp] theorem biiPair_fst (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    (P.biiPair a b).1.1 = P.biiMk a := rfl
@[simp] theorem biiPair_snd (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    (P.biiPair a b).1.2 = P.biiMk b := rfl
@[simp] theorem biiPair_src (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    P.toBiindexedSet.btimesSq.src (P.biiPair a b) = m := rfl
@[simp] theorem biiPair_tgt (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    P.toBiindexedSet.btimesSq.tgt (P.biiPair a b) = n := rfl
@[simp] theorem biiPair_inj (P : Preoperad.{u}) {m n : ℕ} {a₁ b₁ a₂ b₂ : P.Hom m n} :
    P.biiPair a₁ b₁ = P.biiPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨(P.biiMk_inj).mp (congrArg (fun q ↦ q.1.1) h),
    (P.biiMk_inj).mp (congrArg (fun q ↦ q.1.2) h)⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- Every element of `P.toBiindexedSet.btimesSq.Carrier` arises as `P.biiPair a b`. -/
theorem exists_biiPair (P : Preoperad.{u}) (p : P.toBiindexedSet.btimesSq.Carrier) :
    ∃ (m n : ℕ) (a b : P.Hom m n), p = P.biiPair a b := by
  rcases p with ⟨⟨⟨m, n, a⟩, ⟨m', n', b⟩⟩, hs, ht⟩
  dsimp [toBiindexedSet, BiindexedSet.ofIndexed] at hs ht; subst hs ht; exact ⟨m, n, a, b, rfl⟩

/-- Binary operation `biiBoxtimes` on `P.toBiindexedSet.Carrier` induced by `P.boxtimes`. -/
def biiBoxtimes (P : Preoperad.{u}) (x y : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.Carrier := ⟨x.1 + y.1, x.2.1 + y.2.1, P.boxtimes x.2.2 y.2.2⟩

theorem biiBoxtimes_def (P : Preoperad.{u}) (x y : P.toBiindexedSet.Carrier) :
    P.biiBoxtimes x y = ⟨x.1 + y.1, x.2.1 + y.2.1, P.boxtimes x.2.2 y.2.2⟩ := rfl
@[simp] theorem biiBoxtimes_biiMk (P : Preoperad.{u}) {m n m' n' : ℕ}
    (x : P.Hom m n) (y : P.Hom m' n') :
    P.biiBoxtimes (P.biiMk x) (P.biiMk y) = P.biiMk (P.boxtimes x y) := rfl

/-- Strict monoid structure on `P.toBiindexedSet.Carrier` with multiplication `biiBoxtimes` and
identity `P.biiMk (P.id 0)`. -/
instance instMonoidToBiindexedSetCarrier (P : Preoperad.{u}) :
    Monoid P.toBiindexedSet.Carrier where
  mul := P.biiBoxtimes
  one := P.biiMk (P.id 0)
  mul_assoc := fun ⟨m₁, n₁, x₁⟩ ⟨m₂, n₂, x₂⟩ ⟨m₃, n₃, x₃⟩ ↦ (P.biiMk_eq_iff).mpr
    ⟨Nat.add_assoc m₁ m₂ m₃, Nat.add_assoc n₁ n₂ n₃, P.boxtimes_assoc_heq x₁ x₂ x₃⟩
  one_mul := fun ⟨m, n, x₀⟩ ↦ (P.biiMk_eq_iff).mpr
    ⟨Nat.zero_add m, Nat.zero_add n, P.id_zero_boxtimes_heq x₀⟩
  mul_one := fun ⟨m, n, x₀⟩ ↦ (P.biiMk_eq_iff).mpr
    ⟨Nat.add_zero m, Nat.add_zero n, heq_of_eq (P.boxtimes_id_zero x₀)⟩

@[simp] theorem one_toBiindexedSet_eq (P : Preoperad.{u}) :
    (1 : P.toBiindexedSet.Carrier) = P.biiMk (P.id 0) := rfl
@[simp] theorem mul_biiMk (P : Preoperad.{u}) {m n m' n' : ℕ} (x : P.Hom m n) (y : P.Hom m' n') :
    P.biiMk x * P.biiMk y = P.biiMk (P.boxtimes x y) := rfl

end Preoperad

/-! ### Examples of preoperads and morphisms of preoperads -/

private def map0Boxes {m n m' n' : ℕ} (f : Fin m → Fin n) (f' : Fin m' → Fin n') :
    Fin (m + m') → Fin (n + n') :=
  Fin.addCases (fun i ↦ Fin.castAdd n' (f i)) (fun j ↦ Fin.natAdd n (f' j))

private lemma map0Boxes_val_of_lt {m n m' n' : ℕ} (f : Fin m → Fin n) (f' : Fin m' → Fin n')
    (k : Fin (m + m')) (hk : k.val < m) : (map0Boxes f f' k).val = (f ⟨k.val, hk⟩).val := by
  have hkeq : k = Fin.castAdd m' ⟨k.val, hk⟩ := Fin.ext rfl
  conv_lhs => rw [hkeq]; unfold map0Boxes
  rw [Fin.addCases_left, Fin.val_castAdd]

private lemma map0Boxes_val_of_ge {m n m' n' : ℕ} (f : Fin m → Fin n) (f' : Fin m' → Fin n')
    (k : Fin (m + m')) (hk : m ≤ k.val) :
    (map0Boxes f f' k).val = n + (f' ⟨k.val - m, by omega⟩).val := by
  have hkeq : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp [Nat.add_sub_cancel' hk])
  conv_lhs => rw [hkeq]; unfold map0Boxes
  rw [Fin.addCases_right, Fin.val_natAdd]

/-- The finite-map preoperad `Map_0` with morphism sets `Map_0(m, n) = (Fin m → Fin n)`,
left-to-right map composition, and disjoint block sum `f ⊠ f'`. -/
def map0 : Preoperad.{0} where
  Hom m n := Fin m → Fin n
  id _ := _root_.id
  comp f g := g ∘ f
  boxtimes f f' := Fin.addCases (fun i ↦ Fin.castAdd _ (f i)) (fun j ↦ Fin.natAdd _ (f' j))
  id_comp _ := by rfl
  comp_id _ := by rfl
  comp_assoc _ _ _ := by rfl
  id_boxtimes_id m m' := by
    funext k; exact Fin.addCases (fun i ↦ Fin.addCases_left i) (fun j ↦ Fin.addCases_right j) k
  boxtimes_comp u v u' v' := by
    funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Function.comp_apply]
  boxtimes_assoc_heq {m₁ n₁ m₂ n₂ m₃ n₃} x₁ x₂ x₃ := by
    change HEq (map0Boxes (map0Boxes x₁ x₂) x₃) (map0Boxes x₁ (map0Boxes x₂ x₃))
    refine Function.hfunext (congrArg Fin (Nat.add_assoc m₁ m₂ m₃)) fun k₁ k₂ hk ↦ ?_
    refine (fin_heq_iff_val_eq (Nat.add_assoc n₁ n₂ n₃) _ _).mpr ?_
    have hval : k₁.val = k₂.val := (fin_heq_iff_val_eq (Nat.add_assoc m₁ m₂ m₃) k₁ k₂).mp hk
    by_cases h1 : k₁.val < m₁
    · rw [map0Boxes_val_of_lt _ _ k₁ (by omega), map0Boxes_val_of_lt _ _ _ h1,
        map0Boxes_val_of_lt _ _ k₂ (by omega)]
      exact congrArg Fin.val (congrArg x₁ (Fin.ext hval))
    · by_cases h2 : k₁.val < m₁ + m₂
      · rw [map0Boxes_val_of_lt _ _ k₁ h2, map0Boxes_val_of_ge _ _ _ (by dsimp; omega),
          map0Boxes_val_of_ge _ _ k₂ (by omega), map0Boxes_val_of_lt _ _ _ (by dsimp; omega)]
        exact congrArg (n₁ + ·) (congrArg Fin.val (congrArg x₂ (Fin.ext (by simp [hval]))))
      · rw [map0Boxes_val_of_ge _ _ k₁ (by omega), map0Boxes_val_of_ge _ _ k₂ (by omega),
          map0Boxes_val_of_ge _ _ _ (by dsimp; omega), Nat.add_assoc]
        exact congrArg (fun t ↦ n₁ + (n₂ + t))
          (congrArg Fin.val (congrArg x₃ (Fin.ext (by dsimp; omega))))
  id_zero_boxtimes_heq {m n} x := by
    change HEq (map0Boxes _root_.id x) x
    refine Function.hfunext (congrArg Fin (Nat.zero_add m)) fun k₁ k₂ hk ↦ ?_
    refine (fin_heq_iff_val_eq (Nat.zero_add n) _ _).mpr ?_
    have hval : k₁.val = k₂.val := (fin_heq_iff_val_eq (Nat.zero_add m) k₁ k₂).mp hk
    rw [map0Boxes_val_of_ge _ _ k₁ (Nat.zero_le _), Nat.zero_add]
    exact congrArg Fin.val (congrArg x (Fin.ext (by simp [hval])))
  boxtimes_id_zero {m n} x := by
    funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) k
    have hi : Fin.castAdd 0 i = i := Fin.ext rfl
    rw [Fin.addCases_left, hi]; exact Fin.ext rfl

theorem map0_hom_def (m n : ℕ) : map0.Hom m n = (Fin m → Fin n) := rfl
@[ext] theorem map0_hom_ext {m n : ℕ} {f g : map0.Hom m n} (h : ∀ i, f i = g i) : f = g := funext h

/-- Unique morphism instance on `map0.Hom 0 n`. -/
instance instUniqueMap0HomZero (n : ℕ) : Unique (map0.Hom 0 n) :=
  (inferInstance : Unique (Fin 0 → Fin n))

/-- Unique morphism instance on `map0.Hom m 1`. -/
instance instUniqueMap0HomOne (m : ℕ) : Unique (map0.Hom m 1) :=
  (inferInstance : Unique (Fin m → Fin 1))

/-- Subsingleton morphism instance on `map0.Hom m 0`. -/
instance instSubsingletonMap0HomTargetZero (m : ℕ) : Subsingleton (map0.Hom m 0) :=
  (inferInstance : Subsingleton (Fin m → Fin 0))

@[simp] theorem map0_id_apply (m : ℕ) (i : Fin m) : map0.id m i = i := rfl
@[simp] theorem map0_comp_apply {m n o : ℕ} (f : map0.Hom m n) (g : map0.Hom n o) (i : Fin m) :
    map0.comp f g i = g (f i) := rfl
@[simp] theorem map0_boxtimes_castAdd {m n m' n' : ℕ} (f : map0.Hom m n) (f' : map0.Hom m' n')
    (i : Fin m) : map0.boxtimes f f' (Fin.castAdd m' i) = Fin.castAdd n' (f i) := by
  dsimp [map0]; exact Fin.addCases_left i
@[simp] theorem map0_boxtimes_natAdd {m n m' n' : ℕ} (f : map0.Hom m n) (f' : map0.Hom m' n')
    (j : Fin m') : map0.boxtimes f f' (Fin.natAdd m j) = Fin.natAdd n (f' j) := by
  dsimp [map0]; exact Fin.addCases_right j

/-- Any two morphisms in `map0.Hom 0 n` are equal. -/
theorem map0_hom_eq_of_source_zero {n : ℕ} (f g : map0.Hom 0 n) : f = g := Subsingleton.elim f g

/-- Any two morphisms in `map0.Hom m 1` are equal. -/
theorem map0_hom_eq_of_target_one {m : ℕ} (f g : map0.Hom m 1) : f = g := Subsingleton.elim f g

namespace Preoperad

/-- Wrapper structure for morphisms `f^op ∈ P^op(n, m)` in the opposite preoperad, avoiding
reducibility ambiguity with `P.Hom m n`. -/
@[ext]
structure OpHom (P : Preoperad.{u}) (n m : ℕ) : Type u where
  /-- The underlying morphism `f ∈ P(m, n)`. -/
  unop : P.Hom m n

private lemma opHom_mk_heq {P : Preoperad.{u}} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂} (hfg : HEq f g) :
    HEq (⟨f⟩ : OpHom P n₁ m₁) (⟨g⟩ : OpHom P n₂ m₂) := by subst hm hn; cases hfg; rfl

/-- Opposite preoperad `P^op` with `P^op(n, m) = OpHom P n m`, reversed composition
`g^op · f^op = (f · g)^op`, and unreversed monoidal product `f^op ⊠ f'^op = (f ⊠ f')^op`. -/
def op (P : Preoperad.{u}) : Preoperad.{u} where
  Hom n m := OpHom P n m
  id m := ⟨P.id m⟩
  comp f g := ⟨P.comp g.unop f.unop⟩
  boxtimes f f' := ⟨P.boxtimes f.unop f'.unop⟩
  id_comp f := by ext; exact P.comp_id f.unop
  comp_id f := by ext; exact P.id_comp f.unop
  comp_assoc f g h := by ext; exact (P.comp_assoc h.unop g.unop f.unop).symm
  id_boxtimes_id m m' := by ext; exact P.id_boxtimes_id m m'
  boxtimes_comp u v u' v' := by ext; exact P.boxtimes_comp v.unop u.unop v'.unop u'.unop
  boxtimes_assoc_heq {_ m₁ _ m₂ _ m₃} x₁ x₂ x₃ := by
    exact opHom_mk_heq (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc _ _ _)
      (P.boxtimes_assoc_heq x₁.unop x₂.unop x₃.unop)
  id_zero_boxtimes_heq {_ m} x := by
    exact opHom_mk_heq (Nat.zero_add m) (Nat.zero_add _) (P.id_zero_boxtimes_heq x.unop)
  boxtimes_id_zero x := by ext; exact P.boxtimes_id_zero x.unop

/-- Constructor `f ↦ f^op` (`opMk f : P.op.Hom n m`) for opposite preoperad morphisms. -/
def opMk {P : Preoperad.{u}} {m n : ℕ} (f : P.Hom m n) : P.op.Hom n m := ⟨f⟩

theorem opMk_def {P : Preoperad.{u}} {m n : ℕ} (f : P.Hom m n) : opMk f = ⟨f⟩ := rfl
theorem op_hom_def (P : Preoperad.{u}) (n m : ℕ) : P.op.Hom n m = OpHom P n m := rfl
@[simp] theorem unop_opMk {P : Preoperad.{u}} {m n : ℕ} (f : P.Hom m n) : (opMk f).unop = f := rfl
@[simp] theorem opMk_unop {P : Preoperad.{u}} {n m : ℕ} (f : P.op.Hom n m) : opMk f.unop = f := rfl
@[simp] theorem opMk_inj {P : Preoperad.{u}} {m n : ℕ} {f g : P.Hom m n} :
    opMk f = opMk g ↔ f = g := ⟨congrArg OpHom.unop, fun h ↦ by rw [h]⟩
@[simp] theorem op_id (P : Preoperad.{u}) (m : ℕ) : P.op.id m = opMk (P.id m) := rfl
@[simp] theorem op_comp_opMk (P : Preoperad.{u}) {m n o : ℕ} (g : P.Hom n o) (f : P.Hom m n) :
    P.op.comp (opMk g) (opMk f) = opMk (P.comp f g) := rfl
@[simp] theorem unop_op_comp (P : Preoperad.{u}) {n m o : ℕ} (f : P.op.Hom n m)
    (g : P.op.Hom m o) : (P.op.comp f g).unop = P.comp g.unop f.unop := rfl
@[simp] theorem op_boxtimes_opMk (P : Preoperad.{u}) {m n m' n' : ℕ}
    (f : P.Hom m n) (f' : P.Hom m' n') :
    P.op.boxtimes (opMk f) (opMk f') = opMk (P.boxtimes f f') := rfl
@[simp] theorem unop_op_boxtimes (P : Preoperad.{u}) {n m n' m' : ℕ}
    (f : P.op.Hom n m) (f' : P.op.Hom n' m') :
    (P.op.boxtimes f f').unop = P.boxtimes f.unop f'.unop := rfl

end Preoperad

/-- Opposite finite-map preoperad `Map_0^op := map0.op`. -/
abbrev map0Op : Preoperad.{0} := map0.op

theorem map0Op_def : map0Op = map0.op := rfl
theorem map0Op_hom_def (n m : ℕ) : map0Op.Hom n m = Preoperad.OpHom map0 n m := rfl

/-- The endomorphism preoperad `End_0(M)` of a type `M`, with `End_0(M)(m, n) = ((Fin m → M) →
(Fin n → M))`, left-to-right composition, and tuple-concatenation product `⊠`. -/
def end0 (M : Type u) : Preoperad.{u} where
  Hom m n := (Fin m → M) → (Fin n → M)
  id _ := _root_.id
  comp f g := g ∘ f
  boxtimes {m n m' n'} f f' tup :=
    tupleAppend (f fun i ↦ tup (Fin.castAdd m' i)) (f' fun j ↦ tup (Fin.natAdd m j))
  id_comp _ := by rfl
  comp_id _ := by rfl
  comp_assoc _ _ _ := by rfl
  id_boxtimes_id _ _ := by ext tup k; simp
  boxtimes_comp _ _ _ _ := by
    ext tup k; dsimp [Function.comp_apply]; congr 1 <;> · congr 1; ext i; simp
  boxtimes_assoc_heq {m₁ n₁ m₂ n₂ m₃ n₃} x₁ x₂ x₃ := by
    refine Function.hfunext
      (congrArg (fun k ↦ Fin k → M) (Nat.add_assoc m₁ m₂ m₃)) fun tup₁ tup₂ htup ↦ ?_
    have hval_tup : ∀ {i : Fin ((m₁ + m₂) + m₃)} {j : Fin (m₁ + (m₂ + m₃))},
        i.val = j.val → tup₁ i = tup₂ j := fun {i j} hij ↦
      congr_heq htup ((fin_heq_iff_val_eq (Nat.add_assoc m₁ m₂ m₃) i j).mpr hij)
    have h1 : (fun i : Fin m₁ ↦ tup₁ (Fin.castAdd m₃ (Fin.castAdd m₂ i))) =
        (fun i : Fin m₁ ↦ tup₂ (Fin.castAdd (m₂ + m₃) i)) := funext fun _ ↦ hval_tup (by simp)
    have h2 : (fun i : Fin m₂ ↦ tup₂ (Fin.natAdd m₁ (Fin.castAdd m₃ i))) =
        (fun i : Fin m₂ ↦ tup₁ (Fin.castAdd m₃ (Fin.natAdd m₁ i))) :=
      funext fun _ ↦ (hval_tup (by simp)).symm
    have h3 : (fun i : Fin m₃ ↦ tup₁ (Fin.natAdd (m₁ + m₂) i)) =
        (fun i : Fin m₃ ↦ tup₂ (Fin.natAdd m₁ (Fin.natAdd m₂ i))) :=
      funext fun _ ↦ hval_tup (by simp [Nat.add_assoc])
    dsimp; rw [h1, h2, h3]; exact tupleAppend_assoc_heq _ _ _
  id_zero_boxtimes_heq {m _} _ := by
    refine Function.hfunext
      (congrArg (fun k ↦ Fin k → M) (Nat.zero_add m)) fun tup₁ tup₂ htup ↦ ?_
    have hsub : (fun j : Fin m ↦ tup₁ (Fin.natAdd 0 j)) = tup₂ := funext fun j ↦
      congr_heq htup ((fin_heq_iff_val_eq (Nat.zero_add m) (Fin.natAdd 0 j) j).mpr (by simp))
    dsimp; rw [hsub]; exact tupleAppend_empty_left_heq _ _
  boxtimes_id_zero {m _} x := by
    funext tup
    have hsub : (fun i : Fin m ↦ tup (Fin.castAdd 0 i)) = tup :=
      funext fun _ ↦ congrArg tup (Fin.ext rfl)
    exact (congrArg (fun u ↦ tupleAppend (x u) (fun j : Fin 0 ↦ tup (Fin.natAdd m j))) hsub).trans
      (tupleAppend_empty_right (x tup) _)

theorem end0_hom_def (M : Type u) (m n : ℕ) : (end0 M).Hom m n = ((Fin m → M) → (Fin n → M)) := rfl
@[ext] theorem end0_hom_ext {M : Type u} {m n : ℕ} {f g : (end0 M).Hom m n}
    (h : ∀ tup i, f tup i = g tup i) : f = g := funext fun tup ↦ funext (h tup)
@[simp] theorem end0_id_apply (M : Type u) (m : ℕ) (tup : Fin m → M) :
    (end0 M).id m tup = tup := rfl
@[simp] theorem end0_comp_apply {M : Type u} {m n o : ℕ} (f : (end0 M).Hom m n)
    (g : (end0 M).Hom n o) (tup : Fin m → M) : (end0 M).comp f g tup = g (f tup) := rfl

/-- Explicit evaluation of `(end0 M).boxtimes` as `tupleAppend`. -/
theorem end0_boxtimes_apply {M : Type u} {m n m' n' : ℕ} (f : (end0 M).Hom m n)
    (f' : (end0 M).Hom m' n') (tup : Fin (m + m') → M) :
    (end0 M).boxtimes f f' tup =
      tupleAppend (f fun i ↦ tup (Fin.castAdd m' i)) (f' fun j ↦ tup (Fin.natAdd m j)) := rfl

@[simp] theorem end0_boxtimes_apply_castAdd {M : Type u} {m n m' n' : ℕ} (f : (end0 M).Hom m n)
    (f' : (end0 M).Hom m' n') (tup : Fin (m + m') → M) (i : Fin n) :
    (end0 M).boxtimes f f' tup (Fin.castAdd n' i) = f (fun r ↦ tup (Fin.castAdd m' r)) i :=
  tupleAppend_castAdd _ _ i
@[simp] theorem end0_boxtimes_apply_natAdd {M : Type u} {m n m' n' : ℕ} (f : (end0 M).Hom m n)
    (f' : (end0 M).Hom m' n') (tup : Fin (m + m') → M) (j : Fin n') :
    (end0 M).boxtimes f f' tup (Fin.natAdd n j) = f' (fun s ↦ tup (Fin.natAdd m s)) j :=
  tupleAppend_natAdd _ _ j

/-- A morphism of preoperads `φ : P → Q`: an identity-on-objects strict monoidal functor. -/
structure PreoperadHom (P : Preoperad.{u}) (Q : Preoperad.{v}) : Type (max u v) where
  /-- Action on morphism spaces `P(m, n) → Q(m, n)`. -/
  map : {m n : ℕ} → P.Hom m n → Q.Hom m n
  /-- Preservation of identities. -/
  map_id : ∀ (m : ℕ), map (P.id m) = Q.id m
  /-- Preservation of categorical composition. -/
  map_comp : ∀ {m n o : ℕ} (u : P.Hom m n) (v : P.Hom n o),
    map (P.comp u v) = Q.comp (map u) (map v)
  /-- Preservation of horizontal monoidal products. -/
  map_boxtimes : ∀ {m n m' n' : ℕ} (u : P.Hom m n) (u' : P.Hom m' n'),
    map (P.boxtimes u u') = Q.boxtimes (map u) (map u')

namespace PreoperadHom

attribute [simp] map_id map_comp map_boxtimes

@[ext] theorem ext {P : Preoperad.{u}} {Q : Preoperad.{v}} {φ ψ : PreoperadHom P Q}
    (h : ∀ {m n : ℕ} (x : P.Hom m n), φ.map x = ψ.map x) : φ = ψ := by
  cases φ; cases ψ; congr; funext m n x; exact h x

@[simp] theorem map_castHom {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q)
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (x : P.Hom m n) :
    φ.map (P.castHom hm hn x) = Q.castHom hm hn (φ.map x) := by subst hm hn; rfl

/-- Identity morphism of a preoperad `P`. -/
def id (P : Preoperad.{u}) : PreoperadHom P P where
  map x := x
  map_id _ := rfl
  map_comp _ _ := rfl
  map_boxtimes _ _ := rfl

@[simp] theorem id_map (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    (PreoperadHom.id P).map x = x := rfl

/-- Left-to-right composition `φ · ψ` (`seq φ ψ`) of preoperad morphisms. -/
def seq {P : Preoperad.{u}} {Q : Preoperad.{v}} {R : Preoperad.{w}}
    (φ : PreoperadHom P Q) (ψ : PreoperadHom Q R) : PreoperadHom P R where
  map x := ψ.map (φ.map x)
  map_id m := by simp
  map_comp u v := by simp
  map_boxtimes u u' := by simp

@[simp] theorem seq_map {P : Preoperad.{u}} {Q : Preoperad.{v}} {R : Preoperad.{w}}
    (φ : PreoperadHom P Q) (ψ : PreoperadHom Q R) {m n : ℕ} (x : P.Hom m n) :
    (φ.seq ψ).map x = ψ.map (φ.map x) := rfl
@[simp] theorem id_seq {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q) :
    (PreoperadHom.id P).seq φ = φ := by ext; rfl
@[simp] theorem seq_id {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q) :
    φ.seq (PreoperadHom.id Q) = φ := by ext; rfl
@[simp] theorem seq_assoc {P : Preoperad.{u}} {Q : Preoperad.{v}} {R : Preoperad.{w}}
    {S : Preoperad.{z}} (φ : PreoperadHom P Q) (ψ : PreoperadHom Q R) (χ : PreoperadHom R S) :
    (φ.seq ψ).seq χ = φ.seq (ψ.seq χ) := by ext; rfl

/-- Underlying morphism of total biindexed sets induced by a preoperad morphism. -/
def toBiindexedHom {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q) :
    BiindexedHom P.toBiindexedSet Q.toBiindexedSet where
  toFun p := ⟨p.1, p.2.1, φ.map p.2.2⟩
  map_src _ := rfl
  map_tgt _ := rfl

@[simp] theorem toBiindexedHom_biiMk {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (φ : PreoperadHom P Q) {m n : ℕ} (x : P.Hom m n) :
    φ.toBiindexedHom (P.biiMk x) = Q.biiMk (φ.map x) := rfl
@[simp] theorem id_toBiindexedHom (P : Preoperad.{u}) :
    (PreoperadHom.id P).toBiindexedHom = BiindexedHom.id P.toBiindexedSet := by
  ext ⟨_, _, _⟩; rfl
@[simp] theorem seq_toBiindexedHom {P : Preoperad.{u}} {Q : Preoperad.{v}} {R : Preoperad.{w}}
    (φ : PreoperadHom P Q) (ψ : PreoperadHom Q R) :
    (φ.seq ψ).toBiindexedHom = φ.toBiindexedHom.seq ψ.toBiindexedHom := by ext ⟨_, _, _⟩; rfl

section
variable {P : Preoperad.{u}} {Q : Preoperad.{v}}

/-- Mathlib functor `P.Obj ⥤ Q.Obj` induced by a preoperad morphism `φ : P → Q`. -/
def toFunctor (φ : PreoperadHom P Q) : CategoryTheory.Functor P.Obj Q.Obj where
  obj a := ⟨a.val⟩
  map f := φ.map f
  map_id a := by exact φ.map_id a.val
  map_comp f g := by exact φ.map_comp f g

theorem toFunctor_obj_def (φ : PreoperadHom P Q) (a : P.Obj) : φ.toFunctor.obj a = ⟨a.val⟩ := rfl
theorem toFunctor_map_def (φ : PreoperadHom P Q) {a b : P.Obj} (f : a ⟶ b) :
    φ.toFunctor.map f = φ.map f := rfl

private lemma map_obj_eqToHom (φ : PreoperadHom P Q) {a b : P.Obj} (h : a = b) :
    φ.map (CategoryTheory.eqToHom h) =
      CategoryTheory.eqToHom (congrArg (fun c : P.Obj ↦ (⟨c.val⟩ : Q.Obj)) h) := by
  cases h; exact φ.map_id a.val

/-- Core monoidal structure witness for `φ.toFunctor` with identity unit and tensorator. -/
def toCoreMonoidal (φ : PreoperadHom P Q) : CategoryTheory.Functor.CoreMonoidal φ.toFunctor where
  εIso := CategoryTheory.Iso.refl _
  μIso _ _ := CategoryTheory.Iso.refl _
  μIso_hom_natural_left f x' := by
    change Q.comp (Q.boxtimes (φ.map f) (Q.id x'.val)) (Q.id _) =
      Q.comp (Q.id _) (φ.map (P.boxtimes f (P.id x'.val))); simp
  μIso_hom_natural_right x' f := by
    change Q.comp (Q.boxtimes (Q.id x'.val) (φ.map f)) (Q.id _) =
      Q.comp (Q.id _) (φ.map (P.boxtimes (P.id x'.val) f)); simp
  associativity x y z := by
    rw [P.obj_associator_hom, Q.obj_associator_hom]; dsimp [toFunctor, CategoryTheory.Iso.refl]
    simp [φ.map_obj_eqToHom]
  left_unitality x := by
    rw [P.obj_leftUnitor_hom, Q.obj_leftUnitor_hom]; dsimp [toFunctor, CategoryTheory.Iso.refl]
    simp [φ.map_obj_eqToHom]
  right_unitality x := by
    rw [P.obj_rightUnitor_hom, Q.obj_rightUnitor_hom]; dsimp [toFunctor, CategoryTheory.Iso.refl]
    simp only [CategoryTheory.MonoidalCategory.whiskerLeft_id, CategoryTheory.Category.id_comp]
    change Q.id x.val = φ.map (P.id x.val); exact (φ.map_id x.val).symm

/-- Strong (strict) monoidal functor instance on `φ.toFunctor` for a preoperad morphism `φ`. -/
instance instMonoidalToFunctor (φ : PreoperadHom P Q) :
    CategoryTheory.Functor.Monoidal φ.toFunctor :=
  (toCoreMonoidal φ).toMonoidal

end

end PreoperadHom

/-! ### Block-swap maps `seMap`, modular reduction maps `heMap`, and monoidal powers -/

/-- Block-swap map `s_{m, m'} : Fin (m + m') → Fin (m' + m)` in `map0.Hom (m + m') (m' + m)`,
sending the first `m` indices forward by `m'` and the last `m'` indices backward by `m`. -/
def seMap (m m' : ℕ) : map0.Hom (m + m') (m' + m) := ⇑finAddFlip

theorem seMap_def (m m' : ℕ) : seMap m m' = ⇑finAddFlip := rfl
@[simp] theorem seMap_castAdd (m m' : ℕ) (i : Fin m) :
    seMap m m' (Fin.castAdd m' i) = Fin.natAdd m' i := finAddFlip_apply_castAdd i m'
@[simp] theorem seMap_natAdd (m m' : ℕ) (j : Fin m') :
    seMap m m' (Fin.natAdd m j) = Fin.castAdd m j := finAddFlip_apply_natAdd j m

/-- Explicit value formula for `seMap m m'` on `i < m`: `(seMap m m' i).val = i.val + m'`. -/
theorem val_seMap_of_lt {m m' : ℕ} (i : Fin (m + m')) (hi : i.val < m) :
    (seMap m m' i).val = i.val + m' := by
  have hieq : i = Fin.castAdd m' ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [hieq]
  rw [seMap_castAdd, Fin.val_natAdd, Nat.add_comm]

/-- Explicit value formula for `seMap m m'` on `m ≤ i`: `(seMap m m' i).val = i.val - m`. -/
theorem val_seMap_of_ge {m m' : ℕ} (i : Fin (m + m')) (hi : m ≤ i.val) :
    (seMap m m' i).val = i.val - m := by
  have hieq : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp [Nat.add_sub_cancel' hi])
  conv_lhs => rw [hieq]
  rw [seMap_natAdd, Fin.val_castAdd]

/-- Block-swap permutation on `Fin (m + m')` obtained by composing `seMap m m'` with
`finCongr (Nat.add_comm m' m)`. -/
def sePerm (m m' : ℕ) : Equiv.Perm (Fin (m + m')) :=
  finAddFlip.trans (finCongr (Nat.add_comm m' m))

theorem sePerm_def (m m' : ℕ) :
    sePerm m m' = finAddFlip.trans (finCongr (Nat.add_comm m' m)) := rfl

/-- Relation between `sePerm m m'` and `seMap m m'` via `finCongr (Nat.add_comm m' m)`. -/
theorem sePerm_apply (m m' : ℕ) (i : Fin (m + m')) :
    sePerm m m' i = finCongr (Nat.add_comm m' m) (seMap m m' i) := rfl
@[simp] theorem val_sePerm (m m' : ℕ) (i : Fin (m + m')) :
    (sePerm m m' i).val = (seMap m m' i).val := rfl

/-- Modular reduction map `h_{m, m'} : Fin (m' * m) → Fin m'` in `map0.Hom (m' * m) m'`, sending
`i` to `i mod m'`. -/
def heMap (m m' : ℕ) : map0.Hom (m' * m) m' :=
  fun i ↦ ⟨i.val % m', Nat.mod_lt i.val (Nat.pos_of_ne_zero fun h0 ↦ by
    have hlt := i.isLt; simp [h0] at hlt)⟩

@[simp] theorem val_heMap (m m' : ℕ) (i : Fin (m' * m)) : (heMap m m' i).val = i.val % m' := rfl
@[simp] theorem heMap_castAdd (m m' : ℕ) (i : Fin (m' * m)) :
    heMap (m + 1) m' (Fin.castAdd m' i) = heMap m m' i := by ext; simp
@[simp] theorem heMap_natAdd (m m' : ℕ) (j : Fin m') :
    heMap (m + 1) m' (Fin.natAdd (m' * m) j) = j := by ext; simp [Nat.mod_eq_of_lt j.isLt]
@[simp] theorem heMap_zero_left (m' : ℕ) : heMap 0 m' = Fin.elim0 := by ext i; exact Fin.elim0 i
/-- Special case `h_{0, 0} = id_0` in `map0.Hom 0 0`. -/
theorem heMap_zero_zero : heMap 0 0 = map0.id 0 := Subsingleton.elim _ _

/-- Special case `h_{2, 0} = id_0` in `map0.Hom 0 0`. -/
@[simp] theorem heMap_two_zero : heMap 2 0 = map0.id 0 := Subsingleton.elim _ _

/-- Heterogeneous identity `HEq (heMap m 0) (map0.id 0)` across `0 * m = 0`. -/
theorem heMap_zero_right_heq (m : ℕ) : HEq (heMap m 0) (map0.id 0) :=
  Function.hfunext (congrArg Fin (Nat.zero_mul m)) fun i _ _ ↦
    Fin.elim0 (Fin.cast (Nat.zero_mul m) i)

/-- Unique 1-indexed modular characterization of `heMap m m' i`: for `r : Fin m'`, `r` equals
`heMap m m' i` if and only if `m'` divides `(i + 1) - (r + 1)` over `ℤ`. -/
theorem eq_heMap_iff_dvd {m m' : ℕ} (i : Fin (m' * m)) (r : Fin m') :
    r = heMap m m' i ↔ (m' : ℤ) ∣ ((i.val + 1 : ℤ) - (r.val + 1 : ℤ)) := by
  rw [Fin.ext_iff, val_heMap]
  refine ⟨fun hr ↦ ⟨(i.val / m' : ℕ), ?_⟩, ?_⟩
  · have hdiv : (m' : ℤ) * (i.val / m' : ℕ) + (i.val % m' : ℕ) = (i.val : ℤ) := by
      exact_mod_cast Nat.div_add_mod i.val m'
    omega
  · rintro ⟨k, hk⟩
    have hlin : (i.val : ℤ) = (r.val : ℤ) + (m' : ℤ) * k := by omega
    have hmod : ((i.val % m' : ℕ) : ℤ) = (r.val : ℤ) := by
      rw [Int.natCast_emod, hlin, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt)]
    exact Int.ofNat.inj hmod.symm

namespace Preoperad

/-- Recursive horizontal monoidal power `x^{\boxtimes a} : P.Hom (m * a) (n * a)` in a preoperad,
with `x^{\boxtimes 0} = id_0` and `x^{\boxtimes (a + 1)} = x^{\boxtimes a} ⊠ x`. -/
def tensorPow (P : Preoperad.{u}) : ∀ (a : ℕ) {m n : ℕ}, P.Hom m n → P.Hom (m * a) (n * a)
  | 0, _, _, _ => P.id 0
  | a + 1, _, _, x => P.boxtimes (P.tensorPow a x) x

@[simp] theorem tensorPow_zero (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    P.tensorPow 0 x = P.id 0 := rfl
@[simp] theorem tensorPow_succ (P : Preoperad.{u}) (a : ℕ) {m n : ℕ} (x : P.Hom m n) :
    P.tensorPow (a + 1) x = P.boxtimes (P.tensorPow a x) x := rfl
@[simp] theorem tensorPow_id (P : Preoperad.{u}) (a m : ℕ) :
    P.tensorPow a (P.id m) = P.id (m * a) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [tensorPow_succ, ih, P.id_boxtimes_id]; rfl

/-- Functoriality of `tensorPow` with respect to categorical composition:
`(u · v)^{\boxtimes a} = u^{\boxtimes a} · v^{\boxtimes a}`. -/
theorem tensorPow_comp (P : Preoperad.{u}) (a : ℕ) {m n o : ℕ} (u : P.Hom m n) (v : P.Hom n o) :
    P.tensorPow a (P.comp u v) = P.comp (P.tensorPow a u) (P.tensorPow a v) := by
  induction a with
  | zero => simp
  | succ a ih => simp [ih, P.boxtimes_comp]

private lemma boxtimes_heq_of_heq (P : Preoperad.{u}) {m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂')
    {x₁ : P.Hom m₁ n₁} {y₁ : P.Hom m₁' n₁'} {x₂ : P.Hom m₂ n₂} {y₂ : P.Hom m₂' n₂'}
    (h₁ : HEq x₁ y₁) (h₂ : HEq x₂ y₂) : HEq (P.boxtimes x₁ x₂) (P.boxtimes y₁ y₂) := by
  subst hm₁ hn₁ hm₂ hn₂; cases h₁; cases h₂; rfl

/-- First monoidal power `x^{\boxtimes 1}` is heterogeneously equal to `x`. -/
theorem tensorPow_one_heq (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    HEq (P.tensorPow 1 x) x := P.id_zero_boxtimes_heq x

/-- Second monoidal power `x^{\boxtimes 2}` is heterogeneously equal to `x ⊠ x`. -/
theorem tensorPow_two_heq (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n) :
    HEq (P.tensorPow 2 x) (P.boxtimes x x) :=
  P.boxtimes_heq_of_heq (Nat.zero_add m) (Nat.zero_add n) rfl rfl (P.id_zero_boxtimes_heq x) HEq.rfl

/-- Cast-free identity `x^{\boxtimes 1} = rhs` when `x` is heterogeneously equal to `rhs`. -/
theorem tensorPow_one_eq (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n)
    {rhs : P.Hom (m * 1) (n * 1)} (h : HEq x rhs := by rfl) : P.tensorPow 1 x = rhs :=
  eq_of_heq ((P.tensorPow_one_heq x).trans h)

/-- Cast-free identity `x^{\boxtimes 2} = rhs` when `x ⊠ x` is heterogeneously equal to `rhs`. -/
theorem tensorPow_two_eq (P : Preoperad.{u}) {m n : ℕ} (x : P.Hom m n)
    {rhs : P.Hom (m * 2) (n * 2)} (h : HEq (P.boxtimes x x) rhs := by rfl) :
    P.tensorPow 2 x = rhs :=
  eq_of_heq ((P.tensorPow_two_heq x).trans h)

@[simp] theorem op_tensorPow_opMk (P : Preoperad.{u}) (a : ℕ) {m n : ℕ} (f : P.Hom m n) :
    P.op.tensorPow a (opMk f) = opMk (P.tensorPow a f) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [tensorPow_succ, tensorPow_succ, ih, op_boxtimes_opMk]

end Preoperad

@[simp] theorem PreoperadHom.map_tensorPow {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (φ : PreoperadHom P Q) (a : ℕ) {m n : ℕ} (x : P.Hom m n) :
    φ.map (P.tensorPow a x) = Q.tensorPow a (φ.map x) := by
  induction a with
  | zero => simp
  | succ a ih => simp [ih]

/-! ### Eggert-operads, `end0Operad`, morphisms, and algebras -/

/-- An Eggert-operad `(P_0, p_0)`: a set-preoperad `preoperad` equipped with a structure morphism
`structHom : map0Op → preoperad` satisfying the braiding and branching properties. -/
structure EggertOperad : Type (u + 1) where
  /-- Underlying set-preoperad `P_0`. -/
  preoperad : Preoperad.{u}
  /-- Structure morphism `p_0 : Map_0^op → P_0`. -/
  structHom : PreoperadHom map0Op preoperad
  /-- Braiding property: `s_{m, m'}^op p_0 · (x ⊠ x') = (x' ⊠ x) · s_{n, n'}^op p_0`. -/
  braiding : ∀ {m n m' n' : ℕ} (x : preoperad.Hom m n) (x' : preoperad.Hom m' n'),
    preoperad.comp (structHom.map (Preoperad.opMk (seMap m m'))) (preoperad.boxtimes x x') =
      preoperad.comp (preoperad.boxtimes x' x) (structHom.map (Preoperad.opMk (seMap n n')))
  /-- Branching property: `h_{a, m}^op p_0 · x^{\boxtimes a} = x · h_{a, n}^op p_0`. -/
  branching : ∀ (a : ℕ) {m n : ℕ} (x : preoperad.Hom m n),
    preoperad.comp (structHom.map (Preoperad.opMk (heMap a m))) (preoperad.tensorPow a x) =
      preoperad.comp x (structHom.map (Preoperad.opMk (heMap a n)))

namespace EggertOperad

/-- Equality criterion for Eggert-operads from equality of underlying preoperads and pointwise
heterogeneous equality of structure morphisms. -/
theorem ext_of_preoperad_eq {O₁ O₂ : EggertOperad.{u}} (hP : O₁.preoperad = O₂.preoperad)
    (hS : ∀ {n m : ℕ} (f : map0Op.Hom n m), HEq (O₁.structHom.map f) (O₂.structHom.map f)) :
    O₁ = O₂ := by
  cases O₁; cases O₂; dsimp at hP; subst hP; congr
  exact PreoperadHom.ext fun f ↦ eq_of_heq (hS f)

/-- Total biindexed set underlying an Eggert-operad. -/
def toBiindexedSet (O : EggertOperad.{u}) : BiindexedSet.{u} := O.preoperad.toBiindexedSet

theorem toBiindexedSet_def (O : EggertOperad.{u}) :
    O.toBiindexedSet = O.preoperad.toBiindexedSet := rfl

/-- Every morphism `x ∈ O(m, 0)` with target arity `0` equals `h_{0, m}^op p_0` (uniqueness of
target-zero operations, proved via `branching 0`). -/
theorem eq_structHom_heMap_zero (O : EggertOperad.{u}) {m : ℕ} (x : O.preoperad.Hom m 0) :
    x = O.structHom.map (Preoperad.opMk (heMap 0 m)) := by
  have hb := O.branching 0 x
  have h1 := O.preoperad.comp_id (O.structHom.map (Preoperad.opMk (heMap 0 m)))
  have h2 : O.structHom.map (Preoperad.opMk (heMap 0 0)) = O.preoperad.id 0 := by
    rw [heMap_zero_zero]; exact O.structHom.map_id 0
  exact ((h1.symm.trans hb).trans ((congrArg (O.preoperad.comp x) h2).trans
    (O.preoperad.comp_id x))).symm

/-- For every Eggert-operad `O` and source arity `m`, `O.preoperad.Hom m 0` has a unique element. -/
@[instance_reducible]
def hom_zero_unique (O : EggertOperad.{u}) (m : ℕ) : Unique (O.preoperad.Hom m 0) where
  default := O.structHom.map (Preoperad.opMk (heMap 0 m))
  uniq x := O.eq_structHom_heMap_zero x

theorem hom_zero_unique_default (O : EggertOperad.{u}) (m : ℕ) :
    (O.hom_zero_unique m).default = O.structHom.map (Preoperad.opMk (heMap 0 m)) := rfl

/-- Subsingleton instance on target-zero morphism spaces `O.preoperad.Hom m 0`. -/
instance instSubsingletonHomZero (O : EggertOperad.{u}) (m : ℕ) :
    Subsingleton (O.preoperad.Hom m 0) :=
  ⟨fun a b ↦ (O.eq_structHom_heMap_zero a).trans (O.eq_structHom_heMap_zero b).symm⟩

/-- Any two morphisms in `O.preoperad.Hom m 0` are equal. -/
theorem hom_zero_eq (O : EggertOperad.{u}) {m : ℕ} (x y : O.preoperad.Hom m 0) : x = y :=
  Subsingleton.elim x y

end EggertOperad

/-- Structure morphism `e_0 : Map_0^op → End_0(M)` sending `f^op` (`f : Fin m → Fin n`) to tuple
reindexing `(x₁, …, xₙ) ↦ (x_{f(1)}, …, x_{f(m)})`. -/
def end0StructHom (M : Type u) : PreoperadHom map0Op (end0 M) where
  map f tup i := tup (f.unop i)
  map_id _ := by ext tup i; rfl
  map_comp _ _ := by ext tup i; rfl
  map_boxtimes _ _ := by ext tup k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [end0]

@[simp] theorem end0StructHom_map_apply (M : Type u) {n m : ℕ} (f : map0Op.Hom n m)
    (tup : Fin n → M) (i : Fin m) : (end0StructHom M).map f tup i = tup (f.unop i) := rfl

/-- Evaluation of `end0StructHom M` on `Preoperad.opMk f`. -/
theorem end0StructHom_map_opMk_apply (M : Type u) {m n : ℕ} (f : map0.Hom m n) (tup : Fin n → M)
    (i : Fin m) : (end0StructHom M).map (Preoperad.opMk f) tup i = tup (f i) := rfl

/-- The endomorphism Eggert-operad `END_0(M) = (End_0(M), e_0)` of a type `M`. -/
def end0Operad (M : Type u) : EggertOperad.{u} where
  preoperad := end0 M
  structHom := end0StructHom M
  braiding x x' := by ext tup k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  branching a {m n} x := by
    induction a with
    | zero => ext tup k; exact Fin.elim0 k
    | succ a ih =>
      ext tup k
      have ih_tup := congrFun ih tup
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [end0_comp_apply, end0StructHom_map_apply, Preoperad.unop_opMk,
          Preoperad.tensorPow_succ, end0_boxtimes_apply_castAdd, heMap_castAdd]
        exact congrFun ih_tup i
      · simp

theorem end0Operad_def (M : Type u) :
    (end0Operad M).preoperad = end0 M ∧ (end0Operad M).structHom = end0StructHom M := ⟨rfl, rfl⟩
@[simp] theorem end0Operad_preoperad (M : Type u) : (end0Operad M).preoperad = end0 M := rfl
@[simp] theorem end0Operad_structHom (M : Type u) : (end0Operad M).structHom = end0StructHom M :=
  rfl

/-- A morphism of Eggert-operads `φ : O₁ → O₂`: a preoperad morphism `toPreoperadHom` compatible
with the structure morphisms via `p_0 · φ = q_0`. -/
structure EggertOperadHom (O₁ : EggertOperad.{u}) (O₂ : EggertOperad.{v}) : Type (max u v) where
  /-- Underlying morphism of preoperads. -/
  toPreoperadHom : PreoperadHom O₁.preoperad O₂.preoperad
  /-- Compatibility `p_0 · φ = q_0` with the structure morphisms from `map0Op`. -/
  comp_structHom : O₁.structHom.seq toPreoperadHom = O₂.structHom

namespace EggertOperadHom

attribute [simp] comp_structHom

section
variable {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}

/-- Equality of operad morphisms from equality of underlying preoperad morphisms. -/
theorem ext_toPreoperadHom {φ ψ : EggertOperadHom O₁ O₂}
    (h : φ.toPreoperadHom = ψ.toPreoperadHom) : φ = ψ := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : EggertOperadHom O₁ O₂}
    (h : ∀ {m n : ℕ} (x : O₁.preoperad.Hom m n),
      φ.toPreoperadHom.map x = ψ.toPreoperadHom.map x) : φ = ψ :=
  ext_toPreoperadHom (PreoperadHom.ext h)

/-- Action of an Eggert-operad morphism `φ : O₁ → O₂` on morphisms `O₁(m, n) → O₂(m, n)`. -/
def map (φ : EggertOperadHom O₁ O₂) {m n : ℕ} (x : O₁.preoperad.Hom m n) : O₂.preoperad.Hom m n :=
  φ.toPreoperadHom.map x

theorem map_def (φ : EggertOperadHom O₁ O₂) {m n : ℕ} (x : O₁.preoperad.Hom m n) :
    φ.map x = φ.toPreoperadHom.map x := rfl
@[simp] theorem toPreoperadHom_map_structHom (φ : EggertOperadHom O₁ O₂) {n m : ℕ}
    (f : map0Op.Hom n m) : φ.toPreoperadHom.map (O₁.structHom.map f) = O₂.structHom.map f :=
  congrArg (fun ψ ↦ ψ.map f) φ.comp_structHom
@[simp] theorem map_structHom (φ : EggertOperadHom O₁ O₂) {n m : ℕ} (f : map0Op.Hom n m) :
    φ.map (O₁.structHom.map f) = O₂.structHom.map f := φ.toPreoperadHom_map_structHom f
@[simp] theorem map_id (φ : EggertOperadHom O₁ O₂) (m : ℕ) :
    φ.map (O₁.preoperad.id m) = O₂.preoperad.id m := φ.toPreoperadHom.map_id m
@[simp] theorem map_comp (φ : EggertOperadHom O₁ O₂) {m n o : ℕ} (u : O₁.preoperad.Hom m n)
    (v : O₁.preoperad.Hom n o) : φ.map (O₁.preoperad.comp u v) = O₂.preoperad.comp (φ.map u)
      (φ.map v) := φ.toPreoperadHom.map_comp u v
@[simp] theorem map_boxtimes (φ : EggertOperadHom O₁ O₂) {m n m' n' : ℕ}
    (u : O₁.preoperad.Hom m n) (u' : O₁.preoperad.Hom m' n') :
    φ.map (O₁.preoperad.boxtimes u u') = O₂.preoperad.boxtimes (φ.map u) (φ.map u') :=
  φ.toPreoperadHom.map_boxtimes u u'
@[simp] theorem map_tensorPow (φ : EggertOperadHom O₁ O₂) (a : ℕ) {m n : ℕ}
    (x : O₁.preoperad.Hom m n) : φ.map (O₁.preoperad.tensorPow a x) =
      O₂.preoperad.tensorPow a (φ.map x) := φ.toPreoperadHom.map_tensorPow a x
@[simp] theorem map_castHom (φ : EggertOperadHom O₁ O₂) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : O₁.preoperad.Hom m n) :
    φ.map (O₁.preoperad.castHom hm hn x) = O₂.preoperad.castHom hm hn (φ.map x) :=
  φ.toPreoperadHom.map_castHom hm hn x

/-- Underlying morphism of total biindexed sets induced by an Eggert-operad morphism. -/
def toBiindexedHom (φ : EggertOperadHom O₁ O₂) : BiindexedHom O₁.toBiindexedSet O₂.toBiindexedSet :=
  φ.toPreoperadHom.toBiindexedHom

theorem toBiindexedHom_def (φ : EggertOperadHom O₁ O₂) :
    φ.toBiindexedHom = φ.toPreoperadHom.toBiindexedHom := rfl
@[simp] theorem toBiindexedHom_biiMk (φ : EggertOperadHom O₁ O₂) {m n : ℕ}
    (x : O₁.preoperad.Hom m n) :
    φ.toBiindexedHom (O₁.preoperad.biiMk x) = O₂.preoperad.biiMk (φ.map x) := rfl

end

/-- Identity morphism of an Eggert-operad `O`. -/
def id (O : EggertOperad.{u}) : EggertOperadHom O O where
  toPreoperadHom := PreoperadHom.id O.preoperad
  comp_structHom := by simp

theorem id_def (O : EggertOperad.{u}) :
    (EggertOperadHom.id O).toPreoperadHom = PreoperadHom.id O.preoperad := rfl
@[simp] theorem id_toPreoperadHom (O : EggertOperad.{u}) :
    (EggertOperadHom.id O).toPreoperadHom = PreoperadHom.id O.preoperad := rfl
@[simp] theorem id_map (O : EggertOperad.{u}) {m n : ℕ} (x : O.preoperad.Hom m n) :
    (EggertOperadHom.id O).map x = x := rfl

/-- Left-to-right composition `φ · ψ` (`seq φ ψ`) of Eggert-operad morphisms. -/
def seq {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}} {O₃ : EggertOperad.{w}}
    (φ : EggertOperadHom O₁ O₂) (ψ : EggertOperadHom O₂ O₃) : EggertOperadHom O₁ O₃ where
  toPreoperadHom := φ.toPreoperadHom.seq ψ.toPreoperadHom
  comp_structHom := by rw [← PreoperadHom.seq_assoc, φ.comp_structHom, ψ.comp_structHom]

theorem seq_def {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}} {O₃ : EggertOperad.{w}}
    (φ : EggertOperadHom O₁ O₂) (ψ : EggertOperadHom O₂ O₃) :
    (φ.seq ψ).toPreoperadHom = φ.toPreoperadHom.seq ψ.toPreoperadHom := rfl
@[simp] theorem seq_toPreoperadHom {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {O₃ : EggertOperad.{w}} (φ : EggertOperadHom O₁ O₂) (ψ : EggertOperadHom O₂ O₃) :
    (φ.seq ψ).toPreoperadHom = φ.toPreoperadHom.seq ψ.toPreoperadHom := rfl
@[simp] theorem seq_map {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}} {O₃ : EggertOperad.{w}}
    (φ : EggertOperadHom O₁ O₂) (ψ : EggertOperadHom O₂ O₃) {m n : ℕ}
    (x : O₁.preoperad.Hom m n) : (φ.seq ψ).map x = ψ.map (φ.map x) := rfl
@[simp] theorem id_seq {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (φ : EggertOperadHom O₁ O₂) : (EggertOperadHom.id O₁).seq φ = φ := by ext; rfl
@[simp] theorem seq_id {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (φ : EggertOperadHom O₁ O₂) : φ.seq (EggertOperadHom.id O₂) = φ := by ext; rfl
@[simp] theorem seq_assoc {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {O₃ : EggertOperad.{w}} {O₄ : EggertOperad.{z}} (φ : EggertOperadHom O₁ O₂)
    (ψ : EggertOperadHom O₂ O₃) (χ : EggertOperadHom O₃ O₄) :
    (φ.seq ψ).seq χ = φ.seq (ψ.seq χ) := by ext; rfl
@[simp] theorem seq_toBiindexedHom {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {O₃ : EggertOperad.{w}} (φ : EggertOperadHom O₁ O₂) (ψ : EggertOperadHom O₂ O₃) :
    (φ.seq ψ).toBiindexedHom = φ.toBiindexedHom.seq ψ.toBiindexedHom := by ext ⟨_, _, _⟩; rfl

end EggertOperadHom

/-- An `O`-algebra `(M, φ_0)` over an Eggert-operad `O`: a carrier type `M : Type v` together with
an Eggert-operad morphism `action : O → end0Operad M`. -/
structure OperadAlgebra (O : EggertOperad.{u}) : Type (max u (v + 1)) where
  /-- Underlying carrier type `M`. -/
  Carrier : Type v
  /-- Structure morphism `φ_0 : O → END_0(M)`. -/
  action : EggertOperadHom O (end0Operad Carrier)

namespace OperadAlgebra

section
variable {O : EggertOperad.{u}}

/-- Evaluation of an operation `x ∈ O(m, n)` on an `m`-tuple in an `O`-algebra `A`. -/
def eval (A : OperadAlgebra.{u, v} O) {m n : ℕ} (x : O.preoperad.Hom m n)
    (tup : Fin m → A.Carrier) : Fin n → A.Carrier := A.action.map x tup

theorem eval_def (A : OperadAlgebra.{u, v} O) {m n : ℕ} (x : O.preoperad.Hom m n)
    (tup : Fin m → A.Carrier) : A.eval x tup = A.action.map x tup := rfl
@[simp] theorem eval_id (A : OperadAlgebra.{u, v} O) (m : ℕ) (tup : Fin m → A.Carrier) :
    A.eval (O.preoperad.id m) tup = tup := by rw [eval, A.action.map_id]; rfl
@[simp] theorem eval_comp (A : OperadAlgebra.{u, v} O) {m n o : ℕ} (u : O.preoperad.Hom m n)
    (v : O.preoperad.Hom n o) (tup : Fin m → A.Carrier) :
    A.eval (O.preoperad.comp u v) tup = A.eval v (A.eval u tup) := by
  rw [eval, eval, eval, A.action.map_comp]; rfl
@[simp] theorem eval_boxtimes (A : OperadAlgebra.{u, v} O) {m n m' n' : ℕ}
    (u : O.preoperad.Hom m n) (u' : O.preoperad.Hom m' n') (tup : Fin (m + m') → A.Carrier) :
    A.eval (O.preoperad.boxtimes u u') tup =
      tupleAppend (A.eval u fun i ↦ tup (Fin.castAdd m' i))
        (A.eval u' fun j ↦ tup (Fin.natAdd m j)) := by
  rw [eval, eval, eval, A.action.map_boxtimes]; rfl
@[simp] theorem eval_structHom (A : OperadAlgebra.{u, v} O) {n m : ℕ} (f : map0Op.Hom n m)
    (tup : Fin n → A.Carrier) (i : Fin m) : A.eval (O.structHom.map f) tup i = tup (f.unop i) := by
  rw [eval, A.action.map_structHom]; rfl

end

end OperadAlgebra

end Papers.arxiv_2305_01854
