module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Multiple-inheritance hazards
   in dependently-typed algebraic hierarchies", arXiv:2306.00617,
   https://arxiv.org/abs/2306.00617. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Concrete Algebraic Hierarchies: Flat, Nested, `flat_hack`, Root, and Mathlib Examples

Direct Lean 4 realizations of every algebraic hierarchy, dependent typeclass, and kernel
structure-$\eta$ example in Eric Wieser, *"Multiple-inheritance hazards in dependently-typed
algebraic hierarchies"* (`arXiv:2306.00617`, §§2, 3, 4.1, 4.2, 4.4).

Unlike the paper's abbreviated listings (which omit proof fields and leave `neg_smul` as `sorry`),
every hierarchy below carries its algebraic axioms so that `neg_smul` and all concrete `ℤ`
witnesses are proved without `sorry` under standard Lean axioms.

## Main definitions

* `Flat`: Listing 2a flat inheritance encoding (§2.1, §§3.1–3.2).
* `Nested`: Listing 2b nested inheritance encoding with preferred projections and priority-100
  non-preferred constructors (§2.2, §§3.1–3.2, §4.1).
* `Extends`: Listing 1 hierarchy using Lean 4's built-in `extends` (§2).
* `StructEta.Point`: Two-coordinate integer point witnessing kernel structure $\eta$ (§4.1).
* `FlatHack`: Star-tree `flat_hack` hierarchy (§4.2, Fig. 3a).
* `Root`: Atomic root-typeclass `Module` encoding taking six root arguments (§4.4).

## Main results

* `Flat.neg_smul`, `Flat.ring_neg_smul`, `Flat.ring_diamond_rfl`: Flat diamond coherence and
  module negation law (§§2.1, 3.1–3.2).
* `Nested.neg_smul`, `Nested.ring_neg_smul`, `Nested.ring_diamond_rfl`: Listing 2b diamond
  coherence restored by Lean 4's kernel structure $\eta$-reduction (§§2.2, 3.2, 4.1).
* `MathlibExamples`: Dependent typeclass diamond checks on upstream Mathlib's `Module`,
  `Algebra`, `StarRing`, and `CStarRing` (§3.4).
* `StructEta.point_eq_mk_iff`, `StructEta.equiv_symm_symm_rfl`: Kernel $\eta$-equalities (§4.1).
* `FlatHack.ring_diamond_rfl`, `Root.ring_neg_smul`: Mitigation checks (§§4.2, 4.4).
-/

public section

namespace Papers.arxiv_2306_00617

universe u v

/-! ### Section 2.1 & Sections 3.1–3.2: Flat Inheritance (Listing 2a) -/

namespace Flat

/-- Additive monoid in the flat encoding (Listing 2a, §2.1). -/
class AddMonoid (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a

/-- Commutative additive monoid in the flat encoding (Listing 2a, §2.1). -/
class AddCommMonoid (α : Type u) where
  /-- Additive identity element (copied flat). -/
  zero : α
  /-- Binary addition operation (copied flat). -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a

/-- Forgetful flat coercion `AddCommMonoid → AddMonoid`. -/
scoped instance instAddMonoidOfAddCommMonoid (α : Type u) [i : AddCommMonoid α] :
    AddMonoid α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero

/-- Semiring in the flat encoding (Listing 2a, §2.1). -/
class Semiring (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a zero = zero

/-- Forgetful flat coercion `Semiring → AddCommMonoid`. -/
scoped instance instAddCommMonoidOfSemiring (α : Type u) [i : Semiring α] :
    AddCommMonoid α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm

/-- Additive group in the flat encoding (Listing 2a, §2.1). -/
class AddGroup (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

/-- Forgetful flat coercion `AddGroup → AddMonoid`. -/
scoped instance instAddMonoidOfAddGroup (α : Type u) [i : AddGroup α] : AddMonoid α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero

/-- Commutative additive group in the flat encoding (Listing 2a, §2.1). -/
class AddCommGroup (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

/-- Forgetful flat coercion `AddCommGroup → AddGroup`. -/
scoped instance instAddGroupOfAddCommGroup (α : Type u) [i : AddCommGroup α] :
    AddGroup α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  neg := i.neg
  neg_add_cancel := i.neg_add_cancel

/-- Forgetful flat coercion `AddCommGroup → AddCommMonoid`. -/
scoped instance instAddCommMonoidOfAddCommGroup (α : Type u) [i : AddCommGroup α] :
    AddCommMonoid α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm

/-- Ring in the flat encoding (Listing 2a, §2.1), merging the fields of `Semiring` and
`AddCommGroup`. -/
class Ring (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a zero = zero
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

/-- Forgetful flat coercion `Ring → Semiring`. -/
scoped instance instSemiringOfRing (α : Type u) [i : Ring α] : Semiring α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm
  one := i.one
  mul := i.mul
  mul_assoc := i.mul_assoc
  one_mul := i.one_mul
  mul_one := i.mul_one
  left_distrib := i.left_distrib
  right_distrib := i.right_distrib
  zero_mul := i.zero_mul
  mul_zero := i.mul_zero

/-- Forgetful flat coercion `Ring → AddCommGroup`. -/
scoped instance instAddCommGroupOfRing (α : Type u) [i : Ring α] : AddCommGroup α where
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm
  neg := i.neg
  neg_add_cancel := i.neg_add_cancel

/-- Dependent `Module` typeclass consuming `[Semiring R]` and `[AddCommMonoid M]` (§3). -/
class Module (R : Type u) (M : Type v) [iR : Semiring R] [iM : AddCommMonoid M] where
  /-- Scalar multiplication `r • m`. -/
  smul : R → M → M
  /-- Unitality `1 • m = m`. -/
  one_smul : ∀ m : M, smul iR.one m = m
  /-- Compatibility `(r * s) • m = r • (s • m)`. -/
  mul_smul : ∀ (r s : R) (m : M), smul (iR.mul r s) m = smul r (smul s m)
  /-- Distributivity over module addition. -/
  smul_add : ∀ (r : R) (m n : M), smul r (iM.add m n) = iM.add (smul r m) (smul r n)
  /-- Distributivity over scalar addition. -/
  add_smul : ∀ (r s : R) (m : M), smul (iR.add r s) m = iM.add (smul r m) (smul s m)
  /-- Zero scalar annihilation `0 • m = 0`. -/
  zero_smul : ∀ m : M, smul iR.zero m = iM.zero
  /-- Zero vector annihilation `r • 0 = 0`. -/
  smul_zero : ∀ r : R, smul r iM.zero = iM.zero

/-- Every flat semiring is a module over itself via multiplication (§3.1, Fig. 2a). -/
scoped instance instModuleSelf (R : Type u) [iS : Semiring R] :
    @Module R R iS (@instAddCommMonoidOfSemiring R iS) where
  smul := iS.mul
  one_smul := iS.one_mul
  mul_smul := iS.mul_assoc
  smul_add := iS.left_distrib
  add_smul := iS.right_distrib
  zero_smul := iS.zero_mul
  smul_zero := iS.mul_zero

/-- Flat diamond definitional equality: weakening `Ring R` to `AddCommMonoid R` via `Semiring`
is definitionally equal (`rfl`) to weakening via `AddCommGroup` (§3.2). -/
theorem ring_diamond_rfl (R : Type u) [iR : Ring R] :
    (@instAddCommMonoidOfSemiring R (@instSemiringOfRing R iR)) =
    (@instAddCommMonoidOfAddCommGroup R (@instAddCommGroupOfRing R iR)) :=
  rfl

/-- Every flat ring is a module over itself (§3.1, Fig. 2b). -/
@[expose, instance_reducible]
def ringToModule (R : Type u) [Ring R] : Module R R :=
  inferInstance

/-- Negation-scalar compatibility `(-r) • m = -(r • m)` for a flat ring module (§3.2), proved
genuinely from the ring and module axioms without `sorry`. -/
theorem neg_smul (R : Type u) (M : Type v) [iR : Ring R] [iM : AddCommGroup M]
    [iMod : Module R M] (r : R) (m : M) :
    iMod.smul (AddGroup.neg r) m = AddGroup.neg (iMod.smul r m) := by
  have hsum : iM.add (iMod.smul (iR.neg r) m) (iMod.smul r m) = iM.zero := by
    have h1 := (iMod.add_smul (iR.neg r) r m).symm
    have h2 : iMod.smul (iR.add (iR.neg r) r) m = iM.zero := by
      rw [iR.neg_add_cancel]
      exact iMod.zero_smul m
    exact h1.trans h2
  have hcancel : iM.add (iMod.smul r m) (iM.neg (iMod.smul r m)) = iM.zero := by
    rw [iM.add_comm, iM.neg_add_cancel]
  calc
    iMod.smul (iR.neg r) m
      = iM.add (iMod.smul (iR.neg r) m) iM.zero := (iM.add_zero _).symm
    _ = iM.add (iMod.smul (iR.neg r) m)
          (iM.add (iMod.smul r m) (iM.neg (iMod.smul r m))) := by rw [hcancel]
    _ = iM.add (iM.add (iMod.smul (iR.neg r) m) (iMod.smul r m))
          (iM.neg (iMod.smul r m)) := (iM.add_assoc _ _ _).symm
    _ = iM.add iM.zero (iM.neg (iMod.smul r m)) := by rw [hsum]
    _ = iM.neg (iMod.smul r m) := iM.zero_add _

/-- Applying `neg_smul` to a flat ring `R` viewed as an `R`-module succeeds directly (§3.2). -/
theorem ring_neg_smul (R : Type u) [Ring R] (r r' : R) :
    Module.smul (AddGroup.neg r) r' = AddGroup.neg (Module.smul r r') :=
  neg_smul R R r r'

/-- Non-degenerate concrete `ℤ` inhabitant for `Flat.Ring`. -/
@[expose, instance_reducible]
def intRing : Ring ℤ where
  zero := 0
  add := (· + ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  neg := (- ·)
  neg_add_cancel := Int.add_left_neg

/-- Concrete witness evaluating `Flat.ring_neg_smul` on `ℤ`. -/
theorem int_neg_smul_witness :
    let _ := intRing
    Module.smul (AddGroup.neg (2 : ℤ)) (3 : ℤ) = AddGroup.neg (Module.smul (2 : ℤ) (3 : ℤ)) :=
  let _ := intRing
  ring_neg_smul ℤ 2 3

end Flat

/-! ### Section 2.2, Section 3.2 & Section 4.1: Nested Inheritance (Listing 2b) -/

namespace Nested

/-- Additive monoid in the nested encoding (Listing 2b, §2.2). -/
class AddMonoid (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a

/-- Commutative additive monoid in the nested encoding, embedding `AddMonoid` as its preferred
parent field (Listing 2b, §2.2). -/
class AddCommMonoid (α : Type u) where
  /-- Preferred subobject projection to `AddMonoid`. -/
  toAddMonoid : AddMonoid α
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, toAddMonoid.add a b = toAddMonoid.add b a

attribute [instance_reducible, scoped instance] AddCommMonoid.toAddMonoid

/-- Semiring in the nested encoding, embedding `AddCommMonoid` as its preferred parent field
(Listing 2b, §2.2). -/
class Semiring (α : Type u) where
  /-- Preferred subobject projection to `AddCommMonoid`. -/
  toAddCommMonoid : AddCommMonoid α
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α,
    mul a (toAddCommMonoid.toAddMonoid.add b c) =
      toAddCommMonoid.toAddMonoid.add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α,
    mul (toAddCommMonoid.toAddMonoid.add a b) c =
      toAddCommMonoid.toAddMonoid.add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul toAddCommMonoid.toAddMonoid.zero a = toAddCommMonoid.toAddMonoid.zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a toAddCommMonoid.toAddMonoid.zero = toAddCommMonoid.toAddMonoid.zero

attribute [instance_reducible, scoped instance] Semiring.toAddCommMonoid

/-- Additive group in the nested encoding, embedding `AddMonoid` as its preferred parent field
(Listing 2b, §2.2). -/
class AddGroup (α : Type u) where
  /-- Preferred subobject projection to `AddMonoid`. -/
  toAddMonoid : AddMonoid α
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, toAddMonoid.add (neg a) a = toAddMonoid.zero

attribute [instance_reducible, scoped instance] AddGroup.toAddMonoid

/-- Commutative additive group in the nested encoding, embedding `AddGroup` as its preferred
parent field while constructing `AddCommMonoid` via a low-priority non-preferred instance
(Listing 2b, §2.2). -/
class AddCommGroup (α : Type u) where
  /-- Preferred subobject projection to `AddGroup`. -/
  toAddGroup : AddGroup α
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, toAddGroup.toAddMonoid.add a b = toAddGroup.toAddMonoid.add b a

attribute [instance_reducible, scoped instance] AddCommGroup.toAddGroup

/-- Non-preferred (priority 100) constructor coercion `AddCommGroup → AddCommMonoid`
(Listing 2b, §2.2). -/
scoped instance (priority := 100) instAddCommMonoidOfAddCommGroup (α : Type u)
    [i : AddCommGroup α] : AddCommMonoid α where
  toAddMonoid := i.toAddGroup.toAddMonoid
  add_comm := i.add_comm

/-- Ring in the nested encoding, embedding `Semiring` as its preferred parent field while
constructing `AddCommGroup` via a low-priority non-preferred instance (Listing 2b, §2.2). -/
class Ring (α : Type u) where
  /-- Preferred subobject projection to `Semiring`. -/
  toSemiring : Semiring α
  /-- Unary negation operation (non-overlapping field from `AddCommGroup`). -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α,
    toSemiring.toAddCommMonoid.toAddMonoid.add (neg a) a =
      toSemiring.toAddCommMonoid.toAddMonoid.zero

attribute [instance_reducible, scoped instance] Ring.toSemiring

/-- Non-preferred (priority 100) constructor coercion `Ring → AddCommGroup` (Listing 2b, §2.2). -/
scoped instance (priority := 100) instAddCommGroupOfRing (α : Type u) [i : Ring α] :
    AddCommGroup α where
  toAddGroup :=
    { toAddMonoid := i.toSemiring.toAddCommMonoid.toAddMonoid
      neg := i.neg
      neg_add_cancel := i.neg_add_cancel }
  add_comm := i.toSemiring.toAddCommMonoid.add_comm

/-- Dependent `Module` typeclass on nested `Semiring` and `AddCommMonoid` (§3). -/
class Module (R : Type u) (M : Type v) [iR : Semiring R] [iM : AddCommMonoid M] where
  /-- Scalar multiplication `r • m`. -/
  smul : R → M → M
  /-- Unitality `1 • m = m`. -/
  one_smul : ∀ m : M, smul iR.one m = m
  /-- Compatibility `(r * s) • m = r • (s • m)`. -/
  mul_smul : ∀ (r s : R) (m : M), smul (iR.mul r s) m = smul r (smul s m)
  /-- Distributivity over module addition. -/
  smul_add : ∀ (r : R) (m n : M),
    smul r (iM.toAddMonoid.add m n) = iM.toAddMonoid.add (smul r m) (smul r n)
  /-- Distributivity over scalar addition. -/
  add_smul : ∀ (r s : R) (m : M),
    smul (iR.toAddCommMonoid.toAddMonoid.add r s) m = iM.toAddMonoid.add (smul r m) (smul s m)
  /-- Zero scalar annihilation `0 • m = 0`. -/
  zero_smul : ∀ m : M, smul iR.toAddCommMonoid.toAddMonoid.zero m = iM.toAddMonoid.zero
  /-- Zero vector annihilation `r • 0 = 0`. -/
  smul_zero : ∀ r : R, smul r iM.toAddMonoid.zero = iM.toAddMonoid.zero

/-- Every nested semiring is a module over itself via multiplication (§3.1, Fig. 2a). -/
scoped instance instModuleSelf (R : Type u) [iS : Semiring R] :
    @Module R R iS (@Semiring.toAddCommMonoid R iS) where
  smul := iS.mul
  one_smul := iS.one_mul
  mul_smul := iS.mul_assoc
  smul_add := iS.left_distrib
  add_smul := iS.right_distrib
  zero_smul := iS.zero_mul
  smul_zero := iS.mul_zero

/-- **Listing 2b Diamond in Lean 4 (§3.2 & §4.1)**: While this `rfl` failed in Lean 3 (which
lacked kernel structure $\eta$-reduction; see `HazardAnalysis.lean`), it succeeds by `rfl` in
Lean 4 specifically because the kernel $\eta$-reduces `AddCommMonoid` (§4.1). -/
theorem ring_diamond_rfl (R : Type u) [iR : Ring R] :
    (@Semiring.toAddCommMonoid R (@Ring.toSemiring R iR)) =
    (@instAddCommMonoidOfAddCommGroup R (@instAddCommGroupOfRing R iR)) :=
  rfl

/-- Every nested ring is a module over itself (§3.1, Fig. 2b). -/
@[expose, instance_reducible]
def ringToModule (R : Type u) [Ring R] : Module R R :=
  inferInstance

/-- Negation-scalar compatibility `(-r) • m = -(r • m)` for a nested ring module (§3.2). -/
theorem neg_smul (R : Type u) (M : Type v) [iR : Ring R] [iM : AddCommGroup M]
    [iMod : Module R M] (r : R) (m : M) :
    iMod.smul (AddGroup.neg r) m = AddGroup.neg (iMod.smul r m) := by
  have hsum : iM.toAddGroup.toAddMonoid.add (iMod.smul (iR.neg r) m) (iMod.smul r m) =
      iM.toAddGroup.toAddMonoid.zero := by
    rw [← iMod.add_smul, iR.neg_add_cancel, iMod.zero_smul]
  have hcancel : iM.toAddGroup.toAddMonoid.add (iMod.smul r m)
      (iM.toAddGroup.neg (iMod.smul r m)) = iM.toAddGroup.toAddMonoid.zero := by
    rw [iM.add_comm, iM.toAddGroup.neg_add_cancel]
  calc
    iMod.smul (iR.neg r) m
      = iM.toAddGroup.toAddMonoid.add (iMod.smul (iR.neg r) m)
          iM.toAddGroup.toAddMonoid.zero := (iM.toAddGroup.toAddMonoid.add_zero _).symm
    _ = iM.toAddGroup.toAddMonoid.add (iMod.smul (iR.neg r) m)
          (iM.toAddGroup.toAddMonoid.add (iMod.smul r m)
            (iM.toAddGroup.neg (iMod.smul r m))) := by rw [hcancel]
    _ = iM.toAddGroup.toAddMonoid.add
          (iM.toAddGroup.toAddMonoid.add (iMod.smul (iR.neg r) m) (iMod.smul r m))
          (iM.toAddGroup.neg (iMod.smul r m)) :=
      (iM.toAddGroup.toAddMonoid.add_assoc _ _ _).symm
    _ = iM.toAddGroup.toAddMonoid.add iM.toAddGroup.toAddMonoid.zero
          (iM.toAddGroup.neg (iMod.smul r m)) := by rw [hsum]
    _ = iM.toAddGroup.neg (iMod.smul r m) := iM.toAddGroup.toAddMonoid.zero_add _

/-- Applying `Nested.neg_smul` to a nested ring `R` viewed as an `R`-module succeeds in Lean 4
thanks to kernel structure $\eta$-reduction (§§3.2, 4.1). -/
theorem ring_neg_smul (R : Type u) [Ring R] (r r' : R) :
    Module.smul (AddGroup.neg r) r' = AddGroup.neg (Module.smul r r') :=
  neg_smul R R r r'

/-- Non-degenerate concrete `ℤ` inhabitant for `Nested.Ring`. -/
@[expose, instance_reducible]
def intRing : Ring ℤ where
  toSemiring :=
    { toAddCommMonoid :=
        { toAddMonoid :=
            { zero := 0
              add := (· + ·)
              add_assoc := Int.add_assoc
              zero_add := Int.zero_add
              add_zero := Int.add_zero }
          add_comm := Int.add_comm }
      one := 1
      mul := (· * ·)
      mul_assoc := Int.mul_assoc
      one_mul := Int.one_mul
      mul_one := Int.mul_one
      left_distrib := Int.mul_add
      right_distrib := Int.add_mul
      zero_mul := Int.zero_mul
      mul_zero := Int.mul_zero }
  neg := (- ·)
  neg_add_cancel := Int.add_left_neg

/-- Concrete witness evaluating `Nested.ring_neg_smul` on `ℤ`. -/
theorem int_neg_smul_witness :
    let _ := intRing
    Module.smul (AddGroup.neg (2 : ℤ)) (3 : ℤ) = AddGroup.neg (Module.smul (2 : ℤ) (3 : ℤ)) :=
  let _ := intRing
  ring_neg_smul ℤ 2 3

end Nested

/-! ### Section 2: Built-In `extends` Hierarchy (Listing 1) -/

namespace Extends

/-- Additive monoid via built-in `extends` (Listing 1, §2). -/
class AddMonoid (α : Type u) where
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a

/-- Commutative additive monoid via built-in `extends` (Listing 1, §2). -/
class AddCommMonoid (α : Type u) extends AddMonoid α where
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a

/-- Semiring via built-in `extends` (Listing 1, §2). -/
class Semiring (α : Type u) extends AddCommMonoid α where
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a zero = zero

/-- Additive group via built-in `extends` (Listing 1, §2). -/
class AddGroup (α : Type u) extends AddMonoid α where
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

/-- Commutative additive group via built-in `extends` (Listing 1, §2). -/
class AddCommGroup (α : Type u) extends AddGroup α, AddCommMonoid α

/-- Ring via built-in `extends` (Listing 1, §2). -/
class Ring (α : Type u) extends Semiring α, AddCommGroup α

/-- In Lean 4's built-in nested `extends` elaboration, the diamond commutes definitionally
via kernel structure $\eta$-reduction. -/
theorem ring_diamond_rfl (R : Type u) [iR : Ring R] :
    (@Semiring.toAddCommMonoid R (@Ring.toSemiring R iR)) =
    (@AddCommGroup.toAddCommMonoid R (@Ring.toAddCommGroup R iR)) :=
  rfl

/-- Concrete `ℤ` inhabitant for `Extends.Ring`. -/
@[expose, instance_reducible]
def intRing : Ring ℤ where
  zero := 0
  add := (· + ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  neg := (- ·)
  neg_add_cancel := Int.add_left_neg

end Extends

/-! ### Section 3.4: Other Dependent Typeclasses in Mathlib -/

namespace MathlibExamples

/-- Mathlib's `Ring` to `AddCommMonoid` diamond commutes definitionally by `rfl` (§3.2). -/
theorem mathlib_ring_diamond_rfl (R : Type u) [iR : _root_.Ring R] :
    (@_root_.Semiring.toAddCommMonoid R (@_root_.Ring.toSemiring R iR)) =
    (@_root_.AddCommGroup.toAddCommMonoid R (@_root_.Ring.toAddCommGroup R iR)) :=
  rfl

/-- Mathlib's `Module` typeclass on a ring over itself satisfies `(-r) • m = -(r • m)` (§3.2). -/
theorem mathlib_module_neg_smul {R : Type u} [_root_.Ring R] (r r' : R) :
    (-r) • r' = -(r • r') :=
  _root_.neg_smul r r'

/-- Mathlib's `Algebra` dependent typeclass (`[CommSemiring R] [Semiring A]`, §3.4):
a commutative ring `R` is canonically an `R`-algebra with coherent `Semiring` diamond. -/
theorem mathlib_algebra_diamond_rfl (R : Type u) [iR : _root_.CommRing R] :
    (@_root_.CommSemiring.toSemiring R (@_root_.CommRing.toCommSemiring R iR)) =
    (@_root_.Ring.toSemiring R (@_root_.CommRing.toRing R iR)) :=
  rfl

/-- Concrete witness for Mathlib's `Algebra` typeclass on `ℤ` (§3.4). -/
theorem mathlib_algebra_int_witness : Nonempty (_root_.Algebra ℤ ℤ) :=
  ⟨inferInstance⟩

/-- Concrete witness for Mathlib's `StarRing` mixin typeclass on `ℤ` (§3.4). -/
theorem mathlib_starRing_int_witness : Nonempty (_root_.StarRing ℤ) :=
  ⟨inferInstance⟩

/-- Mathlib's `StarRing` mixin diamond (`NonUnitalRing` to `NonUnitalNonAssocSemiring`, §3.4). -/
theorem mathlib_starRing_diamond_rfl (R : Type u) [iR : _root_.Ring R] :
    (@_root_.NonUnitalSemiring.toNonUnitalNonAssocSemiring R
      (@_root_.Semiring.toNonUnitalSemiring R (@_root_.Ring.toSemiring R iR))) =
    (@_root_.NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring R
      (@_root_.NonUnitalRing.toNonUnitalNonAssocRing R (@_root_.Ring.toNonUnitalRing R iR))) :=
  rfl

/-- Concrete witness for Mathlib's `CStarRing` mixin typeclass on `ℝ` (§3.4). -/
theorem mathlib_cstarRing_real_witness : Nonempty (_root_.CStarRing ℝ) :=
  ⟨inferInstance⟩

end MathlibExamples

/-! ### Section 4.1: Kernel Structure $\eta$-Reduction Examples -/

namespace StructEta

/-- Two-coordinate integer point structure (§4.1). -/
@[ext]
structure Point where
  /-- Horizontal coordinate. -/
  x : ℤ
  /-- Vertical coordinate. -/
  y : ℤ

/-- Kernel structure $\eta$-reduction in Lean 4 (§4.1, `paper.md:276`): any `Point` is
definitionally equal (`rfl`) to its constructor applied to its projections. -/
example (p : Point) : p = { x := p.x, y := p.y } :=
  rfl

/-- Coordinate characterization of `Point` equality complementing kernel structure $\eta$ (§4.1). -/
theorem point_eq_mk_iff (p : Point) (a b : ℤ) : p = { x := a, y := b } ↔ p.x = a ∧ p.y = b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Motivating example for kernel structure $\eta$ (§4.1, [8]): `e.symm.symm = e` holds
definitionally (`rfl`) for any equivalence `e : α ≃ β`. -/
theorem equiv_symm_symm_rfl {α : Type u} {β : Type v} (e : α ≃ β) : e.symm.symm = e :=
  rfl

end StructEta

/-! ### Section 4.2: The `flat_hack` Mitigation (Fig. 3a) -/

namespace FlatHack

/-- Empty root structure prepended to every class to force a star spanning tree of preferred
edges, making all algebraic inheritance edges non-preferred (§4.2, Fig. 3a). -/
class FlatRoot (α : Type u) where

/-- `AddMonoid` with `FlatRoot` as preferred parent (§4.2). -/
class AddMonoid (α : Type u) where
  /-- Preferred projection to the empty root `FlatRoot`. -/
  toFlatRoot : FlatRoot α
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a

attribute [instance_reducible, scoped instance] AddMonoid.toFlatRoot

/-- `AddCommMonoid` with `FlatRoot` as preferred parent (§4.2). -/
class AddCommMonoid (α : Type u) where
  /-- Preferred projection to `FlatRoot`. -/
  toFlatRoot : FlatRoot α
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a

attribute [instance_reducible, scoped instance] AddCommMonoid.toFlatRoot

/-- Non-preferred `flat_hack` coercion `AddCommMonoid → AddMonoid`. -/
scoped instance (priority := 100) instAddMonoidOfAddCommMonoid (α : Type u)
    [i : AddCommMonoid α] : AddMonoid α where
  toFlatRoot := i.toFlatRoot
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero

/-- `Semiring` with `FlatRoot` as preferred parent (§4.2). -/
class Semiring (α : Type u) where
  /-- Preferred projection to `FlatRoot`. -/
  toFlatRoot : FlatRoot α
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a zero = zero

attribute [instance_reducible, scoped instance] Semiring.toFlatRoot

/-- Non-preferred `flat_hack` coercion `Semiring → AddCommMonoid`. -/
scoped instance (priority := 100) instAddCommMonoidOfSemiring (α : Type u)
    [i : Semiring α] : AddCommMonoid α where
  toFlatRoot := i.toFlatRoot
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm

/-- `AddCommGroup` with `FlatRoot` as preferred parent (§4.2). -/
class AddCommGroup (α : Type u) where
  /-- Preferred projection to `FlatRoot`. -/
  toFlatRoot : FlatRoot α
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

attribute [instance_reducible, scoped instance] AddCommGroup.toFlatRoot

/-- Non-preferred `flat_hack` coercion `AddCommGroup → AddCommMonoid`. -/
scoped instance (priority := 100) instAddCommMonoidOfAddCommGroup (α : Type u)
    [i : AddCommGroup α] : AddCommMonoid α where
  toFlatRoot := i.toFlatRoot
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm

/-- `Ring` with `FlatRoot` as preferred parent (§4.2). -/
class Ring (α : Type u) where
  /-- Preferred projection to `FlatRoot`. -/
  toFlatRoot : FlatRoot α
  /-- Additive identity element. -/
  zero : α
  /-- Binary addition operation. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law for `zero`. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law for `zero`. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity element. -/
  one : α
  /-- Binary multiplication operation. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left identity law for `one`. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right identity law for `one`. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left annihilation by `zero`. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right annihilation by `zero`. -/
  mul_zero : ∀ a : α, mul a zero = zero
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

attribute [instance_reducible, scoped instance] Ring.toFlatRoot

/-- Non-preferred `flat_hack` coercion `Ring → Semiring`. -/
scoped instance (priority := 100) instSemiringOfRing (α : Type u) [i : Ring α] :
    Semiring α where
  toFlatRoot := i.toFlatRoot
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm
  one := i.one
  mul := i.mul
  mul_assoc := i.mul_assoc
  one_mul := i.one_mul
  mul_one := i.mul_one
  left_distrib := i.left_distrib
  right_distrib := i.right_distrib
  zero_mul := i.zero_mul
  mul_zero := i.mul_zero

/-- Non-preferred `flat_hack` coercion `Ring → AddCommGroup`. -/
scoped instance (priority := 100) instAddCommGroupOfRing (α : Type u) [i : Ring α] :
    AddCommGroup α where
  toFlatRoot := i.toFlatRoot
  zero := i.zero
  add := i.add
  add_assoc := i.add_assoc
  zero_add := i.zero_add
  add_zero := i.add_zero
  add_comm := i.add_comm
  neg := i.neg
  neg_add_cancel := i.neg_add_cancel

/-- Under `flat_hack`, both paths from `Ring` to `AddCommMonoid` unfold to the identical
constructor term (requiring no structure $\eta$-reduction; §4.2, Fig. 3a). -/
theorem ring_diamond_rfl (R : Type u) [iR : Ring R] :
    (@instAddCommMonoidOfSemiring R (@instSemiringOfRing R iR)) =
    (@instAddCommMonoidOfAddCommGroup R (@instAddCommGroupOfRing R iR)) :=
  rfl

/-- Concrete `ℤ` inhabitant for `FlatHack.Ring`. -/
@[expose, instance_reducible]
def intRing : Ring ℤ where
  toFlatRoot := {}
  zero := 0
  add := (· + ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  neg := (- ·)
  neg_add_cancel := Int.add_left_neg

end FlatHack

/-! ### Section 4.4: Banning Non-Root Structures in Dependent Arguments -/

namespace Root

/-- Atomic root typeclass carrying only `zero` (§4.4). -/
class HasZero (α : Type u) where
  /-- Zero element. -/
  zero : α

/-- Atomic root typeclass carrying only `add` (§4.4). -/
class HasAdd (α : Type u) where
  /-- Binary addition. -/
  add : α → α → α

/-- Atomic root typeclass carrying only `one` (§4.4). -/
class HasOne (α : Type u) where
  /-- One element. -/
  one : α

/-- Atomic root typeclass carrying only `mul` (§4.4). -/
class HasMul (α : Type u) where
  /-- Binary multiplication. -/
  mul : α → α → α

/-- Atomic root `Module` typeclass accepting only the six root operator typeclasses
`HasZero R`, `HasAdd R`, `HasOne R`, `HasMul R`, `HasZero M`, `HasAdd M` (§4.4). -/
class Module (R : Type u) (M : Type v)
    [iZ : HasZero R] [iA : HasAdd R] [iO : HasOne R] [iM : HasMul R]
    [iZM : HasZero M] [iAM : HasAdd M] where
  /-- Scalar multiplication. -/
  smul : R → M → M
  /-- Unitality `1 • m = m`. -/
  one_smul : ∀ m : M, smul iO.one m = m
  /-- Compatibility `(r * s) • m = r • (s • m)`. -/
  mul_smul : ∀ (r s : R) (m : M), smul (iM.mul r s) m = smul r (smul s m)
  /-- Distributivity over module addition. -/
  smul_add : ∀ (r : R) (m n : M), smul r (iAM.add m n) = iAM.add (smul r m) (smul r n)
  /-- Distributivity over scalar addition. -/
  add_smul : ∀ (r s : R) (m : M), smul (iA.add r s) m = iAM.add (smul r m) (smul s m)
  /-- Zero scalar annihilation. -/
  zero_smul : ∀ m : M, smul iZ.zero m = iZM.zero
  /-- Zero vector annihilation. -/
  smul_zero : ∀ r : R, smul r iZM.zero = iZM.zero

/-- `AddMonoid` embedding disjoint atomic roots `HasZero` and `HasAdd` (§4.4). -/
class AddMonoid (α : Type u) where
  /-- Preferred projection to `HasZero`. -/
  toHasZero : HasZero α
  /-- Preferred projection to `HasAdd`. -/
  toHasAdd : HasAdd α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, toHasAdd.add (toHasAdd.add a b) c = toHasAdd.add a (toHasAdd.add b c)
  /-- Left identity law. -/
  zero_add : ∀ a : α, toHasAdd.add toHasZero.zero a = a
  /-- Right identity law. -/
  add_zero : ∀ a : α, toHasAdd.add a toHasZero.zero = a

attribute [instance_reducible, scoped instance] AddMonoid.toHasZero AddMonoid.toHasAdd

/-- `AddCommMonoid` extending `AddMonoid` (§4.4). -/
class AddCommMonoid (α : Type u) where
  /-- Preferred projection to `AddMonoid`. -/
  toAddMonoid : AddMonoid α
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α,
    toAddMonoid.toHasAdd.add a b = toAddMonoid.toHasAdd.add b a

attribute [instance_reducible, scoped instance] AddCommMonoid.toAddMonoid

/-- `Semiring` embedding `AddCommMonoid`, `HasOne`, and `HasMul` (§4.4). -/
class Semiring (α : Type u) where
  /-- Preferred projection to `AddCommMonoid`. -/
  toAddCommMonoid : AddCommMonoid α
  /-- Preferred projection to `HasOne`. -/
  toHasOne : HasOne α
  /-- Preferred projection to `HasMul`. -/
  toHasMul : HasMul α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α,
    toHasMul.mul (toHasMul.mul a b) c = toHasMul.mul a (toHasMul.mul b c)
  /-- Left identity law. -/
  one_mul : ∀ a : α, toHasMul.mul toHasOne.one a = a
  /-- Right identity law. -/
  mul_one : ∀ a : α, toHasMul.mul a toHasOne.one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α,
    toHasMul.mul a (toAddCommMonoid.toAddMonoid.toHasAdd.add b c) =
      toAddCommMonoid.toAddMonoid.toHasAdd.add (toHasMul.mul a b) (toHasMul.mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α,
    toHasMul.mul (toAddCommMonoid.toAddMonoid.toHasAdd.add a b) c =
      toAddCommMonoid.toAddMonoid.toHasAdd.add (toHasMul.mul a c) (toHasMul.mul b c)
  /-- Left zero annihilation. -/
  zero_mul : ∀ a : α,
    toHasMul.mul toAddCommMonoid.toAddMonoid.toHasZero.zero a =
      toAddCommMonoid.toAddMonoid.toHasZero.zero
  /-- Right zero annihilation. -/
  mul_zero : ∀ a : α,
    toHasMul.mul a toAddCommMonoid.toAddMonoid.toHasZero.zero =
      toAddCommMonoid.toAddMonoid.toHasZero.zero

attribute [instance_reducible, scoped instance]
  Semiring.toAddCommMonoid Semiring.toHasOne Semiring.toHasMul

/-- `AddGroup` extending `AddMonoid` (§4.4). -/
class AddGroup (α : Type u) where
  /-- Preferred projection to `AddMonoid`. -/
  toAddMonoid : AddMonoid α
  /-- Negation operation. -/
  neg : α → α
  /-- Left inverse law. -/
  neg_add_cancel : ∀ a : α,
    toAddMonoid.toHasAdd.add (neg a) a = toAddMonoid.toHasZero.zero

attribute [instance_reducible, scoped instance] AddGroup.toAddMonoid

/-- `AddCommGroup` extending `AddGroup` with non-preferred `AddCommMonoid` (§4.4). -/
class AddCommGroup (α : Type u) where
  /-- Preferred projection to `AddGroup`. -/
  toAddGroup : AddGroup α
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α,
    toAddGroup.toAddMonoid.toHasAdd.add a b = toAddGroup.toAddMonoid.toHasAdd.add b a

attribute [instance_reducible, scoped instance] AddCommGroup.toAddGroup

/-- Non-preferred coercion `AddCommGroup → AddCommMonoid`. -/
scoped instance (priority := 100) instAddCommMonoidOfAddCommGroup (α : Type u)
    [i : AddCommGroup α] : AddCommMonoid α where
  toAddMonoid := i.toAddGroup.toAddMonoid
  add_comm := i.add_comm

/-- `Ring` extending `Semiring` with non-preferred `AddCommGroup` (§4.4). -/
class Ring (α : Type u) where
  /-- Preferred projection to `Semiring`. -/
  toSemiring : Semiring α
  /-- Negation operation. -/
  neg : α → α
  /-- Left inverse law. -/
  neg_add_cancel : ∀ a : α,
    toSemiring.toAddCommMonoid.toAddMonoid.toHasAdd.add (neg a) a =
      toSemiring.toAddCommMonoid.toAddMonoid.toHasZero.zero

attribute [instance_reducible, scoped instance] Ring.toSemiring

/-- Non-preferred coercion `Ring → AddCommGroup`. -/
scoped instance (priority := 100) instAddCommGroupOfRing (α : Type u) [i : Ring α] :
    AddCommGroup α where
  toAddGroup :=
    { toAddMonoid := i.toSemiring.toAddCommMonoid.toAddMonoid
      neg := i.neg
      neg_add_cancel := i.neg_add_cancel }
  add_comm := i.toSemiring.toAddCommMonoid.add_comm

/-- Because `Root.Module` only depends on atomic root classes (`HasZero`, `HasAdd`, `HasOne`,
`HasMul`), both paths from `Ring` to `HasZero`/`HasAdd` are pure projection chains and agree
without structure $\eta$-reduction (§4.4). -/
theorem ring_root_zero_diamond_rfl (R : Type u) [iR : Ring R] :
    iR.toSemiring.toAddCommMonoid.toAddMonoid.toHasZero =
    (instAddCommGroupOfRing (α := R) (i := iR)).toAddGroup.toAddMonoid.toHasZero :=
  rfl

/-- Both paths from `Ring` to `HasAdd` agree definitionally without $\eta$ (§4.4). -/
theorem ring_root_add_diamond_rfl (R : Type u) [iR : Ring R] :
    iR.toSemiring.toAddCommMonoid.toAddMonoid.toHasAdd =
    (instAddCommGroupOfRing (α := R) (i := iR)).toAddGroup.toAddMonoid.toHasAdd :=
  rfl

/-- Every `Root.Semiring` is a `Root.Module` over itself (§4.4). -/
scoped instance instModuleSelf (R : Type u) [iS : Semiring R] :
    @Module R R
      iS.toAddCommMonoid.toAddMonoid.toHasZero
      iS.toAddCommMonoid.toAddMonoid.toHasAdd
      iS.toHasOne
      iS.toHasMul
      iS.toAddCommMonoid.toAddMonoid.toHasZero
      iS.toAddCommMonoid.toAddMonoid.toHasAdd where
  smul := iS.toHasMul.mul
  one_smul := iS.one_mul
  mul_smul := iS.mul_assoc
  smul_add := iS.left_distrib
  add_smul := iS.right_distrib
  zero_smul := iS.zero_mul
  smul_zero := iS.mul_zero

/-- Negation-scalar compatibility for `Root.Module` (§4.4). -/
theorem neg_smul (R : Type u) (M : Type v) [iR : Ring R] [iM : AddCommGroup M]
    [iMod : Module R M] (r : R) (m : M) :
    iMod.smul (AddGroup.neg r) m = AddGroup.neg (iMod.smul r m) := by
  have hsum : iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul (iR.neg r) m) (iMod.smul r m) =
      iM.toAddGroup.toAddMonoid.toHasZero.zero := by
    rw [← iMod.add_smul, iR.neg_add_cancel, iMod.zero_smul]
  have hcancel : iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul r m)
      (iM.toAddGroup.neg (iMod.smul r m)) = iM.toAddGroup.toAddMonoid.toHasZero.zero := by
    rw [iM.add_comm, iM.toAddGroup.neg_add_cancel]
  calc
    iMod.smul (iR.neg r) m
      = iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul (iR.neg r) m)
          iM.toAddGroup.toAddMonoid.toHasZero.zero :=
      (iM.toAddGroup.toAddMonoid.add_zero _).symm
    _ = iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul (iR.neg r) m)
          (iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul r m)
            (iM.toAddGroup.neg (iMod.smul r m))) := by rw [hcancel]
    _ = iM.toAddGroup.toAddMonoid.toHasAdd.add
          (iM.toAddGroup.toAddMonoid.toHasAdd.add (iMod.smul (iR.neg r) m) (iMod.smul r m))
          (iM.toAddGroup.neg (iMod.smul r m)) :=
      (iM.toAddGroup.toAddMonoid.add_assoc _ _ _).symm
    _ = iM.toAddGroup.toAddMonoid.toHasAdd.add iM.toAddGroup.toAddMonoid.toHasZero.zero
          (iM.toAddGroup.neg (iMod.smul r m)) := by rw [hsum]
    _ = iM.toAddGroup.neg (iMod.smul r m) := iM.toAddGroup.toAddMonoid.zero_add _

/-- Applying `Root.neg_smul` to a `Root.Ring` over itself works without non-root diamonds (§4.4). -/
theorem ring_neg_smul (R : Type u) [Ring R] (r r' : R) :
    Module.smul (AddGroup.neg r) r' = AddGroup.neg (Module.smul r r') :=
  neg_smul R R r r'

/-- Concrete `ℤ` inhabitant for `Root.Ring`. -/
@[expose, instance_reducible]
def intRing : Ring ℤ where
  toSemiring :=
    { toAddCommMonoid :=
        { toAddMonoid :=
            { toHasZero := ⟨0⟩
              toHasAdd := ⟨(· + ·)⟩
              add_assoc := Int.add_assoc
              zero_add := Int.zero_add
              add_zero := Int.add_zero }
          add_comm := Int.add_comm }
      toHasOne := ⟨1⟩
      toHasMul := ⟨(· * ·)⟩
      mul_assoc := Int.mul_assoc
      one_mul := Int.one_mul
      mul_one := Int.mul_one
      left_distrib := Int.mul_add
      right_distrib := Int.add_mul
      zero_mul := Int.zero_mul
      mul_zero := Int.mul_zero }
  neg := (- ·)
  neg_add_cancel := Int.add_left_neg

/-- Concrete witness evaluating `Root.ring_neg_smul` on `ℤ`. -/
theorem int_neg_smul_witness :
    let _ := intRing
    Module.smul (AddGroup.neg (2 : ℤ)) (3 : ℤ) = AddGroup.neg (Module.smul (2 : ℤ) (3 : ℤ)) :=
  let _ := intRing
  ring_neg_smul ℤ 2 3

end Root

end Papers.arxiv_2306_00617
