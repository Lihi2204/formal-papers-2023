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

public import Papers.arxiv_2306_00617.AlgebraicHierarchies
public import Papers.arxiv_2306_00617.CoercionCoherence

/-!
# Implications for Packed and Partially Packed Structures (§5)

Formalizes Section 5 of Eric Wieser, *"Multiple-inheritance hazards in dependently-typed
algebraic hierarchies"* (`arXiv:2306.00617`, `paper.md:343-382`), covering fully packed
modules, partially packed modules (as in MathComp / Hierarchy Builder and Mathlib's category
theory), and the analogous `CommRing → Semiring` diamond hazard for partially packed modules.

## Main definitions

* `Packed.PackedSemiring`, `Packed.PackedAddCommMonoid`, `Packed.FullyPackedModule`,
  `Packed.PartiallyPackedModule`: Packed structures built on top of `Nested` (§5).
* `Packed.FlatPackedSemiring`, `Packed.FlatPackedCommRing`: Flat packed structures modeling
  MathComp's Hierarchy Builder (`paper.md:376`).
* `CommAlgNode`, `CommAlgField`, `commAlgDAG`: The 8-node hierarchy obtained by adding
  `CommSemiring` and `CommRing` above Fig. 1 (`paper.md:374`).
* `commAlgNestedLayout`: Nested layout exhibiting the `CommRing → Semiring` diamond.

## Main results

* `Packed.nested_commRing_packedSemiring_rfl`, `Packed.flat_commRing_packedSemiring_rfl`:
  Definitional equality of packed `Semiring` paths in Lean 4 (via kernel $\eta$ and flat
  packing).
* `commAlgNested_commRing_to_semiring_not_iotaEqv`: Without kernel structure $\eta$-reduction,
  the two `CommRing → Semiring` paths entering `PartiallyPackedModule R` are **provably NOT
  $\iota$-convertible** under nested inheritance (`paper.md:374`).
* `commAlgFlat_commRing_to_semiring_iotaEqv`: Flat packed structures (Hierarchy Builder /
  MathComp) avoid the `CommRing → Semiring` diamond without $\eta$ (`paper.md:376`).
* `commAlgNested_commRing_to_semiring_iotaEtaEqv`: Structure $\eta$-reduction resolves the
  nested `CommRing → Semiring` diamond (§§4.1, 5).
-/

public section

namespace Papers.arxiv_2306_00617

universe u v

/-! ### Concrete Lean 4 Packed & Partially Packed Structures (§5) -/

namespace Packed

open scoped Nested

/-- Commutative semiring in the nested style, extending `Nested.Semiring` with `mul_comm`
(`paper.md:374`). -/
class NestedCommSemiring (α : Type u) where
  /-- Preferred projection to `Nested.Semiring`. -/
  toSemiring : Nested.Semiring α
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ a b : α, toSemiring.mul a b = toSemiring.mul b a

attribute [instance_reducible, scoped instance] NestedCommSemiring.toSemiring

/-- Commutative ring in the nested style, extending `NestedCommSemiring` (preferred) and
`Nested.Ring` (non-preferred) (`paper.md:374`). -/
class NestedCommRing (α : Type u) where
  /-- Preferred projection to `NestedCommSemiring`. -/
  toCommSemiring : NestedCommSemiring α
  /-- Unary negation operation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α,
    toCommSemiring.toSemiring.toAddCommMonoid.toAddMonoid.add (neg a) a =
      toCommSemiring.toSemiring.toAddCommMonoid.toAddMonoid.zero

attribute [instance_reducible, scoped instance] NestedCommRing.toCommSemiring

/-- Non-preferred coercion `NestedCommRing → Nested.Ring`. -/
scoped instance (priority := 100) instNestedRingOfCommRing (α : Type u)
    [i : NestedCommRing α] : Nested.Ring α where
  toSemiring := i.toCommSemiring.toSemiring
  neg := i.neg
  neg_add_cancel := i.neg_add_cancel

/-- Packed semiring bundling a carrier type with a `Nested.Semiring` structure (`paper.md:351`). -/
structure PackedSemiring : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled semiring structure. -/
  inst : Nested.Semiring carrier

attribute [scoped instance] PackedSemiring.inst

/-- Packed commutative additive monoid (`paper.md:352`). -/
structure PackedAddCommMonoid : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled commutative additive monoid structure. -/
  inst : Nested.AddCommMonoid carrier

attribute [scoped instance] PackedAddCommMonoid.inst

/-- Packed commutative ring (`paper.md:374`). -/
structure PackedCommRing : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled commutative ring structure. -/
  inst : NestedCommRing carrier

/-- Naïve fully packed module (`paper.md:358-360`): has no type parameters, so it is immune
to type-parameter diamonds, at the cost that comparing two modules over the same ring requires
an explicit ring equality `V.R = W.R`. -/
structure FullyPackedModule : Type (max u v + 1) where
  /-- Bundled scalar semiring. -/
  R : PackedSemiring.{u}
  /-- Bundled underlying additive commutative monoid. -/
  M : PackedAddCommMonoid.{v}
  /-- Module action of `R` on `M`. -/
  inst : @Nested.Module R.carrier M.carrier R.inst M.inst

/-- Partially packed module over a fixed `R : PackedSemiring` (`paper.md:368-370`):
avoids the `AddCommMonoid` diamond on `M` and allows speaking of multiple modules
`(V W : PartiallyPackedModule R)` over the same ring, while remaining dependently typed in `R`. -/
structure PartiallyPackedModule (R : PackedSemiring.{u}) : Type (max u v + 1) where
  /-- Bundled underlying additive commutative monoid. -/
  M : PackedAddCommMonoid.{v}
  /-- Module action of `R` on `M`. -/
  inst : @Nested.Module R.carrier M.carrier R.inst M.inst

/-- A morphism between two `PartiallyPackedModule R` structures over the same scalar ring `R`,
illustrating why partial packing is mathematically ergonomic (`paper.md:372`). -/
@[ext]
structure PackedModuleHom {R : PackedSemiring.{u}}
    (V W : PartiallyPackedModule.{u, v} R) : Type v where
  /-- Underlying function on carriers. -/
  toFun : V.M.carrier → W.M.carrier
  /-- Additivity law. -/
  map_add : ∀ x y,
    toFun (V.M.inst.toAddMonoid.add x y) = W.M.inst.toAddMonoid.add (toFun x) (toFun y)
  /-- Scalar-action preservation law. -/
  map_smul : ∀ (r : R.carrier) (x : V.M.carrier),
    toFun (V.inst.smul r x) = W.inst.smul r (toFun x)

/-- Forgetful map `PackedCommRing → PackedSemiring` via `CommSemiring`. -/
@[expose]
def PackedCommRing.toPackedSemiringViaCommSemiring (R : PackedCommRing.{u}) :
    PackedSemiring.{u} :=
  ⟨R.carrier, R.inst.toCommSemiring.toSemiring⟩

/-- Forgetful map `PackedCommRing → PackedSemiring` via `Ring`. -/
@[expose]
def PackedCommRing.toPackedSemiringViaRing (R : PackedCommRing.{u}) :
    PackedSemiring.{u} :=
  ⟨R.carrier, (@instNestedRingOfCommRing R.carrier R.inst).toSemiring⟩

/-- In Lean 4 (with kernel structure $\eta$), both packed `CommRing → Semiring` paths agree
definitionally (`rfl`). -/
theorem nested_commRing_packedSemiring_rfl (R : PackedCommRing.{u}) :
    R.toPackedSemiringViaCommSemiring = R.toPackedSemiringViaRing :=
  rfl

/-- Concrete `ℤ` inhabitant for `PackedCommRing`. -/
@[expose]
def intPackedCommRing : PackedCommRing.{0} where
  carrier := ℤ
  inst :=
    { toCommSemiring :=
        { toSemiring := Nested.intRing.toSemiring
          mul_comm := Int.mul_comm }
      neg := (- ·)
      neg_add_cancel := Int.add_left_neg }

/-- Concrete `ℤ`-module inhabitant for `PartiallyPackedModule` (modeling `ℤ` as a `ℤ`-module). -/
@[expose]
def intPartiallyPackedModule :
    PartiallyPackedModule.{0, 0} intPackedCommRing.toPackedSemiringViaCommSemiring where
  M := ⟨ℤ, Nested.intRing.toSemiring.toAddCommMonoid⟩
  inst := @Nested.instModuleSelf ℤ Nested.intRing.toSemiring

/-- Concrete identity morphism witness on `intPartiallyPackedModule`. -/
@[expose]
def intPackedModuleIdHom :
    PackedModuleHom intPartiallyPackedModule intPartiallyPackedModule where
  toFun := id
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Flat packed semiring modeling Hierarchy Builder / MathComp (`paper.md:376`). -/
structure FlatPackedSemiring : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled flat semiring structure. -/
  inst : Flat.Semiring carrier

/-- Flat commutative semiring (`paper.md:376`). -/
class FlatCommSemiring (α : Type u) where
  /-- Additive identity. -/
  zero : α
  /-- Addition. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity. -/
  one : α
  /-- Multiplication. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left multiplicative identity. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right multiplicative identity. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left zero annihilation. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right zero annihilation. -/
  mul_zero : ∀ a : α, mul a zero = zero
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ a b : α, mul a b = mul b a

/-- Flat commutative ring (`paper.md:376`). -/
class FlatCommRing (α : Type u) where
  /-- Additive identity. -/
  zero : α
  /-- Addition. -/
  add : α → α → α
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  /-- Left identity law. -/
  zero_add : ∀ a : α, add zero a = a
  /-- Right identity law. -/
  add_zero : ∀ a : α, add a zero = a
  /-- Commutativity of addition. -/
  add_comm : ∀ a b : α, add a b = add b a
  /-- Multiplicative identity. -/
  one : α
  /-- Multiplication. -/
  mul : α → α → α
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  /-- Left multiplicative identity. -/
  one_mul : ∀ a : α, mul one a = a
  /-- Right multiplicative identity. -/
  mul_one : ∀ a : α, mul a one = a
  /-- Left distributivity. -/
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  /-- Right distributivity. -/
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  /-- Left zero annihilation. -/
  zero_mul : ∀ a : α, mul zero a = zero
  /-- Right zero annihilation. -/
  mul_zero : ∀ a : α, mul a zero = zero
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ a b : α, mul a b = mul b a
  /-- Additive negation. -/
  neg : α → α
  /-- Left additive inverse law. -/
  neg_add_cancel : ∀ a : α, add (neg a) a = zero

/-- Flat coercion `FlatCommSemiring → Flat.Semiring`. -/
scoped instance instFlatSemiringOfCommSemiring (α : Type u) [i : FlatCommSemiring α] :
    Flat.Semiring α where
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

/-- Flat coercion `FlatCommRing → FlatCommSemiring`. -/
scoped instance instFlatCommSemiringOfCommRing (α : Type u) [i : FlatCommRing α] :
    FlatCommSemiring α where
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
  mul_comm := i.mul_comm

/-- Flat coercion `FlatCommRing → Flat.Ring`. -/
scoped instance instFlatRingOfCommRing (α : Type u) [i : FlatCommRing α] : Flat.Ring α where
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
  neg := i.neg
  neg_add_cancel := i.neg_add_cancel

/-- Flat packed commutative ring (`paper.md:376`). -/
structure FlatPackedCommRing : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled flat commutative ring structure. -/
  inst : FlatCommRing carrier

/-- Under flat packed structures (as generated by Coq's Hierarchy Builder / MathComp),
the two `CommRing → Semiring` paths agree definitionally (`rfl`) even without $\eta$
(`paper.md:376`). -/
theorem flat_commRing_packedSemiring_rfl (R : FlatPackedCommRing.{u}) :
    (⟨R.carrier, @instFlatSemiringOfCommSemiring R.carrier
        (@instFlatCommSemiringOfCommRing R.carrier R.inst)⟩ : FlatPackedSemiring.{u}) =
    ⟨R.carrier, @Flat.instSemiringOfRing R.carrier
        (@instFlatRingOfCommRing R.carrier R.inst)⟩ :=
  rfl

end Packed

/-! ### Formal Record-Calculus Proof of the Section 5 `CommRing → Semiring` Diamond Hazard -/

/-- Extended 8-class algebraic hierarchy adding `comm_semiring` and `comm_ring` above Fig. 1
to form the `Semiring` diamond for `PartiallyPackedModule` (`paper.md:374`). -/
inductive CommAlgNode : Type
  /-- `add_monoid` -/
  | addMonoid
  /-- `add_comm_monoid` -/
  | addCommMonoid
  /-- `semiring` -/
  | semiring
  /-- `add_group` -/
  | addGroup
  /-- `add_comm_group` -/
  | addCommGroup
  /-- `ring` -/
  | ring
  /-- `comm_semiring` -/
  | commSemiring
  /-- `comm_ring` -/
  | commRing
  deriving DecidableEq

/-- Primitive fields of the commutative-ring hierarchy (`zero, add, one, mul, neg, mulComm`). -/
inductive CommAlgField : Type
  /-- `zero` -/
  | zero
  /-- `add` -/
  | add
  /-- `one` -/
  | one
  /-- `mul` -/
  | mul
  /-- `neg` -/
  | neg
  /-- `mulComm` -/
  | mulComm
  deriving DecidableEq

/-- Topological rank of each `CommAlgNode`. -/
@[expose]
def CommAlgNode.rank : CommAlgNode → ℕ
  | .addMonoid => 0
  | .addCommMonoid => 1
  | .addGroup => 1
  | .semiring => 2
  | .addCommGroup => 2
  | .ring => 3
  | .commSemiring => 3
  | .commRing => 4

/-- Direct inheritance edges of the commutative-ring hierarchy (`paper.md:374`). -/
@[expose]
def commAlgEdge : CommAlgNode → CommAlgNode → Prop
  | .addCommMonoid, .addMonoid => True
  | .semiring, .addCommMonoid => True
  | .addGroup, .addMonoid => True
  | .addCommGroup, .addGroup => True
  | .addCommGroup, .addCommMonoid => True
  | .ring, .semiring => True
  | .ring, .addCommGroup => True
  | .commSemiring, .semiring => True
  | .commRing, .commSemiring => True
  | .commRing, .ring => True
  | _, _ => False

/-- Every edge of `commAlgEdge` strictly decreases rank. -/
theorem commAlgEdge_rank_lt {u v : CommAlgNode} (h : commAlgEdge u v) : v.rank < u.rank := by
  cases u <;> cases v <;> simp [commAlgEdge, CommAlgNode.rank] at h ⊢

/-- Primitive fields of each class in `commAlgDAG`. -/
@[expose]
def commAlgFields : CommAlgNode → List CommAlgField
  | .addMonoid => [.zero, .add]
  | .addCommMonoid => [.zero, .add]
  | .semiring => [.zero, .add, .one, .mul]
  | .addGroup => [.zero, .add, .neg]
  | .addCommGroup => [.zero, .add, .neg]
  | .ring => [.zero, .add, .one, .mul, .neg]
  | .commSemiring => [.zero, .add, .one, .mul, .mulComm]
  | .commRing => [.zero, .add, .one, .mul, .neg, .mulComm]

/-- The 8-node commutative-ring inheritance DAG (`paper.md:374`). -/
@[expose]
def commAlgDAG : InheritanceDAG CommAlgNode CommAlgField where
  edge := commAlgEdge
  acyclic := Subrelation.wf (r := InvImage (· < ·) CommAlgNode.rank)
    (fun h ↦ commAlgEdge_rank_lt h) (InvImage.wf CommAlgNode.rank Nat.lt_wfRel.wf)
  fields := commAlgFields
  fields_nodup u := by cases u <;> decide
  fields_mono := by
    intro u v h f hf
    cases u <;> cases v <;> cases h <;> cases f <;> simp [commAlgFields] at hf ⊢

/-- Direct edge `commRing → commSemiring`. -/
theorem commAlg_edge_cr_csr : commAlgDAG.edge .commRing .commSemiring := trivial

/-- Direct edge `commSemiring → semiring`. -/
theorem commAlg_edge_csr_sr : commAlgDAG.edge .commSemiring .semiring := trivial

/-- Direct edge `commRing → ring`. -/
theorem commAlg_edge_cr_r : commAlgDAG.edge .commRing .ring := trivial

/-- Direct edge `ring → semiring`. -/
theorem commAlg_edge_r_sr : commAlgDAG.edge .ring .semiring := trivial

/-- Path `CommRing → CommSemiring → Semiring` (blue path 1 in §5, `paper.md:374`). -/
@[expose]
def commRingToSemiringViaCommSemiring : DAGPath commAlgDAG .commRing .semiring :=
  DAGPath.cons (DAGPath.single commAlg_edge_cr_csr) commAlg_edge_csr_sr

/-- Path `CommRing → Ring → Semiring` (blue path 2 in §5, `paper.md:374`). -/
@[expose]
def commRingToSemiringViaRing : DAGPath commAlgDAG .commRing .semiring :=
  DAGPath.cons (DAGPath.single commAlg_edge_cr_r) commAlg_edge_r_sr

/-- Nested layout on `commAlgDAG` where `CommRing → CommSemiring → Semiring` is preferred while
`Ring` prefers `AddCommGroup` (so `Ring → Semiring` is non-preferred), realizing the §5
`Semiring` diamond hazard for partially packed modules (`paper.md:374`). -/
@[expose]
def commAlgNestedLayout : RecordLayout commAlgDAG where
  prefParent
    | .addMonoid => none
    | .addCommMonoid => some .addMonoid
    | .semiring => some .addCommMonoid
    | .addGroup => some .addMonoid
    | .addCommGroup => some .addGroup
    | .ring => some .addCommGroup
    | .commSemiring => some .semiring
    | .commRing => some .commSemiring
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

private theorem commAlgNested_not_pref_ring_semiring :
    ¬ commAlgNestedLayout.PrefReachable .ring .semiring := by
  intro h
  rcases commAlgNestedLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
  cases Option.some.inj hp1
  rcases commAlgNestedLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
  cases Option.some.inj hp2
  rcases commAlgNestedLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, h3⟩
  cases Option.some.inj hp3
  rcases commAlgNestedLayout.prefReachable_of_ne h3 (by decide) with ⟨p4, hp4, _⟩
  cases hp4

/-- **Partially-Packed `CommRing → Semiring` Diamond Hazard Without $\eta$ (§5, `paper.md:374`)**:
Under nested inheritance without kernel structure $\eta$-reduction, the two `CommRing → Semiring`
paths entering the parameter `R : PackedSemiring` of `PartiallyPackedModule R` are **provably
NOT $\iota$-convertible** on a free variable `iCR : CommRing`. -/
theorem commAlgNested_commRing_to_semiring_not_iotaEqv (x : Unit) :
    ¬ IotaEqv
      (commAlgNestedLayout.evalPath commRingToSemiringViaCommSemiring (.var x .commRing))
      (commAlgNestedLayout.evalPath commRingToSemiringViaRing (.var x .commRing)) := by
  have hcr_csr : commAlgNestedLayout.PrefReachable .commRing .commSemiring :=
    Relation.ReflTransGen.single rfl
  have hcsr_sr : commAlgNestedLayout.PrefReachable .commSemiring .semiring :=
    Relation.ReflTransGen.single rfl
  have hcr_sr : commAlgNestedLayout.PrefReachable .commRing .semiring :=
    Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  have hlhs_eq :
      commAlgNestedLayout.evalPath commRingToSemiringViaCommSemiring (.var x .commRing) =
        commAlgNestedLayout.projAlongPref .commRing .semiring hcr_sr (.var x .commRing) := by
    rw [commRingToSemiringViaCommSemiring, commAlgNestedLayout.evalPath_cons_coerce,
      commAlgNestedLayout.evalPath_single,
      commAlgNestedLayout.coerce_of_prefReachable _ hcr_csr,
      commAlgNestedLayout.coerce_of_prefReachable _ hcsr_sr,
      commAlgNestedLayout.projAlongPref_comp hcr_csr hcsr_sr hcr_sr]
  have hrhs_mk :
      ∃ p' es',
        IotaRed (commAlgNestedLayout.evalPath commRingToSemiringViaRing (.var x .commRing))
          (.mk .semiring p' es') := by
    rw [commRingToSemiringViaRing, commAlgNestedLayout.evalPath_cons_coerce,
      commAlgNestedLayout.evalPath_single,
      commAlgNestedLayout.coerce_of_not_prefReachable_some _
        commAlgNested_not_pref_ring_semiring rfl]
    exact ⟨_, _, .refl⟩
  rcases hrhs_mk with ⟨p', es', hmk⟩
  rcases commAlgNestedLayout.normal_projAlongPref_var hcr_sr x with ⟨hnorm, hnotmk⟩
  rw [← hlhs_eq] at hnorm hnotmk
  exact not_iotaEqv_of_normal_not_mk hnorm hnotmk hmk

/-- **Flat Packed Coherence Without $\eta$ (§5, `paper.md:376`)**:
Under flat packed structures (as generated by Hierarchy Builder in MathComp), both
`CommRing → Semiring` paths are $\iota$-convertible without structure $\eta$-reduction. -/
theorem commAlgFlat_commRing_to_semiring_iotaEqv (t : RecordTerm CommAlgNode CommAlgField Unit) :
    IotaEqv
      ((RecordLayout.flat commAlgDAG).evalPath commRingToSemiringViaCommSemiring t)
      ((RecordLayout.flat commAlgDAG).evalPath commRingToSemiringViaRing t) :=
  RecordLayout.evalPath_flat_iotaEqv
    commRingToSemiringViaCommSemiring commRingToSemiringViaRing t

/-- **Kernel Structure $\eta$ Resolution for Nested Partially Packed Modules (§§4.1, 5)**:
With structure $\eta$-reduction enabled, both `CommRing → Semiring` paths become
$\iota\eta$-convertible even under nested inheritance. -/
theorem commAlgNested_commRing_to_semiring_iotaEtaEqv
    (t : RecordTerm CommAlgNode CommAlgField Unit) :
    IotaEtaEqv commAlgNestedLayout
      (commAlgNestedLayout.evalPath commRingToSemiringViaCommSemiring t)
      (commAlgNestedLayout.evalPath commRingToSemiringViaRing t) :=
  commAlgNestedLayout.evalPath_iotaEtaEqv
    commRingToSemiringViaCommSemiring commRingToSemiringViaRing t

end Papers.arxiv_2306_00617
