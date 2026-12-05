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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2305_01854.FreeOperad

/-!
# Construction of the Finitely Presented Eggert-Operad of Groups

This module sets up the finite generator biindexed set `X_{\mathrm{G}}`, the canonical group
endomorphism operations `\mu_M`, `\eta_M`, `\omega_M` in `\mathrm{End}_0(M)`, the structural maps
`f^{(2)}`, `f^{(0)}`, `\mathrm{diag}_M`, `\mathrm{const}_M`, the five-element relation set
`Y_{\mathrm{G}}`, and the finitely presented Eggert-operad `\mathrm{GROUP}_0^{\mathrm{fp}} =
\mathrm{op}\langle X_{\mathrm{G}} \mid Y_{\mathrm{G}} \rangle` with its five defining relations
under standard Lean axioms, following Section 4 preamble and Definitions 4.1–4.2 of Roman Haak,
*"The free Eggert-operad and an operadic description of groups"* (`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.GroupGen`, `Papers.arxiv_2305_01854.groupGenSet`,
  `Papers.arxiv_2305_01854.freeGroupMul`, `Papers.arxiv_2305_01854.freeGroupUnit`,
  `Papers.arxiv_2305_01854.freeGroupInv`: the three-element biindexed set `X_{\mathrm{G}}` and
  its free-operad generators.
- `Papers.arxiv_2305_01854.pairTuple`, `Papers.arxiv_2305_01854.groupMulEnd`,
  `Papers.arxiv_2305_01854.groupUnitEnd`, `Papers.arxiv_2305_01854.groupInvEnd`: binary tuple
  constructor and canonical endomorphism operations in `\mathrm{End}_0(M)`.
- `Papers.arxiv_2305_01854.fTwo`, `Papers.arxiv_2305_01854.fZero`,
  `Papers.arxiv_2305_01854.diagMap`, `Papers.arxiv_2305_01854.constMap`: unique finite maps in
  `\mathrm{Map}_0(2, 1)` and `\mathrm{Map}_0(0, 1)` and induced diagonal and constant maps.
- `Papers.arxiv_2305_01854.groupRelSet`, `Papers.arxiv_2305_01854.groupFpOperad`,
  `Papers.arxiv_2305_01854.groupFpMul`, `Papers.arxiv_2305_01854.groupFpUnit`,
  `Papers.arxiv_2305_01854.groupFpInv`: the five-element relation set `Y_{\mathrm{G}}`, the
  presented operad `\mathrm{GROUP}_0^{\mathrm{fp}}`, and its defining operadic group laws.

## Source correspondence

- Section 4 preamble (`main.tex` lines 1844–1858): `GroupGen`, `groupGenSet`,
  `groupGenSet_fiber_two_one`, `groupGenSet_fiber_zero_one`, `groupGenSet_fiber_one_one`,
  `groupGenSet_fiber_eq_empty`, `freeGroupMul`, `freeGroupUnit`, `freeGroupInv`, `pairTuple`,
  `groupMulEnd`, `groupUnitEnd`, `groupInvEnd`.
- Subsection 4.1, Definition 4.1: `fTwo`,
  `fTwo_unique`, `heMap_two_one`, `fZero`, `fZero_unique`, `diagMap`, `constMap`, `freeFTwoOp`,
  `freeFZeroOp`.
- Subsection 4.1, Definition 4.2: `groupRel1Lhs`..`groupRel5Rhs`,
  `groupRelPair1`..`groupRelPair5`, `groupRelSet`, `finite_groupRelSet`, `groupFpOperad`,
  `groupFpPreoperad`, `groupFpStructHom`, `groupFpQuotHom`, `groupFpMul`, `groupFpUnit`,
  `groupFpInv`, `groupFpFTwoOp`, `groupFpFZeroOp`, `groupFp_mul_assoc`, `groupFp_unit_mul`,
  `groupFp_mul_unit`, `groupFp_inv_mul`, `groupFp_mul_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u

/-! ### Standing setup: the generator biindexed set `X_{\mathrm{G}}` and group endomorphisms -/

/-- Generating operation symbols `\mu`, `\eta`, `\omega` of the biindexed set `X_{\mathrm{G}}` for
the operad of groups. -/
inductive GroupGen : Type
  /-- Binary multiplication generator `\mu` of arity `(2, 1)`. -/
  | mul : GroupGen
  /-- Nullary neutral-element generator `\eta` of arity `(0, 1)`. -/
  | unit : GroupGen
  /-- Unary inversion generator `\omega` of arity `(1, 1)`. -/
  | inv : GroupGen
  deriving DecidableEq

/-- Finite enumeration of the three group generators `\mu`, `\eta`, `\omega`. -/
instance instFintypeGroupGen : Fintype GroupGen where
  elems := {.mul, .unit, .inv}
  complete := by rintro (_ | _ | _) <;> simp

@[simp] theorem card_groupGen : Fintype.card GroupGen = 3 := rfl

namespace GroupGen

/-- Source arity of a group generator: `2` for `\mu`, `0` for `\eta`, and `1` for `\omega`. -/
def src : GroupGen → ℕ
  | .mul => 2
  | .unit => 0
  | .inv => 1

@[simp] theorem src_mul : GroupGen.mul.src = 2 := rfl
@[simp] theorem src_unit : GroupGen.unit.src = 0 := rfl
@[simp] theorem src_inv : GroupGen.inv.src = 1 := rfl

/-- Target arity of a group generator, equal to `1` for all three generators. -/
def tgt : GroupGen → ℕ | _ => 1
@[simp] theorem tgt_apply (x : GroupGen) : x.tgt = 1 := rfl

end GroupGen

/-- The finite biindexed set `X_{\mathrm{G}}` of group generators with `X_{\mathrm{G}}(2, 1) =
\{\mu\}`, `X_{\mathrm{G}}(0, 1) = \{\eta\}`, `X_{\mathrm{G}}(1, 1) = \{\omega\}`, and empty fibers
elsewhere. -/
def groupGenSet : BiindexedSet.{0} := ⟨GroupGen, GroupGen.src, GroupGen.tgt⟩
theorem groupGenSet_def : groupGenSet = ⟨GroupGen, GroupGen.src, GroupGen.tgt⟩ := rfl
theorem groupGenSet_carrier : groupGenSet.Carrier = GroupGen := rfl
@[simp] theorem groupGenSet_src (x : GroupGen) : groupGenSet.src x = x.src := rfl
@[simp] theorem groupGenSet_tgt (x : GroupGen) : groupGenSet.tgt x = 1 := rfl

/-- Finite carrier instance witnessing that `X_{\mathrm{G}}` is finite. -/
instance instFintypeGroupGenSetCarrier : Fintype groupGenSet.Carrier := instFintypeGroupGen
@[simp] theorem card_groupGenSet_carrier : Fintype.card groupGenSet.Carrier = 3 := rfl

/-- The `(2, 1)`-fiber of `X_{\mathrm{G}}` is `\{\mu\}`. -/
@[simp] theorem groupGenSet_fiber_two_one :
    groupGenSet.fiber 2 1 = {(GroupGen.mul : groupGenSet.Carrier)} := by
  ext x
  change groupGenSet.src x = 2 ∧ groupGenSet.tgt x = 1 ↔
    x = (GroupGen.mul : groupGenSet.Carrier)
  cases x <;> simp [groupGenSet_src, groupGenSet_tgt, GroupGen.src]; rfl

/-- The `(0, 1)`-fiber of `X_{\mathrm{G}}` is `\{\eta\}`. -/
@[simp] theorem groupGenSet_fiber_zero_one :
    groupGenSet.fiber 0 1 = {(GroupGen.unit : groupGenSet.Carrier)} := by
  ext x
  change groupGenSet.src x = 0 ∧ groupGenSet.tgt x = 1 ↔
    x = (GroupGen.unit : groupGenSet.Carrier)
  cases x <;> simp [groupGenSet_src, groupGenSet_tgt, GroupGen.src]; rfl

/-- The `(1, 1)`-fiber of `X_{\mathrm{G}}` is `\{\omega\}`. -/
@[simp] theorem groupGenSet_fiber_one_one :
    groupGenSet.fiber 1 1 = {(GroupGen.inv : groupGenSet.Carrier)} := by
  ext x
  change groupGenSet.src x = 1 ∧ groupGenSet.tgt x = 1 ↔
    x = (GroupGen.inv : groupGenSet.Carrier)
  cases x <;> simp [groupGenSet_src, groupGenSet_tgt, GroupGen.src]; rfl

/-- Every fiber `X_{\mathrm{G}}(m, n)` outside `(2, 1)`, `(0, 1)`, and `(1, 1)` is empty. -/
theorem groupGenSet_fiber_eq_empty {m n : ℕ} (h2 : (m, n) ≠ (2, 1)) (h0 : (m, n) ≠ (0, 1))
    (h1 : (m, n) ≠ (1, 1)) : groupGenSet.fiber m n = ∅ := by
  ext x
  rw [BiindexedSet.mem_fiber, Set.mem_empty_iff_false, iff_false]
  cases x <;> rintro ⟨hm, hn⟩
  · exact h2 (Prod.ext hm.symm hn.symm)
  · exact h0 (Prod.ext hm.symm hn.symm)
  · exact h1 (Prod.ext hm.symm hn.symm)

/-- Free-operad multiplication generator `[\mu] \in \mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})
(2, 1)`. -/
def freeGroupMul : (freeOperad groupGenSet).preoperad.Hom 2 1 :=
  freeGen (X := groupGenSet) GroupGen.mul
theorem freeGroupMul_def : freeGroupMul = freeGen (X := groupGenSet) GroupGen.mul := rfl

/-- Free-operad unit generator `[\eta] \in \mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})(0, 1)`. -/
def freeGroupUnit : (freeOperad groupGenSet).preoperad.Hom 0 1 :=
  freeGen (X := groupGenSet) GroupGen.unit
theorem freeGroupUnit_def : freeGroupUnit = freeGen (X := groupGenSet) GroupGen.unit := rfl

/-- Free-operad inversion generator `[\omega] \in \mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})
(1, 1)`. -/
def freeGroupInv : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  freeGen (X := groupGenSet) GroupGen.inv
theorem freeGroupInv_def : freeGroupInv = freeGen (X := groupGenSet) GroupGen.inv := rfl

/-- Assemble two elements `a, b : M` into a `2`-tuple `(a, b) : Fin 2 → M`. -/
def pairTuple {M : Type u} (a b : M) : Fin 2 → M := Fin.cons a (Fin.cons b Fin.elim0)
theorem pairTuple_def {M : Type u} (a b : M) :
    pairTuple a b = Fin.cons a (Fin.cons b Fin.elim0) := rfl
@[simp] theorem pairTuple_zero {M : Type u} (a b : M) : pairTuple a b 0 = a := rfl
@[simp] theorem pairTuple_one {M : Type u} (a b : M) : pairTuple a b 1 = b := rfl

/-- Eta-contraction `(x_0, x_1) = x` for `2`-tuples `Fin 2 → M`. -/
@[simp] theorem pairTuple_eta {M : Type u} (x : Fin 2 → M) : pairTuple (x 0) (x 1) = x := by
  ext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

/-- Concatenation of two `1`-tuples equals `pairTuple` of their unique entries. -/
theorem tupleAppend_one_one {M : Type u} (x y : Fin 1 → M) :
    tupleAppend x y = pairTuple (x 0) (y 0) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
  · exact tupleAppend_castAdd x y 0
  · exact tupleAppend_natAdd x y 0

@[simp] theorem tupleAppend_pairTuple_left_zero {M : Type u} (a b : M) (y : Fin 1 → M) :
    tupleAppend (pairTuple a b) y 0 = a := tupleAppend_castAdd (pairTuple a b) y 0
@[simp] theorem tupleAppend_pairTuple_left_one {M : Type u} (a b : M) (y : Fin 1 → M) :
    tupleAppend (pairTuple a b) y 1 = b := tupleAppend_castAdd (pairTuple a b) y 1
@[simp] theorem tupleAppend_pairTuple_left_two {M : Type u} (a b : M) (y : Fin 1 → M) :
    tupleAppend (pairTuple a b) y 2 = y 0 := tupleAppend_natAdd (pairTuple a b) y 0
@[simp] theorem tupleAppend_pairTuple_right_zero {M : Type u} (x : Fin 1 → M) (b c : M) :
    tupleAppend x (pairTuple b c) 0 = x 0 := tupleAppend_castAdd x (pairTuple b c) 0
@[simp] theorem tupleAppend_pairTuple_right_one {M : Type u} (x : Fin 1 → M) (b c : M) :
    tupleAppend x (pairTuple b c) 1 = b := tupleAppend_natAdd x (pairTuple b c) 0
@[simp] theorem tupleAppend_pairTuple_right_two {M : Type u} (x : Fin 1 → M) (b c : M) :
    tupleAppend x (pairTuple b c) 2 = c := tupleAppend_natAdd x (pairTuple b c) 1

/-- Canonical binary multiplication endomorphism `\mu_M : M^{\times 2} \to M^{\times 1}` sending
`(m, m')` to `m * m'`. -/
def groupMulEnd (M : Type u) [Mul M] : (end0 M).Hom 2 1 := fun x _ ↦ x 0 * x 1
theorem groupMulEnd_def (M : Type u) [Mul M] : groupMulEnd M = (fun x _ ↦ x 0 * x 1) := rfl
@[simp] theorem groupMulEnd_apply (M : Type u) [Mul M] (x : Fin 2 → M) (i : Fin 1) :
    groupMulEnd M x i = x 0 * x 1 := rfl

/-- Canonical nullary unit endomorphism `\eta_M : M^{\times 0} \to M^{\times 1}` sending `()` to
`1`. -/
def groupUnitEnd (M : Type u) [One M] : (end0 M).Hom 0 1 := fun _ _ ↦ 1
theorem groupUnitEnd_def (M : Type u) [One M] : groupUnitEnd M = (fun _ _ ↦ 1) := rfl
@[simp] theorem groupUnitEnd_apply (M : Type u) [One M] (x : Fin 0 → M) (i : Fin 1) :
    groupUnitEnd M x i = 1 := rfl

/-- Canonical unary inversion endomorphism `\omega_M : M^{\times 1} \to M^{\times 1}` sending `m`
to `m⁻¹`. -/
def groupInvEnd (M : Type u) [Inv M] : (end0 M).Hom 1 1 := fun x _ ↦ (x 0)⁻¹
theorem groupInvEnd_def (M : Type u) [Inv M] : groupInvEnd M = (fun x _ ↦ (x 0)⁻¹) := rfl
@[simp] theorem groupInvEnd_apply (M : Type u) [Inv M] (x : Fin 1 → M) (i : Fin 1) :
    groupInvEnd M x i = (x 0)⁻¹ := rfl

/-! ### Subsection 4.1: Structural maps and presentation of `\mathrm{GROUP}_0^{\mathrm{fp}}` -/

/-- The unique finite map `f^{(2)} \in \mathrm{Map}_0(2, 1)`. -/
def fTwo : map0.Hom 2 1 := fun _ ↦ 0
theorem fTwo_def : fTwo = (fun _ ↦ 0 : map0.Hom 2 1) := rfl
@[simp] theorem fTwo_apply (i : Fin 2) : fTwo i = 0 := rfl

/-- Uniqueness of `f^{(2)}` in `\mathrm{Map}_0(2, 1)`. -/
theorem fTwo_unique (g : map0.Hom 2 1) : g = fTwo := map0_hom_eq_of_target_one g fTwo

/-- Identification `h_{2, 1} = f^{(2)}` in `\mathrm{Map}_0(2, 1)`. -/
theorem heMap_two_one : heMap 2 1 = fTwo := fTwo_unique (heMap 2 1)

/-- The unique finite map `f^{(0)} \in \mathrm{Map}_0(0, 1)`. -/
def fZero : map0.Hom 0 1 := Fin.elim0
theorem fZero_def : fZero = (Fin.elim0 : map0.Hom 0 1) := rfl

/-- Uniqueness of `f^{(0)}` in `\mathrm{Map}_0(0, 1)`. -/
theorem fZero_unique (g : map0.Hom 0 1) : g = fZero := map0_hom_eq_of_source_zero g fZero

/-- Diagonal map `\mathrm{diag}_M := (f^{(2)})^{\mathrm{op}} \mathfrak{e}_0 : M^{\times 1} \to
M^{\times 2}` sending `m` to `(m, m)`. -/
def diagMap (M : Type u) : (end0 M).Hom 1 2 := (end0StructHom M).map (Preoperad.opMk fTwo)
theorem diagMap_def (M : Type u) : diagMap M = (end0StructHom M).map (Preoperad.opMk fTwo) := rfl
@[simp] theorem diagMap_apply (M : Type u) (x : Fin 1 → M) (i : Fin 2) :
    diagMap M x i = x 0 := rfl

/-- Explicit `pairTuple` formula `\mathrm{diag}_M(x) = (x_0, x_0)`. -/
theorem diagMap_eq_pairTuple (M : Type u) (x : Fin 1 → M) :
    diagMap M x = pairTuple (x 0) (x 0) := (pairTuple_eta (diagMap M x)).symm

/-- Constant map `\mathrm{const}_M := (f^{(0)})^{\mathrm{op}} \mathfrak{e}_0 : M^{\times 1} \to
M^{\times 0}` sending `m` to `()`. -/
def constMap (M : Type u) : (end0 M).Hom 1 0 := (end0StructHom M).map (Preoperad.opMk fZero)
theorem constMap_def (M : Type u) :
    constMap M = (end0StructHom M).map (Preoperad.opMk fZero) := rfl
@[simp] theorem constMap_apply_eq_emptyTuple (M : Type u) (x : Fin 1 → M) :
    constMap M x = emptyTuple M := Subsingleton.elim _ _

/-- Free-operad structural operation `[(f^{(2)})^{\mathrm{op}}] \in
\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})(1, 2)`. -/
def freeFTwoOp : (freeOperad groupGenSet).preoperad.Hom 1 2 :=
  (freeOperad groupGenSet).structHom.map (Preoperad.opMk fTwo)
theorem freeFTwoOp_def :
    freeFTwoOp = (freeOperad groupGenSet).structHom.map (Preoperad.opMk fTwo) := rfl

/-- Free-operad structural operation `[(f^{(0)})^{\mathrm{op}}] \in
\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})(1, 0)`. -/
def freeFZeroOp : (freeOperad groupGenSet).preoperad.Hom 1 0 :=
  (freeOperad groupGenSet).structHom.map (Preoperad.opMk fZero)
theorem freeFZeroOp_def :
    freeFZeroOp = (freeOperad groupGenSet).structHom.map (Preoperad.opMk fZero) := rfl

/-- Left-hand side `([\mu] \boxtimes [\mathrm{id}_1^{\mathrm{op}}]) \cdot [\mu]` of
`y_{\mathrm{G}}^1`. -/
def groupRel1Lhs : (freeOperad groupGenSet).preoperad.Hom 3 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.boxtimes freeGroupMul
      ((freeOperad groupGenSet).preoperad.id 1)) freeGroupMul
theorem groupRel1Lhs_def : groupRel1Lhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.boxtimes freeGroupMul
        ((freeOperad groupGenSet).preoperad.id 1)) freeGroupMul := rfl

/-- Right-hand side `([\mathrm{id}_1^{\mathrm{op}}] \boxtimes [\mu]) \cdot [\mu]` of
`y_{\mathrm{G}}^1`. -/
def groupRel1Rhs : (freeOperad groupGenSet).preoperad.Hom 3 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.boxtimes
      ((freeOperad groupGenSet).preoperad.id 1) freeGroupMul) freeGroupMul
theorem groupRel1Rhs_def : groupRel1Rhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.boxtimes
        ((freeOperad groupGenSet).preoperad.id 1) freeGroupMul) freeGroupMul := rfl

/-- Left-hand side `([\eta] \boxtimes [\mathrm{id}_1^{\mathrm{op}}]) \cdot [\mu]` of
`y_{\mathrm{G}}^2`. -/
def groupRel2Lhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.boxtimes freeGroupUnit
      ((freeOperad groupGenSet).preoperad.id 1)) freeGroupMul
theorem groupRel2Lhs_def : groupRel2Lhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.boxtimes freeGroupUnit
        ((freeOperad groupGenSet).preoperad.id 1)) freeGroupMul := rfl

/-- Right-hand side `[\mathrm{id}_1^{\mathrm{op}}]` of `y_{\mathrm{G}}^2`. -/
def groupRel2Rhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.id 1
theorem groupRel2Rhs_def : groupRel2Rhs = (freeOperad groupGenSet).preoperad.id 1 := rfl

/-- Left-hand side `([\mathrm{id}_1^{\mathrm{op}}] \boxtimes [\eta]) \cdot [\mu]` of
`y_{\mathrm{G}}^3`. -/
def groupRel3Lhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.boxtimes
      ((freeOperad groupGenSet).preoperad.id 1) freeGroupUnit) freeGroupMul
theorem groupRel3Lhs_def : groupRel3Lhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.boxtimes
        ((freeOperad groupGenSet).preoperad.id 1) freeGroupUnit) freeGroupMul := rfl

/-- Right-hand side `[\mathrm{id}_1^{\mathrm{op}}]` of `y_{\mathrm{G}}^3`. -/
def groupRel3Rhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.id 1
theorem groupRel3Rhs_def : groupRel3Rhs = (freeOperad groupGenSet).preoperad.id 1 := rfl

/-- Left-hand side `[(f^{(2)})^{\mathrm{op}}] \cdot ([\omega] \boxtimes
[\mathrm{id}_1^{\mathrm{op}}]) \cdot [\mu]` of `y_{\mathrm{G}}^4`. -/
def groupRel4Lhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes freeGroupInv
        ((freeOperad groupGenSet).preoperad.id 1))) freeGroupMul
theorem groupRel4Lhs_def : groupRel4Lhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.comp freeFTwoOp
        ((freeOperad groupGenSet).preoperad.boxtimes freeGroupInv
          ((freeOperad groupGenSet).preoperad.id 1))) freeGroupMul := rfl

/-- Right-hand side `[(f^{(0)})^{\mathrm{op}}] \cdot [\eta]` of `y_{\mathrm{G}}^4`. -/
def groupRel4Rhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp freeFZeroOp freeGroupUnit
theorem groupRel4Rhs_def :
    groupRel4Rhs = (freeOperad groupGenSet).preoperad.comp freeFZeroOp freeGroupUnit := rfl

/-- Left-hand side `[(f^{(2)})^{\mathrm{op}}] \cdot ([\mathrm{id}_1^{\mathrm{op}}] \boxtimes
[\omega]) \cdot [\mu]` of `y_{\mathrm{G}}^5`. -/
def groupRel5Lhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp
    ((freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes
        ((freeOperad groupGenSet).preoperad.id 1) freeGroupInv)) freeGroupMul
theorem groupRel5Lhs_def : groupRel5Lhs =
    (freeOperad groupGenSet).preoperad.comp
      ((freeOperad groupGenSet).preoperad.comp freeFTwoOp
        ((freeOperad groupGenSet).preoperad.boxtimes
          ((freeOperad groupGenSet).preoperad.id 1) freeGroupInv)) freeGroupMul := rfl

/-- Right-hand side `[(f^{(0)})^{\mathrm{op}}] \cdot [\eta]` of `y_{\mathrm{G}}^5`. -/
def groupRel5Rhs : (freeOperad groupGenSet).preoperad.Hom 1 1 :=
  (freeOperad groupGenSet).preoperad.comp freeFZeroOp freeGroupUnit
theorem groupRel5Rhs_def :
    groupRel5Rhs = (freeOperad groupGenSet).preoperad.comp freeFZeroOp freeGroupUnit := rfl

/-- First defining relation pair `(y_{\mathrm{G}, 1}^1, y_{\mathrm{G}, 2}^1)` (associativity). -/
def groupRelPair1 : (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  (freeOperad groupGenSet).preoperad.biiPair groupRel1Lhs groupRel1Rhs
theorem groupRelPair1_def :
    groupRelPair1 = (freeOperad groupGenSet).preoperad.biiPair groupRel1Lhs groupRel1Rhs := rfl

/-- Second defining relation pair `(y_{\mathrm{G}, 1}^2, y_{\mathrm{G}, 2}^2)` (left unit). -/
def groupRelPair2 : (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  (freeOperad groupGenSet).preoperad.biiPair groupRel2Lhs groupRel2Rhs
theorem groupRelPair2_def :
    groupRelPair2 = (freeOperad groupGenSet).preoperad.biiPair groupRel2Lhs groupRel2Rhs := rfl

/-- Third defining relation pair `(y_{\mathrm{G}, 1}^3, y_{\mathrm{G}, 2}^3)` (right unit). -/
def groupRelPair3 : (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  (freeOperad groupGenSet).preoperad.biiPair groupRel3Lhs groupRel3Rhs
theorem groupRelPair3_def :
    groupRelPair3 = (freeOperad groupGenSet).preoperad.biiPair groupRel3Lhs groupRel3Rhs := rfl

/-- Fourth defining relation pair `(y_{\mathrm{G}, 1}^4, y_{\mathrm{G}, 2}^4)` (left inverse). -/
def groupRelPair4 : (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  (freeOperad groupGenSet).preoperad.biiPair groupRel4Lhs groupRel4Rhs
theorem groupRelPair4_def :
    groupRelPair4 = (freeOperad groupGenSet).preoperad.biiPair groupRel4Lhs groupRel4Rhs := rfl

/-- Fifth defining relation pair `(y_{\mathrm{G}, 1}^5, y_{\mathrm{G}, 2}^5)` (right inverse). -/
def groupRelPair5 : (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  (freeOperad groupGenSet).preoperad.biiPair groupRel5Lhs groupRel5Rhs
theorem groupRelPair5_def :
    groupRelPair5 = (freeOperad groupGenSet).preoperad.biiPair groupRel5Lhs groupRel5Rhs := rfl

/-- The five-element defining relation subset `Y_{\mathrm{G}}` for `\mathrm{GROUP}_0^{\mathrm{fp}}`
in `\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}}) \mathbin{\boxtimes_{\mathrm{bii}}}
\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
def groupRelSet : Set (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  {groupRelPair1, groupRelPair2, groupRelPair3, groupRelPair4, groupRelPair5}

theorem groupRelSet_def :
    groupRelSet = {groupRelPair1, groupRelPair2, groupRelPair3, groupRelPair4, groupRelPair5} := rfl

/-- Finiteness of the relation set `Y_{\mathrm{G}}`. -/
theorem finite_groupRelSet : Set.Finite groupRelSet :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).insert _

/-- The finitely presented Eggert-operad of groups
`\mathrm{GROUP}_0^{\mathrm{fp}} :=
\mathrm{op}\langle X_{\mathrm{G}} \mid Y_{\mathrm{G}} \rangle`. -/
def groupFpOperad : EggertOperad.{0} := presentedOperad groupGenSet groupRelSet

theorem groupFpOperad_def : groupFpOperad = presentedOperad groupGenSet groupRelSet := rfl

/-- Underlying preoperad `\mathrm{GROUP}_0^{\mathrm{fp,pre}}` of
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
abbrev groupFpPreoperad : Preoperad.{0} := groupFpOperad.preoperad

/-- Structure morphism `\mathfrak{g}_0^{\mathrm{fp}} : \mathrm{Map}_0^{\mathrm{op}} \to
\mathrm{GROUP}_0^{\mathrm{fp,pre}}`. -/
abbrev groupFpStructHom : PreoperadHom map0Op groupFpPreoperad := groupFpOperad.structHom

/-- Canonical quotient morphism `\mathrm{FREE}_0(X_{\mathrm{G}}) \to
\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
abbrev groupFpQuotHom : EggertOperadHom (freeOperad groupGenSet) groupFpOperad :=
  presentedOperadQuotHom groupGenSet groupRelSet

/-- Multiplication generator `[[\mu]] \in \mathrm{GROUP}_0^{\mathrm{fp,pre}}(2, 1)`. -/
def groupFpMul : groupFpPreoperad.Hom 2 1 := presentedGen groupRelSet GroupGen.mul
theorem groupFpMul_def : groupFpMul = presentedGen groupRelSet GroupGen.mul := rfl

/-- Neutral-element generator `[[\eta]] \in \mathrm{GROUP}_0^{\mathrm{fp,pre}}(0, 1)`. -/
def groupFpUnit : groupFpPreoperad.Hom 0 1 := presentedGen groupRelSet GroupGen.unit
theorem groupFpUnit_def : groupFpUnit = presentedGen groupRelSet GroupGen.unit := rfl

/-- Inversion generator `[[\omega]] \in \mathrm{GROUP}_0^{\mathrm{fp,pre}}(1, 1)`. -/
def groupFpInv : groupFpPreoperad.Hom 1 1 := presentedGen groupRelSet GroupGen.inv
theorem groupFpInv_def : groupFpInv = presentedGen groupRelSet GroupGen.inv := rfl

/-- Structural diagonal operation `[[(f^{(2)})^{\mathrm{op}}]] \in
\mathrm{GROUP}_0^{\mathrm{fp,pre}}(1, 2)`. -/
def groupFpFTwoOp : groupFpPreoperad.Hom 1 2 := groupFpStructHom.map (Preoperad.opMk fTwo)
theorem groupFpFTwoOp_def : groupFpFTwoOp = groupFpStructHom.map (Preoperad.opMk fTwo) := rfl

/-- Structural constant operation `[[(f^{(0)})^{\mathrm{op}}]] \in
\mathrm{GROUP}_0^{\mathrm{fp,pre}}(1, 0)`. -/
def groupFpFZeroOp : groupFpPreoperad.Hom 1 0 := groupFpStructHom.map (Preoperad.opMk fZero)
theorem groupFpFZeroOp_def : groupFpFZeroOp = groupFpStructHom.map (Preoperad.opMk fZero) := rfl

@[simp] theorem groupFpQuotHom_map_freeGroupMul : groupFpQuotHom.map freeGroupMul = groupFpMul :=
  rfl
@[simp] theorem groupFpQuotHom_map_freeGroupUnit : groupFpQuotHom.map freeGroupUnit = groupFpUnit :=
  rfl
@[simp] theorem groupFpQuotHom_map_freeGroupInv : groupFpQuotHom.map freeGroupInv = groupFpInv :=
  rfl
@[simp] theorem groupFpQuotHom_map_freeFTwoOp : groupFpQuotHom.map freeFTwoOp = groupFpFTwoOp :=
  groupFpQuotHom.map_structHom (Preoperad.opMk fTwo)
@[simp] theorem groupFpQuotHom_map_freeFZeroOp : groupFpQuotHom.map freeFZeroOp = groupFpFZeroOp :=
  groupFpQuotHom.map_structHom (Preoperad.opMk fZero)

/-- Associativity identity `([[\mu]] \boxtimes [[\mathrm{id}_1^{\mathrm{op}}]]) \cdot [[\mu]] =
([[\mathrm{id}_1^{\mathrm{op}}]] \boxtimes [[\mu]]) \cdot [[\mu]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_mul_assoc :
    groupFpPreoperad.comp
      (groupFpPreoperad.boxtimes groupFpMul (groupFpPreoperad.id 1)) groupFpMul =
      groupFpPreoperad.comp
        (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpMul) groupFpMul := by
  have h : groupFpQuotHom.map groupRel1Lhs = groupFpQuotHom.map groupRel1Rhs :=
    factorOperadByHom_sound_of_mem (Or.inl rfl)
  simpa only [groupRel1Lhs, groupRel1Rhs, EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    EggertOperadHom.map_id, groupFpQuotHom_map_freeGroupMul] using h

/-- Left-neutrality identity `([[\eta]] \boxtimes [[\mathrm{id}_1^{\mathrm{op}}]]) \cdot [[\mu]] =
[[\mathrm{id}_1^{\mathrm{op}}]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_unit_mul :
    groupFpPreoperad.comp
      (groupFpPreoperad.boxtimes groupFpUnit (groupFpPreoperad.id 1)) groupFpMul =
      groupFpPreoperad.id 1 := by
  have h : groupFpQuotHom.map groupRel2Lhs = groupFpQuotHom.map groupRel2Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inl rfl))
  simpa only [groupRel2Lhs, groupRel2Rhs, EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    EggertOperadHom.map_id, groupFpQuotHom_map_freeGroupUnit,
    groupFpQuotHom_map_freeGroupMul] using h

/-- Right-neutrality identity `([[\mathrm{id}_1^{\mathrm{op}}]] \boxtimes [[\eta]]) \cdot [[\mu]] =
[[\mathrm{id}_1^{\mathrm{op}}]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_mul_unit :
    groupFpPreoperad.comp
      (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpUnit) groupFpMul =
      groupFpPreoperad.id 1 := by
  have h : groupFpQuotHom.map groupRel3Lhs = groupFpQuotHom.map groupRel3Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inr (Or.inl rfl)))
  simpa only [groupRel3Lhs, groupRel3Rhs, EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    EggertOperadHom.map_id, groupFpQuotHom_map_freeGroupUnit,
    groupFpQuotHom_map_freeGroupMul] using h

/-- Left-inverse identity `[[(f^{(2)})^{\mathrm{op}}]] \cdot ([[\omega]] \boxtimes
[[\mathrm{id}_1^{\mathrm{op}}]]) \cdot [[\mu]] = [[(f^{(0)})^{\mathrm{op}}]] \cdot [[\eta]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_inv_mul :
    groupFpPreoperad.comp
      (groupFpPreoperad.comp groupFpFTwoOp
        (groupFpPreoperad.boxtimes groupFpInv (groupFpPreoperad.id 1)))
      groupFpMul =
      groupFpPreoperad.comp groupFpFZeroOp groupFpUnit := by
  have h : groupFpQuotHom.map groupRel4Lhs = groupFpQuotHom.map groupRel4Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  simpa only [groupRel4Lhs, groupRel4Rhs, EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    EggertOperadHom.map_id, groupFpQuotHom_map_freeFTwoOp, groupFpQuotHom_map_freeFZeroOp,
    groupFpQuotHom_map_freeGroupInv, groupFpQuotHom_map_freeGroupMul,
    groupFpQuotHom_map_freeGroupUnit] using h

/-- Right-inverse identity `[[(f^{(2)})^{\mathrm{op}}]] \cdot ([[\mathrm{id}_1^{\mathrm{op}}]]
\boxtimes [[\omega]]) \cdot [[\mu]] = [[(f^{(0)})^{\mathrm{op}}]] \cdot [[\eta]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_mul_inv :
    groupFpPreoperad.comp
      (groupFpPreoperad.comp groupFpFTwoOp
        (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpInv))
      groupFpMul =
      groupFpPreoperad.comp groupFpFZeroOp groupFpUnit := by
  have h : groupFpQuotHom.map groupRel5Lhs = groupFpQuotHom.map groupRel5Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simpa only [groupRel5Lhs, groupRel5Rhs, EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    EggertOperadHom.map_id, groupFpQuotHom_map_freeFTwoOp, groupFpQuotHom_map_freeFZeroOp,
    groupFpQuotHom_map_freeGroupInv, groupFpQuotHom_map_freeGroupMul,
    groupFpQuotHom_map_freeGroupUnit] using h

end Papers.arxiv_2305_01854
