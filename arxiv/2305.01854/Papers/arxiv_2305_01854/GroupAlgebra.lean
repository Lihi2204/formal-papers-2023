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

public import Papers.arxiv_2305_01854.GroupOperad
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Ext

/-!
# Equivalence Between `\mathrm{GROUP}_0^{\mathrm{fp}}`-Algebras and Groups

This module proves the two-way correspondence between `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebras
on a carrier `M` and `Group M` structures, establishes the canonical equivalence
`EggertOperadHom groupFpOperad (end0Operad M) ≃ Group M`, and instantiates the correspondence on
the non-abelian symmetric group `S_3 = \mathrm{Perm}(\mathrm{Fin}\;3)` to witness generator
non-commutativity and non-triviality of inversion under standard Lean axioms, following
Subsection 4.1 (Theorems 4.3 and 4.4) of Roman Haak, *"The free Eggert-operad and an operadic
description of groups"* (`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.groupOfGroupFpHom`, `Papers.arxiv_2305_01854.OperadAlgebra.toGroup`:
  group structure on `M` induced by an operad morphism `\gamma : \mathrm{GROUP}_0^{\mathrm{fp}}
  \to \mathrm{END}_0(M)` or a `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra.
- `Papers.arxiv_2305_01854.groupMulEnd_groupOfGroupFpHom`,
  `Papers.arxiv_2305_01854.groupUnitEnd_groupOfGroupFpHom`,
  `Papers.arxiv_2305_01854.groupInvEnd_groupOfGroupFpHom`: operation compatibility identities.
- `Papers.arxiv_2305_01854.groupGenTarget`, `Papers.arxiv_2305_01854.groupToGroupFpHom`,
  `Papers.arxiv_2305_01854.groupToOperadAlgebra`,
  `Papers.arxiv_2305_01854.existsUnique_groupFpHom_of_group`,
  `Papers.arxiv_2305_01854.groupFpHomEquivGroup`: induced `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra
  structure on any group `M` and full round-trip bijection.
- `Papers.arxiv_2305_01854.permThreeGroupAlgebra`,
  `Papers.arxiv_2305_01854.groupFpMul_ne_swap_comp_groupFpMul`,
  `Papers.arxiv_2305_01854.groupFpInv_ne_id`: concrete `S_3` algebra witness and generator
  non-degeneracy theorems.

## Source correspondence

- Subsection 4.1, Theorem 4.3 (`main.tex` lines 1937–1991): `end0_mul_assoc_of_hom`..
  `end0_mul_inv_of_hom`, `groupOfGroupFpHom`, `OperadAlgebra.toGroup`,
  `groupMulEnd_groupOfGroupFpHom`..`groupInvEnd_groupOfGroupFpHom`.
- Subsection 4.1, Theorem 4.4 (`main.tex` lines 2000–2101): `groupGenTarget`,
  `groupGenTarget_respects_groupRelSet`, `groupToGroupFpHom`, `groupToOperadAlgebra`,
  `existsUnique_groupFpHom_of_group`, `groupFpHomEquivGroup`, `permThreeGroupAlgebra`,
  `groupFpMul_ne_swap_comp_groupFpMul`, `groupFpInv_ne_id`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u

/-! ### Pointwise evaluation helpers in `end0 M` -/

private def tripleTuple {M : Type u} (a b c : M) : Fin 3 → M := Fin.cons a (pairTuple b c)
@[simp] private lemma tripleTuple_zero {M : Type u} (a b c : M) : tripleTuple a b c 0 = a := rfl
@[simp] private lemma tripleTuple_one {M : Type u} (a b c : M) : tripleTuple a b c 1 = b := rfl
@[simp] private lemma tripleTuple_two {M : Type u} (a b c : M) : tripleTuple a b c 2 = c := rfl

private lemma end0_boxtimes_one_one_apply {M : Type u} {m₁ m₂ : ℕ}
    (u : (end0 M).Hom m₁ 1) (v : (end0 M).Hom m₂ 1) (tup : Fin (m₁ + m₂) → M) :
    (end0 M).boxtimes u v tup =
      pairTuple (u (fun r ↦ tup (Fin.castAdd m₂ r)) 0)
        (v (fun s ↦ tup (Fin.natAdd m₁ s)) 0) := by
  rw [end0_boxtimes_apply, tupleAppend_one_one]

private lemma end0_eval_assoc_lhs {M : Type u} (μ : (end0 M).Hom 2 1) (tup : Fin 3 → M) :
    (end0 M).comp ((end0 M).boxtimes μ ((end0 M).id 1)) μ tup 0 =
      μ (pairTuple (μ (pairTuple (tup 0) (tup 1)) 0) (tup 2)) 0 := by
  rw [end0_comp_apply, end0_boxtimes_one_one_apply]
  have ht : (fun r : Fin 2 ↦ tup (Fin.castAdd 1 r)) = pairTuple (tup 0) (tup 1) := by
    rw [← pairTuple_eta (fun r : Fin 2 ↦ tup (Fin.castAdd 1 r))]; rfl
  rw [ht]; rfl

private lemma end0_eval_assoc_rhs {M : Type u} (μ : (end0 M).Hom 2 1) (tup : Fin 3 → M) :
    (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) μ) μ tup 0 =
      μ (pairTuple (tup 0) (μ (pairTuple (tup 1) (tup 2)) 0)) 0 := by
  rw [end0_comp_apply, end0_boxtimes_one_one_apply]
  have ht : (fun s : Fin 2 ↦ tup (Fin.natAdd 1 s)) = pairTuple (tup 1) (tup 2) := by
    rw [← pairTuple_eta (fun s : Fin 2 ↦ tup (Fin.natAdd 1 s))]; rfl
  rw [ht]; rfl

private lemma end0_eval_unit_mul {M : Type u} (μ : (end0 M).Hom 2 1) (η : (end0 M).Hom 0 1)
    (tup : Fin 1 → M) :
    (end0 M).comp ((end0 M).boxtimes η ((end0 M).id 1)) μ tup 0 =
      μ (pairTuple (η (emptyTuple M) 0) (tup 0)) 0 := by
  rw [end0_comp_apply, end0_boxtimes_one_one_apply]
  have h0 : (fun r : Fin 0 ↦ tup (Fin.castAdd 1 r)) = emptyTuple M := Subsingleton.elim _ _
  rw [h0]; rfl

private lemma end0_eval_mul_unit {M : Type u} (μ : (end0 M).Hom 2 1) (η : (end0 M).Hom 0 1)
    (tup : Fin 1 → M) :
    (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) η) μ tup 0 =
      μ (pairTuple (tup 0) (η (emptyTuple M) 0)) 0 := by
  rw [end0_comp_apply, end0_boxtimes_one_one_apply]
  have h0 : (fun s : Fin 0 ↦ tup (Fin.natAdd 1 s)) = emptyTuple M := Subsingleton.elim _ _
  rw [h0]; rfl

private lemma end0_eval_inv_mul {M : Type u} (μ : (end0 M).Hom 2 1) (ω : (end0 M).Hom 1 1)
    (tup : Fin 1 → M) :
    (end0 M).comp ((end0 M).comp (diagMap M) ((end0 M).boxtimes ω ((end0 M).id 1))) μ tup 0 =
      μ (pairTuple (ω ((tupleOneEquiv M).symm (tup 0)) 0) (tup 0)) 0 := by
  rw [end0_comp_apply, end0_comp_apply, end0_boxtimes_one_one_apply]
  rfl

private lemma end0_eval_mul_inv {M : Type u} (μ : (end0 M).Hom 2 1) (ω : (end0 M).Hom 1 1)
    (tup : Fin 1 → M) :
    (end0 M).comp ((end0 M).comp (diagMap M) ((end0 M).boxtimes ((end0 M).id 1) ω)) μ tup 0 =
      μ (pairTuple (tup 0) (ω ((tupleOneEquiv M).symm (tup 0)) 0)) 0 := by
  rw [end0_comp_apply, end0_comp_apply, end0_boxtimes_one_one_apply]
  rfl

private lemma end0_eval_const_unit {M : Type u} (η : (end0 M).Hom 0 1) (tup : Fin 1 → M) :
    (end0 M).comp (constMap M) η tup 0 = η (emptyTuple M) 0 := by
  rw [end0_comp_apply, constMap_apply_eq_emptyTuple]

/-! ### From `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebras to groups -/

@[simp] theorem map_groupFpFTwoOp {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    γ.map groupFpFTwoOp = diagMap M :=
  γ.map_structHom (Preoperad.opMk fTwo)

@[simp] theorem map_groupFpFZeroOp {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    γ.map groupFpFZeroOp = constMap M :=
  γ.map_structHom (Preoperad.opMk fZero)

/-- Associativity identity in `\mathrm{End}_0(M)` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`. -/
theorem end0_mul_assoc_of_hom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    (end0 M).comp ((end0 M).boxtimes (γ.map groupFpMul) ((end0 M).id 1)) (γ.map groupFpMul) =
      (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) (γ.map groupFpMul)) (γ.map groupFpMul) := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    end0Operad_preoperad] using congrArg γ.map groupFp_mul_assoc

/-- Left-neutrality identity in `\mathrm{End}_0(M)` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`. -/
theorem end0_unit_mul_of_hom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    (end0 M).comp ((end0 M).boxtimes (γ.map groupFpUnit) ((end0 M).id 1)) (γ.map groupFpMul) =
      (end0 M).id 1 := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    end0Operad_preoperad] using congrArg γ.map groupFp_unit_mul

/-- Right-neutrality identity in `\mathrm{End}_0(M)` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`. -/
theorem end0_mul_unit_of_hom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) (γ.map groupFpUnit)) (γ.map groupFpMul) =
      (end0 M).id 1 := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    end0Operad_preoperad] using congrArg γ.map groupFp_mul_unit

/-- Left-inverse identity in `\mathrm{End}_0(M)` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`. -/
theorem end0_inv_mul_of_hom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    (end0 M).comp ((end0 M).comp (diagMap M)
        ((end0 M).boxtimes (γ.map groupFpInv) ((end0 M).id 1))) (γ.map groupFpMul) =
      (end0 M).comp (constMap M) (γ.map groupFpUnit) := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    map_groupFpFTwoOp, map_groupFpFZeroOp, end0Operad_preoperad] using
    congrArg γ.map groupFp_inv_mul

/-- Right-inverse identity in `\mathrm{End}_0(M)` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`. -/
theorem end0_mul_inv_of_hom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    (end0 M).comp ((end0 M).comp (diagMap M)
        ((end0 M).boxtimes ((end0 M).id 1) (γ.map groupFpInv))) (γ.map groupFpMul) =
      (end0 M).comp (constMap M) (γ.map groupFpUnit) := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    map_groupFpFTwoOp, map_groupFpFZeroOp, end0Operad_preoperad] using
    congrArg γ.map groupFp_mul_inv

/-- Group structure on `M` induced by an operad morphism
`\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`, with multiplication
`[[\mu]]\gamma`, neutral element `[[\eta]]\gamma`, and inversion `[[\omega]]\gamma`. -/
@[instance_reducible]
def groupOfGroupFpHom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) : Group M where
  mul a b := γ.map groupFpMul (pairTuple a b) 0
  one := γ.map groupFpUnit (emptyTuple M) 0
  inv a := γ.map groupFpInv ((tupleOneEquiv M).symm a) 0
  mul_assoc a b c := by
    let μ : (end0 M).Hom 2 1 := γ.map groupFpMul
    have h : (end0 M).comp ((end0 M).boxtimes μ ((end0 M).id 1)) μ (tripleTuple a b c) 0 =
        (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) μ) μ (tripleTuple a b c) 0 :=
      congrFun (congrFun (end0_mul_assoc_of_hom γ) (tripleTuple a b c)) 0
    rwa [end0_eval_assoc_lhs, end0_eval_assoc_rhs] at h
  one_mul a := by
    let μ : (end0 M).Hom 2 1 := γ.map groupFpMul
    let η : (end0 M).Hom 0 1 := γ.map groupFpUnit
    have h : (end0 M).comp ((end0 M).boxtimes η ((end0 M).id 1)) μ ((tupleOneEquiv M).symm a) 0 =
        (end0 M).id 1 ((tupleOneEquiv M).symm a) 0 :=
      congrFun (congrFun (end0_unit_mul_of_hom γ) ((tupleOneEquiv M).symm a)) 0
    rwa [end0_eval_unit_mul, end0_id_apply, tupleOneEquiv_symm_apply] at h
  mul_one a := by
    let μ : (end0 M).Hom 2 1 := γ.map groupFpMul
    let η : (end0 M).Hom 0 1 := γ.map groupFpUnit
    have h : (end0 M).comp ((end0 M).boxtimes ((end0 M).id 1) η) μ ((tupleOneEquiv M).symm a) 0 =
        (end0 M).id 1 ((tupleOneEquiv M).symm a) 0 :=
      congrFun (congrFun (end0_mul_unit_of_hom γ) ((tupleOneEquiv M).symm a)) 0
    rwa [end0_eval_mul_unit, end0_id_apply, tupleOneEquiv_symm_apply] at h
  inv_mul_cancel a := by
    let μ : (end0 M).Hom 2 1 := γ.map groupFpMul
    let η : (end0 M).Hom 0 1 := γ.map groupFpUnit
    let ω : (end0 M).Hom 1 1 := γ.map groupFpInv
    have h : (end0 M).comp ((end0 M).comp (diagMap M) ((end0 M).boxtimes ω ((end0 M).id 1))) μ
          ((tupleOneEquiv M).symm a) 0 =
        (end0 M).comp (constMap M) η ((tupleOneEquiv M).symm a) 0 :=
      congrFun (congrFun (end0_inv_mul_of_hom γ) ((tupleOneEquiv M).symm a)) 0
    rwa [end0_eval_inv_mul, end0_eval_const_unit, tupleOneEquiv_symm_apply] at h

/-- Group structure on the carrier of a `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra `A`. -/
@[instance_reducible]
def OperadAlgebra.toGroup (A : OperadAlgebra.{0, u} groupFpOperad) : Group A.Carrier :=
  groupOfGroupFpHom A.action
theorem OperadAlgebra.toGroup_def (A : OperadAlgebra.{0, u} groupFpOperad) :
    A.toGroup = groupOfGroupFpHom A.action := rfl

/-- Compatibility `\mu_M = [[\mu]]\gamma` for `groupOfGroupFpHom \gamma`. -/
theorem groupMulEnd_groupOfGroupFpHom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    @groupMulEnd M (groupOfGroupFpHom γ).toMul = γ.map groupFpMul := by
  ext x i; rw [Subsingleton.elim i 0]
  change γ.map groupFpMul (pairTuple (x 0) (x 1)) 0 = γ.map groupFpMul x 0
  rw [pairTuple_eta]

/-- Compatibility `\eta_M = [[\eta]]\gamma` for `groupOfGroupFpHom \gamma`. -/
theorem groupUnitEnd_groupOfGroupFpHom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    @groupUnitEnd M (groupOfGroupFpHom γ).toOne = γ.map groupFpUnit := by
  ext x i; rw [Subsingleton.elim i 0, Subsingleton.elim x (emptyTuple M)]; rfl

/-- Compatibility `\omega_M = [[\omega]]\gamma` for `groupOfGroupFpHom \gamma`. -/
theorem groupInvEnd_groupOfGroupFpHom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    @groupInvEnd M (groupOfGroupFpHom γ).toInv = γ.map groupFpInv := by
  ext x i; rw [Subsingleton.elim i 0]
  change γ.map groupFpInv ((tupleOneEquiv M).symm (x 0)) 0 = γ.map groupFpInv x 0
  rw [← tupleOneEquiv_apply x, Equiv.symm_apply_apply]

/-! ### From groups to `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebras and full bijection -/

/-- Fiberwise generator assignment `X_{\mathrm{G}} \to \mathrm{END}_0(M)` sending `\mu \mapsto
\mu_M`, `\eta \mapsto \eta_M`, and `\omega \mapsto \omega_M`. -/
def groupGenTarget (M : Type u) [Group M] :
    ∀ x : groupGenSet.Carrier,
      (end0Operad M).preoperad.Hom (groupGenSet.src x) (groupGenSet.tgt x)
  | .mul => groupMulEnd M
  | .unit => groupUnitEnd M
  | .inv => groupInvEnd M

@[simp] theorem groupGenTarget_mul (M : Type u) [Group M] :
    groupGenTarget M GroupGen.mul = groupMulEnd M := rfl
@[simp] theorem groupGenTarget_unit (M : Type u) [Group M] :
    groupGenTarget M GroupGen.unit = groupUnitEnd M := rfl
@[simp] theorem groupGenTarget_inv (M : Type u) [Group M] :
    groupGenTarget M GroupGen.inv = groupInvEnd M := rfl

/-- The free-operad morphism `\gamma_{\mathrm{fr}} : \mathrm{FREE}_0(X_{\mathrm{G}}) \to
\mathrm{END}_0(M)` induced by a group `M` respects all five relations in `Y_{\mathrm{G}}`. -/
theorem groupGenTarget_respects_groupRelSet (M : Type u) [Group M] :
    ∀ {m n : ℕ} (a b : (freeOperad groupGenSet).preoperad.Hom m n),
      (freeOperad groupGenSet).preoperad.biiPair a b ∈ groupRelSet →
        (liftFreeOperadOfGen (groupGenTarget M)).map a =
          (liftFreeOperadOfGen (groupGenTarget M)).map b := by
  let γFr := liftFreeOperadOfGen (groupGenTarget M)
  have hrel : ∀ p ∈ groupRelSet, γFr.toBiindexedHom p.1.1 = γFr.toBiindexedHom p.1.2 := by
    intro p hp
    have hf2 : γFr.map freeFTwoOp = diagMap M := γFr.map_structHom (Preoperad.opMk fTwo)
    have hf0 : γFr.map freeFZeroOp = constMap M := γFr.map_structHom (Preoperad.opMk fZero)
    have hmul : γFr.map freeGroupMul = groupMulEnd M :=
      liftFreeOperadOfGen_map_freeGen (groupGenTarget M) GroupGen.mul
    have hunit : γFr.map freeGroupUnit = groupUnitEnd M :=
      liftFreeOperadOfGen_map_freeGen (groupGenTarget M) GroupGen.unit
    have hinv : γFr.map freeGroupInv = groupInvEnd M :=
      liftFreeOperadOfGen_map_freeGen (groupGenTarget M) GroupGen.inv
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ((end0 M).biiMk_inj).mpr ?_
      change γFr.map groupRel1Lhs = γFr.map groupRel1Rhs
      simp only [groupRel1Lhs_def, groupRel1Rhs_def, EggertOperadHom.map_comp,
        EggertOperadHom.map_boxtimes, EggertOperadHom.map_id, end0Operad_preoperad, hmul]
      ext tup i; rw [Subsingleton.elim i 0, end0_eval_assoc_lhs, end0_eval_assoc_rhs]
      simp [mul_assoc]
    · refine ((end0 M).biiMk_inj).mpr ?_
      change γFr.map groupRel2Lhs = γFr.map groupRel2Rhs
      simp only [groupRel2Lhs_def, groupRel2Rhs_def, EggertOperadHom.map_comp,
        EggertOperadHom.map_boxtimes, EggertOperadHom.map_id, end0Operad_preoperad, hmul, hunit]
      ext tup i; rw [Subsingleton.elim i 0, end0_eval_unit_mul]; simp
    · refine ((end0 M).biiMk_inj).mpr ?_
      change γFr.map groupRel3Lhs = γFr.map groupRel3Rhs
      simp only [groupRel3Lhs_def, groupRel3Rhs_def, EggertOperadHom.map_comp,
        EggertOperadHom.map_boxtimes, EggertOperadHom.map_id, end0Operad_preoperad, hmul, hunit]
      ext tup i; rw [Subsingleton.elim i 0, end0_eval_mul_unit]; simp
    · refine ((end0 M).biiMk_inj).mpr ?_
      change γFr.map groupRel4Lhs = γFr.map groupRel4Rhs
      simp only [groupRel4Lhs_def, groupRel4Rhs_def, EggertOperadHom.map_comp,
        EggertOperadHom.map_boxtimes, EggertOperadHom.map_id, end0Operad_preoperad, hf2, hf0,
        hmul, hunit, hinv]
      ext tup i; rw [Subsingleton.elim i 0, end0_eval_inv_mul, end0_eval_const_unit]; simp
    · refine ((end0 M).biiMk_inj).mpr ?_
      change γFr.map groupRel5Lhs = γFr.map groupRel5Rhs
      simp only [groupRel5Lhs_def, groupRel5Rhs_def, EggertOperadHom.map_comp,
        EggertOperadHom.map_boxtimes, EggertOperadHom.map_id, end0Operad_preoperad, hf2, hf0,
        hmul, hunit, hinv]
      ext tup i; rw [Subsingleton.elim i 0, end0_eval_mul_inv, end0_eval_const_unit]; simp
  intro m n a b hab
  exact (toBiindexedHom_eq_on_iff_map_eq groupRelSet γFr).mp hrel a b hab

/-- Canonical Eggert-operad morphism `\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to
\mathrm{END}_0(M)` associated to a group `M`. -/
def groupToGroupFpHom (M : Type u) [Group M] :
    EggertOperadHom groupFpOperad (end0Operad M) :=
  liftPresentedOperadOfGen groupRelSet (groupGenTarget M) (groupGenTarget_respects_groupRelSet M)
theorem groupToGroupFpHom_def (M : Type u) [Group M] :
    groupToGroupFpHom M = liftPresentedOperadOfGen groupRelSet (groupGenTarget M)
      (groupGenTarget_respects_groupRelSet M) := rfl
@[simp] theorem groupToGroupFpHom_map_mul (M : Type u) [Group M] :
    (groupToGroupFpHom M).map groupFpMul = groupMulEnd M :=
  liftPresentedOperadOfGen_map_presentedGen groupRelSet (groupGenTarget M) _ GroupGen.mul
@[simp] theorem groupToGroupFpHom_map_unit (M : Type u) [Group M] :
    (groupToGroupFpHom M).map groupFpUnit = groupUnitEnd M :=
  liftPresentedOperadOfGen_map_presentedGen groupRelSet (groupGenTarget M) _ GroupGen.unit
@[simp] theorem groupToGroupFpHom_map_inv (M : Type u) [Group M] :
    (groupToGroupFpHom M).map groupFpInv = groupInvEnd M :=
  liftPresentedOperadOfGen_map_presentedGen groupRelSet (groupGenTarget M) _ GroupGen.inv

/-- Canonical `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra `(M, \gamma)` associated to a group `M`. -/
def groupToOperadAlgebra (M : Type u) [Group M] : OperadAlgebra.{0, u} groupFpOperad :=
  ⟨M, groupToGroupFpHom M⟩
theorem groupToOperadAlgebra_def (M : Type u) [Group M] :
    groupToOperadAlgebra M = ⟨M, groupToGroupFpHom M⟩ := rfl
@[simp] theorem groupToOperadAlgebra_carrier (M : Type u) [Group M] :
    (groupToOperadAlgebra M).Carrier = M := rfl
@[simp] theorem groupToOperadAlgebra_action (M : Type u) [Group M] :
    (groupToOperadAlgebra M).action = groupToGroupFpHom M := rfl

/-- Unique characterization of the operad morphism `\mathrm{GROUP}_0^{\mathrm{fp}} \to
\mathrm{END}_0(M)` induced by a group structure on `M`. -/
theorem existsUnique_groupFpHom_of_group (M : Type u) [Group M] :
    ∃! γ : EggertOperadHom groupFpOperad (end0Operad M),
      γ.map groupFpMul = groupMulEnd M ∧
        γ.map groupFpUnit = groupUnitEnd M ∧
        γ.map groupFpInv = groupInvEnd M := by
  refine ⟨groupToGroupFpHom M, ⟨groupToGroupFpHom_map_mul M, groupToGroupFpHom_map_unit M,
    groupToGroupFpHom_map_inv M⟩, fun γ ⟨hmul, hunit, hinv⟩ ↦ ?_⟩
  refine presentedOperad_hom_ext_of_gen fun x ↦ ?_
  cases x
  · exact hmul.trans (groupToGroupFpHom_map_mul M).symm
  · exact hunit.trans (groupToGroupFpHom_map_unit M).symm
  · exact hinv.trans (groupToGroupFpHom_map_inv M).symm

/-- Round-trip identity recovering the original `Group M` structure from `groupToGroupFpHom M`. -/
@[simp] theorem groupOfGroupFpHom_groupToGroupFpHom (M : Type u) [inst : Group M] :
    groupOfGroupFpHom (groupToGroupFpHom M) = inst := by
  apply Group.ext
  funext a b
  exact congrArg (fun f ↦ f (pairTuple a b) 0) (groupToGroupFpHom_map_mul M)

/-- Round-trip identity recovering `\gamma : \mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)`
from `groupOfGroupFpHom \gamma`. -/
@[simp] theorem groupToGroupFpHom_groupOfGroupFpHom {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    @groupToGroupFpHom M (groupOfGroupFpHom γ) = γ := by
  refine presentedOperad_hom_ext_of_gen fun x ↦ ?_
  cases x
  · exact (@groupToGroupFpHom_map_mul M (groupOfGroupFpHom γ)).trans
      (groupMulEnd_groupOfGroupFpHom γ)
  · exact (@groupToGroupFpHom_map_unit M (groupOfGroupFpHom γ)).trans
      (groupUnitEnd_groupOfGroupFpHom γ)
  · exact (@groupToGroupFpHom_map_inv M (groupOfGroupFpHom γ)).trans
      (groupInvEnd_groupOfGroupFpHom γ)

/-- Canonical equivalence between `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra actions
`\mathrm{GROUP}_0^{\mathrm{fp}} \to \mathrm{END}_0(M)` and `Group M` structures on `M`. -/
def groupFpHomEquivGroup (M : Type u) :
    EggertOperadHom groupFpOperad (end0Operad M) ≃ Group M where
  toFun := groupOfGroupFpHom
  invFun g := @groupToGroupFpHom M g
  left_inv := by intro γ; exact groupToGroupFpHom_groupOfGroupFpHom γ
  right_inv := by intro g; exact @groupOfGroupFpHom_groupToGroupFpHom M g

@[simp] theorem groupFpHomEquivGroup_apply {M : Type u}
    (γ : EggertOperadHom groupFpOperad (end0Operad M)) :
    groupFpHomEquivGroup M γ = groupOfGroupFpHom γ := rfl
@[simp] theorem groupFpHomEquivGroup_symm_apply {M : Type u} (g : Group M) :
    (groupFpHomEquivGroup M).symm g = @groupToGroupFpHom M g := rfl

/-! ### Concrete non-abelian `S_3` witness and generator non-degeneracy -/

/-- Concrete `\mathrm{GROUP}_0^{\mathrm{fp}}`-algebra structure on the non-abelian symmetric group
`S_3 = \mathrm{Perm}(\mathrm{Fin}\;3)`. -/
def permThreeGroupAlgebra : OperadAlgebra.{0, 0} groupFpOperad :=
  groupToOperadAlgebra (Equiv.Perm (Fin 3))

theorem permThreeGroupAlgebra_def :
    permThreeGroupAlgebra = groupToOperadAlgebra (Equiv.Perm (Fin 3)) := rfl

/-- In `\mathrm{GROUP}_0^{\mathrm{fp}}`, `[[\mu]]` is distinct from its braided opposite
`[[s_{1, 1}^{\mathrm{op}}]] \cdot [[\mu]]`, witnessed by non-commuting transpositions in
`\mathrm{Perm}(\mathrm{Fin}\;3)`. -/
theorem groupFpMul_ne_swap_comp_groupFpMul :
    groupFpMul ≠
      groupFpPreoperad.comp (groupFpStructHom.map (Preoperad.opMk (seMap 1 1))) groupFpMul := by
  intro h
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hmap := congrArg (groupToGroupFpHom (Equiv.Perm (Fin 3))).map h
  have heval := congrFun (congrFun hmap (pairTuple σ τ)) 0
  simp only [groupToGroupFpHom_map_mul, EggertOperadHom.map_comp, EggertOperadHom.map_structHom,
    end0Operad_preoperad, end0Operad_structHom, end0_comp_apply, groupMulEnd_apply,
    pairTuple_zero, pairTuple_one, end0StructHom_map_apply, Preoperad.unop_opMk] at heval
  have hs0 : seMap 1 1 (0 : Fin 2) = 1 := seMap_castAdd 1 1 0
  have hs1 : seMap 1 1 (1 : Fin 2) = 0 := seMap_natAdd 1 1 0
  rw [hs0, hs1, pairTuple_one, pairTuple_zero] at heval
  have h0 : (σ * τ) (0 : Fin 3) = (τ * σ) (0 : Fin 3) := congrArg (fun π ↦ π 0) heval
  have hL : (σ * τ) (0 : Fin 3) = 1 := by decide
  have hR : (τ * σ) (0 : Fin 3) = 2 := by decide
  rw [hL, hR] at h0
  exact absurd h0 (by decide)

/-- In `\mathrm{GROUP}_0^{\mathrm{fp}}`, inversion `[[\omega]]` is distinct from the identity
`[[\mathrm{id}_1^{\mathrm{op}}]]`, witnessed by a `3`-cycle in `\mathrm{Perm}(\mathrm{Fin}\;3)`. -/
theorem groupFpInv_ne_id : groupFpInv ≠ groupFpPreoperad.id 1 := by
  intro h
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hmap := congrArg (groupToGroupFpHom (Equiv.Perm (Fin 3))).map h
  have heval := congrFun (congrFun hmap ((tupleOneEquiv (Equiv.Perm (Fin 3))).symm c)) 0
  simp only [groupToGroupFpHom_map_inv, EggertOperadHom.map_id, end0Operad_preoperad,
    groupInvEnd_apply, end0_id_apply, tupleOneEquiv_symm_apply] at heval
  have h0 : c⁻¹ (0 : Fin 3) = c (0 : Fin 3) := congrArg (fun π ↦ π 0) heval
  have hL : c⁻¹ (0 : Fin 3) = 2 := by decide
  have hR : c (0 : Fin 3) = 1 := by decide
  rw [hL, hR] at h0
  exact absurd h0 (by decide)

end Papers.arxiv_2305_01854
