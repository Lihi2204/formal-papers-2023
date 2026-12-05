module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
public import TauCeti.Algebra.Lie.F4.ChevalleyAction
public import TauCeti.Algebra.Lie.Weights.Chevalley.BaseSquare
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
public import TauCeti.LinearAlgebra.RootSystem.GeckConstruction.ChevalleyInvolution
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
public import Papers.arxiv_2312_03439.RootDecompositions
public import Papers.arxiv_2312_03439.StructureDerivation

/-!
# Lie-Algebraic Structure Constants and Sign Realizations for Type $F_4$

This module establishes Carter's four structure-constant identities and the symbolic and
all-positive structure-constant theorems for arbitrary Chevalley systems of type $F_4$ over any
characteristic-zero field, connects `f4StructureConstant` to the pinned `TauCeti` Chevalley basis
and `ChevalleySignChoice`, and constructs explicit Chevalley systems realizing all $2^{20}$
extraspecial sign choices on both the rational Lie algebra `DynkinType.F4.lieAlgebra` and the
complex simple Lie algebra `DynkinType.F4.lieAlgebraBaseChange valid_F4 ℂ`, all under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».coe_indexEquiv_eq_add_iff`, `chevalleyF4StructureConstant`,
  `chevalleyF4_lie_eq_zsmul`, `chevalleyF4_lie_eq_zero`: root-sum transport and integer structure
  constants of an arbitrary `TauCeti.IsChevalleySystem` indexed by `F4.rootSystemBaseChange`.
* `Papers.«arxiv-2312.03439».isCarterF4System_chevalleyF4StructureConstant`,
  `extraspecialSignsOf`, `chevalleyF4StructureConstant_eq_extraspecialSignsOf`,
  `chevalleyF4StructureConstant_eq_f4StructureConstant`,
  `chevalleyF4StructureConstant_eq_f4PosStructureConstant`: Carter's four relations and uniqueness
  of all $48 \times 48$ structure constants from the twenty extraspecial values for any
  characteristic-zero Chevalley system of type $F_4$.
* `Papers.«arxiv-2312.03439».f4RationalBaseChangeEquiv`, `pinnedExtraspecialSigns`,
  `f4StructureConstant_pinnedExtraspecialSigns`, `f4SignChoice`, `f4AllOnesSignChoice`,
  `signedStructureConstant_f4SignChoice`, `signedStructureConstant_f4AllOnesSignChoice`,
  `f4RationalChevalleySystem`, `isChevalleySystem_f4RationalChevalleySystem`,
  `chevalleyF4StructureConstant_f4RationalChevalleySystem`: exact agreement with the pinned
  `TauCeti` basis and realization of all $2^{20}$ sign choices over `ℚ`.
* `Papers.«arxiv-2312.03439».F4ComplexLieAlgebra`, `isSimple_f4ComplexLieAlgebra`,
  `f4ComplexCartan`, `f4ComplexChevalleyInvolution`, `f4ComplexRootSystemEquiv`,
  `f4ComplexChevalleySystem`, `isChevalleySystem_f4ComplexChevalleySystem`,
  `chevalleyF4StructureConstant_f4ComplexChevalleySystem`, `f4ComplexRootVector`,
  `f4ComplexRootVector_ne_zero_and_involution`, `f4ComplexRootVector_lie_of_add_some`,
  `f4ComplexRootVector_lie_eq_zero_of_add_none`, `f4ComplexRootVector_lie_table3`,
  `f4ComplexRootVector_lie_table4`, `f4ComplexRootVector_allOnes_table5`,
  `f4ComplexRootVector_allOnes_table6`: simplicity and explicit Chevalley realization of all
  $2^{20}$ extraspecial sign choices on the complex Lie algebra of type $F_4$.

## Source correspondence

* §1.2, Theorem 1 (lines 207–376 of `arXiv:2312.03439v1`): determination of all non-zero structure
  constants $N_{r,s}$ and $N_{r,-s}$ ($0 \prec r \prec s$) by Tables 3 and 4 when extraspecial
  signs follow Table 2.
* §1.2, Carter's relations (i)–(iv) (lines 378–410 of `arXiv:2312.03439v1`, citing Carter [Car72,
  Theorem 4.1.2]): Lie-algebraic proof of skew-symmetry, cyclic length ratio, opposite-root
  product, and four-root Jacobi relation for Chevalley systems.
* §2.1, Theorem 2 (lines 4271–4342 of `arXiv:2312.03439v1`): all-positive extraspecial choice
  giving Tables 5 and 6.

## Formalization Notes

None (the Table 3 row-label discrepancy on line 254 is recorded in `StructureTableFormulas.lean`,
and the step `(050)` subscript discrepancy and diagram edge discrepancies are recorded in
`StructureDerivation.lean`).
-/

public section

namespace Papers.arxiv_2312_03439

open LieAlgebra LieAlgebra.IsKilling LieModule
open TauCeti TauCeti.DynkinType

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem f4RootIndex_cast (γ₀ : Fin F4.numRoots) :
    f4RootIndex (Fin.cast numRoots_F4 γ₀) = γ₀ := by
  ext; rfl

private theorem cast_f4RootIndex (α : Fin 48) :
    Fin.cast numRoots_F4 (f4RootIndex α) = α := by
  ext; rfl

private theorem f4RootIndex_injective : Function.Injective f4RootIndex :=
  Fin.cast_injective _

private theorem f4Root_opposite_local (α : Fin 48) :
    f4Root (f4OppositeRootIndex α) = -f4Root α := by
  rw [← f4SimplyConnectedRootDatum_root, f4OppositeRootIndex_eq_reflectionPerm,
    f4SimplyConnectedRootDatum.root_reflectionPerm,
    f4SimplyConnectedRootDatum.reflection_apply_self, f4SimplyConnectedRootDatum_root]

private theorem f4Root_add_eq_zero_iff_opposite (α β : Fin 48) :
    f4Root α + f4Root β = 0 ↔ α = f4OppositeRootIndex β := by
  constructor
  · intro h
    apply f4Root.injective
    rw [f4Root_opposite_local]
    exact eq_neg_of_add_eq_zero_left h
  · rintro rfl
    rw [f4Root_opposite_local, neg_add_cancel]

/-! ### 1. General Chevalley Systems of Type $F_4$ over Characteristic-Zero Fields -/

section GeneralChevalleySystem

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

private theorem root_f4BaseChange_eq_add_iff (α β γ : Fin 48) :
    (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex γ) =
        (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex α) +
          (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex β) ↔
      f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β := by
  have h1 : (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex γ) =
        (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex α) +
          (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex β) ↔
      (F4.rationalRootSystem valid_F4).root (f4RootIndex γ) =
        (F4.rationalRootSystem valid_F4).root (f4RootIndex α) +
          (F4.rationalRootSystem valid_F4).root (f4RootIndex β) := by
    rw [root_rootPairingBaseChange, root_rootPairingBaseChange, root_rootPairingBaseChange]
    constructor
    · intro h
      funext j
      have hj := congr_fun h j
      simp only [Pi.add_apply] at hj
      change algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex γ) j) =
        algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex α) j) +
          algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex β) j) at hj
      rw [← map_add] at hj
      exact (RingHom.injective (algebraMap ℚ K)) hj
    · intro h
      funext j
      have hj := congr_fun h j
      simp only [Pi.add_apply] at hj
      change algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex γ) j) =
        algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex α) j) +
          algebraMap ℚ K ((F4.rationalRootSystem valid_F4).root (f4RootIndex β) j)
      rw [hj, map_add]
  have h2 := root_rationalRootSystem_eq_add_zsmul_iff F4 valid_F4
    (f4RootIndex β) (f4RootIndex α) (f4RootIndex γ) 1
  simp only [Int.cast_one, one_smul] at h2
  have h3 : (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex γ) =
        (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex α) +
          (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex β) ↔
      f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β := by
    have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
        (x y z : Fin 48) :
        (P₁.root z = P₁.root x + P₁.root y) ↔ (P₂.root z = P₂.root x + P₂.root y) := by
      subst hP; rfl
    exact aux (simplyConnectedRootDatum_F4 valid_F4) α β γ
  exact h1.trans (h2.trans h3)

/-- Transport a root-addition equality along a `RootPairing.Equiv` from
`F4.rootSystemBaseChange valid_F4 K` to `LieAlgebra.IsKilling.rootSystem H`. -/
theorem coe_indexEquiv_eq_add_iff
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H)) (α β γ : Fin 48) :
    (((E.indexEquiv (f4RootIndex γ) : H.root) : Weight K H L) : H → K) =
        (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
          (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K) ↔
      f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β := by
  have hmap (i : Fin 48) :
      E.weightEquiv ((F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex i)) =
        (rootSystem H).root (E.indexEquiv (f4RootIndex i)) :=
    RootPairing.Hom.root_weightMap_apply _ _ (f4RootIndex i) E.toHom
  have heq : (((E.indexEquiv (f4RootIndex γ) : H.root) : Weight K H L) : H → K) =
        (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
          (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K) ↔
      (rootSystem H).root (E.indexEquiv (f4RootIndex γ)) =
        (rootSystem H).root (E.indexEquiv (f4RootIndex α)) +
          (rootSystem H).root (E.indexEquiv (f4RootIndex β)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext h0
      simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
        Pi.add_apply] using congr_fun h h0
    · funext h0
      simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
        Pi.add_apply] using DFunLike.congr_fun h h0
  rw [heq, ← hmap γ, ← hmap α, ← hmap β, ← map_add, E.weightEquiv.injective.eq_iff]
  exact root_f4BaseChange_eq_add_iff α β γ

private theorem coe_indexEquiv_eq_add_of_f4AddRoot
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H)) {α β γ : Fin 48}
    (h : f4AddRoot α β = some γ) :
    (((E.indexEquiv (f4RootIndex γ) : H.root) : Weight K H L) : H → K) =
      (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
        (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K) :=
  (coe_indexEquiv_eq_add_iff E α β γ).mpr ((f4AddRoot_eq_some_iff_root α β γ).mp h)

private theorem indexEquiv_f4OppositeRootIndex
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H)) (α : Fin 48) :
    ((E.indexEquiv (f4RootIndex (f4OppositeRootIndex α)) : H.root) : Weight K H L) =
      -((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) := by
  have hmap (i : Fin 48) :
      E.weightEquiv ((F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex i)) =
        (rootSystem H).root (E.indexEquiv (f4RootIndex i)) :=
    RootPairing.Hom.root_weightMap_apply _ _ (f4RootIndex i) E.toHom
  have hopp : (F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex (f4OppositeRootIndex α)) =
      -(F4.rootSystemBaseChange valid_F4 K).root (f4RootIndex α) := by
    have hrefl : f4RootIndex (f4OppositeRootIndex α) =
        (F4.rootSystemBaseChange valid_F4 K).reflectionPerm (f4RootIndex α) (f4RootIndex α) := by
      rw [reflectionPerm_rootPairingBaseChange, reflectionPerm_rationalRootSystem,
        f4OppositeRootIndex_eq_reflectionPerm, simplyConnectedRootDatum_F4]
      congr
    rw [hrefl, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hr : (rootSystem H).root (E.indexEquiv (f4RootIndex (f4OppositeRootIndex α))) =
      -(rootSystem H).root (E.indexEquiv (f4RootIndex α)) := by
    rw [← hmap, ← hmap, hopp, map_neg]
  apply Weight.ext
  intro h0
  exact DFunLike.congr_fun hr h0

private theorem chainCoeffs_indexEquiv
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H)) {α β γ : Fin 48}
    (hγ : f4AddRoot α β = some γ) :
    chainTopCoeff (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K)
        ((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) =
      f4SimplyConnectedRootDatum.chainTopCoeff α β ∧
    chainBotCoeff (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K)
        ((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) =
      f4SimplyConnectedRootDatum.chainBotCoeff α β := by
  have hcoe := coe_indexEquiv_eq_add_of_f4AddRoot E hγ
  have hlin : LinearIndependent K
      ![(rootSystem H).root (E.indexEquiv (f4RootIndex α)),
        (rootSystem H).root (E.indexEquiv (f4RootIndex β))] := by
    refine (rootSystem H).linearIndependent_of_add_mem_range_root'
      ⟨E.indexEquiv (f4RootIndex γ), ?_⟩
    ext x
    simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
      Pi.add_apply] using congr_fun hcoe x
  have hrc := rootSystem_chainCoeffs_eq
    (a := ((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L))
    (b := ((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L))
    (by simpa only [rootSystem_root_apply] using hlin)
  have htop : (rootSystem H).chainTopCoeff
      (E.indexEquiv (f4RootIndex α)) (E.indexEquiv (f4RootIndex β)) =
      f4SimplyConnectedRootDatum.chainTopCoeff α β := by
    calc
      _ = (F4.rootSystemBaseChange valid_F4 K).chainTopCoeff (f4RootIndex α) (f4RootIndex β) :=
        E.toHom.chainTopCoeff_indexEquiv _ _
      _ = (F4.rationalRootSystem valid_F4).chainTopCoeff (f4RootIndex α) (f4RootIndex β) :=
        chainTopCoeff_rootPairingBaseChange ..
      _ = (F4.simplyConnectedRootDatum valid_F4).chainTopCoeff (f4RootIndex α) (f4RootIndex β) :=
        chainTopCoeff_rationalRootSystem F4 valid_F4 _ _
      _ = _ := by rw [simplyConnectedRootDatum_F4]; congr
  have hbot : (rootSystem H).chainBotCoeff
      (E.indexEquiv (f4RootIndex α)) (E.indexEquiv (f4RootIndex β)) =
      f4SimplyConnectedRootDatum.chainBotCoeff α β := by
    calc
      _ = (F4.rootSystemBaseChange valid_F4 K).chainBotCoeff (f4RootIndex α) (f4RootIndex β) :=
        E.toHom.chainBotCoeff_indexEquiv _ _
      _ = (F4.rationalRootSystem valid_F4).chainBotCoeff (f4RootIndex α) (f4RootIndex β) :=
        chainBotCoeff_rootPairingBaseChange ..
      _ = (F4.simplyConnectedRootDatum valid_F4).chainBotCoeff (f4RootIndex α) (f4RootIndex β) :=
        chainBotCoeff_rationalRootSystem F4 valid_F4 _ _
      _ = _ := by rw [simplyConnectedRootDatum_F4]; congr
  exact ⟨hrc.1.symm.trans htop, hrc.2.symm.trans hbot⟩

private theorem f4_chainTopCoeff_pos_and_mul_length {α β γ : Fin 48}
    (hγ : f4AddRoot α β = some γ) :
    0 < f4SimplyConnectedRootDatum.chainTopCoeff α β ∧
      (f4SimplyConnectedRootDatum.chainTopCoeff α β : ℤ) * f4Length γ =
        (f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℤ) * f4Length β := by
  have hk := (f4AddRoot_eq_some_iff_root α β γ).mp hγ
  have hadd : f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β ∈
      Set.range f4SimplyConnectedRootDatum.root := ⟨γ, hk⟩
  have hij := f4SimplyConnectedRootDatum.linearIndependent_of_add_mem_range_root' hadd
  have hji := f4SimplyConnectedRootDatum.linearIndependent_of_add_mem_range_root'
    (i := β) (j := α) (by simpa [add_comm] using hadd)
  have hbot := f4SimplyConnectedRootDatum.chainBotCoeff_comm_of_root_add_mem hadd
  have hpq := f4SimplyConnectedRootDatum.chainBotCoeff_sub_chainTopCoeff hij
  have hpq' := f4SimplyConnectedRootDatum.chainBotCoeff_sub_chainTopCoeff hji
  have hp1 : f4SimplyConnectedRootDatum.pairing β α =
      (f4SimplyConnectedRootDatum.chainBotCoeff α β : ℤ) -
        f4SimplyConnectedRootDatum.chainTopCoeff α β := by
    rw [← f4SimplyConnectedRootDatum.algebraMap_pairingIn ℤ, ← hpq]
    simp
  have hp2 : f4SimplyConnectedRootDatum.pairing α β =
      (f4SimplyConnectedRootDatum.chainBotCoeff β α : ℤ) -
        f4SimplyConnectedRootDatum.chainTopCoeff β α := by
    rw [← f4SimplyConnectedRootDatum.algebraMap_pairingIn ℤ, ← hpq']
    simp
  have hlen := f4Length_of_root_eq_add_zsmul α β γ 1 (by rw [one_zsmul, add_comm]; exact hk)
  have hcomm := f4Length_mul_pairing_comm α β
  have htop_pos := f4SimplyConnectedRootDatum.one_le_chainTopCoeff_of_root_add_mem hadd
  rw [hp1] at hlen hcomm
  rw [hp2, ← hbot] at hcomm
  refine ⟨htop_pos, ?_⟩
  rcases f4Length_eq_one_or_eq_two α with lα | lα <;>
    rcases f4Length_eq_one_or_eq_two β with lβ | lβ <;>
    rcases f4Length_eq_one_or_eq_two γ with lγ | lγ <;>
    rcases f4SimplyConnectedRootDatum.chainCoeff_cases_of_root_add_mem hadd with
      hc | ⟨hp, hq, hq'⟩ | ⟨hp, hq, hq'⟩ | ⟨hp, hq, hq'⟩ | ⟨hp, hq, hq'⟩ <;>
    · rw [lα, lβ] at hcomm; rw [lα, lβ, lγ] at hlen; rw [lβ, lγ]; omega

private def f4KillingParent (x : Fin 48) : Fin 48 × Fin 48 :=
  match x.1 with
  | 0 => (0, 0)    | 1 => (0, 10)   | 2 => (10, 11)  | 3 => (11, 12)  | 4 => (10, 12)
  | 5 => (0, 11)   | 6 => (0, 12)   | 7 => (0, 13)   | 8 => (0, 14)   | 9 => (0, 15)
  | 10 => (25, 0)  | 11 => (29, 0)  | 12 => (30, 0)  | 13 => (31, 0)  | 14 => (32, 0)
  | 15 => (33, 0)  | 16 => (31, 10) | 17 => (32, 10) | 18 => (33, 10) | 19 => (32, 11)
  | 20 => (33, 11) | 21 => (33, 13) | 22 => (0, 23)  | 23 => (46, 0)  | 24 => (10, 1)
  | 25 => (10, 0)  | 26 => (11, 10) | 27 => (12, 11) | 28 => (12, 10) | 29 => (11, 0)
  | 30 => (12, 0)  | 31 => (13, 0)  | 32 => (14, 0)  | 33 => (15, 0)  | 34 => (0, 25)
  | 35 => (0, 29)  | 36 => (0, 30)  | 37 => (0, 31)  | 38 => (0, 32)  | 39 => (0, 33)
  | 40 => (23, 15) | 41 => (23, 14) | 42 => (23, 13) | 43 => (23, 12) | 44 => (23, 11)
  | 45 => (23, 10) | 46 => (23, 0)  | _ => (0, 46)

private theorem f4KillingParent_spec (x : Fin 48) :
    (x = 0 ∧ (f4KillingParent x).2 = 0) ∨
      f4AddRoot (f4KillingParent x).1 x = some (f4KillingParent x).2 := by
  revert x; decide

private theorem f4KillingParent_iter3 (x : Fin 48) :
    (f4KillingParent (f4KillingParent (f4KillingParent x).2).2).2 = 0 := by
  revert x; decide

/-- Integer structure-constant table on `Fin 48` induced by any Chevalley system `hx` on `(L, H)`
and root-system equivalence `E` from `F4.rootSystemBaseChange valid_F4 K`. -/
noncomputable def chevalleyF4StructureConstant
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (α β : Fin 48) : ℤ :=
  match h : f4AddRoot α β with
  | some γ =>
    hx.intStructureConstant (E.indexEquiv (f4RootIndex α) : H.root)
      (E.indexEquiv (f4RootIndex β) : H.root) (E.indexEquiv (f4RootIndex γ) : H.root)
      (LieSubalgebra.isNonZero_coe_root _) (coe_indexEquiv_eq_add_of_f4AddRoot E h)
  | none => 0

private theorem chevalleyF4StructureConstant_of_add_some
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {α β γ : Fin 48} (hγ : f4AddRoot α β = some γ) :
    chevalleyF4StructureConstant E hx α β =
      hx.intStructureConstant (E.indexEquiv (f4RootIndex α) : H.root)
        (E.indexEquiv (f4RootIndex β) : H.root) (E.indexEquiv (f4RootIndex γ) : H.root)
        (LieSubalgebra.isNonZero_coe_root _) (coe_indexEquiv_eq_add_of_f4AddRoot E hγ) := by
  dsimp only [chevalleyF4StructureConstant]
  split <;> rename_i h'
  · have heq : γ = _ := Option.some.inj (hγ.symm.trans h')
    subst heq; rfl
  · exact absurd (hγ.symm.trans h') (by simp)

private theorem chevalleyF4StructureConstant_eq_zero_of_add_none
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {α β : Fin 48} (hnone : f4AddRoot α β = none) :
    chevalleyF4StructureConstant E hx α β = 0 := by
  dsimp only [chevalleyF4StructureConstant]
  split <;> rename_i h'
  · exact absurd (hnone.symm.trans h') (by simp)
  · rfl

/-- Lie bracket of enumerated root vectors in `L` when `f4AddRoot α β = some γ`. -/
theorem chevalleyF4_lie_eq_zsmul
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {α β γ : Fin 48} (hγ : f4AddRoot α β = some γ) :
    ⁅x (E.indexEquiv (f4RootIndex α) : H.root), x (E.indexEquiv (f4RootIndex β) : H.root)⁆ =
      chevalleyF4StructureConstant E hx α β • x (E.indexEquiv (f4RootIndex γ) : H.root) := by
  rw [chevalleyF4StructureConstant_of_add_some E hx hγ]
  exact hx.lie_eq_intStructureConstant_zsmul _ _ _ _ _

/-- Lie bracket of enumerated root vectors vanishes when `f4AddRoot α β = none` and `α` is not
opposite to `β`. -/
theorem chevalleyF4_lie_eq_zero
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {α β : Fin 48} (hnone : f4AddRoot α β = none) (hnopp : α ≠ f4OppositeRootIndex β) :
    ⁅x (E.indexEquiv (f4RootIndex α) : H.root), x (E.indexEquiv (f4RootIndex β) : H.root)⁆ =
      0 := by
  apply hx.toIsSl2System.lie_eq_zero_of_rootSpace_add_eq_bot
  by_contra hne_bot
  let χ : Weight K H L :=
    ⟨(((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
      (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K), hne_bot⟩
  have hχ_nz : χ.IsNonZero := by
    change (χ : H → K) ≠ 0
    intro hz
    apply hnopp
    have hneg : ((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) =
        -((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) := by
      apply Weight.ext; intro y
      have hy := congr_fun hz y
      change (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) y +
        (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K) y = 0 at hy
      rw [Weight.coe_neg, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_left hy
    rw [← indexEquiv_f4OppositeRootIndex E β] at hneg
    have hsub : E.indexEquiv (f4RootIndex α) =
        E.indexEquiv (f4RootIndex (f4OppositeRootIndex β)) :=
      Subtype.ext hneg
    exact f4RootIndex_injective (E.indexEquiv.injective hsub)
  let rχ : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ_nz⟩
  obtain ⟨γ₀, hγ₀⟩ := E.indexEquiv.surjective rχ
  let γ : Fin 48 := Fin.cast numRoots_F4 γ₀
  have hidx : f4RootIndex γ = γ₀ := f4RootIndex_cast γ₀
  rw [← hidx] at hγ₀
  have hcoe : (((E.indexEquiv (f4RootIndex γ) : H.root) : Weight K H L) : H → K) =
      (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
        (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K) := by
    rw [hγ₀]; rfl
  have hsome : f4AddRoot α β = some γ :=
    (f4AddRoot_eq_some_iff_root α β γ).mpr ((coe_indexEquiv_eq_add_iff E α β γ).mp hcoe)
  rw [hnone] at hsome
  cases hsome

private theorem chevalleyF4StructureConstant_cast_eq
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {α β γ : Fin 48} (hγ : f4AddRoot α β = some γ)
    (hcoe : (((E.indexEquiv (f4RootIndex γ) : H.root) : Weight K H L) : H → K) =
      (((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) : H → K) +
        (((E.indexEquiv (f4RootIndex β) : H.root) : Weight K H L) : H → K)) :
    (chevalleyF4StructureConstant E hx α β : K) =
      hx.toIsSl2System.structureConstant (E.indexEquiv (f4RootIndex α) : H.root)
        (E.indexEquiv (f4RootIndex β) : H.root) (E.indexEquiv (f4RootIndex γ) : H.root)
        (LieSubalgebra.isNonZero_coe_root _) hcoe := by
  rw [chevalleyF4StructureConstant_of_add_some E hx hγ]
  exact hx.intStructureConstant_cast _ _ _ _ _

private theorem chevalleyF4_killingForm_const
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x) (i : Fin 48) :
    (f4Length i : K) *
        killingForm K L (x (E.indexEquiv (f4RootIndex i) : H.root))
          (x (-(E.indexEquiv (f4RootIndex i) : H.root))) =
      (f4Length 0 : K) *
        killingForm K L (x (E.indexEquiv (f4RootIndex 0) : H.root))
          (x (-(E.indexEquiv (f4RootIndex 0) : H.root))) := by
  let w (j : Fin 48) : Weight K H L := (E.indexEquiv (f4RootIndex j) : H.root)
  have hw_nz (j : Fin 48) : (w j).IsNonZero := LieSubalgebra.isNonZero_coe_root _
  have hκ_step {α β γ : Fin 48} (hγ : f4AddRoot α β = some γ) :
      (f4Length β : K) * killingForm K L (x (w β)) (x (-w β)) =
        (f4Length γ : K) * killingForm K L (x (w γ)) (x (-w γ)) := by
    have hcoe := coe_indexEquiv_eq_add_of_f4AddRoot E hγ
    have hstr := hx.toIsSl2System.chainTopCoeff_mul_killingForm_root_neg_eq (w α) (w β) (w γ)
      (hw_nz α) (hw_nz β) (hw_nz γ) hcoe
    obtain ⟨htop, hbot⟩ := chainCoeffs_indexEquiv E hγ
    rw [htop, hbot] at hstr
    obtain ⟨hq_pos, hq_len⟩ := f4_chainTopCoeff_pos_and_mul_length hγ
    have hq_cast : (f4SimplyConnectedRootDatum.chainTopCoeff α β : K) * (f4Length γ : K) =
        ((f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) : K) * (f4Length β : K) := by
      exact_mod_cast hq_len
    have hq_ne : (f4SimplyConnectedRootDatum.chainTopCoeff α β : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr hq_pos.ne'
    apply mul_left_cancel₀ hq_ne
    calc
      (f4SimplyConnectedRootDatum.chainTopCoeff α β : K) *
          ((f4Length β : K) * killingForm K L (x (w β)) (x (-w β))) =
        (f4Length β : K) * ((f4SimplyConnectedRootDatum.chainTopCoeff α β : K) *
          killingForm K L (x (w β)) (x (-w β))) := by ring
      _ = (f4Length β : K) * ((f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) *
          killingForm K L (x (w γ)) (x (-w γ))) := by rw [hstr]
      _ = (((f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) : K) * (f4Length β : K)) *
          killingForm K L (x (w γ)) (x (-w γ)) := by ring
      _ = ((f4SimplyConnectedRootDatum.chainTopCoeff α β : K) * (f4Length γ : K)) *
          killingForm K L (x (w γ)) (x (-w γ)) := by rw [← hq_cast]
      _ = (f4SimplyConnectedRootDatum.chainTopCoeff α β : K) *
          ((f4Length γ : K) * killingForm K L (x (w γ)) (x (-w γ))) := by ring
  have hκ_parent (j : Fin 48) :
      (f4Length j : K) * killingForm K L (x (w j)) (x (-w j)) =
        (f4Length (f4KillingParent j).2 : K) *
          killingForm K L (x (w (f4KillingParent j).2)) (x (-w (f4KillingParent j).2)) := by
    rcases f4KillingParent_spec j with ⟨rfl, hp0⟩ | hadd
    · rw [hp0]
    · exact hκ_step hadd
  calc
    (f4Length i : K) * killingForm K L (x (w i)) (x (-w i)) =
        (f4Length (f4KillingParent i).2 : K) *
          killingForm K L (x (w (f4KillingParent i).2)) (x (-w (f4KillingParent i).2)) :=
      hκ_parent i
    _ = (f4Length (f4KillingParent (f4KillingParent i).2).2 : K) *
          killingForm K L (x (w (f4KillingParent (f4KillingParent i).2).2))
            (x (-w (f4KillingParent (f4KillingParent i).2).2)) :=
      hκ_parent _
    _ = (f4Length (f4KillingParent (f4KillingParent (f4KillingParent i).2).2).2 : K) *
          killingForm K L (x (w (f4KillingParent (f4KillingParent (f4KillingParent i).2).2).2))
            (x (-w (f4KillingParent (f4KillingParent (f4KillingParent i).2).2).2)) :=
      hκ_parent _
    _ = _ := by rw [f4KillingParent_iter3 i]

private theorem chevalleyF4_cyclic_length
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (r₁ r₂ r₃ : Fin 48) (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ = 0) :
    chevalleyF4StructureConstant E hx r₁ r₂ * f4Length r₁ =
      chevalleyF4StructureConstant E hx r₂ r₃ * f4Length r₃ := by
  let w (j : Fin 48) : Weight K H L := (E.indexEquiv (f4RootIndex j) : H.root)
  have hw_nz (j : Fin 48) : (w j).IsNonZero := LieSubalgebra.isNonZero_coe_root _
  have hγ : f4AddRoot r₁ r₂ = some (f4OppositeRootIndex r₃) := by
    rw [f4AddRoot_eq_some_iff, f4Root_opposite_local]
    ext m; have hm := congr_fun hsum m; simp at hm ⊢; omega
  have hγ' : f4AddRoot r₂ r₃ = some (f4OppositeRootIndex r₁) := by
    rw [f4AddRoot_eq_some_iff, f4Root_opposite_local]
    ext m; have hm := congr_fun hsum m; simp at hm ⊢; omega
  apply Int.cast_injective (α := K)
  push_cast
  have hc1 := coe_indexEquiv_eq_add_of_f4AddRoot E hγ
  have hc2 := coe_indexEquiv_eq_add_of_f4AddRoot E hγ'
  rw [chevalleyF4StructureConstant_cast_eq E hx hγ hc1,
    chevalleyF4StructureConstant_cast_eq E hx hγ' hc2]
  have hw_opp1 : w (f4OppositeRootIndex r₁) = -w r₁ := indexEquiv_f4OppositeRootIndex E r₁
  have hw_opp3 : w (f4OppositeRootIndex r₃) = -w r₃ := indexEquiv_f4OppositeRootIndex E r₃
  have hmk := hx.toIsSl2System.structureConstant_mul_killingForm_eq (w r₁) (w r₂)
    (w (f4OppositeRootIndex r₃)) (hw_nz _) hc1 (hw_nz r₁)
  have hneg_w3 : -w (f4OppositeRootIndex r₃) = w r₃ := by rw [hw_opp3, neg_neg]
  have hc_w2 : ((-w r₁ : Weight K H L) : H → K) =
      (w r₂ : H → K) + ((-w (f4OppositeRootIndex r₃) : Weight K H L) : H → K) := by
    rw [Weight.coe_neg, Weight.coe_neg]
    have hc1' : (w (f4OppositeRootIndex r₃) : H → K) = (w r₁ : H → K) + (w r₂ : H → K) := hc1
    rw [hc1']
    abel
  have hsc_eq : hx.toIsSl2System.structureConstant (w r₂) (-w (f4OppositeRootIndex r₃)) (-w r₁)
      (hw_nz r₁).neg hc_w2 =
      hx.toIsSl2System.structureConstant (w r₂) (w r₃) (w (f4OppositeRootIndex r₁))
        (hw_nz _) hc2 := by
    apply smul_left_injective K
      (hx.toIsSl2System.ne_zero (w (f4OppositeRootIndex r₁)) (hw_nz _))
    have e1 := hx.toIsSl2System.lie_eq_structureConstant_smul (w r₂)
      (-w (f4OppositeRootIndex r₃)) (-w r₁) (hw_nz r₁).neg hc_w2
    have e2 := hx.toIsSl2System.lie_eq_structureConstant_smul (w r₂) (w r₃)
      (w (f4OppositeRootIndex r₁)) (hw_nz _) hc2
    calc
      hx.toIsSl2System.structureConstant (w r₂) (-w (f4OppositeRootIndex r₃)) (-w r₁)
          (hw_nz r₁).neg hc_w2 • x (w (f4OppositeRootIndex r₁)) =
        hx.toIsSl2System.structureConstant (w r₂) (-w (f4OppositeRootIndex r₃)) (-w r₁)
          (hw_nz r₁).neg hc_w2 • x (-w r₁) := by rw [hw_opp1]
      _ = ⁅x (w r₂), x (-w (f4OppositeRootIndex r₃))⁆ := e1.symm
      _ = ⁅x (w r₂), x (w r₃)⁆ := by rw [hneg_w3]
      _ = hx.toIsSl2System.structureConstant (w r₂) (w r₃) (w (f4OppositeRootIndex r₁))
          (hw_nz _) hc2 • x (w (f4OppositeRootIndex r₁)) := e2
  have hkill3 : killingForm K L (x (w (f4OppositeRootIndex r₃)))
      (x (-w (f4OppositeRootIndex r₃))) = killingForm K L (x (w r₃)) (x (-w r₃)) := by
    rw [hw_opp3, neg_neg, LieModule.traceForm_comm]
  rw [hsc_eq, hkill3] at hmk
  have hκ0_ne : killingForm K L (x (w 0)) (x (-w 0)) ≠ 0 :=
    killingForm_ne_zero_of_mem_rootSpace (hw_nz 0) (hx.toIsSl2System.mem_rootSpace (w 0))
      (hx.toIsSl2System.ne_zero (w 0) (hw_nz 0)) (hx.toIsSl2System.mem_rootSpace (-w 0))
      (hx.toIsSl2System.ne_zero (-w 0) (hw_nz 0).neg)
  have hC_ne : (f4Length 0 : K) * killingForm K L (x (w 0)) (x (-w 0)) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (f4Length_pos 0).ne') hκ0_ne
  apply mul_right_cancel₀ hC_ne
  have k1 := chevalleyF4_killingForm_const E hx r₁
  have k3 := chevalleyF4_killingForm_const E hx r₃
  calc
    hx.toIsSl2System.structureConstant (w r₁) (w r₂) (w (f4OppositeRootIndex r₃))
        (hw_nz _) hc1 * (f4Length r₁ : K) *
        ((f4Length 0 : K) * killingForm K L (x (w 0)) (x (-w 0))) =
      (hx.toIsSl2System.structureConstant (w r₁) (w r₂) (w (f4OppositeRootIndex r₃))
        (hw_nz _) hc1 * killingForm K L (x (w r₃)) (x (-w r₃))) *
        ((f4Length r₁ : K) * (f4Length r₃ : K)) := by
      rw [← k3]; ring
    _ = (hx.toIsSl2System.structureConstant (w r₂) (w r₃) (w (f4OppositeRootIndex r₁))
        (hw_nz _) hc2 * killingForm K L (x (w r₁)) (x (-w r₁))) *
        ((f4Length r₁ : K) * (f4Length r₃ : K)) := by rw [hmk]
    _ = hx.toIsSl2System.structureConstant (w r₂) (w r₃) (w (f4OppositeRootIndex r₁))
        (hw_nz _) hc2 * (f4Length r₃ : K) *
        ((f4Length 0 : K) * killingForm K L (x (w 0)) (x (-w 0))) := by
      rw [← k1]; ring

private theorem chevalleyF4_mul_opposite
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (r s γ : Fin 48) (hγ : f4AddRoot r s = some γ) :
    chevalleyF4StructureConstant E hx r s *
        chevalleyF4StructureConstant E hx (f4OppositeRootIndex r) (f4OppositeRootIndex s) =
      -((f4SimplyConnectedRootDatum.chainBotCoeff r s + 1 : ℤ) ^ 2) := by
  let w (j : Fin 48) : Weight K H L := (E.indexEquiv (f4RootIndex j) : H.root)
  have hw_nz (j : Fin 48) : (w j).IsNonZero := LieSubalgebra.isNonZero_coe_root _
  have hγ_opp : f4AddRoot (f4OppositeRootIndex r) (f4OppositeRootIndex s) =
      some (f4OppositeRootIndex γ) := by
    rw [f4AddRoot_opposite, hγ, Option.map_some]
  apply Int.cast_injective (α := K)
  push_cast
  have hc1 := coe_indexEquiv_eq_add_of_f4AddRoot E hγ
  have hc2 := coe_indexEquiv_eq_add_of_f4AddRoot E hγ_opp
  rw [chevalleyF4StructureConstant_cast_eq E hx hγ hc1,
    chevalleyF4StructureConstant_cast_eq E hx hγ_opp hc2]
  have hneg_add : ((-w γ : Weight K H L) : H → K) =
      ((-w r : Weight K H L) : H → K) + ((-w s : Weight K H L) : H → K) := by
    rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg]
    have hc1' : (w γ : H → K) = (w r : H → K) + (w s : H → K) := hc1
    rw [hc1']
    abel
  have hsc_neg : hx.toIsSl2System.structureConstant (w (f4OppositeRootIndex r))
      (w (f4OppositeRootIndex s)) (w (f4OppositeRootIndex γ)) (hw_nz _) hc2 =
      hx.toIsSl2System.structureConstant (-w r) (-w s) (-w γ) (hw_nz γ).neg hneg_add := by
    apply smul_left_injective K
      (hx.toIsSl2System.ne_zero (w (f4OppositeRootIndex γ)) (hw_nz _))
    have e1 := hx.toIsSl2System.lie_eq_structureConstant_smul (w (f4OppositeRootIndex r))
      (w (f4OppositeRootIndex s)) (w (f4OppositeRootIndex γ)) (hw_nz _) hc2
    have e2 := hx.toIsSl2System.lie_eq_structureConstant_smul (-w r) (-w s) (-w γ)
      (hw_nz γ).neg hneg_add
    calc
      hx.toIsSl2System.structureConstant (w (f4OppositeRootIndex r))
          (w (f4OppositeRootIndex s)) (w (f4OppositeRootIndex γ)) (hw_nz _) hc2 •
          x (w (f4OppositeRootIndex γ)) =
        ⁅x (w (f4OppositeRootIndex r)), x (w (f4OppositeRootIndex s))⁆ := e1.symm
      _ = ⁅x (-w r), x (-w s)⁆ := by
          dsimp only [w]
          rw [indexEquiv_f4OppositeRootIndex E r, indexEquiv_f4OppositeRootIndex E s]
      _ = hx.toIsSl2System.structureConstant (-w r) (-w s) (-w γ)
          (hw_nz γ).neg hneg_add • x (-w γ) := e2
      _ = hx.toIsSl2System.structureConstant (-w r) (-w s) (-w γ)
          (hw_nz γ).neg hneg_add • x (w (f4OppositeRootIndex γ)) := by
          dsimp only [w]
          rw [indexEquiv_f4OppositeRootIndex E γ]
  rw [hsc_neg, hx.toIsSl2System.structureConstant_mul_structureConstant_neg_neg
    (w r) (w s) (w γ) (hw_nz r) (hw_nz s) (hw_nz γ) hc1]
  have hbot : chainBotCoeff (w r : H → K) (w s) = f4SimplyConnectedRootDatum.chainBotCoeff r s :=
    (chainCoeffs_indexEquiv E hγ).2
  rw [hbot]
  push_cast
  ring

private theorem chevalleyF4_jacobi_quad
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (r₁ r₂ r₃ r₄ : Fin 48) (hsum : f4Root r₁ + f4Root r₂ + f4Root r₃ + f4Root r₄ = 0)
    (hnopp : NoOppositePair r₁ r₂ r₃ r₄) :
    carterQuadTerm (chevalleyF4StructureConstant E hx) r₁ r₂ r₃ r₄ +
      carterQuadTerm (chevalleyF4StructureConstant E hx) r₂ r₃ r₁ r₄ +
      carterQuadTerm (chevalleyF4StructureConstant E hx) r₃ r₁ r₂ r₄ = 0 := by
  let w (j : Fin 48) : Weight K H L := (E.indexEquiv (f4RootIndex j) : H.root)
  have hw_nz (j : Fin 48) : (w j).IsNonZero := LieSubalgebra.isNonZero_coe_root _
  suffices hint : carterIntQuadTerm (chevalleyF4StructureConstant E hx) r₁ r₂ r₃ r₄ +
      carterIntQuadTerm (chevalleyF4StructureConstant E hx) r₂ r₃ r₁ r₄ +
      carterIntQuadTerm (chevalleyF4StructureConstant E hx) r₃ r₁ r₂ r₄ = 0 by
    have hzero : ∀ α β, f4AddRoot α β = none → chevalleyF4StructureConstant E hx α β = 0 :=
      fun α β h ↦ chevalleyF4StructureConstant_eq_zero_of_add_none E hx h
    have hcast := congr_arg (Int.cast (R := ℝ)) hint
    rw [Int.cast_zero, Int.cast_add, Int.cast_add,
      ← two_mul_carterQuadTerm_eq_intCast hzero,
      ← two_mul_carterQuadTerm_eq_intCast hzero,
      ← two_mul_carterQuadTerm_eq_intCast hzero] at hcast
    linarith
  have hdouble {a b c d : Fin 48} (habcd : f4Root a + f4Root b + f4Root c + f4Root d = 0)
      (hab_nopp : a ≠ f4OppositeRootIndex b) :
      (2 : K) • ⁅⁅x (w a), x (w b)⁆, x (w c)⁆ =
        ((f4Length d * carterIntQuadTerm (chevalleyF4StructureConstant E hx) a b c d : ℤ) : K) •
          x (w (f4OppositeRootIndex d)) := by
    rw [carterIntQuadTerm_def]
    cases hab : f4AddRoot a b with
    | none =>
      rw [chevalleyF4_lie_eq_zero E hx hab hab_nopp, zero_lie, smul_zero, mul_zero,
        Int.cast_zero, zero_smul]
    | some γ =>
      have hγc : f4AddRoot γ c = some (f4OppositeRootIndex d) := by
        have hr := (f4AddRoot_eq_some_iff a b γ).mp hab
        rw [f4AddRoot_eq_some_iff, f4Root_opposite_local, hr]
        ext m; have hm := congr_fun habcd m; simp at hm ⊢; omega
      have hsum3 : f4Root γ + f4Root c + f4Root d = 0 := by
        have hr := (f4AddRoot_eq_some_iff a b γ).mp hab
        rw [hr, ← habcd]
      have hcyc_γcd := chevalleyF4_cyclic_length E hx γ c d hsum3
      have h2len : (3 - f4Length γ) * f4Length γ = 2 := by
        rcases f4Length_eq_one_or_eq_two γ with h | h <;> rw [h] <;> norm_num
      have hcoef : 2 * (chevalleyF4StructureConstant E hx a b *
          chevalleyF4StructureConstant E hx γ c) =
          f4Length d * ((3 - f4Length γ) * chevalleyF4StructureConstant E hx a b *
            chevalleyF4StructureConstant E hx c d) := by
        calc
          2 * (chevalleyF4StructureConstant E hx a b *
              chevalleyF4StructureConstant E hx γ c) =
            (3 - f4Length γ) * chevalleyF4StructureConstant E hx a b *
              (chevalleyF4StructureConstant E hx γ c * f4Length γ) := by
            rw [← h2len]; ring
          _ = (3 - f4Length γ) * chevalleyF4StructureConstant E hx a b *
              (chevalleyF4StructureConstant E hx c d * f4Length d) := by rw [hcyc_γcd]
          _ = _ := by ring
      rw [chevalleyF4_lie_eq_zsmul E hx hab, zsmul_lie, chevalleyF4_lie_eq_zsmul E hx hγc,
        ← mul_zsmul, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Int.cast_two, ← Int.cast_mul,
        hcoef]
  have hjac : ⁅⁅x (w r₁), x (w r₂)⁆, x (w r₃)⁆ + ⁅⁅x (w r₂), x (w r₃)⁆, x (w r₁)⁆ +
      ⁅⁅x (w r₃), x (w r₁)⁆, x (w r₂)⁆ = 0 := by
    rw [← lie_skew ⁅x (w r₁), x (w r₂)⁆ (x (w r₃)),
      ← lie_skew ⁅x (w r₂), x (w r₃)⁆ (x (w r₁)),
      ← lie_skew ⁅x (w r₃), x (w r₁)⁆ (x (w r₂)),
      ← neg_add, ← neg_add, neg_eq_zero]
    have hj := lie_jacobi (x (w r₁)) (x (w r₂)) (x (w r₃))
    rw [← hj]
    abel
  obtain ⟨hn12, hn13, _, hn23, _, _⟩ := (noOppositePair_iff r₁ r₂ r₃ r₄).mp hnopp
  have hn31 : r₃ ≠ f4OppositeRootIndex r₁ := by
    intro h31; apply hn13
    rw [← f4Root_add_eq_zero_iff_opposite, add_comm, f4Root_add_eq_zero_iff_opposite]; exact h31
  have hsum2 : f4Root r₂ + f4Root r₃ + f4Root r₁ + f4Root r₄ = 0 := by
    ext m; have hm := congr_fun hsum m; simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢; omega
  have hsum3 : f4Root r₃ + f4Root r₁ + f4Root r₂ + f4Root r₄ = 0 := by
    ext m; have hm := congr_fun hsum m; simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢; omega
  have hsum_smul := congr_arg ((2 : K) • ·) hjac
  rw [smul_zero, smul_add, smul_add, hdouble (d := r₄) hsum hn12,
    hdouble (d := r₄) hsum2 hn23, hdouble (d := r₄) hsum3 hn31,
    ← add_smul, ← add_smul] at hsum_smul
  have hsc := (smul_eq_zero.mp hsum_smul).resolve_right
    (hx.toIsSl2System.ne_zero (w (f4OppositeRootIndex r₄)) (hw_nz _))
  rw [← Int.cast_add, ← Int.cast_add, ← mul_add, ← mul_add, Int.cast_eq_zero] at hsc
  exact (mul_eq_zero.mp hsc).resolve_left (f4Length_pos r₄).ne'

/-- Every Chevalley system on `(L, H)` indexed by `F4.rootSystemBaseChange valid_F4 K` satisfies
Carter's four structure-constant relations (`IsCarterF4System`). -/
theorem isCarterF4System_chevalleyF4StructureConstant
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x) :
    IsCarterF4System (chevalleyF4StructureConstant E hx) where
  eq_zero_of_add_none α β h := chevalleyF4StructureConstant_eq_zero_of_add_none E hx h
  skew r s := by
    cases h : f4AddRoot r s with
    | none =>
      have h' : f4AddRoot s r = none := by rwa [f4AddRoot_comm]
      rw [chevalleyF4StructureConstant_eq_zero_of_add_none E hx h,
        chevalleyF4StructureConstant_eq_zero_of_add_none E hx h', neg_zero]
    | some γ =>
      have h' : f4AddRoot s r = some γ := by rwa [f4AddRoot_comm]
      apply Int.cast_injective (α := K)
      have hc1 := coe_indexEquiv_eq_add_of_f4AddRoot E h
      rw [Int.cast_neg, chevalleyF4StructureConstant_cast_eq E hx h' (hc1.trans (add_comm _ _)),
        chevalleyF4StructureConstant_cast_eq E hx h hc1]
      exact hx.toIsSl2System.structureConstant_skew _ _ _ _ hc1
  cyclic_length := chevalleyF4_cyclic_length E hx
  mul_opposite := chevalleyF4_mul_opposite E hx
  jacobi_quad := chevalleyF4_jacobi_quad E hx

/-- Read off the twenty extraspecial signs `ExtraspecialSigns` determined by any Chevalley system
`hx` on `(L, H)` and root-system equivalence `E`. -/
noncomputable def extraspecialSignsOf
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x) :
    ExtraspecialSigns :=
  ExtraspecialSigns.getEquiv.symm fun k ↦
    if 0 < chevalleyF4StructureConstant E hx
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2))
    then 1 else -1

private theorem extraspecial_pos_and_mask (k : Fin 20) :
    0 < f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) ∧
      (List.finRange 20).filter
        (fun m ↦ (coboundaryMask (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
          (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2))).getLsbD m.1) = [k] := by
  have h1 : f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1) =
      Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt k).1) := by simp
  have h2 : f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2) =
      Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt k).2) := by simp
  rw [h1, h2]
  revert k; decide

private theorem chevalleyF4StructureConstant_extraspecial_table2
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x) (k : Fin 20) :
    chevalleyF4StructureConstant E hx
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) =
      f4Table2Formula (extraspecialSignsOf E hx) k := by
  let α := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1)
  let β := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)
  have hisSome : (f4AddRoot α β).isSome = true := by
    have h1 : α = Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt k).1) := by simp [α]
    have h2 : β = Fin.castAdd 24 (f4LexToPos (f4ExtraspecialPairAt k).2) := by simp [β]
    rw [h1, h2]; revert k; decide
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hisSome
  have hpm : chevalleyF4StructureConstant E hx α β =
        (f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) ∨
      chevalleyF4StructureConstant E hx α β =
        -(f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) := by
    rw [chevalleyF4StructureConstant_of_add_some E hx hγ, ← (chainCoeffs_indexEquiv E hγ).2]
    exact hx.intStructureConstant_eq_natCast_or_eq_neg_natCast _ _ _
      (LieSubalgebra.isNonZero_coe_root _) (LieSubalgebra.isNonZero_coe_root _)
      (LieSubalgebra.isNonZero_coe_root _) _
  obtain ⟨hpos_val, hmask⟩ := extraspecial_pos_and_mask k
  have habs_all := abs_f4StructureConstant_of_add_some ExtraspecialSigns.allOnes hγ
  rw [f4StructureConstant_allOnes, abs_of_pos hpos_val] at habs_all
  have hmag_eq : ((f4SimplyConnectedRootDatum.chainBotCoeff α β + 1 : ℕ) : ℤ) =
      f4PosStructureConstant α β := by
    push_cast; exact habs_all.symm
  have hmul : f4Table2Formula (extraspecialSignsOf E hx) k =
      f4PosStructureConstant α β * ((extraspecialSignsOf E hx).get k : ℤ) := by
    rw [← f4Table2Formula_eq, f4StructureConstant_eq_evalMask,
      ExtraspecialSigns.evalMask_eq_evalList, hmask, ExtraspecialSigns.evalList_cons,
      ExtraspecialSigns.evalList_nil, mul_one, mul_comm]
  rw [hmul, extraspecialSignsOf, ExtraspecialSigns.get_getEquiv_symm]
  change chevalleyF4StructureConstant E hx α β =
    f4PosStructureConstant α β *
      ↑(if 0 < chevalleyF4StructureConstant E hx α β then (1 : ℤˣ) else -1)
  have hpos_val' : 0 < f4PosStructureConstant α β := hpos_val
  rcases hpm with hp | hn
  · rw [hp, hmag_eq]
    simp only [hpos_val', ↓reduceIte, Units.val_one, mul_one]
  · have hneg_lt : ¬(0 < -(f4PosStructureConstant α β)) := by omega
    rw [hn, hmag_eq]
    simp only [hneg_lt, ↓reduceIte, Units.val_neg, Units.val_one, mul_neg, mul_one]

/-- Every Chevalley system on `(L, H)` indexed by `F4.rootSystemBaseChange valid_F4 K` has
structure constants equal to `f4StructureConstant (extraspecialSignsOf E hx)` on all $48 \times 48$
pairs. -/
theorem chevalleyF4StructureConstant_eq_extraspecialSignsOf
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (α β : Fin 48) :
    chevalleyF4StructureConstant E hx α β =
      f4StructureConstant (extraspecialSignsOf E hx) α β :=
  eq_f4StructureConstant_of_isCarterF4System
    (isCarterF4System_chevalleyF4StructureConstant E hx) (extraspecialSignsOf E hx)
    (chevalleyF4StructureConstant_extraspecial_table2 E hx) α β

/-- General symbolic structure-constant theorem for any characteristic-zero Chevalley system of
type $F_4$: if its values on the twenty extraspecial pairs match `f4Table2Formula s`, then all
$48 \times 48$ structure constants equal `f4StructureConstant s`, giving `f4Table3Formula s` on
non-extraspecial positive pairs and `f4Table4Formula s` on mixed-sign pairs. -/
theorem chevalleyF4StructureConstant_eq_f4StructureConstant
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (s : ExtraspecialSigns)
    (htable2 : ∀ k : Fin 20,
      chevalleyF4StructureConstant E hx
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) = f4Table2Formula s k) :
    (∀ α β : Fin 48, chevalleyF4StructureConstant E hx α β = f4StructureConstant s α β) ∧
      (∀ i j : Fin 24, i < j → (i, j) ∉ f4ExtraspecialLexPairs →
        chevalleyF4StructureConstant E hx
          (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) =
          f4Table3Formula s i j) ∧
      (∀ i j : Fin 24, i < j →
        chevalleyF4StructureConstant E hx
          (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) =
          f4Table4Formula s i j) := by
  have hall := eq_f4StructureConstant_of_isCarterF4System
    (isCarterF4System_chevalleyF4StructureConstant E hx) s htable2
  exact ⟨hall,
    fun i j hij hnot ↦ (hall _ _).trans (f4Table3Formula_eq s i j hij hnot).symm,
    fun i j hij ↦ (hall _ _).trans (f4Table4Formula_eq s i j hij).symm⟩

/-- General all-positive structure-constant theorem for any characteristic-zero Chevalley system of
type $F_4$: if its twenty extraspecial structure constants are positive, then its structure
constants equal `f4PosStructureConstant`, matching `f4Table5` on positive pairs and `f4Table6` on
mixed-sign pairs. -/
theorem chevalleyF4StructureConstant_eq_f4PosStructureConstant
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (hpos : ∀ k : Fin 20, 0 < chevalleyF4StructureConstant E hx
      (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
      (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2))) :
    (∀ α β : Fin 48, chevalleyF4StructureConstant E hx α β = f4PosStructureConstant α β) ∧
      (∀ i j : Fin 24,
        chevalleyF4StructureConstant E hx
          (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) = f4Table5 i j) ∧
      (∀ i j : Fin 24, i < j →
        chevalleyF4StructureConstant E hx
          (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) = f4Table6 i j) := by
  have hs : extraspecialSignsOf E hx = ExtraspecialSigns.allOnes := by
    apply ExtraspecialSigns.ext_get
    intro k
    simp only [extraspecialSignsOf, ExtraspecialSigns.get_getEquiv_symm,
      ExtraspecialSigns.allOnes_get, hpos k, ↓reduceIte]
  have hall : ∀ α β : Fin 48,
      chevalleyF4StructureConstant E hx α β = f4PosStructureConstant α β := fun α β ↦ by
    rw [chevalleyF4StructureConstant_eq_extraspecialSignsOf E hx α β, hs,
      f4StructureConstant_allOnes]
  exact ⟨hall,
    fun i j ↦ (hall _ _).trans (f4PosStructureConstant_pos_pos i j),
    fun i j hij ↦ (hall _ _).trans (f4PosStructureConstant_pos_neg i j hij)⟩

end GeneralChevalleySystem

/-! ### 2. Pinned `TauCeti` Basis, `ChevalleySignChoice`, and Sign Rescaling -/

private theorem f4SCRD_root_eq_add_iff (α β γ : Fin 48) :
    (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex γ) =
        (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex α) +
          (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex β) ↔
      f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β := by
  have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
      (x y z : Fin 48) :
      (P₁.root z = P₁.root x + P₁.root y) ↔ (P₂.root z = P₂.root x + P₂.root y) := by
    subst hP; rfl
  exact aux (simplyConnectedRootDatum_F4 valid_F4) α β γ

/-- Root-system equivalence between `F4.rootSystemBaseChange valid_F4 ℚ` and the Killing root
system of `F4.cartanSubalgebra valid_F4`, whose index equivalence is `F4.rootEquiv valid_F4`. -/
noncomputable def f4RationalBaseChangeEquiv :
    (F4.rootSystemBaseChange valid_F4 ℚ).Equiv (rootSystem (F4.cartanSubalgebra valid_F4)) :=
  (F4.rationalRootSystemEquiv valid_F4).comp
    (RootPairing.Equiv.mk' (F4.rootSystemBaseChange valid_F4 ℚ) (F4.rationalRootSystem valid_F4)
      (LinearEquiv.refl ℚ _) (Equiv.refl _) fun i ↦ by
        rw [root_rootPairingBaseChange]
        ext j; rfl)

private theorem f4RationalBaseChangeEquiv_indexEquiv (γ : Fin F4.numRoots) :
    f4RationalBaseChangeEquiv.indexEquiv γ = F4.rootEquiv valid_F4 γ := by
  rw [F4.rootEquiv_eq_indexEquiv]
  rfl

private theorem chevalleyF4StructureConstant_pinned_eq (α β : Fin 48) :
    chevalleyF4StructureConstant f4RationalBaseChangeEquiv
        (F4.isChevalleySystem_chevalleySystem valid_F4) α β =
      F4.structureConstant valid_F4 (f4RootIndex α) (f4RootIndex β) := by
  cases h : f4AddRoot α β with
  | none =>
    rw [chevalleyF4StructureConstant_eq_zero_of_add_none _ _ h]
    symm
    apply structureConstant_eq_zero
    rintro ⟨γ₀, hγ₀⟩
    let γ : Fin 48 := Fin.cast numRoots_F4 γ₀
    have hidx : f4RootIndex γ = γ₀ := f4RootIndex_cast γ₀
    rw [← hidx] at hγ₀
    have hroot : f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β :=
      (f4SCRD_root_eq_add_iff α β γ).mp hγ₀
    have hsome := (f4AddRoot_eq_some_iff_root α β γ).mpr hroot
    rw [h] at hsome; cases hsome
  | some γ =>
    rw [chevalleyF4StructureConstant_of_add_some _ _ h]
    have hroot := (f4AddRoot_eq_some_iff_root α β γ).mp h
    have hrootF4 : (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex γ) =
        (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex α) +
          (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex β) :=
      (f4SCRD_root_eq_add_iff α β γ).mpr hroot
    rw [eq_structureConstant_iff hrootF4]
    have hlie := (F4.isChevalleySystem_chevalleySystem valid_F4).lie_eq_intStructureConstant_zsmul
      (f4RationalBaseChangeEquiv.indexEquiv (f4RootIndex α) : (F4.cartanSubalgebra valid_F4).root)
      (f4RationalBaseChangeEquiv.indexEquiv (f4RootIndex β) : (F4.cartanSubalgebra valid_F4).root)
      (f4RationalBaseChangeEquiv.indexEquiv (f4RootIndex γ) : (F4.cartanSubalgebra valid_F4).root)
      (LieSubalgebra.isNonZero_coe_root _)
      (coe_indexEquiv_eq_add_of_f4AddRoot f4RationalBaseChangeEquiv h)
    simpa only [f4RationalBaseChangeEquiv_indexEquiv, extendRootFamily_rootEquiv] using hlie

/-- The unique extraspecial sign tuple `ExtraspecialSigns` of the pinned `TauCeti` Chevalley basis
`DynkinType.F4.chevalleySystem valid_F4`. -/
noncomputable def pinnedExtraspecialSigns : ExtraspecialSigns :=
  extraspecialSignsOf f4RationalBaseChangeEquiv (F4.isChevalleySystem_chevalleySystem valid_F4)

/-- `f4StructureConstant pinnedExtraspecialSigns` agrees identically with the pinned `TauCeti`
structure constants `DynkinType.F4.structureConstant DynkinType.valid_F4`. -/
theorem f4StructureConstant_pinnedExtraspecialSigns (α β : Fin 48) :
    f4StructureConstant pinnedExtraspecialSigns α β =
      F4.structureConstant valid_F4 (f4RootIndex α) (f4RootIndex β) := by
  rw [pinnedExtraspecialSigns, ← chevalleyF4StructureConstant_eq_extraspecialSignsOf,
    chevalleyF4StructureConstant_pinned_eq]

/-- Conversion from `ExtraspecialSigns` to `ChevalleySignChoice F4 valid_F4` twisting the pinned
`TauCeti` Chevalley basis into the basis with extraspecial signs `s`. -/
noncomputable def f4SignChoice (s : ExtraspecialSigns) : ChevalleySignChoice F4 valid_F4 where
  sign α := (s * pinnedExtraspecialSigns).rootSign (Fin.cast numRoots_F4 α)
  sign_opposite α := by
    have hrefl : Fin.cast numRoots_F4 ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm α α) =
        f4OppositeRootIndex (Fin.cast numRoots_F4 α) := by
      have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
          (x : Fin 48) : P₁.reflectionPerm x x = P₂.reflectionPerm x x := by
        subst hP; rfl
      rw [f4OppositeRootIndex_eq_reflectionPerm]
      exact aux (simplyConnectedRootDatum_F4 valid_F4) (Fin.cast numRoots_F4 α)
    rw [hrefl, ExtraspecialSigns.rootSign_opposite]

/-- The `ChevalleySignChoice F4 valid_F4` realizing the all-positive extraspecial choice
`ExtraspecialSigns.allOnes`. -/
noncomputable def f4AllOnesSignChoice : ChevalleySignChoice F4 valid_F4 :=
  f4SignChoice ExtraspecialSigns.allOnes

/-- `signedStructureConstant (f4SignChoice s)` agrees identically with `f4StructureConstant s` on
all $48 \times 48$ root pairs. -/
theorem signedStructureConstant_f4SignChoice (s : ExtraspecialSigns) (α β : Fin 48) :
    signedStructureConstant (f4SignChoice s) (f4RootIndex α) (f4RootIndex β) =
      f4StructureConstant s α β := by
  cases h : f4AddRoot α β with
  | none =>
    rw [f4StructureConstant_eq_zero_of_add_none s α β h]
    apply signedStructureConstant_eq_zero
    rintro ⟨γ₀, hγ₀⟩
    let γ : Fin 48 := Fin.cast numRoots_F4 γ₀
    have hidx : f4RootIndex γ = γ₀ := f4RootIndex_cast γ₀
    rw [← hidx] at hγ₀
    have hroot : f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β :=
      (f4SCRD_root_eq_add_iff α β γ).mp hγ₀
    have hsome := (f4AddRoot_eq_some_iff_root α β γ).mpr hroot
    rw [h] at hsome; cases hsome
  | some γ =>
    have hroot := (f4AddRoot_eq_some_iff_root α β γ).mp h
    have hrootF4 : (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex γ) =
        (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex α) +
          (F4.simplyConnectedRootDatum valid_F4).root (f4RootIndex β) :=
      (f4SCRD_root_eq_add_iff α β γ).mpr hroot
    rw [signedStructureConstant_of_root_eq_add (f4SignChoice s) hrootF4,
      ← f4StructureConstant_pinnedExtraspecialSigns α β]
    have hc (x : Fin 48) : (f4SignChoice s).sign (f4RootIndex x) =
        (s * pinnedExtraspecialSigns).rootSign x := by
      dsimp only [f4SignChoice]
      rw [cast_f4RootIndex]
    rw [hc α, hc β, hc γ, ← f4StructureConstant_mul (s * pinnedExtraspecialSigns)
      pinnedExtraspecialSigns h, mul_assoc, ExtraspecialSigns.mul_self,
      ← ExtraspecialSigns.one_eq_allOnes, mul_one]

/-- At `f4AllOnesSignChoice`, `signedStructureConstant` equals `f4PosStructureConstant`. -/
@[simp] theorem signedStructureConstant_f4AllOnesSignChoice (α β : Fin 48) :
    signedStructureConstant f4AllOnesSignChoice (f4RootIndex α) (f4RootIndex β) =
      f4PosStructureConstant α β := by
  rw [f4AllOnesSignChoice, signedStructureConstant_f4SignChoice, f4StructureConstant_allOnes]

section SignRescaling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

private noncomputable def rescaleWeightSign
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    (η : ExtraspecialSigns) (χ : Weight K H L) : K :=
  if h : χ.IsNonZero then
    ((η.rootSign (Fin.cast numRoots_F4
      (E.indexEquiv.symm ⟨χ, by simpa [LieSubalgebra.root] using h⟩)) : ℤ) : K)
  else 1

private theorem rescaleWeightSign_indexEquiv
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    (η : ExtraspecialSigns) (α : Fin 48) :
    rescaleWeightSign E η (E.indexEquiv (f4RootIndex α) : H.root) =
      ((η.rootSign α : ℤ) : K) := by
  have hnz : ((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L).IsNonZero :=
    LieSubalgebra.isNonZero_coe_root _
  rw [rescaleWeightSign]
  split_ifs with h
  · have hsub : (⟨((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L),
        by simp [LieSubalgebra.root]⟩ : H.root) = E.indexEquiv (f4RootIndex α) :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply, cast_f4RootIndex]
  · exact absurd hnz h

private theorem rescaleWeightSign_neg
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    (η : ExtraspecialSigns) {χ : Weight K H L} (hχ : χ.IsNonZero) :
    rescaleWeightSign E η (-χ) = rescaleWeightSign E η χ := by
  let rχ : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  let α : Fin 48 := Fin.cast numRoots_F4 (E.indexEquiv.symm rχ)
  have hα : ((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) = χ := by
    dsimp only [α]
    rw [f4RootIndex_cast, Equiv.apply_symm_apply]
  rw [← hα, ← indexEquiv_f4OppositeRootIndex E α, rescaleWeightSign_indexEquiv,
    rescaleWeightSign_indexEquiv, ExtraspecialSigns.rootSign_opposite]

private theorem isChevalleySystem_rescale
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (η : ExtraspecialSigns) :
    IsChevalleySystem ω (fun χ ↦ rescaleWeightSign E η χ • x χ) := by
  refine hx.smul (rescaleWeightSign E η) (fun χ hχ ↦ ?_) (fun χ hχ ↦ rescaleWeightSign_neg E η hχ)
  rw [rescaleWeightSign_neg E η hχ]
  let rχ : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  let α : Fin 48 := Fin.cast numRoots_F4 (E.indexEquiv.symm rχ)
  have hα : ((E.indexEquiv (f4RootIndex α) : H.root) : Weight K H L) = χ := by
    dsimp only [α]
    rw [f4RootIndex_cast, Equiv.apply_symm_apply]
  rw [← hα, rescaleWeightSign_indexEquiv, ← Int.cast_mul, η.val_rootSign_mul_self α, Int.cast_one]

private theorem chevalleyF4StructureConstant_rescale
    (E : (F4.rootSystemBaseChange valid_F4 K).Equiv (rootSystem H))
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    (η : ExtraspecialSigns) (α β : Fin 48) :
    chevalleyF4StructureConstant E (isChevalleySystem_rescale E hx η) α β =
      f4StructureConstant (η * extraspecialSignsOf E hx) α β := by
  cases h : f4AddRoot α β with
  | none =>
    rw [chevalleyF4StructureConstant_eq_zero_of_add_none _ _ h,
      f4StructureConstant_eq_zero_of_add_none _ _ _ h]
  | some γ =>
    rw [f4StructureConstant_mul η (extraspecialSignsOf E hx) h,
      ← chevalleyF4StructureConstant_eq_extraspecialSignsOf E hx α β]
    have hlie1 := chevalleyF4_lie_eq_zsmul E (isChevalleySystem_rescale E hx η) h
    have hlie0 := chevalleyF4_lie_eq_zsmul E hx h
    change ⁅rescaleWeightSign E η _ • x _, rescaleWeightSign E η _ • x _⁆ =
      _ • (rescaleWeightSign E η _ • x _) at hlie1
    rw [rescaleWeightSign_indexEquiv, rescaleWeightSign_indexEquiv, rescaleWeightSign_indexEquiv,
      lie_smul, smul_lie, hlie0, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K,
      smul_smul, smul_smul, smul_smul] at hlie1
    have hsc := smul_left_injective K
      (hx.toIsSl2System.ne_zero (E.indexEquiv (f4RootIndex γ) : H.root)
        (LieSubalgebra.isNonZero_coe_root _)) hlie1
    have hinv : ((η.rootSign γ : ℤ) : K) * ((η.rootSign γ : ℤ) : K) = 1 := by
      rw [← Int.cast_mul, η.val_rootSign_mul_self γ, Int.cast_one]
    apply Int.cast_injective (α := K)
    push_cast
    calc
      (chevalleyF4StructureConstant E (isChevalleySystem_rescale E hx η) α β : K) =
        (chevalleyF4StructureConstant E (isChevalleySystem_rescale E hx η) α β : K) *
          (((η.rootSign γ : ℤ) : K) * ((η.rootSign γ : ℤ) : K)) := by rw [hinv, mul_one]
      _ = ((chevalleyF4StructureConstant E (isChevalleySystem_rescale E hx η) α β : K) *
            ((η.rootSign γ : ℤ) : K)) * ((η.rootSign γ : ℤ) : K) := by ring
      _ = (((η.rootSign β : ℤ) : K) * ((η.rootSign α : ℤ) : K) *
            (chevalleyF4StructureConstant E hx α β : K)) * ((η.rootSign γ : ℤ) : K) := by
        rw [← hsc]
      _ = _ := by ring

end SignRescaling

/-- Rational Chevalley system on `F4.lieAlgebra valid_F4` realizing any `s : ExtraspecialSigns`. -/
noncomputable def f4RationalChevalleySystem (s : ExtraspecialSigns) :
    Weight ℚ (F4.cartanSubalgebra valid_F4) (F4.lieAlgebra valid_F4) → F4.lieAlgebra valid_F4 :=
  fun χ ↦ rescaleWeightSign f4RationalBaseChangeEquiv (s * pinnedExtraspecialSigns) χ •
    extendRootFamily (F4.chevalleySystem valid_F4) χ

/-- `f4RationalChevalleySystem s` is a genuine `TauCeti.IsChevalleySystem` on
`F4.lieAlgebra valid_F4`. -/
theorem isChevalleySystem_f4RationalChevalleySystem (s : ExtraspecialSigns) :
    IsChevalleySystem (F4.chevalleyInvolution valid_F4) (f4RationalChevalleySystem s) :=
  isChevalleySystem_rescale f4RationalBaseChangeEquiv
    (F4.isChevalleySystem_chevalleySystem valid_F4) (s * pinnedExtraspecialSigns)

/-- `f4RationalChevalleySystem s` realizes `f4StructureConstant s` on all $48 \times 48$ root pairs
of `F4.lieAlgebra valid_F4`. -/
theorem chevalleyF4StructureConstant_f4RationalChevalleySystem (s : ExtraspecialSigns)
    (α β : Fin 48) :
    chevalleyF4StructureConstant f4RationalBaseChangeEquiv
        (isChevalleySystem_f4RationalChevalleySystem s) α β =
      f4StructureConstant s α β := by
  have h1 := chevalleyF4StructureConstant_rescale f4RationalBaseChangeEquiv
    (F4.isChevalleySystem_chevalleySystem valid_F4) (s * pinnedExtraspecialSigns) α β
  rw [← pinnedExtraspecialSigns, mul_assoc, ExtraspecialSigns.mul_self,
    ← ExtraspecialSigns.one_eq_allOnes, mul_one] at h1
  exact h1

/-! ### 3. Realization on the Complex Simple Lie Algebra of Type $F_4$ -/

/-- Complex Geck matrix Lie algebra of type $F_4$, canonically equal to
`F4.lieAlgebraBaseChange valid_F4 ℂ` via `lieAlgebraBaseChange_def`. -/
noncomputable abbrev F4ComplexLieAlgebra :=
  RootPairing.GeckConstruction.lieAlgebra (F4.baseChangeBase valid_F4 ℂ)

/-- The complex Lie algebra `F4.lieAlgebraBaseChange valid_F4 ℂ` of type $F_4$ is simple over
`ℂ`. -/
theorem isSimple_f4ComplexLieAlgebra :
    LieAlgebra.IsSimple ℂ (F4.lieAlgebraBaseChange valid_F4 ℂ) := by
  rw [lieAlgebraBaseChange_def]
  infer_instance

/-- Distinguished Cartan subalgebra of `F4ComplexLieAlgebra`. -/
noncomputable abbrev f4ComplexCartan : LieSubalgebra ℂ F4ComplexLieAlgebra :=
  RootPairing.GeckConstruction.cartanSubalgebra' (F4.baseChangeBase valid_F4 ℂ)

/-- Signed Chevalley involution on `F4ComplexLieAlgebra`. -/
noncomputable def f4ComplexChevalleyInvolution :
    F4ComplexLieAlgebra ≃ₗ⁅ℂ⁆ F4ComplexLieAlgebra :=
  TauCeti.geckChevalleyInvolution (F4.baseChangeBase valid_F4 ℂ)

/-- Root-system equivalence between `F4.rootSystemBaseChange valid_F4 ℂ` and the Killing root
system of `f4ComplexCartan`. -/
noncomputable def f4ComplexRootSystemEquiv :
    (F4.rootSystemBaseChange valid_F4 ℂ).Equiv (rootSystem f4ComplexCartan) :=
  RootPairing.GeckConstruction.equivRootSystem (F4.baseChangeBase valid_F4 ℂ)

private noncomputable def f4ComplexBaseChangeIso :
    F4ComplexLieAlgebra ≃ₗ⁅ℂ⁆ F4.lieAlgebraBaseChange valid_F4 ℂ :=
  LieEquiv.ofEq _ _ (by rw [F4.lieAlgebraBaseChange_def valid_F4 ℂ])

/-- Signed Chevalley involution transported to `F4.lieAlgebraBaseChange valid_F4 ℂ`. -/
noncomputable def f4ComplexBaseChangeInvolution :
    F4.lieAlgebraBaseChange valid_F4 ℂ ≃ₗ⁅ℂ⁆ F4.lieAlgebraBaseChange valid_F4 ℂ :=
  f4ComplexBaseChangeIso.symm.trans (f4ComplexChevalleyInvolution.trans f4ComplexBaseChangeIso)

private theorem exists_base_f4ComplexChevalleySystem :
    ∃ y : Weight ℂ f4ComplexCartan F4ComplexLieAlgebra → F4ComplexLieAlgebra,
      IsChevalleySystem f4ComplexChevalleyInvolution y := by
  let b := F4.baseChangeBase valid_F4 ℂ
  let lb := RootPairing.GeckConstruction.basis b
  obtain ⟨x₀, hx₀⟩ := TauCeti.exists_isSl2System (K := ℂ) (H := f4ComplexCartan)
    (L := F4ComplexLieAlgebra)
  have homega : ∀ y ∈ f4ComplexCartan, f4ComplexChevalleyInvolution y = -y := by
    intro y hy
    rw [← LieSubalgebra.mem_toSubmodule, lb.coe_cartan_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact TauCeti.geckChevalleyInvolution_h b i
    | zero => rw [map_zero, neg_zero]
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, neg_add]
    | smul c _ _ ih => rw [map_smul, ih, smul_neg]
  exact hx₀.exists_isChevalleySystem_of_lieBasis f4ComplexChevalleyInvolution homega lb
    fun i ↦ TauCeti.geckChevalleyInvolution_e b i

private noncomputable def baseF4ComplexChevalleySystem :
    Weight ℂ f4ComplexCartan F4ComplexLieAlgebra → F4ComplexLieAlgebra :=
  Classical.choose exists_base_f4ComplexChevalleySystem

private theorem isChevalleySystem_baseF4Complex :
    IsChevalleySystem f4ComplexChevalleyInvolution baseF4ComplexChevalleySystem :=
  Classical.choose_spec exists_base_f4ComplexChevalleySystem

/-- Complex Chevalley system on `F4ComplexLieAlgebra` realizing any of the $2^{20}$ extraspecial
sign choices `s : ExtraspecialSigns`. -/
noncomputable def f4ComplexChevalleySystem (s : ExtraspecialSigns) :
    Weight ℂ f4ComplexCartan F4ComplexLieAlgebra → F4ComplexLieAlgebra :=
  fun χ ↦ rescaleWeightSign f4ComplexRootSystemEquiv
    (s * extraspecialSignsOf f4ComplexRootSystemEquiv isChevalleySystem_baseF4Complex) χ •
    baseF4ComplexChevalleySystem χ

/-- `f4ComplexChevalleySystem s` is a genuine `TauCeti.IsChevalleySystem` on `F4ComplexLieAlgebra`
for every `s : ExtraspecialSigns`. -/
theorem isChevalleySystem_f4ComplexChevalleySystem (s : ExtraspecialSigns) :
    IsChevalleySystem f4ComplexChevalleyInvolution (f4ComplexChevalleySystem s) :=
  isChevalleySystem_rescale f4ComplexRootSystemEquiv isChevalleySystem_baseF4Complex
    (s * extraspecialSignsOf f4ComplexRootSystemEquiv isChevalleySystem_baseF4Complex)

/-- Sign realization over `ℂ`: for every `s : ExtraspecialSigns` and all `α β : Fin 48`, the
integer structure constant of `f4ComplexChevalleySystem s` equals `f4StructureConstant s α β`. -/
theorem chevalleyF4StructureConstant_f4ComplexChevalleySystem (s : ExtraspecialSigns)
    (α β : Fin 48) :
    chevalleyF4StructureConstant f4ComplexRootSystemEquiv
        (isChevalleySystem_f4ComplexChevalleySystem s) α β =
      f4StructureConstant s α β := by
  have h1 := chevalleyF4StructureConstant_rescale f4ComplexRootSystemEquiv
    isChevalleySystem_baseF4Complex
    (s * extraspecialSignsOf f4ComplexRootSystemEquiv isChevalleySystem_baseF4Complex) α β
  rw [mul_assoc, ExtraspecialSigns.mul_self, ← ExtraspecialSigns.one_eq_allOnes, mul_one] at h1
  exact h1

/-- Root vector $e_\alpha(s)$ in the complex simple Lie algebra `F4.lieAlgebraBaseChange valid_F4 ℂ`
for root `α : Fin 48` and extraspecial signs `s : ExtraspecialSigns`. -/
noncomputable def f4ComplexRootVector (s : ExtraspecialSigns) (α : Fin 48) :
    F4.lieAlgebraBaseChange valid_F4 ℂ :=
  f4ComplexBaseChangeIso (f4ComplexChevalleySystem s
    (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root))

/-- Every complex Chevalley root vector `f4ComplexRootVector s α` is non-zero, and the Chevalley
involution sends `e_α(s)` to `-e_{-α}(s)`. -/
theorem f4ComplexRootVector_ne_zero_and_involution (s : ExtraspecialSigns) (α : Fin 48) :
    f4ComplexRootVector s α ≠ 0 ∧
      f4ComplexBaseChangeInvolution (f4ComplexRootVector s α) =
        -f4ComplexRootVector s (f4OppositeRootIndex α) := by
  refine ⟨?_, ?_⟩
  · have hne : f4ComplexChevalleySystem s
        (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root) ≠ 0 :=
      (isChevalleySystem_f4ComplexChevalleySystem s).toIsSl2System.ne_zero
        (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root)
        (LieSubalgebra.isNonZero_coe_root _)
    exact fun h ↦ hne (f4ComplexBaseChangeIso.injective
      (h.trans (map_zero f4ComplexBaseChangeIso).symm))
  · have hmap := (isChevalleySystem_f4ComplexChevalleySystem s).map_root
      (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root)
    rw [← indexEquiv_f4OppositeRootIndex f4ComplexRootSystemEquiv α] at hmap
    have hres := congr_arg f4ComplexBaseChangeIso hmap
    have hneg : f4ComplexBaseChangeIso
        (-f4ComplexChevalleySystem s (f4ComplexRootSystemEquiv.indexEquiv
          (f4RootIndex (f4OppositeRootIndex α)) : f4ComplexCartan.root)) =
        -f4ComplexRootVector s (f4OppositeRootIndex α) :=
      map_neg f4ComplexBaseChangeIso _
    calc
      f4ComplexBaseChangeInvolution (f4ComplexRootVector s α) =
        f4ComplexBaseChangeIso (f4ComplexChevalleyInvolution (f4ComplexChevalleySystem s
          (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root))) := by
          dsimp only [f4ComplexRootVector, f4ComplexBaseChangeInvolution]
          simp only [LieEquiv.trans_apply, LieEquiv.symm_apply_apply]
      _ = _ := hres.trans hneg

/-- Lie bracket of complex root vectors `f4ComplexRootVector s` when `f4AddRoot α β = some γ`. -/
theorem f4ComplexRootVector_lie_of_add_some (s : ExtraspecialSigns) {α β γ : Fin 48}
    (hγ : f4AddRoot α β = some γ) :
    ⁅f4ComplexRootVector s α, f4ComplexRootVector s β⁆ =
      (f4StructureConstant s α β : ℂ) • f4ComplexRootVector s γ := by
  have hlie := chevalleyF4_lie_eq_zsmul f4ComplexRootSystemEquiv
    (isChevalleySystem_f4ComplexChevalleySystem s) hγ
  have hsc := chevalleyF4StructureConstant_f4ComplexChevalleySystem s α β
  have hzsm : chevalleyF4StructureConstant f4ComplexRootSystemEquiv
        (isChevalleySystem_f4ComplexChevalleySystem s) α β •
      f4ComplexChevalleySystem s
        (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex γ) : f4ComplexCartan.root) =
      (f4StructureConstant s α β : ℂ) • f4ComplexChevalleySystem s
        (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex γ) : f4ComplexCartan.root) :=
    (congrArg (· • _) hsc).trans
      (Int.cast_smul_eq_zsmul ℂ (f4StructureConstant s α β) _).symm
  have hres := congr_arg f4ComplexBaseChangeIso (hlie.trans hzsm)
  have hml : f4ComplexBaseChangeIso
      ⁅f4ComplexChevalleySystem s
          (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root),
        f4ComplexChevalleySystem s
          (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex β) : f4ComplexCartan.root)⁆ =
      ⁅f4ComplexRootVector s α, f4ComplexRootVector s β⁆ :=
    f4ComplexBaseChangeIso.map_lie _ _
  have hms : f4ComplexBaseChangeIso
      ((f4StructureConstant s α β : ℂ) • f4ComplexChevalleySystem s
        (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex γ) : f4ComplexCartan.root)) =
      (f4StructureConstant s α β : ℂ) • f4ComplexRootVector s γ :=
    f4ComplexBaseChangeIso.map_smul _ _
  exact hml.symm.trans (hres.trans hms)

/-- Lie bracket of complex root vectors vanishes when `f4AddRoot α β = none` and `α` is not
opposite to `β`. -/
theorem f4ComplexRootVector_lie_eq_zero_of_add_none (s : ExtraspecialSigns) {α β : Fin 48}
    (hnone : f4AddRoot α β = none) (hnopp : α ≠ f4OppositeRootIndex β) :
    ⁅f4ComplexRootVector s α, f4ComplexRootVector s β⁆ = 0 := by
  have hlie := chevalleyF4_lie_eq_zero f4ComplexRootSystemEquiv
    (isChevalleySystem_f4ComplexChevalleySystem s) hnone hnopp
  have hres := congr_arg f4ComplexBaseChangeIso hlie
  have hml : f4ComplexBaseChangeIso
      ⁅f4ComplexChevalleySystem s
          (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex α) : f4ComplexCartan.root),
        f4ComplexChevalleySystem s
          (f4ComplexRootSystemEquiv.indexEquiv (f4RootIndex β) : f4ComplexCartan.root)⁆ =
      ⁅f4ComplexRootVector s α, f4ComplexRootVector s β⁆ :=
    f4ComplexBaseChangeIso.map_lie _ _
  exact hml.symm.trans (hres.trans (map_zero f4ComplexBaseChangeIso))

/-- Symbolic structure-constant realization over `ℂ` on non-extraspecial positive root pairs
$0 \prec r_i \prec r_j$: when `f4AddRoot` returns `some γ`, the bracket coefficient in
`F4.lieAlgebraBaseChange valid_F4 ℂ` equals `f4Table3Formula s i j`. -/
theorem f4ComplexRootVector_lie_table3 (s : ExtraspecialSigns) {i j : Fin 24} {γ : Fin 48}
    (hij : i < j) (hnot : (i, j) ∉ f4ExtraspecialLexPairs)
    (hγ : f4AddRoot (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) = some γ) :
    ⁅f4ComplexRootVector s (f4LexEquiv (Fin.castAdd 24 i)),
      f4ComplexRootVector s (f4LexEquiv (Fin.castAdd 24 j))⁆ =
      (f4Table3Formula s i j : ℂ) • f4ComplexRootVector s γ := by
  rw [f4ComplexRootVector_lie_of_add_some s hγ, f4Table3Formula_eq s i j hij hnot]

/-- Symbolic structure-constant realization over `ℂ` on mixed-sign root pairs $(r_i, -r_j)$ with
$0 \prec r_i \prec r_j$: when `f4AddRoot` returns `some γ`, the bracket coefficient in
`F4.lieAlgebraBaseChange valid_F4 ℂ` equals `f4Table4Formula s i j`. -/
theorem f4ComplexRootVector_lie_table4 (s : ExtraspecialSigns) {i j : Fin 24} {γ : Fin 48}
    (hij : i < j)
    (hγ : f4AddRoot (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) = some γ) :
    ⁅f4ComplexRootVector s (f4LexEquiv (Fin.castAdd 24 i)),
      f4ComplexRootVector s (f4LexEquiv (Fin.addNat j 24))⁆ =
      (f4Table4Formula s i j : ℂ) • f4ComplexRootVector s γ := by
  rw [f4ComplexRootVector_lie_of_add_some s hγ, f4Table4Formula_eq s i j hij]

/-- All-positive extraspecial realization over `ℂ` on positive root pairs: when `f4AddRoot` returns
`some γ`, the bracket coefficient in `F4.lieAlgebraBaseChange valid_F4 ℂ` equals `f4Table5 i j`. -/
theorem f4ComplexRootVector_allOnes_table5 {i j : Fin 24} {γ : Fin 48}
    (hγ : f4AddRoot (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) = some γ) :
    ⁅f4ComplexRootVector ExtraspecialSigns.allOnes (f4LexEquiv (Fin.castAdd 24 i)),
      f4ComplexRootVector ExtraspecialSigns.allOnes (f4LexEquiv (Fin.castAdd 24 j))⁆ =
      (f4Table5 i j : ℂ) • f4ComplexRootVector ExtraspecialSigns.allOnes γ := by
  rw [f4ComplexRootVector_lie_of_add_some ExtraspecialSigns.allOnes hγ, f4StructureConstant_allOnes,
    f4PosStructureConstant_pos_pos i j]

/-- All-positive extraspecial realization over `ℂ` on mixed-sign root pairs $(r_i, -r_j)$ with
$0 \prec r_i \prec r_j$: when `f4AddRoot` returns `some γ`, the bracket coefficient in
`F4.lieAlgebraBaseChange valid_F4 ℂ` equals `f4Table6 i j`. -/
theorem f4ComplexRootVector_allOnes_table6 {i j : Fin 24} {γ : Fin 48} (hij : i < j)
    (hγ : f4AddRoot (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) = some γ) :
    ⁅f4ComplexRootVector ExtraspecialSigns.allOnes (f4LexEquiv (Fin.castAdd 24 i)),
      f4ComplexRootVector ExtraspecialSigns.allOnes (f4LexEquiv (Fin.addNat j 24))⁆ =
      (f4Table6 i j : ℂ) • f4ComplexRootVector ExtraspecialSigns.allOnes γ := by
  rw [f4ComplexRootVector_lie_of_add_some ExtraspecialSigns.allOnes hγ, f4StructureConstant_allOnes,
    f4PosStructureConstant_pos_neg i j hij]

end Papers.arxiv_2312_03439
