module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Riad Youmbai and Gang Chen,
"On the number of primitive and quasi-primitive irreducible characters in finite groups",
arXiv:2305.18574 (v2), https://arxiv.org/abs/2305.18574v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.RepresentationTheory.Induction.QuasiPrimitive
public import TauCeti.RepresentationTheory.Symmetric.Standard

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Standard
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Symmetric-Group Counterexample, $S_5$ Primitive Witness, and $D_3$ Metabelian Witness

This module formalizes three concrete witness families complementing the main divisibility and
quasi-primitivity results for finite groups over `ℂ`:

1. **Section 3 $S_4$ counterexample (`Equiv.Perm (Fin 4)`)**: the `3`-dimensional standard
   character `Papers.arxiv_2305_18574.symFourStandardChar` of $S_4$ restricts irreducibly to
   $S_4' = A_4$ and satisfies $\mathbf{V}(\chi) S_4' = S_4$, yet fails to be quasi-primitive
   (and hence fails to be primitive) because its restriction to the Klein four normal subgroup
   $V_4 \trianglelefteq S_4$ splits into three distinct linear characters.
2. **Non-solvable nonlinear primitive witness (`Equiv.Perm (Fin 5)`)**: the `4`-dimensional
   standard character `Papers.arxiv_2305_18574.symFiveStandardChar` of $S_5$ restricts
   irreducibly to $S_5' = A_5$ (a non-abelian simple subgroup of index `2`), is genuinely primitive
   and quasi-primitive, and exhibits a nonlinear character in the intended non-solvable,
   non-metabelian domain.
3. **Non-abelian non-nilpotent metabelian witness (`DihedralGroup 3`)**: the dihedral group $D_3$ of
   order `6` is metabelian and non-abelian with derived subgroup of index `2`, and is not nilpotent
   because it is nontrivial with trivial center.

## Main declarations

* `Papers.arxiv_2305_18574.symFourStandardChar`,
  `Papers.arxiv_2305_18574.symFourStandardChar_def`,
  `Papers.arxiv_2305_18574.commutator_perm_fin_four`,
  `Papers.arxiv_2305_18574.index_commutator_perm_fin_four`,
  `Papers.arxiv_2305_18574.symFourStandardChar_apply_one`,
  `Papers.arxiv_2305_18574.symFourStandardChar_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.symFourStandardChar_res_commutator_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.symFourStandardChar_notMem_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.symFourStandardChar_notMem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.vanishingOffSubgroup_symFourStandardChar_sup_commutator`,
  `Papers.arxiv_2305_18574.coe_vanishingOffSubgroup_mul_commutator_symFourStandardChar`.
* `Papers.arxiv_2305_18574.symFiveStandardChar`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_def`,
  `Papers.arxiv_2305_18574.commutator_perm_fin_five`,
  `Papers.arxiv_2305_18574.index_commutator_perm_fin_five`,
  `Papers.arxiv_2305_18574.not_isMulCommutative_commutator_perm_fin_five`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_apply_one`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_res_commutator_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_mem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.symFiveStandardChar_mem_quasiPrimitiveCharacters`.
* `Papers.arxiv_2305_18574.not_isNilpotent_dihedralGroup_three`,
  `Papers.arxiv_2305_18574.index_commutator_dihedralGroup_three`.

## Source correspondence

* Riad Youmbai and Gang Chen, *On the number of primitive and quasi-primitive irreducible
  characters in finite groups*, `arXiv:2305.18574v2`:
  - Section 3 (Final Remarks, lines 196–199, converse of Theorem `\ref{1149b}` and
    $\mathrm{Irr}_{\mathrm{pri}}(G) \subseteq \mathrm{Irr}_{\mathrm{qua}}(G) \subseteq
    \mathrm{Irr}_{G'}(G)$): `Papers.arxiv_2305_18574.symFourStandardChar`,
    `Papers.arxiv_2305_18574.commutator_perm_fin_four`,
    `Papers.arxiv_2305_18574.index_commutator_perm_fin_four`,
    `Papers.arxiv_2305_18574.symFourStandardChar_apply_one`,
    `Papers.arxiv_2305_18574.symFourStandardChar_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.symFourStandardChar_res_commutator_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.symFourStandardChar_notMem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.symFourStandardChar_notMem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.vanishingOffSubgroup_symFourStandardChar_sup_commutator`,
    `Papers.arxiv_2305_18574.coe_vanishingOffSubgroup_mul_commutator_symFourStandardChar`.
  - Section 2 (Theorem `\ref{1149b}`, Corollary `\ref{1148a}`, and non-solvable / metabelian
    intended-domain witnesses): `Papers.arxiv_2305_18574.symFiveStandardChar`,
    `Papers.arxiv_2305_18574.commutator_perm_fin_five`,
    `Papers.arxiv_2305_18574.index_commutator_perm_fin_five`,
    `Papers.arxiv_2305_18574.not_isMulCommutative_commutator_perm_fin_five`,
    `Papers.arxiv_2305_18574.symFiveStandardChar_apply_one`,
    `Papers.arxiv_2305_18574.symFiveStandardChar_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.symFiveStandardChar_res_commutator_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.symFiveStandardChar_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.symFiveStandardChar_mem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.not_isNilpotent_dihedralGroup_three`,
    `Papers.arxiv_2305_18574.index_commutator_dihedralGroup_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18574

open CategoryTheory TauCeti PaperLib.RepresentationTheory
open scoped commutatorElement

/-! ### 1. Section 3 Counterexample on `Equiv.Perm (Fin 4)` -/

section SymFourCounterexample

open scoped Pointwise

/-- The `3`-dimensional complex standard character of $S_4 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$,
obtained from `TauCeti.standardRepresentation ℂ (Fin 4)`. -/
@[expose] noncomputable def symFourStandardChar : Equiv.Perm (Fin 4) → ℂ :=
  (FDRep.of (standardRepresentation ℂ (Fin 4))).character

/-- Definitional unfolding of `Papers.arxiv_2305_18574.symFourStandardChar`. -/
theorem symFourStandardChar_def :
    symFourStandardChar = (FDRep.of (standardRepresentation ℂ (Fin 4))).character := rfl

private theorem finrank_standardRepresentation_fin_four :
    Module.finrank ℂ (FDRep.of (standardRepresentation ℂ (Fin 4))) = 3 := by
  change Module.finrank ℂ
    (augmentationSubrepresentation ℂ (Equiv.Perm (Fin 4)) (Fin 4)).toSubmodule = 3
  simp

private theorem simple_standardRepresentation_fin_four :
    Simple (FDRep.of (standardRepresentation ℂ (Fin 4))) := by
  rw [FDRep.simple_iff_isIrreducible, FDRep.of_ρ']
  exact isIrreducible_standardRepresentation (by decide) (Or.inr (by norm_num))

private theorem commutator_swap_swap_fin_four {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ⁅Equiv.swap a b, Equiv.swap a c⁆ = Equiv.swap a b * Equiv.swap b c := by
  revert a b c hab hac hbc
  decide

/-- The derived subgroup of $S_4$ equals the alternating group $A_4$. -/
theorem commutator_perm_fin_four :
    commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  refine le_antisymm alternatingGroup.commutator_perm_le ?_
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating (α := Fin 4), Subgroup.closure_le]
  intro σ hσ
  obtain ⟨a, ha⟩ := hσ.isCycle.nonempty_support
  have hnodup := hσ.nodup_iff_mem_support.mpr ha
  have heq := hσ.eq_swap_mul_swap_iff_mem_support.mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hnodup
  rw [heq, ← commutator_swap_swap_fin_four hnodup.1.1 hnodup.1.2 hnodup.2.1]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The derived subgroup of $S_4$ has index `2`. -/
theorem index_commutator_perm_fin_four :
    (commutator (Equiv.Perm (Fin 4))).index = 2 := by
  rw [commutator_perm_fin_four]
  exact alternatingGroup.index_eq_two

/-- `Papers.arxiv_2305_18574.symFourStandardChar` has degree `3`. -/
@[simp, grind =]
theorem symFourStandardChar_apply_one : symFourStandardChar 1 = 3 := by
  rw [symFourStandardChar_def, FDRep.char_one, finrank_standardRepresentation_fin_four]
  norm_num

/-- `Papers.arxiv_2305_18574.symFourStandardChar` is a complex irreducible character of $S_4$. -/
theorem symFourStandardChar_mem_irreducibleCharacters :
    symFourStandardChar ∈ irreducibleCharacters ℂ (Equiv.Perm (Fin 4)) := by
  have : Simple (FDRep.of (standardRepresentation ℂ (Fin 4))) :=
    simple_standardRepresentation_fin_four
  rw [symFourStandardChar_def]
  exact FDRep.character_mem_irreducibleCharacters _

/-- The restriction of `Papers.arxiv_2305_18574.symFourStandardChar` to $S_4'$ is an
irreducible character of $S_4'$. -/
theorem symFourStandardChar_res_commutator_mem_irreducibleCharacters :
    (symFourStandardChar ∘ (commutator (Equiv.Perm (Fin 4))).subtype) ∈
      irreducibleCharacters ℂ (commutator (Equiv.Perm (Fin 4))) := by
  have hSimpleA4 : Simple (alternatingGroupFourStandard ℂ) :=
    simple_alternatingGroupFourStandard ℂ
  let e : commutator (Equiv.Perm (Fin 4)) ≃* alternatingGroup (Fin 4) :=
    MulEquiv.subgroupCongr commutator_perm_fin_four
  let W : FDRep ℂ (commutator (Equiv.Perm (Fin 4))) :=
    (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj (alternatingGroupFourStandard ℂ)
  have hSimpleW : Simple W := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible ((alternatingGroupFourStandard ℂ).ρ.comp e.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff e.toMonoidHom e.surjective]
    exact FDRep.isIrreducible_of_simple (alternatingGroupFourStandard ℂ)
  have hchar : W.character = symFourStandardChar ∘ (commutator (Equiv.Perm (Fin 4))).subtype := by
    ext g
    rw [Function.comp_apply, symFourStandardChar_def]
    change (alternatingGroupFourStandard ℂ).character (e g) =
      (FDRep.of (standardRepresentation ℂ (Fin 4))).character g.1
    rw [alternatingGroupFourStandard_def]
    exact FDRep.character_actionRes _ _ _
  exact hchar ▸ FDRep.character_mem_irreducibleCharacters W

/-- `Papers.arxiv_2305_18574.symFourStandardChar` is not quasi-primitive: its restriction to the
Klein four normal subgroup $V_4 \trianglelefteq S_4$ is not a multiple of a single irreducible
character of $V_4$. -/
theorem symFourStandardChar_notMem_quasiPrimitiveCharacters :
    symFourStandardChar ∉ quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 4)) := by
  intro hqua
  let A4 := alternatingGroup (Fin 4)
  let K : Subgroup A4 := alternatingGroup.kleinFour (Fin 4)
  let V4 : Subgroup (Equiv.Perm (Fin 4)) := K.map A4.subtype
  have hcard4 : Nat.card (Fin 4) = 4 := by simp
  have hKchar : K.Characteristic := alternatingGroup.characteristic_kleinFour hcard4
  have hV4norm : V4.Normal := ConjAct.normal_of_characteristic_of_normal
  obtain ⟨e, φ, _, hφ, hres⟩ := (mem_quasiPrimitiveCharacters_iff.mp hqua).2 V4 hV4norm
  let _ : Fintype V4 := Fintype.ofFinite V4
  let _ : Invertible (Nat.card V4 : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := V4)).ne')
  have hsq_K : ∀ x : K, x * x = 1 := fun x ↦ by
    rw [← sq, ← (alternatingGroup.kleinFour_isKleinFour hcard4).exponent_two]
    exact Monoid.pow_exponent_eq_one x
  have hKcomm : IsMulCommutative K := ⟨⟨fun a b ↦ by
    calc a * b = (a * b) * ((b * a) * (b * a)) := by rw [hsq_K (b * a), mul_one]
      _ = (a * (b * b) * a) * (b * a) := by group
      _ = (a * a) * (b * a) := by rw [hsq_K b, mul_one]
      _ = b * a := by rw [hsq_K a, one_mul]⟩⟩
  let eqvK : K ≃* V4 := K.equivMapOfInjective A4.subtype A4.subtype_injective
  have hV4comm : IsMulCommutative V4 :=
    ⟨⟨fun a b ↦ eqvK.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hφ
  have hdeg1 : characterDegree ℂ i = 1 := characterDegree_eq_one_of_isMulCommutative i
  have hi_mem : i ∈ linearDegreeRows ℂ V4 := mem_linearDegreeRows_iff.mpr hdeg1
  have hφ_one : irreducibleCharacter ℂ i 1 = 1 := by
    rw [irreducibleCharacter_one, hdeg1, Nat.cast_one]
  have hev1 := congrFun hres 1
  rw [Function.comp_apply, map_one, symFourStandardChar_apply_one, Pi.smul_apply,
    nsmul_eq_mul, hφ_one, mul_one] at hev1
  have he3 : e = 3 := Nat.cast_injective hev1.symm
  let g : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
  have hg_mem_A4 : g ∈ A4 :=
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
      ⟨2, 3, by decide, rfl⟩
  have hg_mem_K : (⟨g, hg_mem_A4⟩ : A4) ∈ K := by
    rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four hcard4]
    refine Or.inr ?_
    change g.cycleType = {2, 2}
    exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hg_mem_V4 : g ∈ V4 := ⟨⟨g, hg_mem_A4⟩, hg_mem_K, rfl⟩
  let gV : V4 := ⟨g, hg_mem_V4⟩
  have hgV_sq : gV * gV = 1 := Subtype.ext (by change g * g = 1; decide)
  have hφ_sq : irreducibleCharacter ℂ i gV ^ 2 = 1 := by
    rw [sq, ← irreducibleCharacter_mul_of_mem_linearDegreeRows hi_mem, hgV_sq, hφ_one]
  have hev_g := congrFun hres gV
  rw [Function.comp_apply, Subgroup.coe_subtype, Pi.smul_apply, nsmul_eq_mul, he3] at hev_g
  have hsq_lhs : (symFourStandardChar g) ^ 2 = 9 := by
    calc (symFourStandardChar g) ^ 2 = (((3 : ℕ) : ℂ) * irreducibleCharacter ℂ i gV) ^ 2 := by
          rw [hev_g]
      _ = 9 * (irreducibleCharacter ℂ i gV ^ 2) := by norm_num; ring
      _ = 9 := by rw [hφ_sq, mul_one]
  have hval_g : symFourStandardChar g = -1 := by
    rw [symFourStandardChar_def, FDRep.character_of, char_standardRepresentation, char_ofMulAction]
    have hcard0 : Nat.card {x : Fin 4 // g • x = x} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      change g x = x at hx
      fin_cases x <;> revert hx <;> decide
    rw [hcard0, Nat.cast_zero, zero_sub]
  rw [hval_g] at hsq_lhs
  norm_num at hsq_lhs

/-- `Papers.arxiv_2305_18574.symFourStandardChar` is not primitive. -/
theorem symFourStandardChar_notMem_primitiveCharacters :
    symFourStandardChar ∉ primitiveCharacters ℂ (Equiv.Perm (Fin 4)) :=
  fun h ↦ symFourStandardChar_notMem_quasiPrimitiveCharacters
    (primitiveCharacters_subset_quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 4)) h)

/-- The vanishing-off subgroup $\mathbf{V}(\chi)$ of
`Papers.arxiv_2305_18574.symFourStandardChar` satisfies $\mathbf{V}(\chi) \vee S_4' = S_4$. -/
theorem vanishingOffSubgroup_symFourStandardChar_sup_commutator :
    vanishingOffSubgroup symFourStandardChar ⊔ commutator (Equiv.Perm (Fin 4)) = ⊤ := by
  let S := vanishingOffSubgroup symFourStandardChar ⊔ commutator (Equiv.Perm (Fin 4))
  have hle : commutator (Equiv.Perm (Fin 4)) ≤ S := le_sup_right
  have hidx_dvd : S.index ∣ (commutator (Equiv.Perm (Fin 4))).index :=
    Subgroup.index_dvd_of_le hle
  rw [index_commutator_perm_fin_four] at hidx_dvd
  let s : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1
  have hs_val : symFourStandardChar s = 1 := by
    rw [symFourStandardChar_def, FDRep.character_of, char_standardRepresentation, char_ofMulAction]
    have hcard2 : Nat.card {x : Fin 4 // s • x = x} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hcard2]
    norm_num
  have hs_mem_V : s ∈ vanishingOffSubgroup symFourStandardChar :=
    mem_vanishingOffSubgroup_of_ne_zero (by rw [hs_val]; exact one_ne_zero)
  have hs_mem_S : s ∈ S :=
    (le_sup_left : vanishingOffSubgroup symFourStandardChar ≤ S) hs_mem_V
  have hs_notMem_C : s ∉ commutator (Equiv.Perm (Fin 4)) := by
    rw [commutator_perm_fin_four, Equiv.Perm.mem_alternatingGroup]
    have hsign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
    rw [hsign]
    decide
  have hne : commutator (Equiv.Perm (Fin 4)) ≠ S := fun heq ↦ hs_notMem_C (heq ▸ hs_mem_S)
  have hidx_ne : S.index ≠ 2 := by
    intro h2
    have hmul := Subgroup.relIndex_mul_index hle
    rw [index_commutator_perm_fin_four, h2] at hmul
    have hrel1 : (commutator (Equiv.Perm (Fin 4))).relIndex S = 1 := by omega
    rw [Subgroup.relIndex_eq_one] at hrel1
    exact hne (le_antisymm hle hrel1)
  rcases (Nat.dvd_prime Nat.prime_two).mp hidx_dvd with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exact absurd h2 hidx_ne

/-- Pointwise-product form $\mathbf{V}(\chi) S_4' = S_4$ for
`Papers.arxiv_2305_18574.symFourStandardChar`. -/
theorem coe_vanishingOffSubgroup_mul_commutator_symFourStandardChar :
    (vanishingOffSubgroup symFourStandardChar : Set (Equiv.Perm (Fin 4))) *
      (commutator (Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) = Set.univ := by
  rw [← Subgroup.mul_normal, Subgroup.coe_eq_univ]
  exact vanishingOffSubgroup_symFourStandardChar_sup_commutator

end SymFourCounterexample

/-! ### 2. Non-Solvable Nonlinear Intended-Domain Witness on `Equiv.Perm (Fin 5)` -/

section SymFiveWitness

/-- The `4`-dimensional complex standard character of $S_5 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,5)$,
obtained from `TauCeti.standardRepresentation ℂ (Fin 5)`. -/
@[expose] noncomputable def symFiveStandardChar : Equiv.Perm (Fin 5) → ℂ :=
  (FDRep.of (standardRepresentation ℂ (Fin 5))).character

/-- Definitional unfolding of `Papers.arxiv_2305_18574.symFiveStandardChar`. -/
theorem symFiveStandardChar_def :
    symFiveStandardChar = (FDRep.of (standardRepresentation ℂ (Fin 5))).character := rfl

private theorem finrank_standardRepresentation_fin_five :
    Module.finrank ℂ (FDRep.of (standardRepresentation ℂ (Fin 5))) = 4 := by
  change Module.finrank ℂ
    (augmentationSubrepresentation ℂ (Equiv.Perm (Fin 5)) (Fin 5)).toSubmodule = 4
  simp

/-- The derived subgroup of $S_5$ equals the alternating group $A_5$. -/
theorem commutator_perm_fin_five :
    commutator (Equiv.Perm (Fin 5)) = alternatingGroup (Fin 5) :=
  alternatingGroup.commutator_perm_eq (by simp)

/-- The derived subgroup of $S_5$ has index `2`. -/
theorem index_commutator_perm_fin_five :
    (commutator (Equiv.Perm (Fin 5))).index = 2 := by
  rw [commutator_perm_fin_five]
  exact alternatingGroup.index_eq_two

/-- The derived subgroup $S_5' = A_5$ is non-abelian. -/
theorem not_isMulCommutative_commutator_perm_fin_five :
    ¬ IsMulCommutative (commutator (Equiv.Perm (Fin 5))) := by
  intro hcomm
  let a : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2
  let b : Equiv.Perm (Fin 5) := Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3
  have ha : a ∈ commutator (Equiv.Perm (Fin 5)) := by
    rw [commutator_perm_fin_five]
    exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
      ⟨1, 2, by decide, rfl⟩
  have hb : b ∈ commutator (Equiv.Perm (Fin 5)) := by
    rw [commutator_perm_fin_five]
    exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩
      ⟨2, 3, by decide, rfl⟩
  have hab : a * b = b * a :=
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : commutator (Equiv.Perm (Fin 5))) ⟨b, hb⟩)
  have hne : a * b ≠ b * a := by decide
  exact hne hab

/-- `Papers.arxiv_2305_18574.symFiveStandardChar` has degree `4`. -/
@[simp, grind =]
theorem symFiveStandardChar_apply_one : symFiveStandardChar 1 = 4 := by
  rw [symFiveStandardChar_def, FDRep.char_one, finrank_standardRepresentation_fin_five]
  norm_num

private theorem character_res_standard_fin_five_eq_altFiveAugmentation :
    ((alternatingGroup (Fin 5)).resFDRep
      (FDRep.of (standardRepresentation ℂ (Fin 5)))).character =
      (FDRep.altFiveAugmentationRep ℂ).character := by
  ext g
  rw [FDRep.character_actionRes, FDRep.character_of, FDRep.altFiveAugmentationRep_def,
    FDRep.character_ofShrink, char_standardRepresentation,
    TauCeti.character_augmentationSubrepresentation, char_ofMulAction, char_ofMulAction]
  rfl

private theorem simple_res_standard_fin_five :
    Simple ((alternatingGroup (Fin 5)).resFDRep
      (FDRep.of (standardRepresentation ℂ (Fin 5)))) := by
  have : Simple (FDRep.altFiveAugmentationRep ℂ) :=
    FDRep.simple_altFiveAugmentationRep (by norm_num)
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq
    ((alternatingGroup (Fin 5)).resFDRep (FDRep.of (standardRepresentation ℂ (Fin 5))))
    (FDRep.altFiveAugmentationRep ℂ)
    character_res_standard_fin_five_eq_altFiveAugmentation
  exact Simple.of_iso e

/-- The restriction of `Papers.arxiv_2305_18574.symFiveStandardChar` to $S_5'$ is an
irreducible character of $S_5'$. -/
theorem symFiveStandardChar_res_commutator_mem_irreducibleCharacters :
    (symFiveStandardChar ∘ (commutator (Equiv.Perm (Fin 5))).subtype) ∈
      irreducibleCharacters ℂ (commutator (Equiv.Perm (Fin 5))) := by
  have : Simple ((alternatingGroup (Fin 5)).resFDRep
      (FDRep.of (standardRepresentation ℂ (Fin 5)))) :=
    simple_res_standard_fin_five
  let e : commutator (Equiv.Perm (Fin 5)) ≃* alternatingGroup (Fin 5) :=
    MulEquiv.subgroupCongr commutator_perm_fin_five
  let W : FDRep ℂ (commutator (Equiv.Perm (Fin 5))) :=
    (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj
      ((alternatingGroup (Fin 5)).resFDRep (FDRep.of (standardRepresentation ℂ (Fin 5))))
  have hSimpleW : Simple W := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible
      (((alternatingGroup (Fin 5)).resFDRep (FDRep.of (standardRepresentation ℂ (Fin 5)))).ρ.comp
        e.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff e.toMonoidHom e.surjective]
    exact FDRep.isIrreducible_of_simple _
  have hchar : W.character = symFiveStandardChar ∘ (commutator (Equiv.Perm (Fin 5))).subtype := by
    ext g
    rw [Function.comp_apply, symFiveStandardChar_def]
    exact FDRep.character_actionRes _ _ _
  exact hchar ▸ FDRep.character_mem_irreducibleCharacters W

/-- `Papers.arxiv_2305_18574.symFiveStandardChar` is a complex irreducible character of $S_5$. -/
theorem symFiveStandardChar_mem_irreducibleCharacters :
    symFiveStandardChar ∈ irreducibleCharacters ℂ (Equiv.Perm (Fin 5)) := by
  have : Simple (FDRep.of (standardRepresentation ℂ (Fin 5))) := by
    rw [FDRep.simple_iff_isIrreducible, FDRep.of_ρ']
    exact isIrreducible_standardRepresentation (by decide) (Or.inr (by norm_num))
  rw [symFiveStandardChar_def]
  exact FDRep.character_mem_irreducibleCharacters _

/-- `Papers.arxiv_2305_18574.symFiveStandardChar` is a primitive complex character of $S_5$. -/
theorem symFiveStandardChar_mem_primitiveCharacters :
    symFiveStandardChar ∈ primitiveCharacters ℂ (Equiv.Perm (Fin 5)) := by
  let W := FDRep.of (standardRepresentation ℂ (Fin 5))
  have hSimpleW : Simple W := by
    rw [FDRep.simple_iff_isIrreducible, FDRep.of_ρ']
    exact isIrreducible_standardRepresentation (by decide) (Or.inr (by norm_num))
  have hNotImp : ¬ W.IsImprimitive := by
    rintro ⟨H, hHtop, hH, B, ⟨e⟩⟩
    have hdim : Module.finrank ℂ W = H.index * Module.finrank ℂ B := by
      rw [(FDRep.isoToLinearEquiv e).finrank_eq]
      exact @finrank_indFDRep ℂ (Equiv.Perm (Fin 5)) _ _ H hH B
    have hW4 : Module.finrank ℂ W = 4 := finrank_standardRepresentation_fin_five
    rw [hW4] at hdim
    have hBpos : 0 < Module.finrank ℂ B := by
      by_contra hB0
      have hBeq : Module.finrank ℂ B = 0 := Nat.eq_zero_of_not_pos hB0
      rw [hBeq, mul_zero] at hdim
      omega
    have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero hH.index_ne_zero
    have hidx_le : H.index ≤ 4 := by
      rw [hdim]
      exact Nat.le_mul_of_pos_right H.index hBpos
    let A5 := alternatingGroup (Fin 5)
    let K : Subgroup A5 := H.subgroupOf A5
    have hK_idx_le : K.index ≤ 4 := by
      have hdvd : H.relIndex A5 ∣ H.index := by
        rw [← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal]
        exact Subgroup.relIndex_dvd_index_of_le le_sup_left
      exact (Nat.le_of_dvd hidx_pos hdvd).trans hidx_le
    have hK_fac_lt : K.index.factorial < Nat.card A5 := by
      have hcardA5 : Nat.card A5 = 60 := by
        rw [nat_card_alternatingGroup]
        have : Nat.card (Fin 5) = 5 := by simp
        rw [this]
        decide
      have hfac24 : K.index.factorial ≤ 24 := by
        calc K.index.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hK_idx_le
          _ = 24 := by decide
      omega
    have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    have hK_top : K = ⊤ := by
      by_contra hK_ne
      have hK_card_lt : Nat.card K < Nat.card (⊤ : Subgroup A5) :=
        Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hK_ne)
      have hcore_bot : K.normalCore = ⊥ :=
        (Subgroup.normalCore_normal K).eq_bot_or_eq_top.resolve_right fun htop ↦
          (lt_of_le_of_lt (Subgroup.card_le_of_le K.normalCore_le) hK_card_lt).ne
            (congrArg (fun S : Subgroup A5 ↦ Nat.card S) htop)
      have hcard_le : Nat.card A5 ≤ K.index.factorial := by
        have hbot_idx : (⊥ : Subgroup A5).index = Nat.card A5 := by
          have hmul := (⊥ : Subgroup A5).card_mul_index
          rw [Subgroup.card_bot, one_mul] at hmul
          exact hmul
        rw [← hbot_idx, ← hcore_bot]
        exact K.index_normalCore_le_factorial_index
      exact Nat.lt_irrefl _ (hK_fac_lt.trans_le hcard_le)
    have hA5_le_H : A5 ≤ H := fun x hx ↦
      Subgroup.mem_subgroupOf.mp (hK_top ▸ Subgroup.mem_top (⟨x, hx⟩ : A5))
    have hH_dvd : H.index ∣ 2 := by
      have hA5_idx : A5.index = 2 := alternatingGroup.index_eq_two
      exact hA5_idx ▸ Subgroup.index_dvd_of_le hA5_le_H
    have hH_ne1 : H.index ≠ 1 := fun h1 ↦ hHtop (Subgroup.index_eq_one.mp h1)
    have hH_eq2 : H.index = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hH_dvd with h1 | h2
      · exact absurd h1 hH_ne1
      · exact h2
    have hH_eq_A5 : H = A5 := by
      refine le_antisymm ?_ hA5_le_H
      have hrel := Subgroup.relIndex_mul_index hA5_le_H
      rw [alternatingGroup.index_eq_two, hH_eq2] at hrel
      have hA5_rel : A5.relIndex H = 1 := by omega
      rwa [Subgroup.relIndex_eq_one] at hA5_rel
    have hB2 : Module.finrank ℂ B = 2 := by
      rw [hH_eq2] at hdim
      omega
    let BA5 : FDRep ℂ A5 :=
      (Action.res (FGModuleCat ℂ) (MulEquiv.subgroupCongr hH_eq_A5.symm).toMonoidHom).obj B
    have hBA5_dim : Module.finrank ℂ BA5 = 2 := hB2
    have heInd : Nonempty (indFDRep BA5 ≅ W) := by
      have hchar_eq : (indFDRep BA5).character = (indFDRep B).character := funext fun g ↦ by
        rw [← Subgroup.indClassFun_ofFDRep_character A5 BA5,
          ← Subgroup.indClassFun_ofFDRep_character H B]
        subst hH_eq_A5
        rfl
      obtain ⟨eIso⟩ := FDRep.nonempty_iso_of_character_eq (indFDRep BA5) (indFDRep B) hchar_eq
      exact ⟨eIso ≪≫ e.symm⟩
    obtain ⟨eInd⟩ := heInd
    have hSimpleRes := simple_res_standard_fin_five
    let f : BA5 ⟶ A5.resFDRep W := FDRep.indResFDRepHomEquiv BA5 W eInd.hom
    have hf : f ≠ 0 := by
      intro h0
      have he0 : eInd.hom = 0 :=
        (FDRep.indResFDRepHomEquiv BA5 W).injective (h0.trans (map_zero _).symm)
      have : Nontrivial W := (FDRep.isIrreducible_of_simple W).nontrivial
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have hw0 : w = 0 := by
        calc w = (𝟙 W : W ⟶ W).hom.hom.hom w := rfl
          _ = (eInd.inv ≫ eInd.hom).hom.hom.hom w := by rw [eInd.inv_hom_id]
          _ = (eInd.inv ≫ 0).hom.hom.hom w := by rw [he0]
          _ = 0 := by rw [Limits.comp_zero]; rfl
      exact hw hw0
    let φ : Representation.IntertwiningMap BA5.ρ (A5.resFDRep W).ρ :=
      ⟨f.hom.hom.hom, fun a ↦ LinearMap.ext fun b ↦ by
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (FDRep.hom_hom_hom_comm f a) b⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦
      hf (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun b ↦ DFunLike.congr_fun h0 b)))
    have hResIrr : Representation.IsIrreducible (A5.resFDRep W).ρ :=
      FDRep.isIrreducible_of_simple (A5.resFDRep W)
    have hsurj : Function.Surjective φ := (hResIrr.surjective_or_eq_zero φ).resolve_right hφ_ne
    have hle : Module.finrank ℂ (A5.resFDRep W) ≤ Module.finrank ℂ BA5 :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    have hres_dim : Module.finrank ℂ (A5.resFDRep W) = 4 := hW4
    omega
  rw [mem_primitiveCharacters_iff, symFiveStandardChar_def]
  exact (PaperLib.FDRep.isPrimitiveCharacter_character_iff W).mpr ⟨hSimpleW, hNotImp⟩

/-- `Papers.arxiv_2305_18574.symFiveStandardChar` is a quasi-primitive complex character of
$S_5$. -/
theorem symFiveStandardChar_mem_quasiPrimitiveCharacters :
    symFiveStandardChar ∈ quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 5)) :=
  primitiveCharacters_subset_quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 5))
    symFiveStandardChar_mem_primitiveCharacters

end SymFiveWitness

/-! ### 3. Non-Abelian Non-Nilpotent Metabelian Witness on `DihedralGroup 3` -/

section DihedralThreeWitness

/-- The dihedral group `DihedralGroup 3` of order `6` is not nilpotent, since it is nontrivial
with trivial center. -/
theorem not_isNilpotent_dihedralGroup_three : ¬ Group.IsNilpotent (DihedralGroup 3) := by
  intro hnil
  have hbot : Subgroup.center (DihedralGroup 3) = ⊥ :=
    DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)
  have hne : Subgroup.center (DihedralGroup 3) ≠ ⊥ := Group.IsNilpotent.center_ne_bot _
  exact hne hbot

/-- The derived subgroup of `DihedralGroup 3` has index `2`. -/
theorem index_commutator_dihedralGroup_three :
    (commutator (DihedralGroup 3)).index = 2 := by
  have hcomm_le : commutator (DihedralGroup 3) ≤ dihedralRotations 3 :=
    (Group.Abelianization.commutator_le_ker (dihedralReflectionParity 3)).trans fun x hx ↦ by
      cases x with
      | r i => exact r_mem_dihedralRotations i
      | sr i =>
        rw [MonoidHom.mem_ker, dihedralReflectionParity_sr] at hx
        exact absurd hx (by decide)
  have hr1_mem : DihedralGroup.r (1 : ZMod 3) ∈ commutator (DihedralGroup 3) := by
    have hcomm_eq : ⁅DihedralGroup.sr (0 : ZMod 3), DihedralGroup.r (1 : ZMod 3)⁆ =
        DihedralGroup.r (1 : ZMod 3) := by
      decide
    rw [← hcomm_eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hle_comm : dihedralRotations 3 ≤ commutator (DihedralGroup 3) := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hx
    have hi : DihedralGroup.r i = (DihedralGroup.r (1 : ZMod 3)) ^ i.val := by
      rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
    rw [hi]
    exact Subgroup.pow_mem _ hr1_mem i.val
  have hcomm_eq : commutator (DihedralGroup 3) = dihedralRotations 3 :=
    le_antisymm hcomm_le hle_comm
  rw [hcomm_eq]
  exact index_dihedralRotations 3

end DihedralThreeWitness

end Papers.arxiv_2305_18574
