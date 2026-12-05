module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Order.Hom.Basic

import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Core Definitions for Left and Right Quotient Lattices

This module defines the fundamental objects from Sections 1–4 of Bell, Smertnig, and Tamm,
*Duality of Lattices Associated to Left and Right Quotients* (`arXiv:2306.02491`), built directly on
Mathlib's `Language`, `DFA`, `NFA`, `Language.leftQuotient`, and `CompleteLattice` APIs.

## Main definitions

* `rightQuotient`, `LeftQuotient`, `RightQuotient`: left and right quotients of a language `L`.
* `LeftUnionLattice`, `RightUnionLattice`, `LeftInterLattice`, `RightInterLattice`: the four
  complete lattices `Latt(L, ∪, L)`, `Latt(L, ∪, R)`, `Latt(L, ∩, L)`, and `Latt(L, ∩, R)` of
  unions and intersections of left and right quotients, ordered by inclusion.
* `nfaLeftLanguage`, `nfaRightLanguage`, `dfaLeftLanguage`, `dfaRightLanguage`,
  `nfaHasNoEmptyStates`, `nfaIsPartialDeterministic`, `nfaIsDeterministic`, `nfaDeterminize`,
  `dfaIsMinimal`, `NFAIso`: automata-theoretic notions from Section 2.
* `leftAtomicInter`, `rightAtomicInter`, `leftAtoms`, `rightAtoms`, `LeftAtom`, `RightAtom`,
  `IsInitialLeftAtom`, `IsFinalLeftAtom`, `IsNegativeLeftAtom`, `IsPositiveLeftAtom`, `atomaton`:
  atoms and the átomaton of a language from Section 3.
* `leftAtomOf`, `rightAtomOf`: the canonical atom-quotient correspondences from Notation 4
  (`notn:notn`).

## Implementation notes

The helper lemmas `language_le_iff`, `mem_biInf_language`, `mem_iInf_prop_language`,
`mem_biSup_language`, and `mem_iSup_prop_language` normalize `Language.instMembershipList`
consistently across downstream modules without exposing `Set`-level coercions.
-/

public section

namespace Papers.arxiv_2306_02491

universe u v

variable {α : Type u} {σ : Type v}

/-! ### Basic Language Helper Lemmas -/

/-- Order on languages is wordwise inclusion. -/
theorem language_le_iff {L M : Language α} : L ≤ M ↔ ∀ x : List α, x ∈ L → x ∈ M :=
  Iff.rfl

/-- Membership in the bottom language is always false. -/
@[simp]
theorem notMem_bot_language (x : List α) : x ∉ (⊥ : Language α) :=
  Set.notMem_empty x

/-- Disjointness of languages is absence of common words. -/
theorem language_disjoint_iff {L M : Language α} :
    Disjoint L M ↔ ∀ x : List α, x ∈ L → x ∉ M := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h x hxL hxM
    exact notMem_bot_language x (language_le_iff.mp h x ⟨hxL, hxM⟩)
  · intro h
    rw [language_le_iff]
    intro x hx
    exact absurd hx.2 (h x hx.1)

/-- Membership in the top language is always true. -/
@[simp]
theorem mem_top_language (x : List α) : x ∈ (⊤ : Language α) :=
  Set.mem_univ x

/-- Membership in an indexed infimum of languages. -/
theorem mem_iInf_language {ι : Sort*} {f : ι → Language α} {x : List α} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  change x ∈ Set.iInter f ↔ ∀ i, x ∈ f i
  exact Set.mem_iInter

/-- Membership in a bounded indexed infimum of languages. -/
theorem mem_biInf_language {ι : Type*} {s : Set ι} {f : ι → Language α} {x : List α} :
    x ∈ (⨅ i ∈ s, f i) ↔ ∀ i ∈ s, x ∈ f i := by
  simp only [mem_iInf_language]

/-- Membership in a predicate-guarded indexed infimum of languages. -/
theorem mem_iInf_prop_language {ι : Sort*} {p : ι → Prop} {f : ι → Language α} {x : List α} :
    x ∈ (⨅ (i) (_ : p i), f i) ↔ ∀ i, p i → x ∈ f i := by
  simp only [mem_iInf_language]

/-- Membership in a bounded indexed supremum of languages. -/
theorem mem_biSup_language {ι : Type*} {s : Set ι} {f : ι → Language α} {x : List α} :
    x ∈ (⨆ i ∈ s, f i) ↔ ∃ i ∈ s, x ∈ f i := by
  simp only [Language.mem_iSup, exists_prop]

/-- Membership in a predicate-guarded indexed supremum of languages. -/
theorem mem_iSup_prop_language {ι : Sort*} {p : ι → Prop} {f : ι → Language α} {x : List α} :
    x ∈ (⨆ (i) (_ : p i), f i) ↔ ∃ i, p i ∧ x ∈ f i := by
  simp only [Language.mem_iSup, exists_prop]

/-- Membership in the complement of a language. -/
@[simp]
theorem mem_compl_language {L : Language α} {x : List α} : x ∈ Lᶜ ↔ x ∉ L :=
  Iff.rfl

/-- Membership in the supremum of two languages. -/
@[simp]
theorem mem_sup_language {L M : Language α} {x : List α} : x ∈ L ⊔ M ↔ x ∈ L ∨ x ∈ M :=
  Iff.rfl

/-- Non-bottom languages are precisely those containing some word. -/
theorem language_ne_bot_iff {L : Language α} : L ≠ ⊥ ↔ ∃ w : List α, w ∈ L := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    apply h
    ext w
    simp [hne w]
  · rintro ⟨w, hw⟩ hbot
    rw [hbot] at hw
    exact notMem_bot_language w hw

/-- Reversal commutes with language complement. -/
@[simp]
theorem reverse_compl_language (L : Language α) : Lᶜ.reverse = L.reverseᶜ :=
  rfl

/-- Reversal preserves inclusion of languages. -/
theorem reverse_le_reverse_iff {L M : Language α} : L.reverse ≤ M.reverse ↔ L ≤ M := by
  constructor
  · intro h w hw
    have hw' : w.reverse ∈ L.reverse := by
      rw [Language.mem_reverse, List.reverse_reverse]
      exact hw
    have hm : w.reverse ∈ M.reverse := language_le_iff.mp h w.reverse hw'
    rwa [Language.mem_reverse, List.reverse_reverse] at hm
  · intro h w hw
    exact language_le_iff.mp h w.reverse hw

/-! ### Left and Right Quotients (Section 1) -/

/-- The right quotient `L v⁻¹ = {u ∈ Σ* | uv ∈ L}` of a language `L` by a word `v`. -/
def rightQuotient (L : Language α) (v : List α) : Language α :=
  { u | u ++ v ∈ L }

/-- Membership characterization for `rightQuotient`. -/
@[simp]
theorem mem_rightQuotient {L : Language α} {u v : List α} :
    u ∈ rightQuotient L v ↔ u ++ v ∈ L := by
  rfl

/-- The right quotient by the empty word is the language itself. -/
@[simp]
theorem rightQuotient_nil (L : Language α) : rightQuotient L [] = L := by
  ext u
  simp

/-- Right quotients compose contravariantly with concatenation. -/
theorem rightQuotient_append (L : Language α) (u v : List α) :
    rightQuotient L (u ++ v) = rightQuotient (rightQuotient L v) u := by
  ext w
  simp [List.append_assoc]

/-- Reversing a right quotient yields a left quotient of the reversed language. -/
theorem reverse_rightQuotient (L : Language α) (v : List α) :
    (rightQuotient L v).reverse = L.reverse.leftQuotient v.reverse := by
  ext w
  simp [Language.mem_reverse, Language.mem_leftQuotient]

/-- Reversing a left quotient yields a right quotient of the reversed language. -/
theorem reverse_leftQuotient (L : Language α) (w : List α) :
    (L.leftQuotient w).reverse = rightQuotient L.reverse w.reverse := by
  ext u
  simp [Language.mem_reverse, Language.mem_leftQuotient]

/-- A language is regular if and only if its set of right quotients is finite. -/
theorem isRegular_iff_finite_range_rightQuotient {L : Language α} :
    L.IsRegular ↔ (Set.range (rightQuotient L)).Finite := by
  rw [← Language.isRegular_reverse_iff, Language.isRegular_iff_finite_range_leftQuotient]
  have hrange :
      Set.range (rightQuotient L) = Language.reverse '' Set.range L.reverse.leftQuotient := by
    ext R
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨L.reverse.leftQuotient v.reverse, ⟨v.reverse, rfl⟩, ?_⟩
      rw [← reverse_rightQuotient, Language.reverse_reverse]
    · rintro ⟨K, ⟨v, rfl⟩, rfl⟩
      refine ⟨v.reverse, ?_⟩
      rw [reverse_leftQuotient, Language.reverse_reverse]
  rw [hrange]
  exact (Set.finite_image_iff Language.reverse_injective.injOn).symm

/-- The type of distinct left quotients of a language `L`. -/
abbrev LeftQuotient (L : Language α) : Type u :=
  Set.range L.leftQuotient

/-- The type of distinct right quotients of a language `L`. -/
abbrev RightQuotient (L : Language α) : Type u :=
  Set.range (rightQuotient L)

/-- Every language has at least one left quotient (`[]⁻¹ L = L`). -/
instance instNonemptyLeftQuotient (L : Language α) : Nonempty (LeftQuotient L) :=
  ⟨⟨L, [], Language.leftQuotient_nil L⟩⟩

/-- Every language has at least one right quotient (`L []⁻¹ = L`). -/
instance instNonemptyRightQuotient (L : Language α) : Nonempty (RightQuotient L) :=
  ⟨⟨L, [], rightQuotient_nil L⟩⟩

/-- A regular language has finitely many left quotients. -/
theorem finite_leftQuotient {L : Language α} (hL : L.IsRegular) : Finite (LeftQuotient L) :=
  hL.finite_range_leftQuotient.to_subtype

/-- A regular language has finitely many right quotients. -/
theorem finite_rightQuotient {L : Language α} (hL : L.IsRegular) : Finite (RightQuotient L) :=
  (isRegular_iff_finite_range_rightQuotient.mp hL).to_subtype

/-- Reversal gives a bijection between left quotients of `L.reverse` and right quotients of `L`. -/
def leftQuotientReverseEquiv (L : Language α) : LeftQuotient L.reverse ≃ RightQuotient L where
  toFun K := ⟨K.val.reverse, by
    rcases K.prop with ⟨w, hw⟩
    refine ⟨w.reverse, ?_⟩
    rw [← hw, reverse_leftQuotient, Language.reverse_reverse]⟩
  invFun R := ⟨R.val.reverse, by
    rcases R.prop with ⟨v, hv⟩
    refine ⟨v.reverse, ?_⟩
    rw [← hv, reverse_rightQuotient]⟩
  left_inv K := by
    ext
    simp
  right_inv R := by
    ext
    simp

/-- Underlying language of `leftQuotientReverseEquiv`. -/
@[simp]
theorem leftQuotientReverseEquiv_val (L : Language α) (K : LeftQuotient L.reverse) :
    (leftQuotientReverseEquiv L K).val = K.val.reverse := by
  rfl

/-- Underlying language of `(leftQuotientReverseEquiv L).symm`. -/
@[simp]
theorem leftQuotientReverseEquiv_symm_val (L : Language α) (R : RightQuotient L) :
    ((leftQuotientReverseEquiv L).symm R).val = R.val.reverse := by
  rfl

/-! ### The Four Quotient Lattices (Section 1) -/

/-- The left quotient union lattice `Latt(L, ∪, L)`: all (possibly empty) unions of left quotients
of `L`, ordered by inclusion. -/
@[ext]
structure LeftUnionLattice (L : Language α) where
  /-- The underlying language. -/
  carrier : Language α
  /-- Witness that `carrier` is a union of left quotients of `L`. -/
  exists_biSup : ∃ S : Set (LeftQuotient L), carrier = ⨆ K ∈ S, K.val

/-- The right quotient union lattice `Latt(L, ∪, R)`: all (possibly empty) unions of right
quotients of `L`, ordered by inclusion. -/
@[ext]
structure RightUnionLattice (L : Language α) where
  /-- The underlying language. -/
  carrier : Language α
  /-- Witness that `carrier` is a union of right quotients of `L`. -/
  exists_biSup : ∃ S : Set (RightQuotient L), carrier = ⨆ R ∈ S, R.val

/-- The left quotient intersection lattice `Latt(L, ∩, L)`: all (possibly empty) intersections of
left quotients of `L`, ordered by inclusion. -/
@[ext]
structure LeftInterLattice (L : Language α) where
  /-- The underlying language. -/
  carrier : Language α
  /-- Witness that `carrier` is an intersection of left quotients of `L`. -/
  exists_biInf : ∃ S : Set (LeftQuotient L), carrier = ⨅ K ∈ S, K.val

/-- The right quotient intersection lattice `Latt(L, ∩, R)`: all (possibly empty) intersections of
right quotients of `L`, ordered by inclusion. -/
@[ext]
structure RightInterLattice (L : Language α) where
  /-- The underlying language. -/
  carrier : Language α
  /-- Witness that `carrier` is an intersection of right quotients of `L`. -/
  exists_biInf : ∃ S : Set (RightQuotient L), carrier = ⨅ R ∈ S, R.val

/-- A language in `LeftUnionLattice L` equals the supremum of all left quotients contained in it. -/
theorem LeftUnionLattice.eq_biSup_le {L : Language α} (X : LeftUnionLattice L) :
    X.carrier = ⨆ (K : LeftQuotient L) (_ : K.val ≤ X.carrier), K.val := by
  rcases X.exists_biSup with ⟨S, hS⟩
  apply le_antisymm
  · rw [hS]
    refine iSup₂_le fun K hK ↦ ?_
    refine le_iSup₂_of_le K ?_ le_rfl
    exact le_iSup₂ (f := fun (K : LeftQuotient L) (_ : K ∈ S) ↦ K.val) K hK
  · exact iSup₂_le fun _ hK ↦ hK

/-- A language in `RightUnionLattice L` equals the supremum of all right quotients contained in
it. -/
theorem RightUnionLattice.eq_biSup_le {L : Language α} (Y : RightUnionLattice L) :
    Y.carrier = ⨆ (R : RightQuotient L) (_ : R.val ≤ Y.carrier), R.val := by
  rcases Y.exists_biSup with ⟨S, hS⟩
  apply le_antisymm
  · rw [hS]
    refine iSup₂_le fun R hR ↦ ?_
    refine le_iSup₂_of_le R ?_ le_rfl
    exact le_iSup₂ (f := fun (R : RightQuotient L) (_ : R ∈ S) ↦ R.val) R hR
  · exact iSup₂_le fun _ hR ↦ hR

/-- A language in `LeftInterLattice L` equals the infimum of all left quotients containing it. -/
theorem LeftInterLattice.eq_biInf_le {L : Language α} (X : LeftInterLattice L) :
    X.carrier = ⨅ (K : LeftQuotient L) (_ : X.carrier ≤ K.val), K.val := by
  rcases X.exists_biInf with ⟨S, hS⟩
  apply le_antisymm
  · exact le_iInf₂ fun _ hK ↦ hK
  · rw [hS]
    refine le_iInf₂ fun K hK ↦ ?_
    refine iInf₂_le_of_le K ?_ le_rfl
    exact iInf₂_le (f := fun (K : LeftQuotient L) (_ : K ∈ S) ↦ K.val) K hK

/-- A language in `RightInterLattice L` equals the infimum of all right quotients containing it. -/
theorem RightInterLattice.eq_biInf_le {L : Language α} (Y : RightInterLattice L) :
    Y.carrier = ⨅ (R : RightQuotient L) (_ : Y.carrier ≤ R.val), R.val := by
  rcases Y.exists_biInf with ⟨S, hS⟩
  apply le_antisymm
  · exact le_iInf₂ fun _ hR ↦ hR
  · rw [hS]
    refine le_iInf₂ fun R hR ↦ ?_
    refine iInf₂_le_of_le R ?_ le_rfl
    exact iInf₂_le (f := fun (R : RightQuotient L) (_ : R ∈ S) ↦ R.val) R hR

private theorem biSup_union_language {ι : Type*} (S T : Set ι) (f : ι → Language α) :
    (⨆ i ∈ S, f i) ⊔ (⨆ i ∈ T, f i) = ⨆ i ∈ S ∪ T, f i := by
  apply le_antisymm
  · exact sup_le
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Or.inl hi) le_rfl)
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Or.inr hi) le_rfl)
  · refine iSup₂_le fun i hi ↦ ?_
    rcases hi with h | h
    · exact (le_iSup₂ (f := fun i (_ : i ∈ S) ↦ f i) i h).trans le_sup_left
    · exact (le_iSup₂ (f := fun i (_ : i ∈ T) ↦ f i) i h).trans le_sup_right

private theorem biInf_union_language {ι : Type*} (S T : Set ι) (f : ι → Language α) :
    (⨅ i ∈ S, f i) ⊓ (⨅ i ∈ T, f i) = ⨅ i ∈ S ∪ T, f i := by
  apply le_antisymm
  · refine le_iInf₂ fun i hi ↦ ?_
    rcases hi with h | h
    · exact inf_le_left.trans (iInf₂_le (f := fun i (_ : i ∈ S) ↦ f i) i h)
    · exact inf_le_right.trans (iInf₂_le (f := fun i (_ : i ∈ T) ↦ f i) i h)
  · exact le_inf
      (le_iInf₂ fun i hi ↦ iInf₂_le_of_le i (Or.inl hi) le_rfl)
      (le_iInf₂ fun i hi ↦ iInf₂_le_of_le i (Or.inr hi) le_rfl)

/-- Complete lattice structure on `LeftUnionLattice L` ordered by inclusion, with join given by
union and meet given by the largest union of left quotients contained in the intersection. -/
instance instCompleteLatticeLeftUnionLattice (L : Language α) :
    CompleteLattice (LeftUnionLattice L) where
  le X Y := X.carrier ≤ Y.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := LeftUnionLattice.ext (le_antisymm h₁ h₂)
  sup X Y := ⟨X.carrier ⊔ Y.carrier, by
    rcases X.exists_biSup with ⟨S, hS⟩
    rcases Y.exists_biSup with ⟨T, hT⟩
    exact ⟨S ∪ T, by rw [hS, hT, biSup_union_language]⟩⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf X Y := ⟨⨆ (K : LeftQuotient L) (_ : K.val ≤ X.carrier ⊓ Y.carrier), K.val,
    ⟨{ K | K.val ≤ X.carrier ⊓ Y.carrier }, rfl⟩⟩
  inf_le_left X Y := iSup₂_le fun _ hK ↦ hK.trans inf_le_left
  inf_le_right X Y := iSup₂_le fun _ hK ↦ hK.trans inf_le_right
  le_inf Z X Y hZX hZY := by
    change Z.carrier ≤ ⨆ (K : LeftQuotient L) (_ : K.val ≤ X.carrier ⊓ Y.carrier), K.val
    rw [Z.eq_biSup_le]
    exact iSup₂_le fun K hK ↦ le_iSup₂_of_le K (le_inf (hK.trans hZX) (hK.trans hZY)) le_rfl
  sSup S := ⟨⨆ X ∈ S, X.carrier, by
    refine ⟨{ K : LeftQuotient L | ∃ X ∈ S, K.val ≤ X.carrier }, ?_⟩
    apply le_antisymm
    · refine iSup₂_le fun X hX ↦ ?_
      rw [X.eq_biSup_le]
      exact iSup₂_le fun K hK ↦ le_iSup₂_of_le K ⟨X, hX, hK⟩ le_rfl
    · exact iSup₂_le fun K ⟨X, hX, hK⟩ ↦ hK.trans (le_iSup₂ (f := fun X _ ↦ X.carrier) X hX)⟩
  isLUB_sSup S := ⟨fun X hX ↦ le_iSup₂ (f := fun X _ ↦ X.carrier) X hX, fun Z hZ ↦ by
    change (⨆ X ∈ S, X.carrier) ≤ Z.carrier
    exact iSup₂_le fun X hX ↦ hZ hX⟩
  sInf S := ⟨⨆ (K : LeftQuotient L) (_ : ∀ X ∈ S, K.val ≤ X.carrier), K.val,
    ⟨{ K | ∀ X ∈ S, K.val ≤ X.carrier }, rfl⟩⟩
  isGLB_sInf S := ⟨fun X hX ↦ by
    change (⨆ (K : LeftQuotient L) (_ : ∀ Y ∈ S, K.val ≤ Y.carrier), K.val) ≤ X.carrier
    exact iSup₂_le fun _ hK ↦ hK X hX, fun Z hZ ↦ by
    change Z.carrier ≤ ⨆ (K : LeftQuotient L) (_ : ∀ X ∈ S, K.val ≤ X.carrier), K.val
    rw [Z.eq_biSup_le]
    exact iSup₂_le fun K hK ↦ le_iSup₂_of_le K (fun X hX ↦ hK.trans (hZ hX)) le_rfl⟩
  top := ⟨⨆ K : LeftQuotient L, K.val, ⟨Set.univ, by simp⟩⟩
  le_top X := by
    change X.carrier ≤ ⨆ K : LeftQuotient L, K.val
    rw [X.eq_biSup_le]
    exact iSup₂_le fun K _ ↦ le_iSup (fun K : LeftQuotient L ↦ K.val) K
  bot := ⟨⊥, ⟨∅, by simp⟩⟩
  bot_le _ := bot_le

/-- Complete lattice structure on `RightUnionLattice L` ordered by inclusion. -/
instance instCompleteLatticeRightUnionLattice (L : Language α) :
    CompleteLattice (RightUnionLattice L) where
  le X Y := X.carrier ≤ Y.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := RightUnionLattice.ext (le_antisymm h₁ h₂)
  sup X Y := ⟨X.carrier ⊔ Y.carrier, by
    rcases X.exists_biSup with ⟨S, hS⟩
    rcases Y.exists_biSup with ⟨T, hT⟩
    exact ⟨S ∪ T, by rw [hS, hT, biSup_union_language]⟩⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf X Y := ⟨⨆ (R : RightQuotient L) (_ : R.val ≤ X.carrier ⊓ Y.carrier), R.val,
    ⟨{ R | R.val ≤ X.carrier ⊓ Y.carrier }, rfl⟩⟩
  inf_le_left X Y := iSup₂_le fun _ hR ↦ hR.trans inf_le_left
  inf_le_right X Y := iSup₂_le fun _ hR ↦ hR.trans inf_le_right
  le_inf Z X Y hZX hZY := by
    change Z.carrier ≤ ⨆ (R : RightQuotient L) (_ : R.val ≤ X.carrier ⊓ Y.carrier), R.val
    rw [Z.eq_biSup_le]
    exact iSup₂_le fun R hR ↦ le_iSup₂_of_le R (le_inf (hR.trans hZX) (hR.trans hZY)) le_rfl
  sSup S := ⟨⨆ X ∈ S, X.carrier, by
    refine ⟨{ R : RightQuotient L | ∃ X ∈ S, R.val ≤ X.carrier }, ?_⟩
    apply le_antisymm
    · refine iSup₂_le fun X hX ↦ ?_
      rw [X.eq_biSup_le]
      exact iSup₂_le fun R hR ↦ le_iSup₂_of_le R ⟨X, hX, hR⟩ le_rfl
    · exact iSup₂_le fun R ⟨X, hX, hR⟩ ↦ hR.trans (le_iSup₂ (f := fun X _ ↦ X.carrier) X hX)⟩
  isLUB_sSup S := ⟨fun X hX ↦ le_iSup₂ (f := fun X _ ↦ X.carrier) X hX, fun Z hZ ↦ by
    change (⨆ X ∈ S, X.carrier) ≤ Z.carrier
    exact iSup₂_le fun X hX ↦ hZ hX⟩
  sInf S := ⟨⨆ (R : RightQuotient L) (_ : ∀ X ∈ S, R.val ≤ X.carrier), R.val,
    ⟨{ R | ∀ X ∈ S, R.val ≤ X.carrier }, rfl⟩⟩
  isGLB_sInf S := ⟨fun X hX ↦ by
    change (⨆ (R : RightQuotient L) (_ : ∀ Y ∈ S, R.val ≤ Y.carrier), R.val) ≤ X.carrier
    exact iSup₂_le fun _ hR ↦ hR X hX, fun Z hZ ↦ by
    change Z.carrier ≤ ⨆ (R : RightQuotient L) (_ : ∀ X ∈ S, R.val ≤ X.carrier), R.val
    rw [Z.eq_biSup_le]
    exact iSup₂_le fun R hR ↦ le_iSup₂_of_le R (fun X hX ↦ hR.trans (hZ hX)) le_rfl⟩
  top := ⟨⨆ R : RightQuotient L, R.val, ⟨Set.univ, by simp⟩⟩
  le_top X := by
    change X.carrier ≤ ⨆ R : RightQuotient L, R.val
    rw [X.eq_biSup_le]
    exact iSup₂_le fun R _ ↦ le_iSup (fun R : RightQuotient L ↦ R.val) R
  bot := ⟨⊥, ⟨∅, by simp⟩⟩
  bot_le _ := bot_le

/-- Complete lattice structure on `LeftInterLattice L` ordered by inclusion, with meet given by
intersection and join given by the smallest intersection of left quotients containing the union. -/
instance instCompleteLatticeLeftInterLattice (L : Language α) :
    CompleteLattice (LeftInterLattice L) where
  le X Y := X.carrier ≤ Y.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := LeftInterLattice.ext (le_antisymm h₁ h₂)
  inf X Y := ⟨X.carrier ⊓ Y.carrier, by
    rcases X.exists_biInf with ⟨S, hS⟩
    rcases Y.exists_biInf with ⟨T, hT⟩
    exact ⟨S ∪ T, by rw [hS, hT, biInf_union_language]⟩⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sup X Y := ⟨⨅ (K : LeftQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ K.val), K.val,
    ⟨{ K | X.carrier ⊔ Y.carrier ≤ K.val }, rfl⟩⟩
  le_sup_left X Y := le_iInf₂ fun _ hK ↦ le_sup_left.trans hK
  le_sup_right X Y := le_iInf₂ fun _ hK ↦ le_sup_right.trans hK
  sup_le X Y Z hXZ hYZ := by
    change (⨅ (K : LeftQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ K.val), K.val) ≤ Z.carrier
    rw [Z.eq_biInf_le]
    exact le_iInf₂ fun K hK ↦ iInf₂_le_of_le K (sup_le (hXZ.trans hK) (hYZ.trans hK)) le_rfl
  sInf S := ⟨⨅ X ∈ S, X.carrier, by
    refine ⟨{ K : LeftQuotient L | ∃ X ∈ S, X.carrier ≤ K.val }, ?_⟩
    apply le_antisymm
    · exact le_iInf₂ fun K ⟨X, hX, hK⟩ ↦ (iInf₂_le (f := fun X _ ↦ X.carrier) X hX).trans hK
    · refine le_iInf₂ fun X hX ↦ ?_
      rw [X.eq_biInf_le]
      exact le_iInf₂ fun K hK ↦ iInf₂_le_of_le K ⟨X, hX, hK⟩ le_rfl⟩
  isGLB_sInf S := ⟨fun X hX ↦ iInf₂_le (f := fun X _ ↦ X.carrier) X hX,
    fun Z hZ ↦ by
      change Z.carrier ≤ ⨅ X ∈ S, X.carrier
      exact le_iInf₂ fun X hX ↦ hZ hX⟩
  sSup S := ⟨⨅ (K : LeftQuotient L) (_ : ∀ X ∈ S, X.carrier ≤ K.val), K.val,
    ⟨{ K | ∀ X ∈ S, X.carrier ≤ K.val }, rfl⟩⟩
  isLUB_sSup S := ⟨fun X hX ↦ by
    change X.carrier ≤ ⨅ (K : LeftQuotient L) (_ : ∀ Y ∈ S, Y.carrier ≤ K.val), K.val
    exact le_iInf₂ fun _ hK ↦ hK X hX, fun Z hZ ↦ by
    change (⨅ (K : LeftQuotient L) (_ : ∀ X ∈ S, X.carrier ≤ K.val), K.val) ≤ Z.carrier
    rw [Z.eq_biInf_le]
    exact le_iInf₂ fun K hK ↦ iInf₂_le_of_le K (fun X hX ↦ (hZ hX).trans hK) le_rfl⟩
  top := ⟨⊤, ⟨∅, by simp⟩⟩
  le_top _ := le_top
  bot := ⟨⨅ K : LeftQuotient L, K.val, ⟨Set.univ, by simp⟩⟩
  bot_le X := by
    change (⨅ K : LeftQuotient L, K.val) ≤ X.carrier
    rw [X.eq_biInf_le]
    exact le_iInf₂ fun K _ ↦ iInf_le (fun K : LeftQuotient L ↦ K.val) K

/-- Complete lattice structure on `RightInterLattice L` ordered by inclusion. -/
instance instCompleteLatticeRightInterLattice (L : Language α) :
    CompleteLattice (RightInterLattice L) where
  le X Y := X.carrier ≤ Y.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := RightInterLattice.ext (le_antisymm h₁ h₂)
  inf X Y := ⟨X.carrier ⊓ Y.carrier, by
    rcases X.exists_biInf with ⟨S, hS⟩
    rcases Y.exists_biInf with ⟨T, hT⟩
    exact ⟨S ∪ T, by rw [hS, hT, biInf_union_language]⟩⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sup X Y := ⟨⨅ (R : RightQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ R.val), R.val,
    ⟨{ R | X.carrier ⊔ Y.carrier ≤ R.val }, rfl⟩⟩
  le_sup_left X Y := le_iInf₂ fun _ hR ↦ le_sup_left.trans hR
  le_sup_right X Y := le_iInf₂ fun _ hR ↦ le_sup_right.trans hR
  sup_le X Y Z hXZ hYZ := by
    change (⨅ (R : RightQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ R.val), R.val) ≤ Z.carrier
    rw [Z.eq_biInf_le]
    exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le R (sup_le (hXZ.trans hR) (hYZ.trans hR)) le_rfl
  sInf S := ⟨⨅ X ∈ S, X.carrier, by
    refine ⟨{ R : RightQuotient L | ∃ X ∈ S, X.carrier ≤ R.val }, ?_⟩
    apply le_antisymm
    · exact le_iInf₂ fun R ⟨X, hX, hR⟩ ↦ (iInf₂_le (f := fun X _ ↦ X.carrier) X hX).trans hR
    · refine le_iInf₂ fun X hX ↦ ?_
      rw [X.eq_biInf_le]
      exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le R ⟨X, hX, hR⟩ le_rfl⟩
  isGLB_sInf S := ⟨fun X hX ↦ iInf₂_le (f := fun X _ ↦ X.carrier) X hX,
    fun Z hZ ↦ by
      change Z.carrier ≤ ⨅ X ∈ S, X.carrier
      exact le_iInf₂ fun X hX ↦ hZ hX⟩
  sSup S := ⟨⨅ (R : RightQuotient L) (_ : ∀ X ∈ S, X.carrier ≤ R.val), R.val,
    ⟨{ R | ∀ X ∈ S, X.carrier ≤ R.val }, rfl⟩⟩
  isLUB_sSup S := ⟨fun X hX ↦ by
    change X.carrier ≤ ⨅ (R : RightQuotient L) (_ : ∀ Y ∈ S, Y.carrier ≤ R.val), R.val
    exact le_iInf₂ fun _ hR ↦ hR X hX, fun Z hZ ↦ by
    change (⨅ (R : RightQuotient L) (_ : ∀ X ∈ S, X.carrier ≤ R.val), R.val) ≤ Z.carrier
    rw [Z.eq_biInf_le]
    exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le R (fun X hX ↦ (hZ hX).trans hR) le_rfl⟩
  top := ⟨⊤, ⟨∅, by simp⟩⟩
  le_top _ := le_top
  bot := ⟨⨅ R : RightQuotient L, R.val, ⟨Set.univ, by simp⟩⟩
  bot_le X := by
    change (⨅ R : RightQuotient L, R.val) ≤ X.carrier
    rw [X.eq_biInf_le]
    exact le_iInf₂ fun R _ ↦ iInf_le (fun R : RightQuotient L ↦ R.val) R

/-- Order relation on `LeftUnionLattice L` is inclusion of underlying languages. -/
@[simp]
theorem LeftUnionLattice.le_iff {L : Language α} {X Y : LeftUnionLattice L} :
    X ≤ Y ↔ X.carrier ≤ Y.carrier := by
  rfl

/-- Join in `LeftUnionLattice L` is union of languages. -/
@[simp]
theorem LeftUnionLattice.sup_carrier {L : Language α} (X Y : LeftUnionLattice L) :
    (X ⊔ Y).carrier = X.carrier ⊔ Y.carrier := by
  rfl

/-- Meet in `LeftUnionLattice L` is the union of left quotients contained in the intersection. -/
@[simp]
theorem LeftUnionLattice.inf_carrier {L : Language α} (X Y : LeftUnionLattice L) :
    (X ⊓ Y).carrier = ⨆ (K : LeftQuotient L) (_ : K.val ≤ X.carrier ⊓ Y.carrier), K.val := by
  rfl

/-- Bottom in `LeftUnionLattice L` is the empty language. -/
@[simp]
theorem LeftUnionLattice.bot_carrier (L : Language α) : (⊥ : LeftUnionLattice L).carrier = ⊥ := by
  rfl

/-- Top in `LeftUnionLattice L` is the union of all left quotients. -/
@[simp]
theorem LeftUnionLattice.top_carrier (L : Language α) :
    (⊤ : LeftUnionLattice L).carrier = ⨆ K : LeftQuotient L, K.val := by
  rfl

/-- Order relation on `RightUnionLattice L` is inclusion of underlying languages. -/
@[simp]
theorem RightUnionLattice.le_iff {L : Language α} {X Y : RightUnionLattice L} :
    X ≤ Y ↔ X.carrier ≤ Y.carrier := by
  rfl

/-- Join in `RightUnionLattice L` is union of languages. -/
@[simp]
theorem RightUnionLattice.sup_carrier {L : Language α} (X Y : RightUnionLattice L) :
    (X ⊔ Y).carrier = X.carrier ⊔ Y.carrier := by
  rfl

/-- Meet in `RightUnionLattice L` is the union of right quotients contained in the intersection. -/
@[simp]
theorem RightUnionLattice.inf_carrier {L : Language α} (X Y : RightUnionLattice L) :
    (X ⊓ Y).carrier = ⨆ (R : RightQuotient L) (_ : R.val ≤ X.carrier ⊓ Y.carrier), R.val := by
  rfl

/-- Bottom in `RightUnionLattice L` is the empty language. -/
@[simp]
theorem RightUnionLattice.bot_carrier (L : Language α) :
    (⊥ : RightUnionLattice L).carrier = ⊥ := by
  rfl

/-- Top in `RightUnionLattice L` is the union of all right quotients. -/
@[simp]
theorem RightUnionLattice.top_carrier (L : Language α) :
    (⊤ : RightUnionLattice L).carrier = ⨆ R : RightQuotient L, R.val := by
  rfl

/-- Order relation on `LeftInterLattice L` is inclusion of underlying languages. -/
@[simp]
theorem LeftInterLattice.le_iff {L : Language α} {X Y : LeftInterLattice L} :
    X ≤ Y ↔ X.carrier ≤ Y.carrier := by
  rfl

/-- Meet in `LeftInterLattice L` is intersection of languages. -/
@[simp]
theorem LeftInterLattice.inf_carrier {L : Language α} (X Y : LeftInterLattice L) :
    (X ⊓ Y).carrier = X.carrier ⊓ Y.carrier := by
  rfl

/-- Join in `LeftInterLattice L` is the intersection of left quotients containing the union. -/
@[simp]
theorem LeftInterLattice.sup_carrier {L : Language α} (X Y : LeftInterLattice L) :
    (X ⊔ Y).carrier = ⨅ (K : LeftQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ K.val), K.val := by
  rfl

/-- Top in `LeftInterLattice L` is `Σ*`. -/
@[simp]
theorem LeftInterLattice.top_carrier (L : Language α) : (⊤ : LeftInterLattice L).carrier = ⊤ := by
  rfl

/-- Bottom in `LeftInterLattice L` is the intersection of all left quotients. -/
@[simp]
theorem LeftInterLattice.bot_carrier (L : Language α) :
    (⊥ : LeftInterLattice L).carrier = ⨅ K : LeftQuotient L, K.val := by
  rfl

/-- Order relation on `RightInterLattice L` is inclusion of underlying languages. -/
@[simp]
theorem RightInterLattice.le_iff {L : Language α} {X Y : RightInterLattice L} :
    X ≤ Y ↔ X.carrier ≤ Y.carrier := by
  rfl

/-- Meet in `RightInterLattice L` is intersection of languages. -/
@[simp]
theorem RightInterLattice.inf_carrier {L : Language α} (X Y : RightInterLattice L) :
    (X ⊓ Y).carrier = X.carrier ⊓ Y.carrier := by
  rfl

/-- Join in `RightInterLattice L` is the intersection of right quotients containing the union. -/
@[simp]
theorem RightInterLattice.sup_carrier {L : Language α} (X Y : RightInterLattice L) :
    (X ⊔ Y).carrier = ⨅ (R : RightQuotient L) (_ : X.carrier ⊔ Y.carrier ≤ R.val), R.val := by
  rfl

/-- Top in `RightInterLattice L` is `Σ*`. -/
@[simp]
theorem RightInterLattice.top_carrier (L : Language α) :
    (⊤ : RightInterLattice L).carrier = ⊤ := by
  rfl

/-- Bottom in `RightInterLattice L` is the intersection of all right quotients. -/
@[simp]
theorem RightInterLattice.bot_carrier (L : Language α) :
    (⊥ : RightInterLattice L).carrier = ⨅ R : RightQuotient L, R.val := by
  rfl

/-- Embedding a single left quotient into `LeftUnionLattice L`. -/
def LeftUnionLattice.ofQuotient {L : Language α} (K : LeftQuotient L) : LeftUnionLattice L :=
  ⟨K.val, ⟨{K}, by simp⟩⟩

/-- Embedding a single right quotient into `RightUnionLattice L`. -/
def RightUnionLattice.ofQuotient {L : Language α} (R : RightQuotient L) : RightUnionLattice L :=
  ⟨R.val, ⟨{R}, by simp⟩⟩

/-- Embedding a single left quotient into `LeftInterLattice L`. -/
def LeftInterLattice.ofQuotient {L : Language α} (K : LeftQuotient L) : LeftInterLattice L :=
  ⟨K.val, ⟨{K}, by simp⟩⟩

/-- Embedding a single right quotient into `RightInterLattice L`. -/
def RightInterLattice.ofQuotient {L : Language α} (R : RightQuotient L) : RightInterLattice L :=
  ⟨R.val, ⟨{R}, by simp⟩⟩

/-- The underlying language of `LeftUnionLattice.ofQuotient K` is `K.val`. -/
@[simp]
theorem LeftUnionLattice.ofQuotient_carrier {L : Language α} (K : LeftQuotient L) :
    (LeftUnionLattice.ofQuotient K).carrier = K.val := by
  rfl

/-- The underlying language of `RightUnionLattice.ofQuotient R` is `R.val`. -/
@[simp]
theorem RightUnionLattice.ofQuotient_carrier {L : Language α} (R : RightQuotient L) :
    (RightUnionLattice.ofQuotient R).carrier = R.val := by
  rfl

/-- The underlying language of `LeftInterLattice.ofQuotient K` is `K.val`. -/
@[simp]
theorem LeftInterLattice.ofQuotient_carrier {L : Language α} (K : LeftQuotient L) :
    (LeftInterLattice.ofQuotient K).carrier = K.val := by
  rfl

/-- The underlying language of `RightInterLattice.ofQuotient R` is `R.val`. -/
@[simp]
theorem RightInterLattice.ofQuotient_carrier {L : Language α} (R : RightQuotient L) :
    (RightInterLattice.ofQuotient R).carrier = R.val := by
  rfl

/-- For a regular language, `LeftUnionLattice L` is finite. -/
theorem finite_leftUnionLattice {L : Language α} (hL : L.IsRegular) :
    Finite (LeftUnionLattice L) := by
  have : Finite (LeftQuotient L) := finite_leftQuotient hL
  refine Finite.of_surjective (fun S : Set (LeftQuotient L) ↦ ⟨⨆ K ∈ S, K.val, S, rfl⟩) ?_
  rintro ⟨X, S, rfl⟩
  exact ⟨S, rfl⟩

/-- For a regular language, `RightUnionLattice L` is finite. -/
theorem finite_rightUnionLattice {L : Language α} (hL : L.IsRegular) :
    Finite (RightUnionLattice L) := by
  have : Finite (RightQuotient L) := finite_rightQuotient hL
  refine Finite.of_surjective (fun S : Set (RightQuotient L) ↦ ⟨⨆ R ∈ S, R.val, S, rfl⟩) ?_
  rintro ⟨Y, S, rfl⟩
  exact ⟨S, rfl⟩

/-- For a regular language, `LeftInterLattice L` is finite. -/
theorem finite_leftInterLattice {L : Language α} (hL : L.IsRegular) :
    Finite (LeftInterLattice L) := by
  have : Finite (LeftQuotient L) := finite_leftQuotient hL
  refine Finite.of_surjective (fun S : Set (LeftQuotient L) ↦ ⟨⨅ K ∈ S, K.val, S, rfl⟩) ?_
  rintro ⟨X, S, rfl⟩
  exact ⟨S, rfl⟩

/-- For a regular language, `RightInterLattice L` is finite. -/
theorem finite_rightInterLattice {L : Language α} (hL : L.IsRegular) :
    Finite (RightInterLattice L) := by
  have : Finite (RightQuotient L) := finite_rightQuotient hL
  refine Finite.of_surjective (fun S : Set (RightQuotient L) ↦ ⟨⨅ R ∈ S, R.val, S, rfl⟩) ?_
  rintro ⟨Y, S, rfl⟩
  exact ⟨S, rfl⟩

/-! ### Automata Notions (Section 2) -/

/-- The left language of a state `q` in an NFA `N`: `{w ∈ Σ* | q ∈ δ(I, w)}`. -/
def nfaLeftLanguage (N : NFA α σ) (q : σ) : Language α :=
  { w | q ∈ N.eval w }

/-- Membership in the left language of a state in an NFA. -/
@[simp]
theorem mem_nfaLeftLanguage {N : NFA α σ} {q : σ} {w : List α} :
    w ∈ nfaLeftLanguage N q ↔ q ∈ N.eval w := by
  rfl

/-- The right language of a state `q` in an NFA `N`: `{w ∈ Σ* | δ(q, w) ∩ F ≠ ∅}`. -/
def nfaRightLanguage (N : NFA α σ) (q : σ) : Language α :=
  N.acceptsFrom {q}

/-- Membership in the right language of a state in an NFA. -/
@[simp]
theorem mem_nfaRightLanguage {N : NFA α σ} {q : σ} {w : List α} :
    w ∈ nfaRightLanguage N q ↔ ∃ f ∈ N.accept, f ∈ N.evalFrom {q} w := by
  exact N.mem_acceptsFrom

/-- The left language of a state `q` in a DFA `D`: `{w ∈ Σ* | δ(q₀, w) = q}`. -/
def dfaLeftLanguage (D : DFA α σ) (q : σ) : Language α :=
  { w | D.eval w = q }

/-- Membership in the left language of a state in a DFA. -/
@[simp]
theorem mem_dfaLeftLanguage {D : DFA α σ} {q : σ} {w : List α} :
    w ∈ dfaLeftLanguage D q ↔ D.eval w = q := by
  rfl

/-- The right language of a state `q` in a DFA `D`: `{w ∈ Σ* | δ(q, w) ∈ F}`. -/
def dfaRightLanguage (D : DFA α σ) (q : σ) : Language α :=
  D.acceptsFrom q

/-- The right language of a state `q` in a DFA `D` equals `D.acceptsFrom q`. -/
@[simp]
theorem dfaRightLanguage_eq_acceptsFrom (D : DFA α σ) (q : σ) :
    dfaRightLanguage D q = D.acceptsFrom q := by
  rfl

/-- Membership in the right language of a state in a DFA. -/
theorem mem_dfaRightLanguage {D : DFA α σ} {q : σ} {w : List α} :
    w ∈ dfaRightLanguage D q ↔ D.evalFrom q w ∈ D.accept := by
  exact D.mem_acceptsFrom

/-- A state of an NFA is reachable if its left language is nonempty. -/
def nfaIsReachable (N : NFA α σ) (q : σ) : Prop :=
  ∃ w : List α, w ∈ nfaLeftLanguage N q

/-- Characterization of `nfaIsReachable`. -/
theorem nfaIsReachable_iff {N : NFA α σ} {q : σ} :
    nfaIsReachable N q ↔ ∃ w : List α, w ∈ nfaLeftLanguage N q :=
  Iff.rfl

/-- An NFA has no empty states if every state has nonempty right language. -/
def nfaHasNoEmptyStates (N : NFA α σ) : Prop :=
  ∀ q : σ, ∃ w : List α, w ∈ nfaRightLanguage N q

/-- Characterization of `nfaHasNoEmptyStates`. -/
theorem nfaHasNoEmptyStates_iff {N : NFA α σ} :
    nfaHasNoEmptyStates N ↔ ∀ q : σ, ∃ w : List α, w ∈ nfaRightLanguage N q :=
  Iff.rfl

/-- An NFA is (partially) deterministic if it has at most one initial state and at most one
transition target from each state on each symbol. -/
def nfaIsPartialDeterministic (N : NFA α σ) : Prop :=
  N.start.Subsingleton ∧ ∀ (q : σ) (a : α), (N.step q a).Subsingleton

/-- Characterization of `nfaIsPartialDeterministic`. -/
theorem nfaIsPartialDeterministic_iff {N : NFA α σ} :
    nfaIsPartialDeterministic N ↔
      N.start.Subsingleton ∧ ∀ (q : σ) (a : α), (N.step q a).Subsingleton :=
  Iff.rfl

/-- An NFA is (totally) deterministic if it has a unique initial state and a unique transition
target from each state on each symbol (matching a DFA). -/
def nfaIsDeterministic (N : NFA α σ) : Prop :=
  (∃ q₀ : σ, N.start = {q₀}) ∧ ∀ (q : σ) (a : α), ∃ q' : σ, N.step q a = {q'}

/-- Characterization of `nfaIsDeterministic`. -/
theorem nfaIsDeterministic_iff {N : NFA α σ} :
    nfaIsDeterministic N ↔
      (∃ q₀ : σ, N.start = {q₀}) ∧ ∀ (q : σ) (a : α), ∃ q' : σ, N.step q a = {q'} :=
  Iff.rfl

/-- Every totally deterministic NFA is partially deterministic. -/
theorem nfaIsPartialDeterministic_of_deterministic {N : NFA α σ} (h : nfaIsDeterministic N) :
    nfaIsPartialDeterministic N := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨q₀, hq₀⟩
    rw [hq₀]
    exact Set.subsingleton_singleton
  · intro q a
    rcases h.2 q a with ⟨q', hq'⟩
    rw [hq']
    exact Set.subsingleton_singleton

/-- The subset-construction determinization `Nᴰ` of an NFA `N`, restricted to reachable states
(Section 2 of `arXiv:2306.02491`). -/
def nfaDeterminize (N : NFA α σ) : DFA α (Set.range N.eval) where
  step S a := ⟨N.stepSet S.val a, by
    rcases S.prop with ⟨w, hw⟩
    refine ⟨w ++ [a], ?_⟩
    rw [NFA.eval_append_singleton, hw]⟩
  start := ⟨N.start, ⟨[], N.eval_nil⟩⟩
  accept := { S | (S.val ∩ N.accept).Nonempty }

/-- Step function of `nfaDeterminize N`. -/
@[simp]
theorem nfaDeterminize_step_val (N : NFA α σ) (S : Set.range N.eval) (a : α) :
    ((nfaDeterminize N).step S a).val = N.stepSet S.val a := by
  rfl

/-- Start state of `nfaDeterminize N`. -/
@[simp]
theorem nfaDeterminize_start_val (N : NFA α σ) : (nfaDeterminize N).start.val = N.start := by
  rfl

/-- Acceptance predicate of `nfaDeterminize N`. -/
@[simp]
theorem mem_nfaDeterminize_accept (N : NFA α σ) (S : Set.range N.eval) :
    S ∈ (nfaDeterminize N).accept ↔ (S.val ∩ N.accept).Nonempty := by
  rfl

/-- A DFA is minimal if every state is reachable and distinct states have distinct right languages
(equivalently, minimum state count among finite DFAs accepting the same language). -/
def dfaIsMinimal (D : DFA α σ) : Prop :=
  Function.Surjective D.eval ∧ Function.Injective D.acceptsFrom

/-- Characterization of `dfaIsMinimal`. -/
theorem dfaIsMinimal_iff {D : DFA α σ} :
    dfaIsMinimal D ↔ Function.Surjective D.eval ∧ Function.Injective D.acceptsFrom :=
  Iff.rfl

/-- An isomorphism between two NFAs over the same alphabet. -/
structure NFAIso (N₁ : NFA α σ) {τ : Type*} (N₂ : NFA α τ) where
  /-- The underlying bijection on state sets. -/
  toEquiv : σ ≃ τ
  /-- Preservation of initial states. -/
  map_start : ∀ q : σ, toEquiv q ∈ N₂.start ↔ q ∈ N₁.start
  /-- Preservation of accepting states. -/
  map_accept : ∀ q : σ, toEquiv q ∈ N₂.accept ↔ q ∈ N₁.accept
  /-- Preservation of transitions. -/
  map_step : ∀ (q p : σ) (a : α), toEquiv p ∈ N₂.step (toEquiv q) a ↔ p ∈ N₁.step q a

/-! ### Left and Right Atoms and the Átomaton (Sections 3–4) -/

/-- A left atomic intersection `I_S = (⋂_{K ∈ S} K) ∩ (⋂_{K ∉ S} Kᶜ)` of left quotients of `L`
(Equation `eq:leftatomic`). -/
def leftAtomicInter (L : Language α) (S : Set (LeftQuotient L)) : Language α :=
  (⨅ K ∈ S, K.val) ⊓ (⨅ K ∈ Sᶜ, K.valᶜ)

/-- A right atomic intersection `J_T = (⋂_{R ∈ T} R) ∩ (⋂_{R ∉ T} Rᶜ)` of right quotients of `L`. -/
def rightAtomicInter (L : Language α) (T : Set (RightQuotient L)) : Language α :=
  (⨅ R ∈ T, R.val) ⊓ (⨅ R ∈ Tᶜ, R.valᶜ)

/-- Membership characterization for `leftAtomicInter`. -/
theorem mem_leftAtomicInter {L : Language α} {S : Set (LeftQuotient L)} {x : List α} :
    x ∈ leftAtomicInter L S ↔ ∀ K : LeftQuotient L, x ∈ K.val ↔ K ∈ S := by
  rw [leftAtomicInter, Language.mem_inf, mem_biInf_language, mem_biInf_language]
  constructor
  · rintro ⟨h1, h2⟩ K
    exact ⟨fun hx ↦ by_contra fun hK ↦ h2 K hK hx, fun hK ↦ h1 K hK⟩
  · intro h
    exact ⟨fun K hK ↦ (h K).mpr hK, fun K hK hx ↦ hK ((h K).mp hx)⟩

/-- Membership characterization for `rightAtomicInter`. -/
theorem mem_rightAtomicInter {L : Language α} {T : Set (RightQuotient L)} {x : List α} :
    x ∈ rightAtomicInter L T ↔ ∀ R : RightQuotient L, x ∈ R.val ↔ R ∈ T := by
  rw [rightAtomicInter, Language.mem_inf, mem_biInf_language, mem_biInf_language]
  constructor
  · rintro ⟨h1, h2⟩ R
    exact ⟨fun hx ↦ by_contra fun hR ↦ h2 R hR hx, fun hR ↦ h1 R hR⟩
  · intro h
    exact ⟨fun R hR ↦ (h R).mpr hR, fun R hR hx ↦ hR ((h R).mp hx)⟩

/-- The set of left atoms of `L` (nonempty left atomic intersections). -/
def leftAtoms (L : Language α) : Set (Language α) :=
  { A | ∃ S : Set (LeftQuotient L), A = leftAtomicInter L S ∧ A ≠ ⊥ }

/-- Membership characterization for `leftAtoms`. -/
theorem mem_leftAtoms_iff {L : Language α} {A : Language α} :
    A ∈ leftAtoms L ↔ ∃ S : Set (LeftQuotient L), A = leftAtomicInter L S ∧ A ≠ ⊥ :=
  Iff.rfl

/-- The set of right atoms of `L` (nonempty right atomic intersections). -/
def rightAtoms (L : Language α) : Set (Language α) :=
  { B | ∃ T : Set (RightQuotient L), B = rightAtomicInter L T ∧ B ≠ ⊥ }

/-- Membership characterization for `rightAtoms`. -/
theorem mem_rightAtoms_iff {L : Language α} {B : Language α} :
    B ∈ rightAtoms L ↔ ∃ T : Set (RightQuotient L), B = rightAtomicInter L T ∧ B ≠ ⊥ :=
  Iff.rfl

/-- The type of left atoms of a language `L`. -/
abbrev LeftAtom (L : Language α) : Type u :=
  leftAtoms L

/-- The type of right atoms of a language `L`. -/
abbrev RightAtom (L : Language α) : Type u :=
  rightAtoms L

/-- A left atom is initial if it is contained in `L`. -/
def IsInitialLeftAtom (L : Language α) (A : LeftAtom L) : Prop :=
  A.val ≤ L

/-- Characterization of `IsInitialLeftAtom`. -/
theorem isInitialLeftAtom_iff {L : Language α} {A : LeftAtom L} :
    IsInitialLeftAtom L A ↔ A.val ≤ L :=
  Iff.rfl

/-- A left atom is final if it contains the empty word `[]`. -/
def IsFinalLeftAtom (L : Language α) (A : LeftAtom L) : Prop :=
  [] ∈ A.val

/-- Characterization of `IsFinalLeftAtom`. -/
theorem isFinalLeftAtom_iff {L : Language α} {A : LeftAtom L} :
    IsFinalLeftAtom L A ↔ [] ∈ A.val :=
  Iff.rfl

/-- A left atom is negative if it is the intersection of complements of all left quotients. -/
def IsNegativeLeftAtom (L : Language α) (A : LeftAtom L) : Prop :=
  A.val = leftAtomicInter L ∅

/-- Characterization of `IsNegativeLeftAtom`. -/
theorem isNegativeLeftAtom_iff {L : Language α} {A : LeftAtom L} :
    IsNegativeLeftAtom L A ↔ A.val = leftAtomicInter L ∅ :=
  Iff.rfl

/-- A left atom is positive if it is not the negative atom. -/
def IsPositiveLeftAtom (L : Language α) (A : LeftAtom L) : Prop :=
  ¬ IsNegativeLeftAtom L A

/-- Characterization of `IsPositiveLeftAtom`. -/
theorem isPositiveLeftAtom_iff {L : Language α} {A : LeftAtom L} :
    IsPositiveLeftAtom L A ↔ ¬ IsNegativeLeftAtom L A :=
  Iff.rfl

/-- The átomaton `𝒜` of a language `L` (Section 3 of `arXiv:2306.02491`):
its states are the left atoms of `L`, initial states are initial left atoms (`A ⊆ L`),
accepting states are final left atoms (`[] ∈ A`), and `B ∈ α(A, a)` iff `B ⊆ a⁻¹ A`. -/
def atomaton (L : Language α) : NFA α (LeftAtom L) where
  step A a := { B | B.val ≤ A.val.leftQuotient [a] }
  start := { A | IsInitialLeftAtom L A }
  accept := { A | IsFinalLeftAtom L A }

/-- Transitions of `atomaton L`. -/
@[simp]
theorem mem_atomaton_step_iff {L : Language α} {A B : LeftAtom L} {a : α} :
    B ∈ (atomaton L).step A a ↔ B.val ≤ A.val.leftQuotient [a] := by
  rfl

/-- Initial states of `atomaton L`. -/
@[simp]
theorem mem_atomaton_start_iff {L : Language α} {A : LeftAtom L} :
    A ∈ (atomaton L).start ↔ IsInitialLeftAtom L A := by
  rfl

/-- Accepting states of `atomaton L`. -/
@[simp]
theorem mem_atomaton_accept_iff {L : Language α} {A : LeftAtom L} :
    A ∈ (atomaton L).accept ↔ IsFinalLeftAtom L A := by
  rfl

/-- The canonical left atom corresponding to a right quotient `R` (Notation 4):
`{w ∈ Σ* | L w⁻¹ = R}`. -/
def leftAtomOf (L : Language α) (R : RightQuotient L) : Language α :=
  { w | rightQuotient L w = R.val }

/-- The canonical right atom corresponding to a left quotient `K` (Notation 4):
`{w ∈ Σ* | w⁻¹ L = K}`. -/
def rightAtomOf (L : Language α) (K : LeftQuotient L) : Language α :=
  { w | L.leftQuotient w = K.val }

/-- Membership in `leftAtomOf L R`. -/
@[simp]
theorem mem_leftAtomOf {L : Language α} {R : RightQuotient L} {w : List α} :
    w ∈ leftAtomOf L R ↔ rightQuotient L w = R.val := by
  rfl

/-- Membership in `rightAtomOf L K`. -/
@[simp]
theorem mem_rightAtomOf {L : Language α} {K : LeftQuotient L} {w : List α} :
    w ∈ rightAtomOf L K ↔ L.leftQuotient w = K.val := by
  rfl

/-- Predicate stating that a language `X` is a (possibly empty) union of left atoms of `L`. -/
def IsUnionOfLeftAtoms (L : Language α) (X : Language α) : Prop :=
  ∃ S : Set (RightQuotient L), X = ⨆ R ∈ S, leftAtomOf L R

/-- Characterization of `IsUnionOfLeftAtoms`. -/
theorem isUnionOfLeftAtoms_iff {L : Language α} {X : Language α} :
    IsUnionOfLeftAtoms L X ↔ ∃ S : Set (RightQuotient L), X = ⨆ R ∈ S, leftAtomOf L R :=
  Iff.rfl

/-- Predicate stating that a language `Y` is a (possibly empty) union of right atoms of `L`. -/
def IsUnionOfRightAtoms (L : Language α) (Y : Language α) : Prop :=
  ∃ T : Set (LeftQuotient L), Y = ⨆ K ∈ T, rightAtomOf L K

/-- Characterization of `IsUnionOfRightAtoms`. -/
theorem isUnionOfRightAtoms_iff {L : Language α} {Y : Language α} :
    IsUnionOfRightAtoms L Y ↔ ∃ T : Set (LeftQuotient L), Y = ⨆ K ∈ T, rightAtomOf L K :=
  Iff.rfl

end Papers.arxiv_2306_02491

end
