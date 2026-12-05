module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2303_00322.RelationalModels

/-!
# Concrete Kleene Algebras, KATs, and KAWTs (Examples 3–5)

This module formalizes Examples 3–5 and the isomorphism remark at `main.tex:455` of
*Kleene Algebra With Tests for Weighted Programs* (`arXiv:2303.00322` by Igor Sedlár,
`main.tex:289-341, 377-409, 455`).

## Main definitions

- `Papers.arxiv_2303_00322.RelKA`: relational `*`-continuous KAT `Rel_X`
  (Example 3(1) & Example 4(2), `main.tex:290-294, 322`).
- `Papers.arxiv_2303_00322.RegLang`: regular-language `*`-continuous Kleene algebra `Reg_Δ`
  built directly on Mathlib's `Language` and `RegularExpression` (Example 3(2), `main.tex:296-305`).
- `Papers.arxiv_2303_00322.GuardedLang`: guarded-language `*`-continuous KAT `G_{A,T}`
  (Example 4(3), `main.tex:324-341`).
- `Papers.arxiv_2303_00322.TropicalGuarded`, `TropicalRel`, `TropicalGuardedCrisp`:
  the concrete KAWTs `T^G` and `T^{Cart_X}` and the crisp subalgebra of `T^G`
  (Example 5, `main.tex:377-409`).

## Main results

- `relKA_equiv_boolCart`, `guardedLang_equiv_boolGuarded`: Remark at `main.tex:455` identifying
  `Rel_X` and `G_{A,T}` with `Bo^{Cart_X}` and `Bo^{Gu_{A,T}}`.
- `tropicalGuarded_crisp_proper`, `tropicalGuarded_crisp_equiv_guardedLang`: Example 5(1)
  (`main.tex:406`).
-/

public section

namespace Papers.arxiv_2303_00322

universe u v

open scoped Computability

/-! ### Examples 3 & 4: `Rel_X`, `Reg_Δ`, and `G_{A,T}` (`main.tex:289-341, 455`) -/

/-- Example 3(1) & Example 4(2) (`main.tex:290-294, 322`): the Kleene algebra with tests of
binary relations `Rel_X = (2^{X × X}, ∪, ∘, *, id_X, ∅)` with tests `2^{id_X}` on `X`. -/
@[ext]
structure RelKA (X : Type u) : Type u where
  /-- Underlying binary relation `R ∈ SetRel X X`. -/
  rel : SetRel X X

namespace RelKA

variable {X : Type u}

noncomputable instance : CompleteLattice (RelKA X) where
  le R S := R.rel ⊆ S.rel
  lt R S := R.rel ⊂ S.rel
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := RelKA.ext (Set.Subset.antisymm h1 h2)
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans (by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 ↦ h2 (Set.Subset.antisymm h1 h3)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 ↦ h2 (h3 ▸ Set.Subset.rfl)⟩)
  sup R S := ⟨R.rel ∪ S.rel⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf R S := ⟨R.rel ∩ S.rel⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup s := ⟨⋃ R ∈ s, R.rel⟩
  sInf s := ⟨⋂ R ∈ s, R.rel⟩
  isLUB_sSup s :=
    ⟨fun R hR ↦ Set.subset_biUnion_of_mem hR,
     fun _ hU ↦ Set.iUnion₂_subset fun _ hR ↦ hU hR⟩
  isGLB_sInf s :=
    ⟨fun R hR ↦ Set.biInter_subset_of_mem hR,
     fun _ hL ↦ Set.subset_iInter₂ fun _ hR ↦ hL hR⟩
  bot := ⟨∅⟩
  top := ⟨Set.univ⟩
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _

instance : Zero (RelKA X) := ⟨⟨∅⟩⟩
instance : One (RelKA X) := ⟨⟨SetRel.id⟩⟩
instance : Add (RelKA X) := ⟨fun R S ↦ ⟨R.rel ∪ S.rel⟩⟩
instance : Mul (RelKA X) := ⟨fun R S ↦ ⟨R.rel.comp S.rel⟩⟩

@[simp] theorem zero_rel : (0 : RelKA X).rel = ∅ := by rfl
@[simp] theorem one_rel : (1 : RelKA X).rel = SetRel.id := by rfl
@[simp] theorem add_rel (R S : RelKA X) : (R + S).rel = R.rel ∪ S.rel := by rfl
@[simp] theorem mul_rel (R S : RelKA X) : (R * S).rel = R.rel.comp S.rel := by rfl
@[simp] theorem sSup_rel (s : Set (RelKA X)) : (sSup s).rel = ⋃ R ∈ s, R.rel := by rfl

@[simp]
theorem iSup_rel {ι : Sort*} (f : ι → RelKA X) : (⨆ i, f i).rel = ⋃ i, (f i).rel := by
  change (sSup (Set.range f)).rel = ⋃ i, (f i).rel
  rw [sSup_rel]
  ext p
  simp

instance : Semiring (RelKA X) where
  add_assoc _ _ _ := RelKA.ext (Set.union_assoc _ _ _)
  zero_add _ := RelKA.ext (Set.empty_union _)
  add_zero _ := RelKA.ext (Set.union_empty _)
  add_comm _ _ := RelKA.ext (Set.union_comm _ _)
  nsmul := nsmulRec
  mul_assoc R S T := RelKA.ext (SetRel.comp_assoc R.rel S.rel T.rel)
  one_mul R := RelKA.ext (SetRel.id_comp R.rel)
  mul_one R := RelKA.ext (SetRel.comp_id R.rel)
  left_distrib R S T := by
    ext ⟨a, c⟩
    simp only [mul_rel, add_rel, SetRel.mem_comp, Set.mem_union]
    constructor
    · rintro ⟨b, hab, hbc | hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, hab, Or.inl hbc⟩
      · exact ⟨b, hab, Or.inr hbc⟩
  right_distrib R S T := by
    ext ⟨a, c⟩
    simp only [mul_rel, add_rel, SetRel.mem_comp, Set.mem_union]
    constructor
    · rintro ⟨b, hab | hab, hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, Or.inl hab, hbc⟩
      · exact ⟨b, Or.inr hab, hbc⟩
  zero_mul R := RelKA.ext (SetRel.empty_comp R.rel)
  mul_zero R := RelKA.ext (SetRel.comp_empty R.rel)

noncomputable instance : CompleteIdemSemiring (RelKA X) where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib R s := by
    ext ⟨a, c⟩
    simp only [mul_rel, sSup_rel, iSup_rel, SetRel.mem_comp, Set.mem_iUnion]
    constructor
    · rintro ⟨b, hab, ⟨T, hTs, hbc⟩⟩
      exact ⟨T, hTs, b, hab, hbc⟩
    · rintro ⟨T, hTs, b, hab, hbc⟩
      exact ⟨b, hab, T, hTs, hbc⟩
  sSup_mul_distrib s T := by
    ext ⟨a, c⟩
    simp only [mul_rel, sSup_rel, iSup_rel, SetRel.mem_comp, Set.mem_iUnion]
    constructor
    · rintro ⟨b, ⟨R, hRs, hab⟩, hbc⟩
      exact ⟨R, hRs, b, hab, hbc⟩
    · rintro ⟨R, hRs, b, hab, hbc⟩
      exact ⟨b, ⟨R, hRs, hab⟩, hbc⟩

noncomputable instance : KStar (RelKA X) := ⟨CompleteIdemSemiring.kstar⟩

/-- Example 3(1) (`main.tex:290-294`): `Rel_X` is a `*`-continuous Kleene algebra. -/
noncomputable instance : StarContinuousKleeneAlgebra (RelKA X) :=
  starContinuousKleeneAlgebraOfComplete (RelKA X) (fun _ ↦ rfl)

/-- Example 4(2) (`main.tex:322`): `Rel_X` with `B = 2^{id_X}` is a `*`-continuous KAT. -/
noncomputable instance : StarContinuousKAT (RelKA X) where
  tests :=
    { carrier := {R | R.rel ⊆ SetRel.id}
      zero_mem' := Set.empty_subset _
      one_mem' := Set.Subset.rfl
      add_mem' := fun h1 h2 ↦ Set.union_subset h1 h2
      mul_mem' := fun {R S} hR hS p hp ↦ by
        rcases p with ⟨a, c⟩
        rcases hp with ⟨b, hab, hbc⟩
        exact (hR hab).trans (hS hbc)
      compl := fun R ↦ ⟨⟨SetRel.id \ R.1.rel⟩, Set.sdiff_subset⟩
      le_one' := fun h ↦ h
      mul_comm' := fun {R S} hR hS ↦ by
        ext ⟨a, c⟩
        simp only [mul_rel, SetRel.mem_comp]
        constructor
        · rintro ⟨b, hab, hbc⟩
          have h1 : a = b := hR hab
          have h2 : b = c := hS hbc
          subst h1 h2
          exact ⟨a, hbc, hab⟩
        · rintro ⟨b, hab, hbc⟩
          have h1 : a = b := hS hab
          have h2 : b = c := hR hbc
          subst h1 h2
          exact ⟨a, hbc, hab⟩
      mul_compl' := fun R ↦ by
        ext ⟨a, c⟩
        simp only [mul_rel, zero_rel, SetRel.mem_comp, Set.mem_empty_iff_false, iff_false]
        rintro ⟨b, hab, ⟨hbc, hnot⟩⟩
        have h1 : a = b := R.2 hab
        have h2 : b = c := hbc
        subst h1 h2
        exact hnot hab
      add_compl' := fun R ↦ by
        ext ⟨a, c⟩
        simp only [add_rel, one_rel, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact R.2 h
          · exact h
        · intro h
          by_cases hr : (a, c) ∈ R.1.rel
          · exact Or.inl hr
          · exact Or.inr ⟨h, hr⟩ }

end RelKA

private theorem boolSemiring_top_eq_one : (⊤ : BoolSemiring) = 1 :=
  BoolSemiring.ext rfl

private theorem boolSemiring_bot_eq_zero : (⊥ : BoolSemiring) = 0 :=
  BoolSemiring.ext rfl

private theorem boolSemiring_eq_zero_or_one (x : BoolSemiring) : x = 0 ∨ x = 1 := by
  cases hx : x.val
  · exact Or.inl (BoolSemiring.ext hx)
  · exact Or.inr (BoolSemiring.ext hx)

private theorem boolSemiring_one_ne_zero : (1 : BoolSemiring) ≠ 0 := by
  intro h
  have := congrArg BoolSemiring.val h
  rw [BoolSemiring.one_val, BoolSemiring.zero_val] at this
  exact Bool.noConfusion this

private noncomputable def relKAToBoolCartRingHom (X : Type u) [Nonempty X] :
    RelKA X →+* PartialSemigroupFun (cartPartialSemigroup X) BoolSemiring where
  toFun R := ⟨fun p ↦ @ite _ (p ∈ R.rel) (Classical.propDecidable _) 1 0⟩
  map_zero' := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rw [PartialSemigroupFun.mk_apply, PartialSemigroupFun.zero_apply, RelKA.zero_rel]
    have hnot : (p : X × X) ∉ (∅ : Set (X × X)) := Set.notMem_empty p
    simp [hnot]
  map_one' := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rw [PartialSemigroupFun.mk_apply, RelKA.one_rel,
      PartialSemigroupFun.one_apply (P := cartPartialSemigroup X)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  map_add' R S := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rw [PartialSemigroupFun.add_apply, PartialSemigroupFun.mk_apply,
      PartialSemigroupFun.mk_apply, PartialSemigroupFun.mk_apply, RelKA.add_rel]
    split_ifs with hU hR hS hS hR hS hS
    · exact (add_idem (1 : BoolSemiring)).symm
    · exact (add_zero (1 : BoolSemiring)).symm
    · exact (zero_add (1 : BoolSemiring)).symm
    · exact absurd hU (fun h ↦ h.elim hR hS)
    · exact absurd (Or.inl hR) hU
    · exact absurd (Or.inl hR) hU
    · exact absurd (Or.inr hS) hU
    · exact (zero_add (0 : BoolSemiring)).symm
  map_mul' R S := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rcases p with ⟨a, c⟩
    let fR : RelWeightedKA X BoolSemiring :=
      ⟨fun q ↦ if q ∈ R.rel then 1 else 0⟩
    let fS : RelWeightedKA X BoolSemiring :=
      ⟨fun q ↦ if q ∈ S.rel then 1 else 0⟩
    change (if (a, c) ∈ R.rel.comp S.rel then (1 : BoolSemiring) else 0) = (fR * fS) (a, c)
    rw [RelWeightedKA.mul_apply_eq fR fS a c]
    by_cases h : (a, c) ∈ R.rel.comp S.rel
    · rcases h with ⟨b, hab, hbc⟩
      have hle : (1 : BoolSemiring) ≤ ⨆ u : X, fR (a, u) * fS (u, c) :=
        le_iSup_of_le b (by
          change (1 : BoolSemiring) ≤ (if (a, b) ∈ R.rel then 1 else 0) *
            (if (b, c) ∈ S.rel then 1 else 0)
          simp [hab, hbc])
      have heq : (⨆ u : X, fR (a, u) * fS (u, c)) = 1 :=
        le_antisymm (boolSemiring_top_eq_one ▸ le_top) hle
      rw [heq]
      have hmem : (a, c) ∈ R.rel.comp S.rel := ⟨b, hab, hbc⟩
      simp [hmem]
    · have hle : (⨆ u : X, fR (a, u) * fS (u, c)) ≤ 0 := by
        refine iSup_le fun u ↦ ?_
        change (if (a, u) ∈ R.rel then (1 : BoolSemiring) else 0) *
          (if (u, c) ∈ S.rel then 1 else 0) ≤ 0
        by_cases hau : (a, u) ∈ R.rel
        · have huc : (u, c) ∉ S.rel := fun huc ↦ h ⟨u, hau, huc⟩
          simp [hau, huc]
        · simp [hau]
      have heq : (⨆ u : X, fR (a, u) * fS (u, c)) = 0 :=
        le_antisymm hle (boolSemiring_bot_eq_zero ▸ bot_le)
      rw [heq]
      simp [h]

private theorem relKAToBoolCartRingHom_apply {X : Type u} [Nonempty X] (R : RelKA X) (a b : X) :
    relKAToBoolCartRingHom X R (a, b) =
      @ite _ ((a, b) ∈ R.rel) (Classical.propDecidable _) 1 0 := rfl

/-- Remark at `main.tex:455`: `Rel_X` is isomorphic as a KAT to `Bo^{Cart_X}`. -/
noncomputable def relKA_equiv_boolCart (X : Type u) [Nonempty X] :
    KATEquiv (RelKA X) (PartialSemigroupFun (cartPartialSemigroup X) BoolSemiring) where
  toFun := relKAToBoolCartRingHom X
  invFun f := ⟨{p | f p = 1}⟩
  left_inv R := by
    classical
    ext ⟨a, b⟩
    change relKAToBoolCartRingHom X R (a, b) = 1 ↔ (a, b) ∈ R.rel
    rw [relKAToBoolCartRingHom_apply]
    by_cases h : (a, b) ∈ R.rel <;> simp [h, boolSemiring_one_ne_zero.symm]
  right_inv f := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rcases p with ⟨a, b⟩
    change relKAToBoolCartRingHom X ⟨{q | f q = 1}⟩ (a, b) = f (a, b)
    rw [relKAToBoolCartRingHom_apply]
    rcases boolSemiring_eq_zero_or_one (f (a, b)) with h0 | h1
    · simp [h0, boolSemiring_one_ne_zero.symm]
    · simp [h1]
  map_add' R S := (relKAToBoolCartRingHom X).map_add R S
  map_mul' R S := (relKAToBoolCartRingHom X).map_mul R S
  map_kstar' R := by
    classical
    let e := relKAToBoolCartRingHom X
    apply PartialSemigroupFun.ext
    intro p
    rcases p with ⟨a, b⟩
    have hk := PartialSemigroupFun.kstar_apply (P := cartPartialSemigroup X) (e R) (a, b)
    change e (⨆ n : ℕ, R ^ n) (a, b) = (e R)∗ (a, b)
    rw [hk, relKAToBoolCartRingHom_apply, RelKA.iSup_rel]
    have hpow : ∀ n : ℕ, (e R ^ n) (a, b) = e (R ^ n) (a, b) := fun n ↦ by rw [← map_pow]
    simp_rw [hpow]
    by_cases h : (a, b) ∈ ⋃ n : ℕ, (R ^ n).rel
    · rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      have hle : (1 : BoolSemiring) ≤ ⨆ k : ℕ, e (R ^ k) (a, b) :=
        le_iSup_of_le n (by rw [relKAToBoolCartRingHom_apply]; simp [hn])
      have heq : (⨆ k : ℕ, e (R ^ k) (a, b)) = 1 :=
        le_antisymm (boolSemiring_top_eq_one ▸ le_top) hle
      rw [heq]; simp [h]
    · have hle : (⨆ k : ℕ, e (R ^ k) (a, b)) ≤ 0 := by
        refine iSup_le fun k ↦ ?_
        have hk' : (a, b) ∉ (R ^ k).rel := fun hk' ↦ h (Set.mem_iUnion.mpr ⟨k, hk'⟩)
        rw [relKAToBoolCartRingHom_apply]; simp [hk']
      have heq : (⨆ k : ℕ, e (R ^ k) (a, b)) = 0 :=
        le_antisymm hle (boolSemiring_bot_eq_zero ▸ bot_le)
      rw [heq]; simp [h]
  mem_tests_iff' R := by
    classical
    rw [PartialSemigroupFun.mem_tests_iff]
    constructor
    · intro hR
      refine ⟨fun _ ↦ boolSemiring_eq_zero_or_one _, fun p hp ↦ ?_⟩
      rcases p with ⟨a, b⟩
      rw [relKAToBoolCartRingHom_apply]
      have hnot : (a, b) ∉ R.rel := fun h ↦ hp (hR h)
      simp [hnot]
    · rintro ⟨_, hzero⟩ ⟨a, b⟩ hp
      by_contra hnot
      have hz := hzero (a, b) hnot
      rw [relKAToBoolCartRingHom_apply] at hz
      simp [hp] at hz
  map_compl' R := by
    classical
    apply PartialSemigroupFun.ext
    intro p
    rcases p with ⟨a, b⟩
    have hmem : relKAToBoolCartRingHom X R.1 ∈ KleeneAlgebraWithTests.tests := by
      rw [PartialSemigroupFun.mem_tests_iff]
      refine ⟨fun _ ↦ boolSemiring_eq_zero_or_one _, fun q hq ↦ ?_⟩
      rcases q with ⟨x, y⟩
      rw [relKAToBoolCartRingHom_apply]
      have hnot : (x, y) ∉ R.1.rel := fun h ↦ hq (R.2 h)
      simp [hnot]
    have hc := PartialSemigroupFun.compl_apply (P := cartPartialSemigroup X)
      ⟨relKAToBoolCartRingHom X R.1, hmem⟩ (a, b)
    change relKAToBoolCartRingHom X ⟨SetRel.id \ R.1.rel⟩ (a, b) =
      (KleeneAlgebraWithTests.tests.compl ⟨relKAToBoolCartRingHom X R.1, hmem⟩ :
        RelWeightedKA X BoolSemiring) (a, b)
    rw [hc, relKAToBoolCartRingHom_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      refine h2 ⟨h1.1, ?_⟩
      change relKAToBoolCartRingHom X R.1 (a, b) ≠ 1
      rw [relKAToBoolCartRingHom_apply]
      simp [h1.2, boolSemiring_one_ne_zero.symm]
    · exfalso
      refine h1 ⟨h2.1, fun hR ↦ h2.2 ?_⟩
      change relKAToBoolCartRingHom X R.1 (a, b) = 1
      rw [relKAToBoolCartRingHom_apply]
      simp [hR]
    · rfl

/-- Example 3(2) (`main.tex:296-305`): the Kleene algebra `Reg_Δ` of regular languages over an
alphabet `Δ`, built directly on Mathlib's `Language Δ` and `RegularExpression Δ`. -/
@[ext]
structure RegLang (Δ : Type u) : Type u where
  /-- Underlying formal language in `Language Δ`. -/
  lang : Language Δ
  /-- Witness that `lang` is regular (`∃ r : RegularExpression Δ, r.matches' = lang`). -/
  isRegular : ∃ r : RegularExpression Δ, r.matches' = lang

namespace RegLang

variable {Δ : Type u}

instance : Zero (RegLang Δ) := ⟨⟨0, ⟨0, RegularExpression.matches'_zero⟩⟩⟩
instance : One (RegLang Δ) := ⟨⟨1, ⟨1, RegularExpression.matches'_epsilon⟩⟩⟩
instance : Add (RegLang Δ) :=
  ⟨fun L M ↦ ⟨L.lang + M.lang, by
    rcases L.isRegular with ⟨r, hr⟩
    rcases M.isRegular with ⟨s, hs⟩
    exact ⟨r + s, by rw [RegularExpression.matches'_add, hr, hs]⟩⟩⟩
instance : Mul (RegLang Δ) :=
  ⟨fun L M ↦ ⟨L.lang * M.lang, by
    rcases L.isRegular with ⟨r, hr⟩
    rcases M.isRegular with ⟨s, hs⟩
    exact ⟨r * s, by rw [RegularExpression.matches'_mul, hr, hs]⟩⟩⟩
instance : KStar (RegLang Δ) :=
  ⟨fun L ↦ ⟨L.lang∗, by
    rcases L.isRegular with ⟨r, hr⟩
    exact ⟨r.star, by rw [RegularExpression.matches'_star, hr]⟩⟩⟩

/-- Embed a single letter `a : Δ` as the regular language `{[a]}`. -/
def char (a : Δ) : RegLang Δ :=
  ⟨{[a]}, ⟨.char a, RegularExpression.matches'_char a⟩⟩

instance : KleeneAlgebra (RegLang Δ) where
  add_assoc _ _ _ := RegLang.ext (add_assoc _ _ _)
  zero_add _ := RegLang.ext (zero_add _)
  add_zero _ := RegLang.ext (add_zero _)
  add_comm _ _ := RegLang.ext (add_comm _ _)
  nsmul := nsmulRec
  mul_assoc _ _ _ := RegLang.ext (mul_assoc _ _ _)
  one_mul _ := RegLang.ext (one_mul _)
  mul_one _ := RegLang.ext (mul_one _)
  left_distrib _ _ _ := RegLang.ext (left_distrib _ _ _)
  right_distrib _ _ _ := RegLang.ext (right_distrib _ _ _)
  zero_mul _ := RegLang.ext (zero_mul _)
  mul_zero _ := RegLang.ext (mul_zero _)
  le L M := L.lang ≤ M.lang
  lt L M := L.lang < M.lang
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := RegLang.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup L M := L + M
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  bot := 0
  bot_le _ := bot_le
  add_eq_sup _ _ := rfl
  one_le_kstar _ := one_le_kstar
  mul_kstar_le_kstar _ := mul_kstar_le_kstar
  kstar_mul_le_kstar _ := kstar_mul_le_kstar
  mul_kstar_le_self _ _ := mul_kstar_le_self
  kstar_mul_le_self _ _ := kstar_mul_le_self

@[simp] theorem zero_lang : (0 : RegLang Δ).lang = 0 := by rfl
@[simp] theorem one_lang : (1 : RegLang Δ).lang = 1 := by rfl
@[simp] theorem add_lang (L M : RegLang Δ) : (L + M).lang = L.lang + M.lang := by rfl
@[simp] theorem mul_lang (L M : RegLang Δ) : (L * M).lang = L.lang * M.lang := by rfl
@[simp] theorem kstar_lang (L : RegLang Δ) : L∗.lang = L.lang∗ := by rfl

@[simp]
theorem pow_lang (L : RegLang Δ) (n : ℕ) : (L ^ n).lang = L.lang ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_lang]
  | succ n ih => rw [pow_succ, pow_succ, mul_lang, ih]

/-- Example 3(2) (`main.tex:296-305`): `Reg_Δ` is a `*`-continuous Kleene algebra. -/
instance : StarContinuousKleeneAlgebra (RegLang Δ) where
  mul_kstar_mul_isLUB x y z := by
    have hlang : x.lang * y.lang∗ * z.lang = ⨆ n : ℕ, x.lang * y.lang ^ n * z.lang := by
      rw [Language.kstar_eq_iSup_pow, Language.mul_iSup, Language.iSup_mul]
    constructor
    · rintro _ ⟨n, rfl⟩
      change (x * y ^ n * z).lang ≤ (x * y∗ * z).lang
      rw [mul_lang, mul_lang, pow_lang, mul_lang, mul_lang, kstar_lang, hlang]
      exact le_iSup (fun k : ℕ ↦ x.lang * y.lang ^ k * z.lang) n
    · intro u hu
      change (x * y∗ * z).lang ≤ u.lang
      rw [mul_lang, mul_lang, kstar_lang, hlang]
      refine iSup_le fun n ↦ ?_
      have hnu : (x * y ^ n * z).lang ≤ u.lang := hu ⟨n, rfl⟩
      simpa only [mul_lang, pow_lang] using hnu

end RegLang

/-- Example 4(3) (`main.tex:324-341`): the `*`-continuous Kleene algebra with tests of guarded
languages `G_{A,T} = (2^{GS_{A,T}}, 2^{1_A}, ∪, ⋄, *, ⁻, 1_A, ∅)`. -/
@[ext]
structure GuardedLang (A : Type u) (T : Type v) : Type (max u v) where
  /-- Underlying set of guarded strings over `(A, T)`. -/
  carrier : Set (GuardedString A T)

namespace GuardedLang

variable {A : Type u} {T : Type v}

noncomputable instance : CompleteLattice (GuardedLang A T) where
  le L M := L.carrier ⊆ M.carrier
  lt L M := L.carrier ⊂ M.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := GuardedLang.ext (Set.Subset.antisymm h1 h2)
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans (by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 ↦ h2 (Set.Subset.antisymm h1 h3)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 ↦ h2 (h3 ▸ Set.Subset.rfl)⟩)
  sup L M := ⟨L.carrier ∪ M.carrier⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf L M := ⟨L.carrier ∩ M.carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup s := ⟨⋃ L ∈ s, L.carrier⟩
  sInf s := ⟨⋂ L ∈ s, L.carrier⟩
  isLUB_sSup s :=
    ⟨fun L hL ↦ Set.subset_biUnion_of_mem hL,
     fun _ hU ↦ Set.iUnion₂_subset fun _ hL ↦ hU hL⟩
  isGLB_sInf s :=
    ⟨fun L hL ↦ Set.biInter_subset_of_mem hL,
     fun _ hL ↦ Set.subset_iInter₂ fun _ hL' ↦ hL hL'⟩
  bot := ⟨∅⟩
  top := ⟨Set.univ⟩
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _

instance : Zero (GuardedLang A T) := ⟨⟨∅⟩⟩
instance : One (GuardedLang A T) := ⟨⟨{s | s.IsAtom}⟩⟩
instance : Add (GuardedLang A T) := ⟨fun L M ↦ ⟨L.carrier ∪ M.carrier⟩⟩
instance : Mul (GuardedLang A T) :=
  ⟨fun L M ↦ ⟨{s | ∃ x ∈ L.carrier, ∃ y ∈ M.carrier,
    (guardedPartialSemigroup A T).MulEq x y s}⟩⟩

@[simp] theorem zero_carrier : (0 : GuardedLang A T).carrier = ∅ := by rfl
@[simp] theorem one_carrier : (1 : GuardedLang A T).carrier = {s | s.IsAtom} := by rfl
@[simp] theorem add_carrier (L M : GuardedLang A T) :
    (L + M).carrier = L.carrier ∪ M.carrier := by rfl
theorem mem_mul_carrier (L M : GuardedLang A T) (s : GuardedString A T) :
    s ∈ (L * M).carrier ↔
      ∃ x ∈ L.carrier, ∃ y ∈ M.carrier, (guardedPartialSemigroup A T).MulEq x y s := Iff.rfl
@[simp] theorem sSup_carrier (s : Set (GuardedLang A T)) :
    (sSup s).carrier = ⋃ L ∈ s, L.carrier := by rfl
@[simp] theorem iSup_carrier {ι : Sort*} (f : ι → GuardedLang A T) :
    (⨆ i, f i).carrier = ⋃ i, (f i).carrier := by
  change (sSup (Set.range f)).carrier = ⋃ i, (f i).carrier
  rw [sSup_carrier]
  ext s
  simp

instance : Semiring (GuardedLang A T) where
  add_assoc _ _ _ := GuardedLang.ext (Set.union_assoc _ _ _)
  zero_add _ := GuardedLang.ext (Set.empty_union _)
  add_zero _ := GuardedLang.ext (Set.union_empty _)
  add_comm _ _ := GuardedLang.ext (Set.union_comm _ _)
  nsmul := nsmulRec
  mul_assoc L M N := by
    ext s
    simp only [mem_mul_carrier]
    constructor
    · rintro ⟨u, ⟨x, hx, y, hy, hxy⟩, z, hz, huz⟩
      obtain ⟨v, hyv, hxv⟩ :=
        ((guardedPartialSemigroup A T).mulEq_assoc_iff x y z s).mp ⟨u, hxy, huz⟩
      exact ⟨x, hx, v, ⟨y, hy, z, hz, hyv⟩, hxv⟩
    · rintro ⟨x, hx, v, ⟨y, hy, z, hz, hyv⟩, hxv⟩
      obtain ⟨u, hxy, huz⟩ :=
        ((guardedPartialSemigroup A T).mulEq_assoc_iff x y z s).mpr ⟨v, hyv, hxv⟩
      exact ⟨u, ⟨x, hx, y, hy, hxy⟩, z, hz, huz⟩
  one_mul L := by
    ext s
    simp only [mem_mul_carrier, one_carrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, ⟨hxy, hmul⟩⟩
      have hyx : y = s := ((guardedPartialSemigroup A T).mul_left_id hxy hx).symm.trans hmul
      rwa [← hyx]
    · intro hs
      obtain ⟨x, hxI, hxs⟩ := (guardedPartialSemigroup A T).exists_left_id s
      exact ⟨x, hxI, s, hs, ⟨hxs, (guardedPartialSemigroup A T).mul_left_id hxs hxI⟩⟩
  mul_one L := by
    ext s
    simp only [mem_mul_carrier, one_carrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, ⟨hxy, hmul⟩⟩
      have hxs : x = s := ((guardedPartialSemigroup A T).mul_right_id hxy hy).symm.trans hmul
      rwa [← hxs]
    · intro hs
      obtain ⟨y, hyI, hsy⟩ := (guardedPartialSemigroup A T).exists_right_id s
      exact ⟨s, hs, y, hyI, ⟨hsy, (guardedPartialSemigroup A T).mul_right_id hsy hyI⟩⟩
  left_distrib L M N := by
    ext s
    simp only [mem_mul_carrier, add_carrier, Set.mem_union]
    constructor
    · rintro ⟨x, hx, y, hy | hy, hxy⟩
      · exact Or.inl ⟨x, hx, y, hy, hxy⟩
      · exact Or.inr ⟨x, hx, y, hy, hxy⟩
    · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
      · exact ⟨x, hx, y, Or.inl hy, hxy⟩
      · exact ⟨x, hx, y, Or.inr hy, hxy⟩
  right_distrib L M N := by
    ext s
    simp only [mem_mul_carrier, add_carrier, Set.mem_union]
    constructor
    · rintro ⟨x, hx | hx, y, hy, hxy⟩
      · exact Or.inl ⟨x, hx, y, hy, hxy⟩
      · exact Or.inr ⟨x, hx, y, hy, hxy⟩
    · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
      · exact ⟨x, Or.inl hx, y, hy, hxy⟩
      · exact ⟨x, Or.inr hx, y, hy, hxy⟩
  zero_mul L := by
    ext s
    simp only [mem_mul_carrier, zero_carrier, Set.mem_empty_iff_false, false_and, exists_false]
  mul_zero L := by
    ext s
    simp only [mem_mul_carrier, zero_carrier, Set.mem_empty_iff_false, false_and, exists_false,
      and_false]

noncomputable instance : CompleteIdemSemiring (GuardedLang A T) where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib L s := by
    ext x
    simp only [mem_mul_carrier, sSup_carrier, iSup_carrier, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, ⟨M, hMs, hb⟩, hab⟩
      exact ⟨M, hMs, a, ha, b, hb, hab⟩
    · rintro ⟨M, hMs, a, ha, b, hb, hab⟩
      exact ⟨a, ha, b, ⟨M, hMs, hb⟩, hab⟩
  sSup_mul_distrib s M := by
    ext x
    simp only [mem_mul_carrier, sSup_carrier, iSup_carrier, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ⟨L, hLs, ha⟩, b, hb, hab⟩
      exact ⟨L, hLs, a, ha, b, hb, hab⟩
    · rintro ⟨L, hLs, a, ha, b, hb, hab⟩
      exact ⟨a, ⟨L, hLs, ha⟩, b, hb, hab⟩

noncomputable instance : KStar (GuardedLang A T) := ⟨CompleteIdemSemiring.kstar⟩

noncomputable instance : StarContinuousKleeneAlgebra (GuardedLang A T) :=
  starContinuousKleeneAlgebraOfComplete (GuardedLang A T) (fun _ ↦ rfl)

/-- Example 4(3) (`main.tex:336-341`): `G_{A,T}` is a `*`-continuous KAT. -/
noncomputable instance : StarContinuousKAT (GuardedLang A T) where
  tests :=
    { carrier := {L | L.carrier ⊆ {s | s.IsAtom}}
      zero_mem' := Set.empty_subset _
      one_mem' := Set.Subset.rfl
      add_mem' := fun h1 h2 ↦ Set.union_subset h1 h2
      mul_mem' := fun {L M} hL hM s ⟨x, hx, y, hy, ⟨hxy, hmul⟩⟩ ↦ by
        rw [← hmul]
        exact (guardedPartialSemigroup A T).id_mul_id (hL hx) (hM hy) hxy
      compl := fun L ↦ ⟨⟨{s | s.IsAtom} \ L.1.carrier⟩, Set.sdiff_subset⟩
      le_one' := fun h ↦ h
      mul_comm' := fun {L M} hL hM ↦ by
        ext s
        simp only [mem_mul_carrier]
        constructor
        · rintro ⟨x, hx, y, hy, ⟨hxy, hmul⟩⟩
          have heq := (guardedPartialSemigroup A T).eq_of_id_D (hL hx) (hM hy) hxy
          have hxs : x = s :=
            ((guardedPartialSemigroup A T).mul_right_id hxy (hM hy)).symm.trans hmul
          subst heq hxs
          exact ⟨x, hy, x, hx, (guardedPartialSemigroup A T).id_mul_self (hL hx)⟩
        · rintro ⟨x, hx, y, hy, ⟨hxy, hmul⟩⟩
          have heq := (guardedPartialSemigroup A T).eq_of_id_D (hM hx) (hL hy) hxy
          have hxs : x = s :=
            ((guardedPartialSemigroup A T).mul_right_id hxy (hL hy)).symm.trans hmul
          subst heq hxs
          exact ⟨x, hy, x, hx, (guardedPartialSemigroup A T).id_mul_self (hM hx)⟩
      mul_compl' := fun L ↦ by
        ext s
        simp only [mem_mul_carrier, zero_carrier, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx, y, ⟨hyI, hynot⟩, ⟨hxy, _⟩⟩
        have heq := (guardedPartialSemigroup A T).eq_of_id_D (L.2 hx) hyI hxy
        exact hynot (heq ▸ hx)
      add_compl' := fun L ↦ by
        ext s
        simp only [add_carrier, one_carrier, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact L.2 h
          · exact h
        · intro h
          by_cases hs : s ∈ L.1.carrier
          · exact Or.inl hs
          · exact Or.inr ⟨h, hs⟩ }

end GuardedLang

private noncomputable def guardedLangToBoolRingHom (A : Type u) (T : Type v) :
    GuardedLang A T →+* PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring where
  toFun L := ⟨fun s ↦ @ite _ (s ∈ L.carrier) (Classical.propDecidable _) 1 0⟩
  map_zero' := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    rw [PartialSemigroupFun.mk_apply, PartialSemigroupFun.zero_apply, GuardedLang.zero_carrier]
    have hnot : (s : GuardedString A T) ∉ (∅ : Set (GuardedString A T)) := Set.notMem_empty s
    simp [hnot]
  map_one' := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    rw [PartialSemigroupFun.mk_apply, GuardedLang.one_carrier]
    let t : GuardedString A T := s
    change (if t ∈ {u : GuardedString A T | u.IsAtom} then (1 : BoolSemiring) else 0) =
      (1 : PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring) s
    by_cases h : t.IsAtom
    · have hm : s ∈ (guardedPartialSemigroup A T).I := h
      rw [PartialSemigroupFun.one_apply_of_mem hm]
      simp [h]
    · have hm : s ∉ (guardedPartialSemigroup A T).I := h
      rw [PartialSemigroupFun.one_apply_of_notMem hm]
      simp [h]
  map_add' L M := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    rw [PartialSemigroupFun.add_apply, PartialSemigroupFun.mk_apply,
      PartialSemigroupFun.mk_apply, PartialSemigroupFun.mk_apply, GuardedLang.add_carrier]
    by_cases hL : (s : GuardedString A T) ∈ L.carrier <;>
      by_cases hM : (s : GuardedString A T) ∈ M.carrier
    · have hU : (s : GuardedString A T) ∈ L.carrier ∪ M.carrier := Or.inl hL
      simp [hU, hL, hM]
    · have hU : (s : GuardedString A T) ∈ L.carrier ∪ M.carrier := Or.inl hL
      simp [hU, hL, hM]
    · have hU : (s : GuardedString A T) ∈ L.carrier ∪ M.carrier := Or.inr hM
      simp [hU, hL, hM]
    · have hU : (s : GuardedString A T) ∉ L.carrier ∪ M.carrier := fun h ↦ h.elim hL hM
      simp [hU, hL, hM]
  map_mul' L M := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    let t : GuardedString A T := s
    let fL : PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring :=
      ⟨fun u ↦ if u ∈ L.carrier then 1 else 0⟩
    let fM : PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring :=
      ⟨fun u ↦ if u ∈ M.carrier then 1 else 0⟩
    change (if t ∈ (L * M).carrier then (1 : BoolSemiring) else 0) = (fL * fM) s
    rw [PartialSemigroupFun.mul_apply (P := guardedPartialSemigroup A T) fL fM s]
    by_cases h : t ∈ (L * M).carrier
    · rcases h with ⟨y, hy, z, hz, hyz⟩
      have hle : (1 : BoolSemiring) ≤
          ⨆ (y) (z) (_ : (guardedPartialSemigroup A T).MulEq y z s), fL y * fM z :=
        le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz (by
          change (1 : BoolSemiring) ≤ (if y ∈ L.carrier then 1 else 0) *
            (if z ∈ M.carrier then 1 else 0)
          simp [hy, hz])))
      have heq : (⨆ (y) (z) (_ : (guardedPartialSemigroup A T).MulEq y z s), fL y * fM z) = 1 :=
        le_antisymm (boolSemiring_top_eq_one ▸ le_top) hle
      rw [heq]
      have hmem : t ∈ (L * M).carrier := ⟨y, hy, z, hz, hyz⟩
      simp [hmem]
    · have hle : (⨆ (y) (z) (_ : (guardedPartialSemigroup A T).MulEq y z s),
          fL y * fM z) ≤ 0 := by
        refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        change (if y ∈ L.carrier then (1 : BoolSemiring) else 0) *
          (if z ∈ M.carrier then 1 else 0) ≤ 0
        by_cases hy : y ∈ L.carrier
        · have hz : z ∉ M.carrier := fun hz ↦ h ⟨y, hy, z, hz, hyz⟩
          simp [hy, hz]
        · simp [hy]
      have heq : (⨆ (y) (z) (_ : (guardedPartialSemigroup A T).MulEq y z s),
          fL y * fM z) = 0 :=
        le_antisymm hle (boolSemiring_bot_eq_zero ▸ bot_le)
      rw [heq]; simp [h]

private theorem guardedLangToBoolRingHom_apply {A : Type u} {T : Type v}
    (L : GuardedLang A T) (s : GuardedString A T) :
    guardedLangToBoolRingHom A T L s =
      @ite _ (s ∈ L.carrier) (Classical.propDecidable _) 1 0 := rfl

/-- Remark at `main.tex:455`: `G_{A,T}` is isomorphic as a KAT to `Bo^{Gu_{A,T}}`. -/
noncomputable def guardedLang_equiv_boolGuarded (A : Type u) (T : Type v) :
    KATEquiv (GuardedLang A T)
      (PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring) where
  toFun := guardedLangToBoolRingHom A T
  invFun f := ⟨{s | f s = 1}⟩
  left_inv L := by
    classical
    ext s
    change guardedLangToBoolRingHom A T L s = 1 ↔ s ∈ L.carrier
    rw [guardedLangToBoolRingHom_apply]
    by_cases h : s ∈ L.carrier <;> simp [h, boolSemiring_one_ne_zero.symm]
  right_inv f := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    let t : GuardedString A T := s
    change guardedLangToBoolRingHom A T ⟨{u | f u = 1}⟩ t = f t
    rw [guardedLangToBoolRingHom_apply]
    rcases boolSemiring_eq_zero_or_one (f t) with h0 | h1
    · simp [h0, boolSemiring_one_ne_zero.symm]
    · simp [h1]
  map_add' L M := (guardedLangToBoolRingHom A T).map_add L M
  map_mul' L M := (guardedLangToBoolRingHom A T).map_mul L M
  map_kstar' L := by
    classical
    let e := guardedLangToBoolRingHom A T
    apply PartialSemigroupFun.ext
    intro s
    let t : GuardedString A T := s
    have hk := PartialSemigroupFun.kstar_apply (P := guardedPartialSemigroup A T) (e L) s
    change e (⨆ n : ℕ, L ^ n) t = (e L)∗ s
    rw [hk, guardedLangToBoolRingHom_apply, GuardedLang.iSup_carrier]
    have hpow : ∀ n : ℕ, (e L ^ n) s = e (L ^ n) t := fun n ↦ by rw [← map_pow]
    simp_rw [hpow]
    by_cases h : t ∈ ⋃ n : ℕ, (L ^ n).carrier
    · rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      have hle : (1 : BoolSemiring) ≤ ⨆ k : ℕ, e (L ^ k) t :=
        le_iSup_of_le n (by rw [guardedLangToBoolRingHom_apply]; simp [hn])
      have heq : (⨆ k : ℕ, e (L ^ k) t) = 1 :=
        le_antisymm (boolSemiring_top_eq_one ▸ le_top) hle
      rw [heq]; simp [h]
    · have hle : (⨆ k : ℕ, e (L ^ k) t) ≤ 0 := by
        refine iSup_le fun k ↦ ?_
        have hk' : t ∉ (L ^ k).carrier := fun hk' ↦ h (Set.mem_iUnion.mpr ⟨k, hk'⟩)
        rw [guardedLangToBoolRingHom_apply]; simp [hk']
      have heq : (⨆ k : ℕ, e (L ^ k) t) = 0 :=
        le_antisymm hle (boolSemiring_bot_eq_zero ▸ bot_le)
      rw [heq]; simp [h]
  mem_tests_iff' L := by
    classical
    rw [PartialSemigroupFun.mem_tests_iff]
    constructor
    · intro hL
      refine ⟨fun _ ↦ boolSemiring_eq_zero_or_one _, fun s hs ↦ ?_⟩
      let t : GuardedString A T := s
      change guardedLangToBoolRingHom A T L t = 0
      rw [guardedLangToBoolRingHom_apply]
      have hnot : t ∉ L.carrier := fun h ↦ hs (hL h)
      simp [hnot]
    · rintro ⟨_, hzero⟩ s hs
      by_contra hnot
      have hz := hzero s hnot
      change guardedLangToBoolRingHom A T L s = 0 at hz
      rw [guardedLangToBoolRingHom_apply] at hz
      simp [hs] at hz
  map_compl' L := by
    classical
    apply PartialSemigroupFun.ext
    intro s
    let t : GuardedString A T := s
    have hmem : guardedLangToBoolRingHom A T L.1 ∈ KleeneAlgebraWithTests.tests := by
      rw [PartialSemigroupFun.mem_tests_iff]
      refine ⟨fun _ ↦ boolSemiring_eq_zero_or_one _, fun u hu ↦ ?_⟩
      let v : GuardedString A T := u
      change guardedLangToBoolRingHom A T L.1 v = 0
      rw [guardedLangToBoolRingHom_apply]
      have hnot : v ∉ L.1.carrier := fun h ↦ hu (L.2 h)
      simp [hnot]
    have hc := PartialSemigroupFun.compl_apply (P := guardedPartialSemigroup A T)
      ⟨guardedLangToBoolRingHom A T L.1, hmem⟩ s
    change guardedLangToBoolRingHom A T ⟨{u | u.IsAtom} \ L.1.carrier⟩ t =
      (KleeneAlgebraWithTests.tests.compl ⟨guardedLangToBoolRingHom A T L.1, hmem⟩ :
        PartialSemigroupFun (guardedPartialSemigroup A T) BoolSemiring) s
    rw [hc, guardedLangToBoolRingHom_apply]
    by_cases hsI : t.IsAtom <;> by_cases hsL : t ∈ L.1.carrier
    · have hm : s ∈ (guardedPartialSemigroup A T).I := hsI
      have h1 : guardedLangToBoolRingHom A T L.1 s = 1 := by
        change guardedLangToBoolRingHom A T L.1 t = 1
        rw [guardedLangToBoolRingHom_apply]; simp [hsL]
      simp [hsI, hsL, hm, h1]
    · have hm : s ∈ (guardedPartialSemigroup A T).I := hsI
      have h0 : guardedLangToBoolRingHom A T L.1 s ≠ 1 := by
        change guardedLangToBoolRingHom A T L.1 t ≠ 1
        rw [guardedLangToBoolRingHom_apply]; simp [hsL, boolSemiring_one_ne_zero.symm]
      simp [hsI, hsL, hm, h0]
    · have hm : s ∉ (guardedPartialSemigroup A T).I := hsI
      simp [hsI, hsL, hm]
    · have hm : s ∉ (guardedPartialSemigroup A T).I := hsI
      simp [hsI, hsL, hm]

/-! ### Example 5: `T^G` and `T^{Cart_X}` (`main.tex:377-409`) -/

/-- Example 5(1) (`main.tex:379-406`): the `*`-continuous KAWT `T^G` of functions
`GS_{A,T} → ℕ∞` into the tropical semiring `TropicalENat`. -/
abbrev TropicalGuarded (A : Type u) (T : Type v) : Type (max u v) :=
  PartialSemigroupFun (guardedPartialSemigroup A T) TropicalENat

namespace TropicalGuarded

/-- Pointwise multiplication in `T^G` evaluated at a guarded string `s`. -/
theorem mul_apply {A : Type u} {T : Type v} (f g : TropicalGuarded A T) (s : GuardedString A T) :
    (f * g) s = ⨆ (y : GuardedString A T) (z : GuardedString A T)
      (_ : (guardedPartialSemigroup A T).MulEq y z s), f y * g z :=
  PartialSemigroupFun.mul_apply (P := guardedPartialSemigroup A T) f g s

/-- Pointwise Kleene star in `T^G` evaluated at a guarded string `s`. -/
theorem kstar_apply {A : Type u} {T : Type v} (f : TropicalGuarded A T) (s : GuardedString A T) :
    f∗ s = ⨆ n : ℕ, (f ^ n) s :=
  PartialSemigroupFun.kstar_apply (P := guardedPartialSemigroup A T) f s

/-- Pointwise test complement in `T^G` evaluated at a guarded string `s`. -/
theorem compl_apply {A : Type u} {T : Type v}
    (f : KleeneAlgebraWithTests.tests (K := TropicalGuarded A T)) (s : GuardedString A T) :
    (KleeneAlgebraWithTests.tests.compl f : TropicalGuarded A T) s =
      @ite _ (s.IsAtom ∧ f.1 s ≠ 1) (Classical.propDecidable _) 1 0 :=
  PartialSemigroupFun.compl_apply (P := guardedPartialSemigroup A T) f s

end TropicalGuarded

/-- Example 5(2) (`main.tex:408`): the `*`-continuous KAWT `T^{Cart_X}` combining the tropical
semiring `T` and `Rel_X`. -/
abbrev TropicalRel (X : Type u) [Nonempty X] : Type u :=
  PartialSemigroupFun (cartPartialSemigroup X) TropicalENat

/-- The crisp subalgebra `{0^ℕ, ∞}^{GS}` of `T^G` (Example 5(1), `main.tex:406`). -/
@[ext]
structure TropicalGuardedCrisp (A : Type u) (T : Type v) : Type (max u v) where
  /-- Underlying function in `T^G`. -/
  toTG : TropicalGuarded A T
  /-- Every value lies in `{0, 1}` (i.e. `{∞, 0^ℕ}` in `ℕ∞`). -/
  isCrisp : ∀ s, toTG s = 0 ∨ toTG s = 1

/-- Example 5(1) (`main.tex:406`): the crisp subalgebra `{0^ℕ, ∞}^{GS}` is a *proper*
subalgebra of `T^G` (the constant-`1` weight function does not take values in `{0^ℕ, ∞}`). -/
theorem tropicalGuarded_crisp_proper (A : Type u) (T : Type v) :
    ∃ f : TropicalGuarded A T, ¬ (∀ s, f s = 0 ∨ f s = 1) := by
  refine ⟨⟨fun _ ↦ TropicalENat.ofNat 1⟩, ?_⟩
  intro h
  rcases h (GuardedString.ofAtom fun _ ↦ false) with h0 | h1
  · exact TropicalENat.ofNat_ne_zero 1 h0
  · have := TropicalENat.ofNat_inj.mp (h1.trans TropicalENat.ofNat_zero.symm)
    exact Nat.one_ne_zero this

namespace TropicalGuardedCrisp

variable {A : Type u} {T : Type v}

private theorem mul_isCrisp (f g : TropicalGuardedCrisp A T) (s : GuardedString A T) :
    (f.toTG * g.toTG) s = 0 ∨ (f.toTG * g.toTG) s = 1 := by
  rw [TropicalGuarded.mul_apply]
  by_cases h : ∃ y z, (guardedPartialSemigroup A T).MulEq y z s ∧ f.toTG y = 1 ∧ g.toTG z = 1
  · rcases h with ⟨y, z, hyz, hy, hz⟩
    right
    apply le_antisymm (TropicalENat.le_one _)
    refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
    rw [hy, hz, mul_one]
  · left
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
    rcases f.isCrisp y with hy | hy
    · rw [hy, zero_mul]
    · rcases g.isCrisp z with hz | hz
      · rw [hz, mul_zero]
      · exact absurd ⟨y, z, hyz, hy, hz⟩ h

private theorem kstar_isCrisp (f : TropicalGuardedCrisp A T) (s : GuardedString A T) :
    f.toTG∗ s = 0 ∨ f.toTG∗ s = 1 := by
  have hpow : ∀ n : ℕ, ∀ t, (f.toTG ^ n) t = 0 ∨ (f.toTG ^ n) t = 1 := by
    intro n
    induction n with
    | zero =>
      intro t
      rw [pow_zero]
      by_cases ht : t ∈ (guardedPartialSemigroup A T).I
      · exact Or.inr (PartialSemigroupFun.one_apply_of_mem ht)
      · exact Or.inl (PartialSemigroupFun.one_apply_of_notMem ht)
    | succ n ih =>
      intro t
      rw [pow_succ]
      exact mul_isCrisp ⟨f.toTG ^ n, ih⟩ f t
  rw [TropicalGuarded.kstar_apply]
  by_cases h : ∃ n : ℕ, (f.toTG ^ n) s = 1
  · rcases h with ⟨n, hn⟩
    right
    apply le_antisymm (TropicalENat.le_one _)
    exact le_iSup_of_le n (hn ▸ le_rfl)
  · left
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun n ↦ ?_
    rcases hpow n s with h0 | h1
    · rw [h0]
    · exact absurd ⟨n, h1⟩ h

noncomputable instance : Zero (TropicalGuardedCrisp A T) := ⟨⟨0, fun _ ↦ Or.inl rfl⟩⟩
noncomputable instance : One (TropicalGuardedCrisp A T) :=
  ⟨⟨1, fun s ↦ by
    by_cases hs : s ∈ (guardedPartialSemigroup A T).I
    · exact Or.inr (PartialSemigroupFun.one_apply_of_mem hs)
    · exact Or.inl (PartialSemigroupFun.one_apply_of_notMem hs)⟩⟩
noncomputable instance : Add (TropicalGuardedCrisp A T) :=
  ⟨fun f g ↦ ⟨f.toTG + g.toTG, fun s ↦ by
    rcases f.isCrisp s with hf | hf <;> rcases g.isCrisp s with hg | hg
    · exact Or.inl (by simp [hf, hg])
    · exact Or.inr (by simp [hf, hg])
    · exact Or.inr (by simp [hf, hg])
    · exact Or.inr (by simp [hf, hg])⟩⟩
noncomputable instance : Mul (TropicalGuardedCrisp A T) :=
  ⟨fun f g ↦ ⟨f.toTG * g.toTG, by exact mul_isCrisp f g⟩⟩
noncomputable instance : KStar (TropicalGuardedCrisp A T) :=
  ⟨fun f ↦ ⟨f.toTG∗, by exact kstar_isCrisp f⟩⟩

noncomputable instance : KleeneAlgebra (TropicalGuardedCrisp A T) where
  add_assoc _ _ _ := TropicalGuardedCrisp.ext (add_assoc _ _ _)
  zero_add _ := TropicalGuardedCrisp.ext (zero_add _)
  add_zero _ := TropicalGuardedCrisp.ext (add_zero _)
  add_comm _ _ := TropicalGuardedCrisp.ext (add_comm _ _)
  nsmul := nsmulRec
  mul_assoc _ _ _ := TropicalGuardedCrisp.ext (mul_assoc _ _ _)
  one_mul _ := TropicalGuardedCrisp.ext (one_mul _)
  mul_one _ := TropicalGuardedCrisp.ext (mul_one _)
  left_distrib _ _ _ := TropicalGuardedCrisp.ext (left_distrib _ _ _)
  right_distrib _ _ _ := TropicalGuardedCrisp.ext (right_distrib _ _ _)
  zero_mul _ := TropicalGuardedCrisp.ext (zero_mul _)
  mul_zero _ := TropicalGuardedCrisp.ext (mul_zero _)
  le f g := f.toTG ≤ g.toTG
  lt f g := f.toTG < g.toTG
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := TropicalGuardedCrisp.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup f g := f + g
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  bot := 0
  bot_le _ := bot_le
  add_eq_sup _ _ := rfl
  one_le_kstar _ := one_le_kstar
  mul_kstar_le_kstar _ := mul_kstar_le_kstar
  kstar_mul_le_kstar _ := kstar_mul_le_kstar
  mul_kstar_le_self _ _ := mul_kstar_le_self
  kstar_mul_le_self _ _ := kstar_mul_le_self

noncomputable instance : KleeneAlgebraWithTests (TropicalGuardedCrisp A T) where
  tests :=
    { carrier := {f | f.toTG ∈ KleeneAlgebraWithTests.tests}
      zero_mem' := KleeneAlgebraWithTests.tests.zero_mem
      one_mem' := KleeneAlgebraWithTests.tests.one_mem
      add_mem' := fun hf hg ↦ KleeneAlgebraWithTests.tests.add_mem hf hg
      mul_mem' := fun hf hg ↦ KleeneAlgebraWithTests.tests.mul_mem hf hg
      compl := fun f ↦
        ⟨⟨(KleeneAlgebraWithTests.tests.compl ⟨f.1.toTG, f.2⟩ : TropicalGuarded A T),
          ((PartialSemigroupFun.mem_tests_iff _).mp
            (KleeneAlgebraWithTests.tests.compl ⟨f.1.toTG, f.2⟩).2).1⟩,
         (KleeneAlgebraWithTests.tests.compl ⟨f.1.toTG, f.2⟩).2⟩
      le_one' := fun hf ↦ KleeneAlgebraWithTests.tests.le_one hf
      mul_comm' := fun hf hg ↦
        TropicalGuardedCrisp.ext (KleeneAlgebraWithTests.tests.mul_comm hf hg)
      mul_compl' := fun f ↦
        TropicalGuardedCrisp.ext (KleeneAlgebraWithTests.tests.mul_compl' ⟨f.1.toTG, f.2⟩)
      add_compl' := fun f ↦
        TropicalGuardedCrisp.ext (KleeneAlgebraWithTests.tests.add_compl' ⟨f.1.toTG, f.2⟩) }

end TropicalGuardedCrisp

/-- Example 5(1) (`main.tex:406`): the crisp subalgebra `{0^ℕ, ∞}^{GS}` of `T^G` is isomorphic
as a KAT to the algebra of guarded languages `G_{A,T}`. -/
noncomputable def tropicalGuarded_crisp_equiv_guardedLang (A : Type u) (T : Type v) :
    KATEquiv (TropicalGuardedCrisp A T) (GuardedLang A T) where
  toFun f := ⟨{s | f.toTG s = 1}⟩
  invFun L :=
    ⟨⟨fun s ↦ @ite _ (s ∈ L.carrier) (Classical.propDecidable _) 1 0⟩, by
      classical
      intro s
      by_cases h : s ∈ L.carrier
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])⟩
  left_inv f := by
    classical
    apply TropicalGuardedCrisp.ext
    apply PartialSemigroupFun.ext
    intro s
    rw [PartialSemigroupFun.mk_apply]
    split_ifs with h
    · exact h.symm
    · rcases f.isCrisp s with h0 | h1
      · exact h0.symm
      · exact absurd h1 h
  right_inv L := by
    classical
    ext s
    change (if s ∈ L.carrier then (1 : TropicalENat) else 0) = 1 ↔ s ∈ L.carrier
    by_cases h : s ∈ L.carrier <;> simp [h]
  map_add' f g := by
    ext s
    change (f.toTG s + g.toTG s = 1) ↔ f.toTG s = 1 ∨ g.toTG s = 1
    rcases f.isCrisp s with hf | hf <;> rcases g.isCrisp s with hg | hg <;>
      simp [hf, hg]
  map_mul' f g := by
    ext s
    change (f.toTG * g.toTG) s = 1 ↔ s ∈ (⟨{t | f.toTG t = 1}⟩ * ⟨{t | g.toTG t = 1}⟩ :
      GuardedLang A T).carrier
    rw [GuardedLang.mem_mul_carrier, TropicalGuarded.mul_apply]
    constructor
    · intro h1
      by_contra hne
      have hle : (⨆ (y : GuardedString A T) (z : GuardedString A T)
          (_ : (guardedPartialSemigroup A T).MulEq y z s),
          f.toTG y * g.toTG z) ≤ 0 := by
        refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        rcases f.isCrisp y with hy | hy
        · rw [hy, zero_mul]
        · rcases g.isCrisp z with hz | hz
          · rw [hz, mul_zero]
          · exact absurd ⟨y, hy, z, hz, hyz⟩ hne
      rw [h1] at hle
      exact TropicalENat.ofNat_ne_zero 0 (TropicalENat.ofNat_zero.trans (le_antisymm hle bot_le))
    · rintro ⟨y, hy, z, hz, hyz⟩
      apply le_antisymm (TropicalENat.le_one _)
      refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
      rw [hy, hz, mul_one]
  map_kstar' f := by
    have hpow : ∀ n : ℕ, (⟨{s | (f ^ n).toTG s = 1}⟩ : GuardedLang A T) =
        (⟨{s | f.toTG s = 1}⟩ : GuardedLang A T) ^ n := by
      intro n
      induction n with
      | zero =>
        ext s
        rw [pow_zero, pow_zero, GuardedLang.one_carrier]
        change (1 : TropicalGuarded A T) s = 1 ↔ s.IsAtom
        by_cases h : s.IsAtom
        · simp [PartialSemigroupFun.one_apply_of_mem (P := guardedPartialSemigroup A T) h, h]
        · simp [PartialSemigroupFun.one_apply_of_notMem (P := guardedPartialSemigroup A T) h, h]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext s
        change ((f ^ n).toTG * f.toTG) s = 1 ↔ _
        rw [GuardedLang.mem_mul_carrier, TropicalGuarded.mul_apply]
        constructor
        · intro h1
          by_contra hne
          have hle : (⨆ (y : GuardedString A T) (z : GuardedString A T)
              (_ : (guardedPartialSemigroup A T).MulEq y z s),
              (f ^ n).toTG y * f.toTG z) ≤ 0 := by
            refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
            rcases (f ^ n).isCrisp y with hy | hy
            · rw [hy, zero_mul]
            · rcases f.isCrisp z with hz | hz
              · rw [hz, mul_zero]
              · exact absurd ⟨y, hy, z, hz, hyz⟩ hne
          rw [h1] at hle
          exact TropicalENat.ofNat_ne_zero 0
            (TropicalENat.ofNat_zero.trans (le_antisymm hle bot_le))
        · rintro ⟨y, hy, z, hz, hyz⟩
          apply le_antisymm (TropicalENat.le_one _)
          refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
          rw [hy, hz, mul_one]
    ext s
    change f.toTG∗ s = 1 ↔ s ∈ (⨆ n : ℕ, (⟨{t | f.toTG t = 1}⟩ : GuardedLang A T) ^ n).carrier
    rw [GuardedLang.iSup_carrier, TropicalGuarded.kstar_apply, Set.mem_iUnion]
    have hpow' : ∀ n : ℕ, (f.toTG ^ n) s = (f ^ n).toTG s := fun n ↦ by
      have heq : f.toTG ^ n = (f ^ n).toTG := by
        induction n with
        | zero => rfl
        | succ k ihk => rw [pow_succ, pow_succ, ihk]; rfl
      rw [heq]
    constructor
    · intro h1
      by_contra hne
      push Not at hne
      have hle : (⨆ n : ℕ, (f.toTG ^ n) s) ≤ 0 := by
        refine iSup_le fun n ↦ ?_
        rw [hpow' n]
        rcases (f ^ n).isCrisp s with h0 | h1'
        · rw [h0]
        · have hn := hne n
          rw [← hpow n] at hn
          exact absurd h1' hn
      rw [h1] at hle
      exact TropicalENat.ofNat_ne_zero 0 (TropicalENat.ofNat_zero.trans (le_antisymm hle bot_le))
    · rintro ⟨n, hn⟩
      rw [← hpow n] at hn
      apply le_antisymm (TropicalENat.le_one _)
      exact le_iSup_of_le n (by rw [hpow' n]; exact hn ▸ le_rfl)
  mem_tests_iff' f := by
    change f.toTG ∈ KleeneAlgebraWithTests.tests ↔ {s | f.toTG s = 1} ⊆ {s | s.IsAtom}
    rw [PartialSemigroupFun.mem_tests_iff_literal]
    exact ⟨fun h _ hs ↦ h.2 _ hs, fun h ↦ ⟨f.isCrisp, fun _ hs ↦ h hs⟩⟩
  map_compl' f := by
    classical
    ext s
    change (KleeneAlgebraWithTests.tests.compl ⟨f.1.toTG, f.2⟩ : TropicalGuarded A T) s = 1 ↔
      s.IsAtom ∧ f.1.toTG s ≠ 1
    rw [TropicalGuarded.compl_apply]
    by_cases hs : s.IsAtom <;> by_cases hf : f.1.toTG s = 1 <;>
      simp [hs, hf]

end Papers.arxiv_2303_00322
