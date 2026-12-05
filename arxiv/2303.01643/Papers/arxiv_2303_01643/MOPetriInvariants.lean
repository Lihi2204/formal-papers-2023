module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01643.Decomposition

/-!
# Classification of Additive Invariants of Monically Open Petri Nets

This module formalizes Section 4.3 of *Additive Invariants of Open Petri Nets* (`arXiv:2303.01643`),
classifying all functors `MOPetri ⥤ BN` (and in particular all additive invariants of monically
open Petri nets):

1. `bodyTypeFunctor` and `lemma_body_type_functor` (Lemma 4.7): for every body type `β`, the
   transition counter `F_β : MOPetri ⥤ BN` is a strong monoidal functor.
2. `IsBoundaryPair`, `mopeApexCard`, `boundaryTypeFunctor`, and `exists_non_monoidal_mope_functor`
   (Lemma 4.8): for any non-decreasing sequences `a, z : ℕ → ℕ` satisfying
   `k * (a 1 + z 1) = a k + z k`, there is a functor `F_{a,z} : MOPetri ⥤ BN` given by
   `(a |S| - a |X|) + (z |S| - z |Y|)`; unlike `OPetri`, not every functor `MOPetri ⥤ BN` is
   monoidal.
3. `lemma_functor_implies_condition_a` and `lemma_functor_implies_condition_b` (Lemma 4.9): every
   functor `F : MOPetri ⥤ BN` satisfies `k * (F(η_1) + F(ε_1)) = F(η_k) + F(ε_k)` and is
   determined on transitionless mope nets by its values on boundary nets.
4. `lemma_moo` (Lemma 4.10): for every functor `F : MOPetri ⥤ BN`, endomorphism `f : X ⟶ X`, and
   finite set `S`, `F(f ⊗ₘ 𝟙 S) = F(f)`.
5. `mopeLinearComb`, `mope_invariant_classification`, and `mope_invariant_classification_unique`
   (Theorem 4.11): every functor `F : MOPetri ⥤ BN` decomposes uniquely as
   `F_{a,z} + ∑_β d_β F_β`.

All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_01643.bodyTypeFunctor`, `lemma_body_type_functor`.
* `Papers.arxiv_2303_01643.IsBoundaryPair`, `mopeApexCard`, `boundaryTypeFunctor`,
  `exists_non_monoidal_mope_functor`.
* `Papers.arxiv_2303_01643.lemma_functor_implies_condition_a`,
  `lemma_functor_implies_condition_b`, `isBoundaryPair_of_functor`.
* `Papers.arxiv_2303_01643.lemma_moo`.
* `Papers.arxiv_2303_01643.mopeLinearComb`, `mope_invariant_classification_eq`,
  `mope_invariant_classification`, `mope_invariant_classification_unique`.

## Source correspondence

* `arXiv:2303.01643` (`04-invariants.tex` §4.3, version compiled
  February 9, 2024):
  - `04-invariants.tex`: `bodyTypeFunctor`,
    `lemma_body_type_functor`.
  - `04-invariants.tex`:
    `IsBoundaryPair`, `boundaryTypeFunctor`.
  - `04-invariants.tex`:
    `lemma_functor_implies_condition_a`, `lemma_functor_implies_condition_b`.
  - `04-invariants.tex`: `lemma_moo`.
  - `04-invariants.tex`: `mopeLinearComb`,
    `mope_invariant_classification`, `mope_invariant_classification_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib PaperLib.FintypeCat
  PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.SingleObjMonoidal

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
private theorem natCard_finObj (n : ℕ) : Nat.card (finObj.{0} n) = n := by
  rw [Nat.card_congr (finObjEquiv.{0} n), Nat.card_fin]

private theorem valAdd_iterate_comp (F : MOPetri ⥤ BN) {X : MOPetri} (g : X ⟶ X) (n : ℕ) :
    F.valAdd (Nat.iterate (fun h ↦ h ≫ g) n (𝟙 X)) = n * F.valAdd g := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, F.valAdd_id, Nat.zero_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', F.valAdd_comp, ih, Nat.succ_mul]

private theorem valAdd_mopeListComp (F : MOPetri ⥤ BN) {S : MOPetri} (gs : List (S ⟶ S)) :
    F.valAdd (mopeListComp gs) = (gs.map F.valAdd).sum := by
  induction gs with
  | nil => rw [mopeListComp_nil, F.valAdd_id, List.map_nil, List.sum_nil]
  | cons g rest ih =>
    rw [mopeListComp_cons, F.valAdd_comp, ih, List.map_cons, List.sum_cons]

/-! ### Part 1: Body-Type Functors (Lemma `lem:body-type-functor`) -/

section BodyTypeFunctor

/-- The body-type counting functor `F_β : MOPetri ⥤ BN` sending each mope net to the number of
transitions in its decorating Petri net of body type `β`. -/
noncomputable def bodyTypeFunctor (β : PetriNet.BodyType) : MOPetri ⥤ BN :=
  Functor.ofValAdd (MOPetri.countBodyType β) (MOPetri.countBodyType_id β)
    (MOPetri.countBodyType_comp β)

theorem bodyTypeFunctor_def (β : PetriNet.BodyType) :
    bodyTypeFunctor β =
      Functor.ofValAdd (MOPetri.countBodyType β) (MOPetri.countBodyType_id β)
        (MOPetri.countBodyType_comp β) := (rfl)

@[simp, grind =] theorem bodyTypeFunctor_valAdd (β : PetriNet.BodyType) {X Y : MOPetri}
    (f : X ⟶ Y) : (bodyTypeFunctor β).valAdd f = MOPetri.countBodyType β f :=
  Functor.valAdd_ofValAdd _ _ _ f

/-- Each body-type counting functor `bodyTypeFunctor β : MOPetri ⥤ BN` is strong monoidal. -/
noncomputable instance instMonoidalBodyTypeFunctor (β : PetriNet.BodyType) :
    (bodyTypeFunctor β).Monoidal :=
  Functor.monoidalOfValAddTensor (bodyTypeFunctor β) fun f g ↦ by
    rw [bodyTypeFunctor_valAdd, bodyTypeFunctor_valAdd, bodyTypeFunctor_valAdd]
    exact MOPetri.countBodyType_tensorHom β f g

/-- **Lemma `lem:body-type-functor`**: for every body type `β`, `bodyTypeFunctor β` is an additive
invariant of monically open Petri nets. -/
theorem lemma_body_type_functor (β : PetriNet.BodyType) :
    mopeIsAdditiveInvariant (bodyTypeFunctor β) :=
  (mopeIsAdditiveInvariant_def _).mpr ⟨instMonoidalBodyTypeFunctor β⟩

/-- Kronecker-delta evaluation of `bodyTypeFunctor β` on canonical body mope nets. -/
theorem bodyTypeFunctor_bodyNet (β β' : PetriNet.BodyType) :
    (bodyTypeFunctor β).valAdd (MOPetri.bodyNet β') = if β = β' then 1 else 0 := by
  rw [bodyTypeFunctor_valAdd]
  exact MOPetri.countBodyType_bodyNet β β'

/-- `bodyTypeFunctor β` evaluates to `1` on `MOPetri.bodyNet β`. -/
theorem bodyTypeFunctor_bodyNet_self (β : PetriNet.BodyType) :
    (bodyTypeFunctor β).valAdd (MOPetri.bodyNet β) = 1 := by
  rw [bodyTypeFunctor_bodyNet, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `bodyTypeFunctor β` vanishes on every transitionless mope net. -/
theorem bodyTypeFunctor_of_isTransitionless (β : PetriNet.BodyType) {X Y : MOPetri} {f : X ⟶ Y}
    (hf : MOPetri.isTransitionless f) : (bodyTypeFunctor β).valAdd f = 0 := by
  rw [bodyTypeFunctor_valAdd]
  exact MOPetri.countBodyType_of_isTransitionless β hf

end BodyTypeFunctor

/-! ### Part 2: Boundary-Type Functors (Lemma `lem:boundary-type-functor`) -/

section BoundaryTypeFunctor

/-- The compatibility condition on sequences `a, z : ℕ → ℕ` in Lemma `lem:boundary-type-functor`
(Equation `eq:az-condition`): both sequences are non-decreasing and satisfy
`k * (a 1 + z 1) = a k + z k` for every `k : ℕ`. -/
def IsBoundaryPair (a z : ℕ → ℕ) : Prop :=
  Monotone a ∧ Monotone z ∧ ∀ k : ℕ, k * (a 1 + z 1) = a k + z k

theorem isBoundaryPair_iff (a z : ℕ → ℕ) :
    IsBoundaryPair a z ↔ Monotone a ∧ Monotone z ∧ ∀ k : ℕ, k * (a 1 + z 1) = a k + z k :=
  Iff.rfl

namespace IsBoundaryPair

theorem a_mono {a z : ℕ → ℕ} (h : IsBoundaryPair a z) : Monotone a := h.1

theorem z_mono {a z : ℕ → ℕ} (h : IsBoundaryPair a z) : Monotone z := h.2.1

theorem sum_eq {a z : ℕ → ℕ} (h : IsBoundaryPair a z) (k : ℕ) :
    k * (a 1 + z 1) = a k + z k := h.2.2 k

theorem a_zero {a z : ℕ → ℕ} (h : IsBoundaryPair a z) : a 0 = 0 := by
  have h0 := h.sum_eq 0
  omega

theorem z_zero {a z : ℕ → ℕ} (h : IsBoundaryPair a z) : z 0 = 0 := by
  have h0 := h.sum_eq 0
  omega

end IsBoundaryPair

/-- Cardinality of the apex (species set) of a monically open Petri net `f : X ⟶ Y`. -/
noncomputable def mopeApexCard {X Y : MOPetri} (f : X ⟶ Y) : ℕ :=
  OPetri.lift (fun P ↦ Nat.card P.cospan.apex)
    (fun _ _ ⟨e⟩ ↦ Nat.card_congr e.cospanIso.equiv) f.hom

private theorem mopeApexCard_eq_lift {X Y : MOPetri} (f : X ⟶ Y) :
    mopeApexCard f =
      OPetri.lift (fun P ↦ Nat.card P.cospan.apex)
        (fun _ _ ⟨e⟩ ↦ Nat.card_congr e.cospanIso.equiv) f.hom := (rfl)

@[simp, grind =] theorem mopeApexCard_mk {X Y : MOPetri}
    (P : OpenPetriRep X.obj.asFintype Y.obj.asFintype) (hP : P.IsMonic) :
    mopeApexCard (MOPetri.mk P hP) = Nat.card P.cospan.apex := by
  rw [mopeApexCard_eq_lift]
  have h : (MOPetri.mk (X := X) (Y := Y) P hP).hom = OPetri.mk P := MOPetri.inclusion_mk P hP
  rw [h, OPetri.lift_mk]

@[simp, grind =] theorem mopeApexCard_id (X : MOPetri) :
    mopeApexCard (𝟙 X) = Nat.card X.obj := (rfl)

/-- For any mope net `f : X ⟶ Y`, the domain cardinality is at most the apex cardinality. -/
theorem natCard_dom_le_mopeApexCard {X Y : MOPetri} (f : X ⟶ Y) :
    Nat.card X.obj ≤ mopeApexCard f := by
  obtain ⟨P, hP, rfl⟩ := MOPetri.exists_mk f
  rw [mopeApexCard_mk]
  exact FintypeCat.natCard_le_of_injective ((OpenPetriRep.isMonic_iff P).mp hP).1

/-- For any mope net `f : X ⟶ Y`, the codomain cardinality is at most the apex cardinality. -/
theorem natCard_cod_le_mopeApexCard {X Y : MOPetri} (f : X ⟶ Y) :
    Nat.card Y.obj ≤ mopeApexCard f := by
  obtain ⟨P, hP, rfl⟩ := MOPetri.exists_mk f
  rw [mopeApexCard_mk]
  exact FintypeCat.natCard_le_of_injective ((OpenPetriRep.isMonic_iff P).mp hP).2

/-- Pushout cardinality formula for composition of mope nets:
`mopeApexCard (f ≫ g) = mopeApexCard f + mopeApexCard g - Nat.card Y.obj`. -/
theorem mopeApexCard_comp {X Y Z : MOPetri} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mopeApexCard (f ≫ g) = mopeApexCard f + mopeApexCard g - Nat.card Y.obj := by
  obtain ⟨P, hP, rfl⟩ := MOPetri.exists_mk f
  obtain ⟨Q, hQ, rfl⟩ := MOPetri.exists_mk g
  rw [MOPetri.mk_comp_mk, mopeApexCard_mk, mopeApexCard_mk, mopeApexCard_mk]
  exact FintypeCat.natCard_pushoutObj_of_injective P.cospan.inr
    ((OpenPetriRep.isMonic_iff Q).mp hQ).1

/-- Apex cardinality of an identity-cospan mope net over `S` is `Nat.card S`. -/
theorem mopeApexCard_of_idCospanRep {S : FintypeCat.{0}} (P : PetriNet S) :
    mopeApexCard (MOPetri.mk (X := MOPetri.of S) (Y := MOPetri.of S)
      (OPetri.idCospanRep P) (OPetri.idCospanRep_isMonic P)) = Nat.card S := by
  rw [mopeApexCard_mk]
  rfl

/-- Apex cardinality of `MOPetri.boundaryEta S` is `Nat.card S`. -/
@[simp, grind =] theorem mopeApexCard_boundaryEta (S : FintypeCat.{0}) :
    mopeApexCard (MOPetri.boundaryEta S) = Nat.card S := by
  rw [mopeApexCard_eq_lift, MOPetri.boundaryEta_hom, OPetri.boundaryEta_eq_mk, OPetri.lift_mk]
  rfl

/-- Apex cardinality of `MOPetri.boundaryEpsilon S` is `Nat.card S`. -/
@[simp, grind =] theorem mopeApexCard_boundaryEpsilon (S : FintypeCat.{0}) :
    mopeApexCard (MOPetri.boundaryEpsilon S) = Nat.card S := by
  rw [mopeApexCard_eq_lift, MOPetri.boundaryEpsilon_hom, OPetri.boundaryEpsilon_eq_mk,
    OPetri.lift_mk]
  rfl

/-- Apex cardinality of `MOPetri.bodyNet β` is `β.card`. -/
@[simp, grind =] theorem mopeApexCard_bodyNet (β : PetriNet.BodyType) :
    mopeApexCard (MOPetri.bodyNet β) = β.card := by
  rw [mopeApexCard_eq_lift, MOPetri.bodyNet_hom, OPetri.bodyNet_def, OPetri.lift_mk]
  exact natCard_finObj β.card

private theorem boundaryTypeVal_id (a z : ℕ → ℕ) (X : MOPetri) :
    (a (mopeApexCard (𝟙 X)) - a (Nat.card X.obj)) +
      (z (mopeApexCard (𝟙 X)) - z (Nat.card X.obj)) = 0 := by
  rw [mopeApexCard_id, Nat.sub_self, Nat.sub_self, add_zero]

private theorem boundaryTypeVal_comp (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    {X Y Z : MOPetri} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a (mopeApexCard (f ≫ g)) - a (Nat.card X.obj)) +
        (z (mopeApexCard (f ≫ g)) - z (Nat.card Z.obj)) =
      ((a (mopeApexCard f) - a (Nat.card X.obj)) + (z (mopeApexCard f) - z (Nat.card Y.obj))) +
        ((a (mopeApexCard g) - a (Nat.card Y.obj)) +
          (z (mopeApexCard g) - z (Nat.card Z.obj))) := by
  rw [mopeApexCard_comp]
  have hx : Nat.card X.obj ≤ mopeApexCard f := natCard_dom_le_mopeApexCard f
  have hy1 : Nat.card Y.obj ≤ mopeApexCard f := natCard_cod_le_mopeApexCard f
  have hy2 : Nat.card Y.obj ≤ mopeApexCard g := natCard_dom_le_mopeApexCard g
  have hz : Nat.card Z.obj ≤ mopeApexCard g := natCard_cod_le_mopeApexCard g
  have hax : a (Nat.card X.obj) ≤ a (mopeApexCard f) := haz.a_mono hx
  have hay : a (Nat.card Y.obj) ≤ a (mopeApexCard g) := haz.a_mono hy2
  have haxc : a (Nat.card X.obj) ≤ a (mopeApexCard f + mopeApexCard g - Nat.card Y.obj) :=
    haz.a_mono (by omega)
  have hzy : z (Nat.card Y.obj) ≤ z (mopeApexCard f) := haz.z_mono hy1
  have hzz : z (Nat.card Z.obj) ≤ z (mopeApexCard g) := haz.z_mono hz
  have hzzc : z (Nat.card Z.obj) ≤ z (mopeApexCard f + mopeApexCard g - Nat.card Y.obj) :=
    haz.z_mono (by omega)
  have hs1 := haz.sum_eq (mopeApexCard f)
  have hs2 := haz.sum_eq (mopeApexCard g)
  have hsy := haz.sum_eq (Nat.card Y.obj)
  have hsc := haz.sum_eq (mopeApexCard f + mopeApexCard g - Nat.card Y.obj)
  have hmul : (mopeApexCard f + mopeApexCard g - Nat.card Y.obj) * (a 1 + z 1) +
      Nat.card Y.obj * (a 1 + z 1) =
      mopeApexCard f * (a 1 + z 1) + mopeApexCard g * (a 1 + z 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
  omega

/-- **Lemma `lem:boundary-type-functor`**: for any boundary pair `(a, z)` satisfying
`IsBoundaryPair a z`, the formula `(a |S| - a |X|) + (z |S| - z |Y|)` defines a functor
`F_{a,z} : MOPetri ⥤ BN`. -/
noncomputable def boundaryTypeFunctor (a z : ℕ → ℕ) (haz : IsBoundaryPair a z) : MOPetri ⥤ BN :=
  Functor.ofValAdd
    (fun {X Y} f ↦
      (a (mopeApexCard f) - a (Nat.card X.obj)) + (z (mopeApexCard f) - z (Nat.card Y.obj)))
    (boundaryTypeVal_id a z)
    (fun f g ↦ boundaryTypeVal_comp a z haz f g)

@[simp, grind =] theorem boundaryTypeFunctor_valAdd (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    {X Y : MOPetri} (f : X ⟶ Y) :
    (boundaryTypeFunctor a z haz).valAdd f =
      (a (mopeApexCard f) - a (Nat.card X.obj)) + (z (mopeApexCard f) - z (Nat.card Y.obj)) :=
  Functor.valAdd_ofValAdd _ (boundaryTypeVal_id a z)
    (fun f g ↦ boundaryTypeVal_comp a z haz f g) f

/-- `boundaryTypeFunctor a z haz` evaluates to `a |S|` on `MOPetri.boundaryEta S`. -/
theorem boundaryTypeFunctor_boundaryEta (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (S : FintypeCat.{0}) :
    (boundaryTypeFunctor a z haz).valAdd (MOPetri.boundaryEta S) = a (Nat.card S) := by
  rw [boundaryTypeFunctor_valAdd, mopeApexCard_boundaryEta,
    show Nat.card (MOPetri.of (finObj.{0} 0)).obj = 0 from natCard_finObj 0, haz.a_zero]
  change (a (Nat.card S) - 0) + (z (Nat.card S) - z (Nat.card S)) = a (Nat.card S)
  omega

/-- `boundaryTypeFunctor a z haz` evaluates to `z |S|` on `MOPetri.boundaryEpsilon S`. -/
theorem boundaryTypeFunctor_boundaryEpsilon (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (S : FintypeCat.{0}) :
    (boundaryTypeFunctor a z haz).valAdd (MOPetri.boundaryEpsilon S) = z (Nat.card S) := by
  rw [boundaryTypeFunctor_valAdd, mopeApexCard_boundaryEpsilon,
    show Nat.card (MOPetri.of (finObj.{0} 0)).obj = 0 from natCard_finObj 0, haz.z_zero]
  change (a (Nat.card S) - a (Nat.card S)) + (z (Nat.card S) - 0) = z (Nat.card S)
  omega

/-- `boundaryTypeFunctor a z haz` vanishes on every identity-cospan mope net. -/
theorem boundaryTypeFunctor_idCospanRep (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    {S : FintypeCat.{0}} (P : PetriNet S) :
    (boundaryTypeFunctor a z haz).valAdd
      (MOPetri.mk (X := MOPetri.of S) (Y := MOPetri.of S)
        (OPetri.idCospanRep P) (OPetri.idCospanRep_isMonic P)) = 0 := by
  rw [boundaryTypeFunctor_valAdd, mopeApexCard_of_idCospanRep]
  change (a (Nat.card S) - a (Nat.card S)) + (z (Nat.card S) - z (Nat.card S)) = 0
  omega

/-- `boundaryTypeFunctor a z haz` vanishes on every canonical body mope net `MOPetri.bodyNet β`. -/
theorem boundaryTypeFunctor_bodyNet (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (β : PetriNet.BodyType) :
    (boundaryTypeFunctor a z haz).valAdd (MOPetri.bodyNet β) = 0 := by
  rw [boundaryTypeFunctor_valAdd, mopeApexCard_bodyNet,
    show Nat.card (MOPetri.of (finObj.{0} β.card)).obj = β.card from natCard_finObj β.card,
    Nat.sub_self, Nat.sub_self, add_zero]

/-- **Sharpness (non-monoidal functor `MOPetri ⥤ BN`)**: unlike `OPetri`, there exists a functor
`MOPetri ⥤ BN` that does not admit a strong monoidal structure. -/
theorem exists_non_monoidal_mope_functor :
    ∃ F : MOPetri ⥤ BN, ¬ mopeIsAdditiveInvariant F := by
  let a : ℕ → ℕ := fun k ↦ if k ≤ 1 then 0 else 1
  let z : ℕ → ℕ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else k - 1
  have haz : IsBoundaryPair a z := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; dsimp only [a]; split_ifs <;> omega
    · intro i j hij; dsimp only [z]; split_ifs <;> omega
    · intro k
      have ha1 : a 1 = 0 := rfl
      have hz1 : z 1 = 1 := rfl
      rw [ha1, hz1]
      dsimp only [a, z]
      split_ifs <;> omega
  refine ⟨boundaryTypeFunctor a z haz, fun hMon ↦ ?_⟩
  have hTensor := (mopeIsAdditiveInvariant_iff _).mp hMon
    (MOPetri.boundaryEta (finObj.{0} 1)) (MOPetri.boundaryEta (finObj.{0} 1))
  have h1 : (boundaryTypeFunctor a z haz).valAdd (MOPetri.boundaryEta (finObj.{0} 1)) = 0 := by
    rw [boundaryTypeFunctor_boundaryEta, natCard_finObj]
    rfl
  have hSum := congrArg (boundaryTypeFunctor a z haz).valAdd
    (MOPetri.boundaryEta_sum (finObj.{0} 1) (finObj.{0} 1))
  rw [(boundaryTypeFunctor a z haz).valAdd_comp,
    (boundaryTypeFunctor a z haz).valAdd_eq_zero_of_isIso (λ_ (MOPetri.of (finObj.{0} 0))).inv,
    zero_add, hTensor, h1, boundaryTypeFunctor_boundaryEta] at hSum
  have hCard : Nat.card (FintypeCat.of (finObj.{0} 1 ⊕ finObj.{0} 1)) = 2 := by
    change Nat.card (finObj.{0} 1 ⊕ finObj.{0} 1) = 2
    rw [Nat.card_sum, natCard_finObj]
  rw [hCard] at hSum
  have ha2 : a 2 = 1 := rfl
  rw [ha2] at hSum
  omega

end BoundaryTypeFunctor

/-! ### Part 3: Necessary Conditions on Functors (Lemma `lem:functor-implies-condition`) -/

section FunctorImpliesCondition

/-- Postcomposing `MOPetri.boundaryEta S` with a bijection isomorphism yields
`MOPetri.boundaryEta T`. -/
theorem mope_boundaryEta_comp_equivIso_hom {S T : FintypeCat.{0}} (e : S ≃ T) :
    MOPetri.boundaryEta S ≫ (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom =
      MOPetri.boundaryEta T := by
  apply InducedWideCategory.Hom.ext
  change (MOPetri.boundaryEta S).hom ≫
      (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom.hom =
    (MOPetri.boundaryEta T).hom
  rw [MOPetri.boundaryEta_hom, MOPetri.equivIso_hom_hom, MOPetri.boundaryEta_hom]
  exact OPetri.boundaryEta_comp_isoOfEquiv_hom e

/-- Precomposing `MOPetri.boundaryEpsilon T` with a bijection isomorphism yields
`MOPetri.boundaryEpsilon S`. -/
theorem mope_equivIso_hom_comp_boundaryEpsilon {S T : FintypeCat.{0}} (e : S ≃ T) :
    (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom ≫ MOPetri.boundaryEpsilon T =
      MOPetri.boundaryEpsilon S := by
  apply InducedWideCategory.Hom.ext
  change (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom.hom ≫
      (MOPetri.boundaryEpsilon T).hom = (MOPetri.boundaryEpsilon S).hom
  rw [MOPetri.equivIso_hom_hom, MOPetri.boundaryEpsilon_hom, MOPetri.boundaryEpsilon_hom]
  exact OPetri.isoOfEquiv_hom_comp_boundaryEpsilon e

/-- Any functor `F : MOPetri ⥤ BN` takes the same value on `boundaryEta S` and `boundaryEta T`
whenever `S ≃ T`. -/
theorem mope_valAdd_boundaryEta_eq_of_equiv (F : MOPetri ⥤ BN) {S T : FintypeCat.{0}}
    (e : S ≃ T) :
    F.valAdd (MOPetri.boundaryEta S) = F.valAdd (MOPetri.boundaryEta T) := by
  have h := congrArg F.valAdd (mope_boundaryEta_comp_equivIso_hom e)
  rw [F.valAdd_comp, F.valAdd_eq_zero_of_isIso
    (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom, add_zero] at h
  exact h

/-- Any functor `F : MOPetri ⥤ BN` takes the same value on `boundaryEpsilon S` and
`boundaryEpsilon T` whenever `S ≃ T`. -/
theorem mope_valAdd_boundaryEpsilon_eq_of_equiv (F : MOPetri ⥤ BN) {S T : FintypeCat.{0}}
    (e : S ≃ T) :
    F.valAdd (MOPetri.boundaryEpsilon S) = F.valAdd (MOPetri.boundaryEpsilon T) := by
  have h := congrArg F.valAdd (mope_equivIso_hom_comp_boundaryEpsilon e)
  rw [F.valAdd_comp, F.valAdd_eq_zero_of_isIso
    (MOPetri.equivIso (X := MOPetri.of S) (Y := MOPetri.of T) e).hom, zero_add] at h
  exact h.symm

/-- `F.valAdd (MOPetri.boundaryEta S)` depends on `S` only through `Nat.card S`. -/
theorem mope_valAdd_boundaryEta_eq_finObj (F : MOPetri ⥤ BN) (S : FintypeCat.{0}) :
    F.valAdd (MOPetri.boundaryEta S) =
      F.valAdd (MOPetri.boundaryEta (finObj.{0} (Nat.card S))) :=
  mope_valAdd_boundaryEta_eq_of_equiv F (equivEquivIso.symm (isoFinObj S))

/-- `F.valAdd (MOPetri.boundaryEpsilon S)` depends on `S` only through `Nat.card S`. -/
theorem mope_valAdd_boundaryEpsilon_eq_finObj (F : MOPetri ⥤ BN) (S : FintypeCat.{0}) :
    F.valAdd (MOPetri.boundaryEpsilon S) =
      F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} (Nat.card S))) :=
  mope_valAdd_boundaryEpsilon_eq_of_equiv F (equivEquivIso.symm (isoFinObj S))

/-- Any functor `F : MOPetri ⥤ BN` takes the same value on `boundaryEta S` and `boundaryEta T`
when `Nat.card S = Nat.card T`. -/
theorem mope_valAdd_boundaryEta_eq_of_card_eq (F : MOPetri ⥤ BN) {S T : FintypeCat.{0}}
    (h : Nat.card S = Nat.card T) :
    F.valAdd (MOPetri.boundaryEta S) = F.valAdd (MOPetri.boundaryEta T) := by
  rw [mope_valAdd_boundaryEta_eq_finObj F S, mope_valAdd_boundaryEta_eq_finObj F T, h]

/-- Any functor `F : MOPetri ⥤ BN` takes the same value on `boundaryEpsilon S` and
`boundaryEpsilon T` when `Nat.card S = Nat.card T`. -/
theorem mope_valAdd_boundaryEpsilon_eq_of_card_eq (F : MOPetri ⥤ BN) {S T : FintypeCat.{0}}
    (h : Nat.card S = Nat.card T) :
    F.valAdd (MOPetri.boundaryEpsilon S) = F.valAdd (MOPetri.boundaryEpsilon T) := by
  rw [mope_valAdd_boundaryEpsilon_eq_finObj F S, mope_valAdd_boundaryEpsilon_eq_finObj F T, h]

/-- Step monotonicity of `k ↦ F.valAdd (MOPetri.boundaryEta (finObj k))`. -/
theorem mope_valAdd_boundaryEta_le_succ (F : MOPetri ⥤ BN) (k : ℕ) :
    F.valAdd (MOPetri.boundaryEta (finObj.{0} k)) ≤
      F.valAdd (MOPetri.boundaryEta (finObj.{0} (k + 1))) := by
  obtain ⟨j, _, hj⟩ := MOPetri.boundaryEta_succ_factor k
  have h := congrArg F.valAdd hj
  rw [F.valAdd_comp] at h
  omega

/-- Step monotonicity of `k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj k))`. -/
theorem mope_valAdd_boundaryEpsilon_le_succ (F : MOPetri ⥤ BN) (k : ℕ) :
    F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k)) ≤
      F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} (k + 1))) := by
  obtain ⟨j, _, hj⟩ := MOPetri.boundaryEpsilon_succ_factor k
  have h := congrArg F.valAdd hj
  rw [F.valAdd_comp] at h
  omega

/-- Monotonicity of `k ↦ F.valAdd (MOPetri.boundaryEta (finObj k))`. -/
theorem mope_valAdd_boundaryEta_mono (F : MOPetri ⥤ BN) :
    Monotone fun k : ℕ ↦ F.valAdd (MOPetri.boundaryEta (finObj.{0} k)) :=
  monotone_nat_of_le_succ (mope_valAdd_boundaryEta_le_succ F)

/-- Monotonicity of `k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj k))`. -/
theorem mope_valAdd_boundaryEpsilon_mono (F : MOPetri ⥤ BN) :
    Monotone fun k : ℕ ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k)) :=
  monotone_nat_of_le_succ (mope_valAdd_boundaryEpsilon_le_succ F)

/-- Cardinality version of Equation `eq:az-condition` for any functor `F : MOPetri ⥤ BN` and
finite set `S`: `|S| * (F(η_1) + F(ε_1)) = F(η_S) + F(ε_S)`. -/
theorem mope_valAdd_boundaryEta_add_boundaryEpsilon (F : MOPetri ⥤ BN) (S : FintypeCat.{0}) :
    Nat.card S * (F.valAdd (MOPetri.boundaryEta (finObj.{0} 1)) +
        F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} 1))) =
      F.valAdd (MOPetri.boundaryEta S) + F.valAdd (MOPetri.boundaryEpsilon S) := by
  have h := congrArg F.valAdd (MOPetri.boundaryEta_comp_boundaryEpsilon_eq_iterComp S)
  rw [F.valAdd_comp, valAdd_iterate_comp, F.valAdd_comp] at h
  exact h.symm

/-- **Lemma `lem:functor-implies-condition` (a)**: for any functor `F : MOPetri ⥤ BN` and `k : ℕ`,
`k * (F(η_1) + F(ε_1)) = F(η_k) + F(ε_k)`. -/
theorem lemma_functor_implies_condition_a (F : MOPetri ⥤ BN) (k : ℕ) :
    k * (F.valAdd (MOPetri.boundaryEta (finObj.{0} 1)) +
        F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} 1))) =
      F.valAdd (MOPetri.boundaryEta (finObj.{0} k)) +
        F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k)) := by
  have h := mope_valAdd_boundaryEta_add_boundaryEpsilon F (finObj.{0} k)
  rw [natCard_finObj] at h
  exact h

/-- Every functor `F : MOPetri ⥤ BN` induces a boundary pair
`(k ↦ F(η_k), k ↦ F(ε_k))` satisfying `IsBoundaryPair`. -/
theorem isBoundaryPair_of_functor (F : MOPetri ⥤ BN) :
    IsBoundaryPair (fun k ↦ F.valAdd (MOPetri.boundaryEta (finObj.{0} k)))
      (fun k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k))) :=
  ⟨mope_valAdd_boundaryEta_mono F, mope_valAdd_boundaryEpsilon_mono F,
    lemma_functor_implies_condition_a F⟩

/-- Non-underflow bound `F(η_X) ≤ F(η_S)` for any monic cospan `c : X → S ← Y`. -/
theorem mope_valAdd_boundaryEta_le_apex (F : MOPetri ⥤ BN) {X Y : FintypeCat.{0}}
    (c : CospanRep X Y) (hc : (OpenPetriRep.ofCospan c).IsMonic) :
    F.valAdd (MOPetri.boundaryEta X) ≤ F.valAdd (MOPetri.boundaryEta c.apex) := by
  rw [mope_valAdd_boundaryEta_eq_finObj F X, mope_valAdd_boundaryEta_eq_finObj F c.apex]
  exact mope_valAdd_boundaryEta_mono F
    (FintypeCat.natCard_le_of_injective ((OpenPetriRep.isMonic_iff _).mp hc).1)

/-- Non-underflow bound `F(ε_Y) ≤ F(ε_S)` for any monic cospan `c : X → S ← Y`. -/
theorem mope_valAdd_boundaryEpsilon_le_apex (F : MOPetri ⥤ BN) {X Y : FintypeCat.{0}}
    (c : CospanRep X Y) (hc : (OpenPetriRep.ofCospan c).IsMonic) :
    F.valAdd (MOPetri.boundaryEpsilon Y) ≤ F.valAdd (MOPetri.boundaryEpsilon c.apex) := by
  rw [mope_valAdd_boundaryEpsilon_eq_finObj F Y, mope_valAdd_boundaryEpsilon_eq_finObj F c.apex]
  exact mope_valAdd_boundaryEpsilon_mono F
    (FintypeCat.natCard_le_of_injective ((OpenPetriRep.isMonic_iff _).mp hc).2)

/-- **Lemma `lem:functor-implies-condition` (b)** (representative form): for any monic cospan
representative `c : X → S ← Y`,
`F(X → S ← Y, 0_S) = (F(η_S) - F(η_X)) + (F(ε_S) - F(ε_Y))`. -/
theorem lemma_functor_implies_condition_b_ofCospan (F : MOPetri ⥤ BN) {X Y : FintypeCat.{0}}
    (c : CospanRep X Y) (hc : (OpenPetriRep.ofCospan c).IsMonic) :
    F.valAdd (MOPetri.mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan c) hc) =
      (F.valAdd (MOPetri.boundaryEta c.apex) - F.valAdd (MOPetri.boundaryEta X)) +
        (F.valAdd (MOPetri.boundaryEpsilon c.apex) - F.valAdd (MOPetri.boundaryEpsilon Y)) := by
  have hCap := congrArg F.valAdd (MOPetri.boundaryEta_comp_ofCospan_comp_boundaryEpsilon c hc)
  rw [F.valAdd_comp, F.valAdd_comp, F.valAdd_comp] at hCap
  have h1 := mope_valAdd_boundaryEta_le_apex F c hc
  have h2 := mope_valAdd_boundaryEpsilon_le_apex F c hc
  omega

/-- **Lemma `lem:functor-implies-condition` (b)**: for any transitionless mope net `f : X ⟶ Y`,
`F(f) = (F(η_{|S|}) - F(η_X)) + (F(ε_{|S|}) - F(ε_Y))`. -/
theorem lemma_functor_implies_condition_b (F : MOPetri ⥤ BN) {X Y : MOPetri} {f : X ⟶ Y}
    (hf : MOPetri.isTransitionless f) :
    F.valAdd f =
      (F.valAdd (MOPetri.boundaryEta (finObj.{0} (mopeApexCard f))) -
          F.valAdd (MOPetri.boundaryEta X.obj.asFintype)) +
        (F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} (mopeApexCard f))) -
          F.valAdd (MOPetri.boundaryEpsilon Y.obj.asFintype)) := by
  obtain ⟨c, rfl⟩ := (MOPetri.isTransitionless_iff_exists_ofMonicCospan f).mp hf
  obtain ⟨r, hr⟩ := Cospan.exists_mk c.hom
  have hMon : (OpenPetriRep.ofCospan r).IsMonic := by
    have hmc : isMonicCospan (Cospan.mk r) := hr ▸ c.property
    exact (OpenPetriRep.isMonic_iff _).mpr ((isMonicCospan_mk r).mp hmc)
  have hEq : MOPetri.ofMonicCospan.map c =
      MOPetri.mk (X := MOPetri.of X.obj.asFintype) (Y := MOPetri.of Y.obj.asFintype)
        (OpenPetriRep.ofCospan r) hMon := by
    apply InducedWideCategory.Hom.ext
    rw [MOPetri.ofMonicCospan_map_hom, hr, OPetri.ofCospan_mk]
    exact (MOPetri.inclusion_mk (X := MOPetri.of X.obj.asFintype)
      (Y := MOPetri.of Y.obj.asFintype) (OpenPetriRep.ofCospan r) hMon).symm
  rw [hEq, lemma_functor_implies_condition_b_ofCospan F r hMon, mopeApexCard_mk,
    OpenPetriRep.ofCospan_cospan, mope_valAdd_boundaryEta_eq_finObj F r.apex,
    mope_valAdd_boundaryEpsilon_eq_finObj F r.apex]

end FunctorImpliesCondition

/-! ### Part 4: Tensoring an Endomorphism with an Identity (Lemma `lem:moo`) -/

section LemmaMoo

/-- **Lemma `lem:moo`**: for any functor `F : MOPetri ⥤ BN`, any endomorphism `f : X ⟶ X` in
`MOPetri`, and any finite set `S`, `F(f ⊗ₘ 𝟙 S) = F(f)`. -/
theorem lemma_moo (F : MOPetri ⥤ BN) {X : MOPetri} (f : X ⟶ X) (S : FintypeCat.{0}) :
    F.valAdd (f ⊗ₘ 𝟙 (MOPetri.of S)) = F.valAdd f := by
  let X₀ : FintypeCat.{0} := X.obj.asFintype
  let f₀ : MOPetri.of X₀ ⟶ MOPetri.of X₀ := f
  let p : MOPetri.of (finObj.{0} 0) ⟶ MOPetri.of (finObj.{0} 0) :=
    (λ_ (MOPetri.of (finObj.{0} 0))).inv ≫
      (MOPetri.boundaryEta X₀ ⊗ₘ MOPetri.boundaryEta S) ≫
      (f₀ ⊗ₘ 𝟙 (MOPetri.of S)) ≫
      (MOPetri.boundaryEpsilon X₀ ⊗ₘ MOPetri.boundaryEpsilon S) ≫
      (λ_ (MOPetri.of (finObj.{0} 0))).hom
  have hp1 : p =
      MOPetri.boundaryEta (FintypeCat.of (X₀ ⊕ S)) ≫
        (f₀ ⊗ₘ 𝟙 (MOPetri.of S)) ≫
        MOPetri.boundaryEpsilon (FintypeCat.of (X₀ ⊕ S)) := by
    dsimp only [p]
    rw [← Category.assoc ((λ_ (MOPetri.of (finObj.{0} 0))).inv), MOPetri.boundaryEta_sum,
      MOPetri.boundaryEpsilon_sum]
  have hp2 : p =
      (MOPetri.boundaryEta X₀ ≫ f₀ ≫ MOPetri.boundaryEpsilon X₀) ≫
        (MOPetri.boundaryEta S ≫ 𝟙 (MOPetri.of S) ≫ MOPetri.boundaryEpsilon S) := by
    dsimp only [p]
    rw [← Category.assoc (f₀ ⊗ₘ 𝟙 (MOPetri.of S)), MonoidalCategory.tensorHom_comp_tensorHom,
      ← Category.assoc (MOPetri.boundaryEta X₀ ⊗ₘ MOPetri.boundaryEta S),
      MonoidalCategory.tensorHom_comp_tensorHom]
    exact (MOPetri.comp_eq_tensor_of_empty _ _).symm
  have hVal1 : F.valAdd p =
      (Nat.card X₀ + Nat.card S) *
        (F.valAdd (MOPetri.boundaryEta (finObj.{0} 1)) +
          F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} 1))) +
        F.valAdd f₀ := by
    rw [hp2, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp,
      F.valAdd_id, zero_add]
    have hX := mope_valAdd_boundaryEta_add_boundaryEpsilon F X₀
    have hS := mope_valAdd_boundaryEta_add_boundaryEpsilon F S
    rw [Nat.add_mul]
    omega
  have hVal2 : F.valAdd p =
      (Nat.card X₀ + Nat.card S) *
        (F.valAdd (MOPetri.boundaryEta (finObj.{0} 1)) +
          F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} 1))) +
        F.valAdd (f₀ ⊗ₘ 𝟙 (MOPetri.of S)) := by
    rw [hp1, F.valAdd_comp, F.valAdd_comp]
    have hXS := mope_valAdd_boundaryEta_add_boundaryEpsilon F (FintypeCat.of (X₀ ⊕ S))
    have hCard : Nat.card (FintypeCat.of (X₀ ⊕ S)) = Nat.card X₀ + Nat.card S := by
      change Nat.card (X₀ ⊕ S) = Nat.card X₀ + Nat.card S
      exact Nat.card_sum
    rw [hCard] at hXS
    omega
  dsimp only [f₀] at hVal1 hVal2
  omega

end LemmaMoo

/-! ### Part 5: Classification of Functors (Theorem `thm:mope-invariant-classification`) -/

section Classification

/-- For any coefficient function `d : PetriNet.BodyType → ℕ` and mope net `f`, only finitely many
body types `β` have `(d β • bodyTypeFunctor β).valAdd f ≠ 0`. -/
theorem finite_support_nsmul_bodyTypeFunctor (d : PetriNet.BodyType → ℕ)
    {X Y : MOPetri} (f : X ⟶ Y) :
    (Function.support fun β : PetriNet.BodyType ↦ (d β • bodyTypeFunctor β).valAdd f).Finite := by
  refine (MOPetri.finite_support_countBodyType f).subset fun β hβ ↦ ?_
  rw [Function.mem_support] at hβ ⊢
  rw [Functor.valAdd_nsmul, bodyTypeFunctor_valAdd, smul_eq_mul] at hβ
  intro hZero
  rw [hZero, Nat.mul_zero] at hβ
  exact hβ rfl

/-- The locally finite linear combination `F_{a,z} + ∑_β d_β F_β : MOPetri ⥤ BN` associated with a
boundary pair `(a, z)` and body-type weights `d : PetriNet.BodyType → ℕ`. -/
noncomputable def mopeLinearComb (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) : MOPetri ⥤ BN :=
  boundaryTypeFunctor a z haz +
    Functor.locallyFiniteSum (fun β ↦ d β • bodyTypeFunctor β)
      (finite_support_nsmul_bodyTypeFunctor d)

theorem mopeLinearComb_def (a z : ℕ → ℕ) (haz : IsBoundaryPair a z) (d : PetriNet.BodyType → ℕ) :
    mopeLinearComb a z haz d =
      boundaryTypeFunctor a z haz +
        Functor.locallyFiniteSum (fun β ↦ d β • bodyTypeFunctor β)
          (finite_support_nsmul_bodyTypeFunctor d) := (rfl)

@[simp, grind =] theorem mopeLinearComb_valAdd (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) {X Y : MOPetri} (f : X ⟶ Y) :
    (mopeLinearComb a z haz d).valAdd f =
      (boundaryTypeFunctor a z haz).valAdd f +
        ∑ᶠ β : PetriNet.BodyType, d β * (bodyTypeFunctor β).valAdd f := by
  rw [mopeLinearComb_def, Functor.valAdd_add, Functor.valAdd_locallyFiniteSum]
  congr 1
  refine finsum_congr fun β ↦ ?_
  rw [Functor.valAdd_nsmul, smul_eq_mul]

/-- `mopeLinearComb a z haz d` agrees with `boundaryTypeFunctor a z haz` on every transitionless
mope net. -/
theorem mopeLinearComb_of_isTransitionless (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) {X Y : MOPetri} {f : X ⟶ Y} (hf : MOPetri.isTransitionless f) :
    (mopeLinearComb a z haz d).valAdd f = (boundaryTypeFunctor a z haz).valAdd f := by
  rw [mopeLinearComb_valAdd]
  have hZero : (∑ᶠ β : PetriNet.BodyType, d β * (bodyTypeFunctor β).valAdd f) = 0 := by
    refine (finsum_congr fun β ↦ ?_).trans finsum_zero
    rw [bodyTypeFunctor_of_isTransitionless β hf, Nat.mul_zero]
  rw [hZero, add_zero]

/-- `mopeLinearComb a z haz d` evaluates to `a |S|` on `MOPetri.boundaryEta S`. -/
theorem mopeLinearComb_boundaryEta (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) (S : FintypeCat.{0}) :
    (mopeLinearComb a z haz d).valAdd (MOPetri.boundaryEta S) = a (Nat.card S) := by
  rw [mopeLinearComb_of_isTransitionless a z haz d (MOPetri.isTransitionless_boundaryEta S)]
  exact boundaryTypeFunctor_boundaryEta a z haz S

/-- `mopeLinearComb a z haz d` evaluates to `z |S|` on `MOPetri.boundaryEpsilon S`. -/
theorem mopeLinearComb_boundaryEpsilon (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) (S : FintypeCat.{0}) :
    (mopeLinearComb a z haz d).valAdd (MOPetri.boundaryEpsilon S) = z (Nat.card S) := by
  rw [mopeLinearComb_of_isTransitionless a z haz d (MOPetri.isTransitionless_boundaryEpsilon S)]
  exact boundaryTypeFunctor_boundaryEpsilon a z haz S

/-- `mopeLinearComb a z haz d` evaluates to `d β` on `MOPetri.bodyNet β`. -/
theorem mopeLinearComb_bodyNet (a z : ℕ → ℕ) (haz : IsBoundaryPair a z)
    (d : PetriNet.BodyType → ℕ) (β : PetriNet.BodyType) :
    (mopeLinearComb a z haz d).valAdd (MOPetri.bodyNet β) = d β := by
  rw [mopeLinearComb_valAdd, boundaryTypeFunctor_bodyNet, zero_add]
  have hSingle :
      (∑ᶠ β' : PetriNet.BodyType, d β' * (bodyTypeFunctor β').valAdd (MOPetri.bodyNet β)) =
        d β * (bodyTypeFunctor β).valAdd (MOPetri.bodyNet β) := by
    refine finsum_eq_single _ β fun β' hne ↦ ?_
    rw [bodyTypeFunctor_bodyNet, ite_eq_right_iff.mpr fun h ↦ absurd h hne, Nat.mul_zero]
  rw [hSingle, bodyTypeFunctor_bodyNet_self, Nat.mul_one]

/-- Explicit decomposition of any functor `F : MOPetri ⥤ BN` into its canonical boundary-type
functor and weighted sum of body-type functors. -/
theorem mope_invariant_classification_eq (F : MOPetri ⥤ BN) :
    F = mopeLinearComb
      (fun k ↦ F.valAdd (MOPetri.boundaryEta (finObj.{0} k)))
      (fun k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k)))
      (isBoundaryPair_of_functor F)
      (fun β ↦ F.valAdd (MOPetri.bodyNet β)) := by
  let a : ℕ → ℕ := fun k ↦ F.valAdd (MOPetri.boundaryEta (finObj.{0} k))
  let z : ℕ → ℕ := fun k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k))
  let haz : IsBoundaryPair a z := isBoundaryPair_of_functor F
  let d : PetriNet.BodyType → ℕ := fun β ↦ F.valAdd (MOPetri.bodyNet β)
  let G : MOPetri ⥤ BN := mopeLinearComb a z haz d
  apply Functor.singleObj_ext
  intro X Y f
  obtain ⟨S, q, gs, q', _, _, hf, hqq', hgs⟩ := mope_decomp_atomic f
  have hF : F.valAdd f = F.valAdd q + (gs.map F.valAdd).sum + F.valAdd q' := by
    rw [hf, F.valAdd_comp, F.valAdd_comp, valAdd_mopeListComp, add_assoc]
  have hG : G.valAdd f = G.valAdd q + (gs.map G.valAdd).sum + G.valAdd q' := by
    rw [hf, G.valAdd_comp, G.valAdd_comp, valAdd_mopeListComp, add_assoc]
  have hTrans : MOPetri.isTransitionless (q ≫ q') := by
    rw [hqq']
    exact (MOPetri.isTransitionless_iff_exists_ofMonicCospan _).mpr ⟨MOPetri.toCospan.map f, rfl⟩
  have hOuter : F.valAdd q + F.valAdd q' = G.valAdd q + G.valAdd q' := by
    rw [← F.valAdd_comp, ← G.valAdd_comp,
      lemma_functor_implies_condition_b F hTrans,
      mopeLinearComb_of_isTransitionless a z haz d hTrans,
      boundaryTypeFunctor_valAdd,
      mope_valAdd_boundaryEta_eq_finObj F X.obj.asFintype,
      mope_valAdd_boundaryEpsilon_eq_finObj F Y.obj.asFintype]
  have hMap : gs.map F.valAdd = gs.map G.valAdd := by
    refine List.map_congr_left fun g hg ↦ ?_
    obtain ⟨_, _, _, β, S₀, e, rfl⟩ := hgs g hg
    rw [F.valAdd_conj_iso, G.valAdd_conj_iso, lemma_moo F, lemma_moo G]
    exact (mopeLinearComb_bodyNet a z haz d β).symm
  rw [hF, hG, hMap]
  omega

/-- **Theorem `thm:mope-invariant-classification`**: every functor `F : MOPetri ⥤ BN` decomposes as
`F_{a,z} + ∑_β d_β F_β` for a boundary pair `(a, z)` satisfying Equation `eq:az-condition` and
natural coefficients `d : PetriNet.BodyType → ℕ`. -/
theorem mope_invariant_classification (F : MOPetri ⥤ BN) :
    ∃ (a z : ℕ → ℕ) (haz : IsBoundaryPair a z) (d : PetriNet.BodyType → ℕ),
      F = mopeLinearComb a z haz d :=
  ⟨fun k ↦ F.valAdd (MOPetri.boundaryEta (finObj.{0} k)),
    fun k ↦ F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k)),
    isBoundaryPair_of_functor F,
    fun β ↦ F.valAdd (MOPetri.bodyNet β),
    mope_invariant_classification_eq F⟩

/-- Uniqueness of the decomposition in Theorem `thm:mope-invariant-classification`: the sequences
`a`, `z` and body-type weights `d` are uniquely recovered by evaluating `F` on boundary nets and
canonical body nets. -/
theorem mope_invariant_classification_unique {F : MOPetri ⥤ BN} {a z : ℕ → ℕ}
    {haz : IsBoundaryPair a z} {d : PetriNet.BodyType → ℕ}
    (h : F = mopeLinearComb a z haz d) :
    (∀ k : ℕ, a k = F.valAdd (MOPetri.boundaryEta (finObj.{0} k))) ∧
      (∀ k : ℕ, z k = F.valAdd (MOPetri.boundaryEpsilon (finObj.{0} k))) ∧
      (∀ β : PetriNet.BodyType, d β = F.valAdd (MOPetri.bodyNet β)) := by
  subst h
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun β ↦ ?_⟩
  · rw [mopeLinearComb_boundaryEta, natCard_finObj]
  · rw [mopeLinearComb_boundaryEpsilon, natCard_finObj]
  · rw [mopeLinearComb_bodyNet]

end Classification

end Papers.arxiv_2303_01643
