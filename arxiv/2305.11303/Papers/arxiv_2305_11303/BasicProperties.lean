module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Localization.Predicate
public import Papers.arxiv_2305_11303.Defs

/-!
# Basic Properties of Categorical Dilatations

Formalizes Fact `\ref{locasdil}` (`L613-615`) and the basic properties of Section 3
(`L633-676`, `L742-746`) of Arnaud Mayeux's "Dilatations of categories" (`arXiv:2305.11303v2`),
working under standard Lean axioms.

## Main declarations

* `isBimorphism_of_faithful`: a morphism whose image under a faithful functor is a bimorphism is a
  bimorphism (`Fact \ref{bimo}`).
* `Dilatation.theta`, `Dilatation.propdil_existsUnique`, `Dilatation.propdil_eq_frac`: canonical
  functor `Θ : C ⥤ Dilatation M` and unique factorization of `[n]` through `[d_i]`
  (`Prop \ref{propdil}`).
* `Dilatation.mono_ofHom_denom`, `Dilatation.epi_ofHom_denom`,
  `Dilatation.isBimorphism_ofHom_denom`, `Dilatation.isBimorphism_ofHom`: `[d_i]` is a
  bimorphism (`Prop \ref{nonz}`).
* `Dilatation.isDilFraction_eq_top_of_sieve_top`, `Dilatation.equivLocalizationOfSieveTop`,
  `Dilatation.isLocalization_theta_of_sieve_top`: localization as a dilatation with maximal
  sieves (`Fact \ref{locasdil}`), with specializations to `M.topSameDenom` and `Center.topOf W`.
* `Dilatation.inducedSieve`, `Dilatation.prop_exc`: generated sieve `S^{C'}_{Θ(N_i)}` and
  inclusion `S^{C'}_{Θ(N_i)} ≤ S^{C'}_{Θ(d_i)}` (`Def 3.4`, `Prop \ref{exc}`).
* `Dilatation.inclusionFunctor`, `Dilatation.instFaithfulInclusionFunctor`: faithful functoriality
  under sieve inclusion (`Fact \ref{inclusionfonctoriel}`).

## Formalization notes

None for this module.
-/

public section

universe w v u v₁ u₁ v₂ u₂

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction

/-- A morphism whose image under a faithful functor is a bimorphism is itself a bimorphism. -/
theorem isBimorphism_of_faithful {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) [F.Faithful] {X Y : A} (f : X ⟶ Y)
    (h : Mono (F.map f) ∧ Epi (F.map f)) : Mono f ∧ Epi f :=
  ⟨F.mono_of_mono_map h.1, F.epi_of_epi_map h.2⟩

namespace Dilatation

section WithCenter

variable {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C)

/-- The canonical functor `Θ : C ⥤ Dilatation M` sending `X` to `mkObj M X` and `a` to
`ofHom M a`. -/
@[expose] noncomputable def theta : C ⥤ Dilatation M where
  obj X := mkObj M X
  map a := ofHom M a
  map_id X := ofHom_id M X
  map_comp a b := ofHom_comp M a b

@[simp] theorem theta_obj (X : C) : (theta M).obj X = mkObj M X := rfl

@[simp] theorem theta_map {X Y : C} (a : X ⟶ Y) : (theta M).map a = ofHom M a := rfl

theorem theta_comp_toLocalization : theta M ⋙ toLocalization M = M.denoms.Q :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    change M.denoms.Q.map f = eqToHom (rfl : M.denoms.Q.obj X = M.denoms.Q.obj X) ≫
      M.denoms.Q.map f ≫ eqToHom (rfl : M.denoms.Q.obj Y = M.denoms.Q.obj Y)
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-- For every `i : M.index` and `n : X ⟶ M.cod i` in `M.sieve i`, there exists a unique morphism
`b : mkObj M X ⟶ mkObj M (M.dom i)` in `Dilatation M` with `b ≫ Θ(d_i) = Θ(n)`. -/
theorem propdil_existsUnique {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    ∃! b : mkObj M X ⟶ mkObj M (M.dom i),
      b ≫ (theta M).map (M.denom i) = (theta M).map n := by
  refine ⟨frac M i n hn, ?_, ?_⟩
  · simpa only [theta_obj, theta_map] using frac_comp_ofHom M i n hn
  · intro m hm
    apply (toLocalization M).map_injective
    let m' : M.denoms.Q.obj X ⟶ M.denoms.Q.obj (M.dom i) := m.hom
    have hm' : m' ≫ M.denoms.Q.map (M.denom i) = M.denoms.Q.map n :=
      congrArg (fun k ↦ k.hom) hm
    change m' = M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i)
    calc
      m' = m' ≫ 𝟙 (M.denoms.Q.obj (M.dom i)) := (Category.comp_id _).symm
      _ = m' ≫ (M.denoms.Q.map (M.denom i) ≫ wInv (M.denom i) (Center.denoms.mk i)) := by
          have hw : M.denoms.Q.map (M.denom i) ≫ wInv (M.denom i) (Center.denoms.mk i) =
              𝟙 (M.denoms.Q.obj (M.dom i)) :=
            (wIso (M.denom i) (Center.denoms.mk i)).hom_inv_id
          rw [hw]
      _ = (m' ≫ M.denoms.Q.map (M.denom i)) ≫ wInv (M.denom i) (Center.denoms.mk i) :=
          (Category.assoc _ _ _).symm
      _ = M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i) := by rw [hm']

theorem propdil_eq_frac {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n)
    {b : mkObj M X ⟶ mkObj M (M.dom i)}
    (hb : b ≫ (theta M).map (M.denom i) = (theta M).map n) :
    b = frac M i n hn :=
  (propdil_existsUnique M i n hn).unique hb
    (by simpa only [theta_obj, theta_map] using frac_comp_ofHom M i n hn)

/-- For every `i : M.index`, `[d_i]` is a bimorphism in `Dilatation M`. -/
theorem isBimorphism_ofHom_denom (i : M.index) :
    Mono (ofHom M (M.denom i)) ∧ Epi (ofHom M (M.denom i)) := by
  apply isBimorphism_of_faithful (toLocalization M)
  change Mono (M.denoms.Q.map (M.denom i)) ∧ Epi (M.denoms.Q.map (M.denom i))
  have : IsIso (M.denoms.Q.map (M.denom i)) := (wIso (M.denom i) (Center.denoms.mk i)).isIso_hom
  exact ⟨inferInstance, inferInstance⟩

theorem mono_ofHom_denom (i : M.index) : Mono (ofHom M (M.denom i)) :=
  (isBimorphism_ofHom_denom M i).1

theorem epi_ofHom_denom (i : M.index) : Epi (ofHom M (M.denom i)) :=
  (isBimorphism_ofHom_denom M i).2

theorem isBimorphism_ofHom {Z Y : C} (d : Z ⟶ Y) (hd : M.denoms d) :
    Mono (ofHom M d) ∧ Epi (ofHom M d) := by
  rcases hd with ⟨i⟩
  exact isBimorphism_ofHom_denom M i

section LocAsDil

/-- When every sieve of `M` is maximal (`⊤`), every morphism in `M.denoms.Localization` is a
fraction (`IsDilFraction M = ⊤`). -/
theorem isDilFraction_eq_top_of_sieve_top (h : ∀ i, M.sieve i = ⊤) : IsDilFraction M = ⊤ := by
  refine Localization.Construction.morphismProperty_eq_top _
    (fun X Y f ↦ isDilFraction_ofHom M f) fun X Y d hd ↦ ?_
  rcases hd with ⟨i⟩
  have hs := IsDilFraction.single (M := M) i (𝟙 (M.cod i)) (by rw [h i]; exact Sieve.top_apply _)
  rwa [M.denoms.Q.map_id, Category.id_comp] at hs

theorem full_toLocalization_of_sieve_top (h : ∀ i, M.sieve i = ⊤) : (toLocalization M).Full :=
  { map_surjective := fun f ↦
      ⟨⟨f, (congrArg (fun Q : MorphismProperty M.denoms.Localization ↦ Q f)
        (isDilFraction_eq_top_of_sieve_top M h)).mpr trivial⟩, rfl⟩ }

instance instEssSurjToLocalization : (toLocalization M).EssSurj where
  mem_essImage Y := ⟨⟨Y⟩, ⟨Iso.refl Y⟩⟩

theorem isEquivalence_toLocalization_of_sieve_top (h : ∀ i, M.sieve i = ⊤) :
    (toLocalization M).IsEquivalence :=
  have := full_toLocalization_of_sieve_top M h
  {}

/-- Equivalence `Dilatation M ≌ M.denoms.Localization` when every sieve of `M` is `⊤`. -/
@[expose] noncomputable def equivLocalizationOfSieveTop (h : ∀ i, M.sieve i = ⊤) :
    Dilatation M ≌ M.denoms.Localization :=
  have := isEquivalence_toLocalization_of_sieve_top M h
  (toLocalization M).asEquivalence

@[simp] theorem equivLocalizationOfSieveTop_functor (h : ∀ i, M.sieve i = ⊤) :
    (equivLocalizationOfSieveTop M h).functor = toLocalization M :=
  rfl

/-- When every sieve of `M` is `⊤`, `theta M` is a localization functor for `M.denoms`. -/
theorem isLocalization_theta_of_sieve_top (h : ∀ i, M.sieve i = ⊤) :
    (theta M).IsLocalization M.denoms := by
  let eq := equivLocalizationOfSieveTop M h
  let e₀ : theta M ⋙ eq.functor ≅ M.denoms.Q :=
    eqToIso (by rw [equivLocalizationOfSieveTop_functor]; exact theta_comp_toLocalization M)
  let e : M.denoms.Q ⋙ eq.symm.functor ≅ theta M :=
    Functor.isoWhiskerRight e₀.symm eq.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ eq.unitIso.symm ≪≫ Functor.rightUnitor _
  exact Functor.IsLocalization.of_equivalence_target M.denoms.Q M.denoms (theta M) eq.symm e

theorem isDilFraction_topSameDenom : IsDilFraction M.topSameDenom = ⊤ :=
  isDilFraction_eq_top_of_sieve_top M.topSameDenom (fun _ ↦ rfl)

/-- Equivalence `Dilatation M.topSameDenom ≌ M.denoms.Localization`. -/
@[expose] noncomputable def equivLocalizationOfTopSameDenom :
    Dilatation M.topSameDenom ≌ M.denoms.Localization :=
  equivLocalizationOfSieveTop M.topSameDenom (fun _ ↦ rfl)

theorem isLocalization_theta_topSameDenom :
    (theta M.topSameDenom).IsLocalization M.denoms :=
  isLocalization_theta_of_sieve_top M.topSameDenom (fun _ ↦ rfl)

end LocAsDil

section InducedSieveAndExc

/-- The sieve `S^{C'}_{Θ(N_i)}` over `mkObj M (M.cod i)` in `Dilatation M` generated by
`{ Θ(n) | n ∈ M.sieve i }`. -/
@[expose] noncomputable def inducedSieve (i : M.index) : Sieve (mkObj M (M.cod i)) :=
  (M.sieve i).functorPushforward (theta M)

theorem inducedSieve_def (i : M.index) :
    inducedSieve M i = (M.sieve i).functorPushforward (theta M) :=
  rfl

theorem inducedSieve_apply (i : M.index) {A : Dilatation M} (f : A ⟶ mkObj M (M.cod i)) :
    inducedSieve M i f ↔
      ∃ (X : C) (n : X ⟶ M.cod i) (t : A ⟶ mkObj M X), M.sieve i n ∧ f = t ≫ ofHom M n :=
  Iff.rfl

theorem ofHom_mem_inducedSieve (i : M.index) {X : C} (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    inducedSieve M i (ofHom M n) :=
  ⟨X, n, 𝟙 _, hn, (Category.id_comp _).symm⟩

/-- For any `i : M.index`, the sieve `S^{C'}_{Θ(N_i)}` is contained in the sieve generated by
`Θ(d_i)`. -/
theorem prop_exc (i : M.index) :
    inducedSieve M i ≤ generatedSieveOver (ofHom M (M.denom i)) := by
  rintro A f hf
  rw [inducedSieve_apply] at hf
  rcases hf with ⟨X, n, t, hn, rfl⟩
  rw [generatedSieveOver_apply]
  exact ⟨t ≫ frac M i n hn, by rw [Category.assoc, frac_comp_ofHom]⟩

end InducedSieveAndExc

section Inclusion

theorem isDilFraction_mono_withSieves {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) {A B : M.denoms.Localization} {f : A ⟶ B}
    (hf : IsDilFraction M f) : IsDilFraction (M.withSieves N) f := by
  induction hf with
  | ofHom a => exact IsDilFraction.ofHom a
  | single i n hn => exact IsDilFraction.single (M := M.withSieves N) i n (h i _ hn)
  | comp _ _ ih₁ ih₂ => exact IsDilFraction.comp ih₁ ih₂

/-- An inclusion of sieves `M.sieve i ≤ N i` induces a canonical functor
`Dilatation M ⥤ Dilatation (M.withSieves N)`. -/
@[expose] noncomputable def inclusionFunctor {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) : Dilatation M ⥤ Dilatation (M.withSieves N) where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, isDilFraction_mono_withSieves M h f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem inclusionFunctor_obj {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) (X : Dilatation M) :
    (inclusionFunctor M h).obj X = ⟨X.obj⟩ :=
  rfl

@[simp] theorem inclusionFunctor_map {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) {X Y : Dilatation M} (f : X ⟶ Y) :
    (inclusionFunctor M h).map f = ⟨f.hom, isDilFraction_mono_withSieves M h f.property⟩ :=
  rfl

theorem inclusionFunctor_comp_toLocalization {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) :
    inclusionFunctor M h ⋙ toLocalization (M.withSieves N) = toLocalization M :=
  rfl

theorem theta_comp_inclusionFunctor {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) :
    theta M ⋙ inclusionFunctor M h = theta (M.withSieves N) :=
  rfl

/-- The canonical functor `inclusionFunctor M h` is faithful. -/
instance instFaithfulInclusionFunctor {N : ∀ i : M.index, Sieve (M.cod i)}
    (h : ∀ i, M.sieve i ≤ N i) : (inclusionFunctor M h).Faithful where
  map_injective {X Y f g} hfg := by
    apply WideSubcategory.hom_ext
    exact congrArg (fun x : (inclusionFunctor M h).obj X ⟶
      (inclusionFunctor M h).obj Y ↦ x.hom) hfg

end Inclusion

end WithCenter

section TopOf

variable {C : Type u} [Category.{v} C]

theorem isDilFraction_topOf (W : MorphismProperty C) :
    IsDilFraction (Center.topOf W) = ⊤ :=
  isDilFraction_eq_top_of_sieve_top (Center.topOf W) (fun _ ↦ rfl)

private theorem isLocalization_of_eq {D : Type u₁} [Category.{v₁} D]
    {L : C ⥤ D} {W₁ W₂ : MorphismProperty C} (h : W₁ = W₂)
    (hL : L.IsLocalization W₁) : L.IsLocalization W₂ := by
  subst h
  exact hL

theorem isLocalization_theta_topOf (W : MorphismProperty C) :
    (theta (Center.topOf W)).IsLocalization W :=
  isLocalization_of_eq (Center.topOf_denoms W)
    (isLocalization_theta_of_sieve_top (Center.topOf W) (fun _ ↦ rfl))

end TopOf

end Dilatation

end Papers.arxiv_2305_11303
