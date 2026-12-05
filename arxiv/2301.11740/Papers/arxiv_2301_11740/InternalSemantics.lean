module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ImplicativeCompleteness
public import PaperLib.CategoryTheory.Logic.TriposExponential
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Papers.arxiv_2301_11740.AxiomsSchema

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Miquel's Completeness Theorem and Internal Topos Semantics of $\mathcal{L}_\in$

This module formalizes Miquel's tripos completeness theorem (Section 3, Theorem 3.1) and the
categorical internal subobject semantics of first-order intuitionistic and classical set theory
$\mathcal{L}_\in$ in elementary toposes (Section 5) from Samuele Maschio, *Implicative models of
intuitionistic set theory* (`arXiv:2301.11740v1`), verified under standard Lean axioms.

## Main declarations

- **Miquel's completeness theorem**: `theorem_3_1_miquel`, establishing that every set-based
  tripos is isomorphic to an implicative tripos `SetTripos.implicativeTripos A`.
- **Internal $\mathcal{L}_\in$-models and subobject semantics**: `InternalSetModel`, `powObj`,
  `varProj`, `dropLastProj`, `termProj`, `diagSubobject`, `memSubobject`, `subobjectInterp`,
  `intSubobjectInterp`, `intSubobjectInterp_ofBoundedFormula`, `InternalSetModel.SatisfiesInt`,
  and `InternalSetModel.Satisfies`.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex` (`arXiv:2301.11740v1`):

- **Theorem 3.1** (`\label{teomiq}`, lines 100–102): `theorem_3_1_miquel`.
- **Section 5** (lines 437–446): `InternalSetModel`, `subobjectInterp`, `intSubobjectInterp`,
  `InternalSetModel.SatisfiesInt`, `InternalSetModel.Satisfies`.
-/

public section

universe w w' u

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Miquel's Completeness Theorem for Set-Based Triposes -/

/-- Every set-based tripos `P` over `Type u` is isomorphic as a hyperdoctrine to the implicative
tripos `SetTripos.implicativeTripos A` associated to some implicative algebra
`A : ImplicativeAlgebra.{u}`. -/
theorem theorem_3_1_miquel (P : SetTripos.{w, u}) :
    ∃ A : ImplicativeAlgebra.{u},
      Nonempty (TriposIso P.toHyperdoctrine (SetTripos.implicativeTripos A).toHyperdoctrine) :=
  SetTripos.exists_implicativeTripos_iso P

/-! ### 2. Categorical Internal $\mathcal{L}_\in$-Models and Subobject Semantics -/

/-- An internal $\mathcal{L}_\in$-structure in a category `C` with finite limits, consisting of a
carrier object `obj`, a membership relation domain `memObj`, and a monomorphism
`memHom : memObj ⟶ obj ⨯ obj`. -/
structure InternalSetModel (C : Type*) [Category C] [HasFiniteLimits C] where
  /-- Carrier object `M : C` of the internal set-theoretic universe. -/
  obj : C
  /-- Domain object `E : C` of the internal membership relation. -/
  memObj : C
  /-- Membership monomorphism `m : E ⟶ M ⨯ M`. -/
  memHom : memObj ⟶ Limits.prod obj obj
  /-- Monicity of the membership morphism `memHom`. -/
  [mono_memHom : Mono memHom]

attribute [local instance] InternalSetModel.mono_memHom

section FiniteLimitStructures

variable {C : Type*} [Category C] [HasFiniteLimits C]

/-- Finite context object `M^n` defined iteratively by `M^0 = ⊤_ C` and `M^{n+1} = M^n ⨯ M`. -/
@[expose]
noncomputable def powObj (M : C) : ℕ → C
  | 0 => ⊤_ C
  | n + 1 => Limits.prod (powObj M n) M

@[simp]
theorem powObj_zero (M : C) : powObj M 0 = ⊤_ C := rfl

@[simp]
theorem powObj_succ (M : C) (n : ℕ) : powObj M (n + 1) = Limits.prod (powObj M n) M := rfl

/-- `i`-th variable projection `π_i : M^n ⟶ M` for `i : Fin n`. -/
noncomputable def varProj (M : C) : {n : ℕ} → Fin n → (powObj M n ⟶ M)
  | 0, i => i.elim0
  | _ + 1, i => Fin.lastCases Limits.prod.snd (fun j ↦ Limits.prod.fst ≫ varProj M j) i

@[simp]
theorem varProj_last (M : C) (n : ℕ) : varProj M (Fin.last n) = Limits.prod.snd := by
  rw [varProj]; exact Fin.lastCases_last

@[simp]
theorem varProj_castSucc (M : C) {n : ℕ} (j : Fin n) :
    varProj M j.castSucc = Limits.prod.fst ≫ varProj M j := by
  rw [varProj]; exact Fin.lastCases_castSucc j

/-- Context-weakening projection `M^{n+1} ⟶ M^n` forgetting the last variable. -/
noncomputable def dropLastProj (M : C) (n : ℕ) : powObj M (n + 1) ⟶ powObj M n := Limits.prod.fst

theorem dropLastProj_def (M : C) (n : ℕ) : dropLastProj M n = Limits.prod.fst := by rfl

/-- Interpretation of a first-order $\mathcal{L}_\in$-term in context `Fin n` as a morphism
`M^n ⟶ M`. -/
noncomputable def termProj (ℳ : InternalSetModel C) (n : ℕ) :
    FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n) → (powObj ℳ.obj n ⟶ ℳ.obj)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => varProj ℳ.obj i
  | .func f _ => Empty.elim f

@[simp]
theorem termProj_var_inr (ℳ : InternalSetModel C) (n : ℕ) (i : Fin n) :
    termProj ℳ n (.var (.inr i)) = varProj ℳ.obj i := by rfl

/-- Diagonal subobject `Δ_M : Subobject (M ⨯ M)` representing internal equality. -/
noncomputable def diagSubobject (M : C) : Subobject (Limits.prod M M) :=
  have : Mono (Limits.prod.lift (𝟙 M) (𝟙 M)) := mono_of_mono_fac (Limits.prod.lift_fst _ _)
  Subobject.mk (Limits.prod.lift (𝟙 M) (𝟙 M))

theorem diagSubobject_def (M : C) :
    diagSubobject M =
      (have : Mono (Limits.prod.lift (𝟙 M) (𝟙 M)) := mono_of_mono_fac (Limits.prod.lift_fst _ _)
       Subobject.mk (Limits.prod.lift (𝟙 M) (𝟙 M))) := by rfl

/-- Membership subobject `Subobject.mk ℳ.memHom : Subobject (M ⨯ M)`. -/
noncomputable def memSubobject (ℳ : InternalSetModel C) : Subobject (Limits.prod ℳ.obj ℳ.obj) :=
  Subobject.mk ℳ.memHom

theorem memSubobject_def (ℳ : InternalSetModel C) :
    memSubobject ℳ = Subobject.mk ℳ.memHom := by rfl

private lemma le_pullback_iff_exists_comm {X Z : C} (f : X ⟶ Z) (R : Subobject X)
    (S : Subobject Z) :
    R ≤ (Subobject.pullback f).obj S ↔ ∃ u : (R : C) ⟶ (S : C), R.arrow ≫ f = u ≫ S.arrow :=
  ⟨fun h ↦ ⟨Subobject.ofLE R _ h ≫ Subobject.pullbackπ f S,
      by rw [Category.assoc, (Subobject.isPullback f S).w, ← Category.assoc, Subobject.ofLE_arrow]⟩,
    fun ⟨u, hu⟩ ↦ Subobject.le_pullback_of_comm f u hu.symm⟩

private lemma mk_le_iff_pullback_eq_top {U X : C} (m : U ⟶ X) [Mono m] (N : Subobject X) :
    Subobject.mk m ≤ N ↔ (Subobject.pullback m).obj N = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr ((le_pullback_iff_exists_comm m ⊤ N).mpr
      ⟨(⊤ : Subobject U).arrow ≫ (Subobject.underlyingIso m).inv ≫ Subobject.ofLE _ N h, by
        rw [Category.assoc, Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]⟩),
    fun h ↦ let ⟨u, hu⟩ := (le_pullback_iff_exists_comm m ⊤ N).mp h.ge
      Subobject.le_of_comm ((Subobject.underlyingIso m).hom ≫ inv (⊤ : Subobject U).arrow ≫ u)
        (by rw [Category.assoc, Category.assoc, ← hu, IsIso.inv_hom_id_assoc,
          Subobject.underlyingIso_hom_comp_eq_mk])⟩

private lemma eq_of_section_equalizer {X Y : C} {f₁ f₂ : X ⟶ Y}
    (s : X ⟶ equalizer f₁ f₂) (hs : s ≫ equalizer.ι f₁ f₂ = 𝟙 X) : f₁ = f₂ := by
  simpa only [← Category.assoc, hs, Category.id_comp] using s ≫= equalizer.condition f₁ f₂

private lemma eq_of_top_le_mk_equalizer {X Y : C} {f₁ f₂ : X ⟶ Y}
    (h : (⊤ : Subobject X) ≤ Subobject.mk (equalizer.ι f₁ f₂)) : f₁ = f₂ :=
  eq_of_section_equalizer
    (inv (⊤ : Subobject X).arrow ≫ Subobject.ofLE _ _ h ≫ (Subobject.underlyingIso _).hom)
    (by rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.ofLE_arrow, IsIso.inv_hom_id])

private lemma pullback_fst_mk {X Z E : C} (h : X ⟶ Z) [Mono h] :
    (Subobject.pullback (Limits.prod.fst : Limits.prod Z E ⟶ Z)).obj (Subobject.mk h) =
      Subobject.mk (Limits.prod.map h (𝟙 E)) := by
  refine le_antisymm ?_ (Subobject.le_pullback_of_comm _ ((Subobject.underlyingIso _).hom ≫
      Limits.prod.fst ≫ (Subobject.underlyingIso h).inv) (by
      rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow, ← Limits.prod.map_fst h,
        ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]))
  obtain ⟨u, hu⟩ := (le_pullback_iff_exists_comm
    (Limits.prod.fst : Limits.prod Z E ⟶ Z) _ (Subobject.mk h)).mp le_rfl
  refine Subobject.le_of_comm (Limits.prod.lift (u ≫ (Subobject.underlyingIso h).hom)
    (((Subobject.pullback Limits.prod.fst).obj (Subobject.mk h)).arrow ≫ Limits.prod.snd) ≫
    (Subobject.underlyingIso (Limits.prod.map h (𝟙 E))).inv) ?_
  rw [Category.assoc, Subobject.underlyingIso_arrow]; apply Limits.prod.hom_ext <;> simp [← hu]

private lemma pullback_mk_equalizer {X Y W : C} (f : X ⟶ Y) (u v : Y ⟶ W) :
    (Subobject.pullback f).obj (Subobject.mk (equalizer.ι u v)) =
      Subobject.mk (equalizer.ι (f ≫ u) (f ≫ v)) := by
  refine le_antisymm ?_ (Subobject.le_pullback_of_comm f ((Subobject.underlyingIso _).hom ≫
      equalizer.lift (equalizer.ι (f ≫ u) (f ≫ v) ≫ f)
        (by simpa only [Category.assoc] using equalizer.condition (f ≫ u) (f ≫ v)) ≫
      (Subobject.underlyingIso (equalizer.ι u v)).inv)
      (by rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι,
        ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]))
  obtain ⟨k, hk⟩ := (le_pullback_iff_exists_comm f _ (Subobject.mk (equalizer.ι u v))).mp le_rfl
  have hk' : ((Subobject.pullback f).obj (Subobject.mk (equalizer.ι u v))).arrow ≫ f =
      (k ≫ (Subobject.underlyingIso (equalizer.ι u v)).hom) ≫ equalizer.ι u v := by
    rw [hk, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  refine Subobject.le_of_comm (equalizer.lift _ (by
      rw [← Category.assoc, hk', Category.assoc, equalizer.condition, ← Category.assoc, ← hk',
        Category.assoc]) ≫ (Subobject.underlyingIso (equalizer.ι (f ≫ u) (f ≫ v))).inv) ?_
  rw [Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι]

end FiniteLimitStructures

section ToposSemantics

variable {C : Type*} [Category C] [IsElementaryTopos C]

private noncomputable def nameGlobal {X : C} (R : Subobject X) :
    ⊤_ C ⟶ (PowerObject.of X).obj :=
  have : Mono (Limits.prod.lift R.arrow (terminal.from (R : C))) :=
    mono_of_mono_fac (Limits.prod.lift_fst _ _)
  (PowerObject.of X).transpose (Limits.prod.lift R.arrow (terminal.from (R : C)))

private noncomputable def nameConst {X : C} (R : Subobject X) : X ⟶ (PowerObject.of X).obj :=
  terminal.from X ≫ nameGlobal R

private lemma pullback_map_nameGlobal_eq {X : C} (R : Subobject X) :
    (Subobject.pullback (Limits.prod.map (𝟙 X) (nameGlobal R))).obj
        (PowerObject.of X).memSubobject =
      (Subobject.pullback (Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X)).obj R := by
  have : Mono (Limits.prod.lift R.arrow (terminal.from (R : C))) :=
    mono_of_mono_fac (Limits.prod.lift_fst _ _)
  rw [← (PowerObject.of X).relEquiv_apply, nameGlobal, (PowerObject.of X).relEquiv_transpose]
  refine le_antisymm
    (Subobject.le_pullback_of_comm _ (Subobject.underlyingIso _).hom (by
      simpa [Category.assoc] using Subobject.underlyingIso_hom_comp_eq_mk
        (Limits.prod.lift R.arrow (terminal.from (R : C))) =≫ Limits.prod.fst)) ?_
  obtain ⟨u, hu⟩ := (le_pullback_iff_exists_comm
    (Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) _ R).mp le_rfl
  refine Subobject.le_of_comm (u ≫ (Subobject.underlyingIso _).inv) ?_
  rw [Category.assoc, Subobject.underlyingIso_arrow]
  apply Limits.prod.hom_ext <;> [simp [← hu]; exact Subsingleton.elim _ _]

private lemma pullback_lift_id_nameConst {X : C} (R : Subobject X) :
    (Subobject.pullback (Limits.prod.lift (𝟙 X) (nameConst R))).obj
        (PowerObject.of X).memSubobject = R := by
  have hcomp : Limits.prod.lift (𝟙 X) (nameConst R) =
      Limits.prod.lift (𝟙 X) (terminal.from X) ≫ Limits.prod.map (𝟙 X) (nameGlobal R) := by
    apply Limits.prod.hom_ext <;> simp [nameConst]
  rw [hcomp, Subobject.pullback_comp, pullback_map_nameGlobal_eq,
    ← Subobject.pullback_comp, Limits.prod.lift_fst, Subobject.pullback_id]

private noncomputable def botSub (X : C) : Subobject X :=
  (Subobject.forall (Limits.prod.fst : Limits.prod X (PowerObject.of X).obj ⟶ X)).obj
    (PowerObject.of X).memSubobject

private lemma botSub_le {X : C} (R : Subobject X) : botSub X ≤ R := by
  have h := (Subobject.pullback (Limits.prod.lift (𝟙 X) (nameConst R))).monotone
    ((Subobject.le_forall_iff _ _ _).mp (le_rfl : botSub X ≤ botSub X))
  rwa [← Subobject.pullback_comp, Limits.prod.lift_fst, Subobject.pullback_id,
    pullback_lift_id_nameConst] at h

private lemma botSub_terminal_subobject_eq_top
    (S : Subobject ((botSub (⊤_ C) : Subobject (⊤_ C)) : C)) : S = ⊤ := by
  let B₀ := botSub (⊤_ C); have : Mono (S.arrow ≫ B₀.arrow) := mono_comp _ _
  refine Subobject.map_obj_injective B₀.arrow ?_
  have hS : (Subobject.map B₀.arrow).obj S = Subobject.mk (S.arrow ≫ B₀.arrow) := by
    conv_lhs => rw [← Subobject.mk_arrow S]
    exact Subobject.map_mk S.arrow B₀.arrow
  have hT : (Subobject.map B₀.arrow).obj ⊤ = B₀ := by
    conv_lhs => rw [← Subobject.mk_arrow (⊤ : Subobject _), Subobject.map_mk]
    conv_rhs => rw [← Subobject.mk_arrow B₀]
    exact Subobject.mk_eq_mk_of_comm _ _ (asIso (⊤ : Subobject _).arrow) (by simp)
  rw [hS, hT, le_antisymm (Subobject.le_of_comm ((Subobject.underlyingIso _).hom ≫ S.arrow)
    (by rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk])) (botSub_le _)]

private lemma botSub_terminal_prod_subobject_eq_top {W : C}
    (M : Subobject (Limits.prod ((botSub (⊤_ C) : Subobject (⊤_ C)) : C) W)) : M = ⊤ := by
  have hle := (botSub_terminal_subobject_eq_top
    ((Subobject.forall (Limits.prod.fst : Limits.prod _ W ⟶ _)).obj M)).ge
  rw [Subobject.le_forall_iff, Subobject.pullback_top] at hle; exact top_unique hle

private noncomputable def isInitial_botSub_terminal :
    IsInitial ((botSub (⊤_ C) : Subobject (⊤_ C)) : C) := by
  let B₀ := botSub (⊤_ C)
  have hmono : ∀ {Z : C} (f : (B₀ : C) ⟶ Z), Mono f := fun _ ↦
    ⟨fun _ _ _ ↦ (cancel_mono B₀.arrow).mp (Subsingleton.elim _ _)⟩
  have hex : ∀ X : C, Nonempty ((B₀ : C) ⟶ X) := fun X ↦ by
    let g : (B₀ : C) ⟶ (PowerObject.of X).obj := B₀.arrow ≫ nameGlobal (⊤ : Subobject X)
    have : Mono g := hmono g
    have hmk : @Subobject.mk _ _ _ _ g (hmono g) ≤ botSub (PowerObject.of X).obj := by
      rw [botSub, Subobject.le_forall_iff, pullback_fst_mk g, mk_le_iff_pullback_eq_top]
      exact botSub_terminal_prod_subobject_eq_top _
    exact ⟨(Subobject.underlyingIso g).inv ≫
      Subobject.ofLE _ _ (hmk.trans (botSub_le (Subobject.mk (PowerObject.of X).singleton))) ≫
      (Subobject.underlyingIso (PowerObject.of X).singleton).hom⟩
  exact IsInitial.ofUniqueHom (fun X ↦ (hex X).some) fun Y m ↦
    eq_of_top_le_mk_equalizer (botSub_terminal_subobject_eq_top
      (Subobject.mk (equalizer.ι m (hex Y).some))).ge

scoped instance instHasInitialOfIsElementaryTopos : HasInitial C :=
  isInitial_botSub_terminal.hasInitial

scoped instance instInitialMonoClassOfIsElementaryTopos : InitialMonoClass C where
  isInitial_mono_from {_} _ hI :=
    ⟨fun _ _ _ ↦ (cancel_mono (hI.uniqueUpToIso isInitial_botSub_terminal).hom).mp
      ((cancel_mono (botSub (⊤_ C)).arrow).mp (Subsingleton.elim _ _))⟩

private lemma hom_ext_of_to_initial {T V : C} (v : T ⟶ ⊥_ C) (m₁ m₂ : T ⟶ V) : m₁ = m₂ := by
  let e₀ : ⊥_ C ≅ ((botSub (⊤_ C) : Subobject (⊤_ C)) : C) :=
    initialIsInitial.uniqueUpToIso isInitial_botSub_terminal
  have h := congrArg (Subobject.pullback (Limits.prod.lift (v ≫ e₀.hom) (𝟙 T))).obj
    (botSub_terminal_prod_subobject_eq_top ((Subobject.pullback (Limits.prod.snd :
      Limits.prod ((botSub (⊤_ C) : Subobject (⊤_ C)) : C) T ⟶ T)).obj
      (Subobject.mk (equalizer.ι m₁ m₂))))
  rw [Subobject.pullback_top, ← Subobject.pullback_comp, Limits.prod.lift_snd,
    Subobject.pullback_id] at h
  exact eq_of_top_le_mk_equalizer h.ge

private lemma pullback_forall_prod_fst {X Y E : C} (f : X ⟶ Y) (M : Subobject (Limits.prod Y E)) :
    (Subobject.pullback f).obj ((Subobject.forall (Limits.prod.fst : Limits.prod Y E ⟶ Y)).obj M) =
      (Subobject.forall (Limits.prod.fst : Limits.prod X E ⟶ X)).obj
        ((Subobject.pullback (Limits.prod.map f (𝟙 E))).obj M) := by
  let 𝒞 := (@HasSubobjectClassifier.exists_classifier C _ _).some
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj E)
  let Φ : ∀ Z : C, Subobject (Limits.prod Z E) ≃
      (Z ⟶ ((Limits.prod.functor.obj E).rightAdjoint).obj 𝒞.Ω) := fun Z ↦
    (𝒞.predEquiv _).symm.trans (((Limits.prod.braiding Z E).homCongr (Iso.refl 𝒞.Ω)).trans
      (adj.homEquiv Z 𝒞.Ω))
  have hΦ : ∀ {Z' Z : C} (g : Z' ⟶ Z) (N : Subobject (Limits.prod Z E)),
      Φ Z' ((Subobject.pullback (Limits.prod.map g (𝟙 E))).obj N) = g ≫ Φ Z N := fun g N ↦ by
    have hp : (𝒞.predEquiv _).symm ((Subobject.pullback (Limits.prod.map g (𝟙 E))).obj N) =
        Limits.prod.map g (𝟙 E) ≫ (𝒞.predEquiv _).symm N := (𝒞.predEquiv _).injective
      (by rw [Equiv.apply_symm_apply, 𝒞.predEquiv_comp, Equiv.apply_symm_apply])
    have hb : (Limits.prod.braiding _ E).inv ≫ Limits.prod.map g (𝟙 E) =
        (Limits.prod.functor.obj E).map g ≫ (Limits.prod.braiding _ E).inv := by
      apply Limits.prod.hom_ext <;> simp
    change (adj.homEquiv _ 𝒞.Ω) ((Limits.prod.braiding _ E).inv ≫
        (𝒞.predEquiv _).symm ((Subobject.pullback (Limits.prod.map g (𝟙 E))).obj N) ≫ 𝟙 𝒞.Ω) =
      g ≫ (adj.homEquiv _ 𝒞.Ω) ((Limits.prod.braiding _ E).inv ≫
        (𝒞.predEquiv _).symm N ≫ 𝟙 𝒞.Ω)
    rw [hp, Category.comp_id, Category.comp_id, ← Category.assoc, hb, Category.assoc,
      Adjunction.homEquiv_naturality_left]
  have hfe : ∀ {Z : C} (N : Subobject (Limits.prod Z E)),
      (Subobject.forall (Limits.prod.fst : Limits.prod Z E ⟶ Z)).obj N =
        Subobject.mk (equalizer.ι (Φ Z N) (Φ Z ⊤)) := fun {Z} N ↦ eq_of_forall_le_iff fun S ↦ by
    rw [Subobject.le_forall_iff]; conv_lhs => rw [← S.mk_arrow]
    rw [pullback_fst_mk, mk_le_iff_pullback_eq_top, ← (Φ (S : C)).apply_eq_iff_eq, hΦ,
      show Φ (S : C) ⊤ = S.arrow ≫ Φ Z ⊤ by
        simpa only [Subobject.pullback_top] using hΦ S.arrow ⊤]
    refine ⟨fun h ↦ Subobject.le_of_comm
      (equalizer.lift S.arrow h ≫ (Subobject.underlyingIso _).inv)
      (by rw [Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι]), fun h ↦ ?_⟩
    have h1 := (Subobject.underlyingIso (equalizer.ι (Φ Z N) (Φ Z ⊤))).hom ≫=
      equalizer.condition (Φ Z N) (Φ Z ⊤)
    rw [← Category.assoc, ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk] at h1
    simpa only [← Category.assoc, Subobject.ofLE_arrow h] using (Subobject.ofLE S _ h) ≫= h1
  rw [hfe M, pullback_mk_equalizer, hfe, hΦ f M, ← Subobject.pullback_top (Limits.prod.map f (𝟙 E)),
    hΦ f ⊤]

scoped instance instHasImagesOfIsElementaryTopos : HasImages C where
  has_image {X Y} f := by
    let PX := PowerObject.of X; let PY := PowerObject.of Y
    let fInv := (PX.relEquiv PY.obj).symm
      ((Subobject.pullback (Limits.prod.map f (𝟙 PY.obj))).obj PY.memSubobject)
    let topX := (PX.relEquiv PY.obj).symm ⊤; let e := equalizer.ι fInv topX
    let imSub := (Subobject.forall (Limits.prod.fst :
      Limits.prod Y (equalizer fInv topX) ⟶ Y)).obj
      ((Subobject.pullback (Limits.prod.map (𝟙 Y) e)).obj PY.memSubobject)
    have hmap_eq : ∀ {W : C} (g : W ⟶ PY.obj), Limits.prod.map (𝟙 X) g ≫
        Limits.prod.map f (𝟙 PY.obj) = Limits.prod.map f (𝟙 W) ≫ Limits.prod.map (𝟙 Y) g :=
      fun _ ↦ by rw [Limits.prod.map_map, Limits.prod.map_map]; simp
    have him_pull : (Subobject.pullback f).obj imSub = ⊤ := by
      rw [pullback_forall_prod_fst, ← Subobject.pullback_comp]
      have h1 := congrArg (PX.relEquiv (equalizer fInv topX)) (equalizer.condition fInv topX)
      simp only [PX.relEquiv_comp] at h1
      change (Subobject.pullback _).obj (PX.relEquiv PY.obj fInv) =
        (Subobject.pullback _).obj (PX.relEquiv PY.obj topX) at h1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Subobject.pullback_top] at h1
      rw [← hmap_eq e, Subobject.pullback_comp, h1]
      exact top_unique ((Subobject.le_forall_iff _ _ _).mpr (by rw [Subobject.pullback_top]))
    obtain ⟨u₀, hu₀⟩ := (le_pullback_iff_exists_comm f ⊤ imSub).mp him_pull.ge
    let F₀ : MonoFactorisation f :=
      { I := (imSub : C), m := imSub.arrow, e := inv (⊤ : Subobject X).arrow ≫ u₀,
        fac := by rw [Category.assoc, ← hu₀, IsIso.inv_hom_id_assoc] }
    have hR_le : ∀ F' : MonoFactorisation f, imSub ≤ Subobject.mk F'.m := fun F' ↦ by
      let R := Subobject.mk F'.m
      have hR_top : (Subobject.pullback f).obj R = ⊤ := eq_top_iff.mpr
        ((le_pullback_iff_exists_comm f ⊤ R).mpr ⟨(⊤ : Subobject X).arrow ≫ F'.e ≫
          (Subobject.underlyingIso F'.m).inv, by
          rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow, F'.fac]⟩)
      have hcR : nameGlobal R ≫ fInv = nameGlobal R ≫ topX := by
        apply (PX.relEquiv (⊤_ C)).injective; simp only [PX.relEquiv_comp]
        change (Subobject.pullback _).obj (PX.relEquiv PY.obj fInv) =
          (Subobject.pullback _).obj (PX.relEquiv PY.obj topX)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Subobject.pullback_top,
          ← Subobject.pullback_comp, hmap_eq (nameGlobal R), Subobject.pullback_comp,
          pullback_map_nameGlobal_eq, ← Subobject.pullback_comp, Limits.prod.map_fst,
          Subobject.pullback_comp, hR_top, Subobject.pullback_top]
      have h := (Subobject.pullback (Limits.prod.lift (𝟙 Y)
        (terminal.from Y ≫ equalizer.lift (nameGlobal R) hcR))).monotone
        ((Subobject.le_forall_iff _ _ _).mp (le_rfl : imSub ≤ imSub))
      rwa [← Subobject.pullback_comp, Limits.prod.lift_fst, Subobject.pullback_id,
        ← Subobject.pullback_comp, show Limits.prod.lift (𝟙 Y) (terminal.from Y ≫
          equalizer.lift (nameGlobal R) hcR) ≫ Limits.prod.map (𝟙 Y) e =
          Limits.prod.lift (𝟙 Y) (nameConst R) by
          rw [Limits.prod.lift_map, Category.comp_id, Category.assoc, equalizer.lift_ι, nameConst],
        pullback_lift_id_nameConst] at h
    exact HasImage.mk ⟨F₀,
      { lift := fun F' ↦ Subobject.ofLE imSub _ (hR_le F') ≫ (Subobject.underlyingIso F'.m).hom,
        lift_fac := fun F' ↦ by
          rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow] }⟩

private noncomputable def supSub {Z : C} (P Q : Subobject Z) : Subobject Z :=
  let PZ := PowerObject.of Z
  let cont : Subobject Z → Subobject PZ.obj := fun A ↦
    (Subobject.forall (Limits.prod.snd : Limits.prod Z PZ.obj ⟶ PZ.obj)).obj
      (Subobject.imp ((Subobject.pullback Limits.prod.fst).obj A) PZ.memSubobject)
  (Subobject.forall (Limits.prod.fst : Limits.prod Z PZ.obj ⟶ Z)).obj
    (Subobject.imp ((Subobject.pullback Limits.prod.snd).obj (cont P ⊓ cont Q)) PZ.memSubobject)

private lemma supSub_le_iff {Z : C} (P Q R : Subobject Z) : supSub P Q ≤ R ↔ P ≤ R ∧ Q ≤ R := by
  let PZ := PowerObject.of Z
  let cont : Subobject Z → Subobject PZ.obj := fun A ↦
    (Subobject.forall (Limits.prod.snd : Limits.prod Z PZ.obj ⟶ PZ.obj)).obj
      (Subobject.imp ((Subobject.pullback Limits.prod.fst).obj A) PZ.memSubobject)
  have hleft : ∀ {A : Subobject Z}, cont P ⊓ cont Q ≤ cont A → A ≤ supSub P Q := fun {A} hle ↦ by
    rw [supSub, Subobject.le_forall_iff, Subobject.le_imp_iff]
    have hc := (Subobject.le_forall_iff _ _ _).mp (le_rfl : cont A ≤ cont A)
    rw [Subobject.le_imp_iff, inf_comm] at hc
    exact (inf_le_inf_left _ ((Subobject.pullback Limits.prod.snd).monotone hle)).trans hc
  refine ⟨fun h ↦ ⟨(hleft inf_le_left).trans h, (hleft inf_le_right).trans h⟩,
    fun ⟨hPR, hQR⟩ ↦ ?_⟩
  have : Mono (nameGlobal R) := mono_of_mono_fac (Subsingleton.elim (nameGlobal R ≫
    terminal.from _) (𝟙 (⊤_ C)))
  have hcont : ∀ {A : Subobject Z}, A ≤ R → Subobject.mk (nameGlobal R) ≤ cont A := fun hAR ↦ by
    rw [Subobject.le_forall_iff, Subobject.le_imp_iff]
    let m := Limits.prod.map (𝟙 Z) (nameGlobal R)
    obtain ⟨u, hu⟩ := (le_pullback_iff_exists_comm
      (Limits.prod.snd : Limits.prod Z PZ.obj ⟶ PZ.obj) _ (Subobject.mk (nameGlobal R))).mp le_rfl
    have hsnd : (Subobject.pullback (Limits.prod.snd : Limits.prod Z PZ.obj ⟶ PZ.obj)).obj
        (Subobject.mk (nameGlobal R)) ≤ Subobject.mk m :=
      Subobject.le_of_comm (Limits.prod.lift (_ ≫ Limits.prod.fst)
          (u ≫ (Subobject.underlyingIso (nameGlobal R)).hom) ≫ (Subobject.underlyingIso m).inv)
        (by rw [Category.assoc, Subobject.underlyingIso_arrow]; apply Limits.prod.hom_ext
            · rw [Category.assoc, Limits.prod.map_fst, Category.comp_id, Limits.prod.lift_fst]
            · rw [Category.assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc,
                Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, ← hu])
    refine (inf_le_inf_right _ hsnd).trans ?_
    rw [inf_comm, ← Subobject.exists_pullback_eq_inf_of_mono m]
    refine (Subobject.existsPullbackAdj m).gc.l_le ?_
    rw [pullback_map_nameGlobal_eq, ← Subobject.pullback_comp, Limits.prod.map_fst,
      Category.comp_id]
    exact (Subobject.pullback Limits.prod.fst).monotone hAR
  have hPQ := (mk_le_iff_pullback_eq_top (nameGlobal R) (cont P ⊓ cont Q)).mp
    (le_inf (hcont hPR) (hcont hQR))
  have h := (Subobject.pullback (Limits.prod.lift (𝟙 Z) (nameConst R))).monotone
    ((Subobject.le_imp_iff _ _ _).mp ((Subobject.le_forall_iff _ _ _).mp
      (le_rfl : supSub P Q ≤ supSub P Q)))
  rw [(Subobject.existsPullbackAdj (Limits.prod.lift (𝟙 Z) (nameConst R))).gc.u_inf,
    ← Subobject.pullback_comp, Limits.prod.lift_fst, Subobject.pullback_id,
    ← Subobject.pullback_comp, Limits.prod.lift_snd] at h
  change supSub P Q ⊓ (Subobject.pullback (terminal.from Z ≫ nameGlobal R)).obj
    (cont P ⊓ cont Q) ≤ _ at h
  rwa [Subobject.pullback_comp, hPQ, Subobject.pullback_top, inf_top_eq,
    pullback_lift_id_nameConst] at h

private lemma pullback_supSub {W Z : C} (f : W ⟶ Z) (P Q : Subobject Z) :
    (Subobject.pullback f).obj (supSub P Q) =
      supSub ((Subobject.pullback f).obj P) ((Subobject.pullback f).obj Q) :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [supSub_le_iff, ← Subobject.le_forall_iff, supSub_le_iff, Subobject.le_forall_iff,
      Subobject.le_forall_iff]

private lemma supSub_inf_distrib {Z : C} (P Q B : Subobject Z) :
    supSub P Q ⊓ B = supSub (P ⊓ B) (Q ⊓ B) :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [supSub_le_iff, ← Subobject.le_imp_iff, supSub_le_iff, Subobject.le_imp_iff,
      Subobject.le_imp_iff]

private lemma hasBinaryCoproduct_of_isElementaryTopos (X Y : C) : HasBinaryCoproduct X Y := by
  let PX := PowerObject.of X; let PY := PowerObject.of Y
  let inl₀ := Limits.prod.lift PX.singleton (terminal.from X ≫ nameGlobal (⊥ : Subobject Y))
  let inr₀ := Limits.prod.lift (terminal.from Y ≫ nameGlobal (⊥ : Subobject X)) PY.singleton
  have : Mono inl₀ := mono_of_mono_fac (Limits.prod.lift_fst _ _)
  have : Mono inr₀ := mono_of_mono_fac (Limits.prod.lift_snd _ _)
  let U := supSub (Subobject.mk inl₀) (Subobject.mk inr₀)
  let i₁ := (Subobject.underlyingIso inl₀).inv ≫
    Subobject.ofLE _ U ((supSub_le_iff _ _ U).mp le_rfl).1
  let i₂ := (Subobject.underlyingIso inr₀).inv ≫
    Subobject.ofLE _ U ((supSub_le_iff _ _ U).mp le_rfl).2
  have hi₁ : i₁ ≫ U.arrow = inl₀ := by
    rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  have hi₂ : i₂ ≫ U.arrow = inr₀ := by
    rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  have : Mono i₁ := mono_of_mono_fac hi₁; have : Mono i₂ := mono_of_mono_fac hi₂
  have hdisj : ∀ {T V : C} (a : T ⟶ X) (b : T ⟶ Y), a ≫ i₁ = b ≫ i₂ →
      ∀ m₁ m₂ : T ⟶ V, m₁ = m₂ := fun {T V} a b hab m₁ m₂ ↦ by
    have hab_Z : a ≫ inl₀ = b ≫ inr₀ := by rw [← hi₁, ← hi₂, ← Category.assoc, hab, Category.assoc]
    have h1 := hab_Z =≫ Limits.prod.fst
    rw [Category.assoc, Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst,
      ← Category.assoc, Subsingleton.elim (b ≫ terminal.from Y) (a ≫ terminal.from X),
      Category.assoc] at h1
    have htop : (Subobject.pullback (Limits.prod.lift a (a ≫ PX.singleton))).obj
        PX.memSubobject = ⊤ := by
      rw [show Limits.prod.lift a (a ≫ PX.singleton) =
          a ≫ Limits.diag X ≫ Limits.prod.map (𝟙 X) PX.singleton by
          apply Limits.prod.hom_ext <;> simp, Subobject.pullback_comp, Subobject.pullback_comp,
        ← PX.relEquiv_apply, PX.relEquiv_singleton, Subobject.pullback_self, Subobject.pullback_top]
    have hbot : (Subobject.pullback (Limits.prod.lift a (a ≫ PX.singleton))).obj
        PX.memSubobject = (Subobject.pullback a).obj (⊥ : Subobject X) := by
      rw [show Limits.prod.lift a (a ≫ PX.singleton) =
          a ≫ Limits.prod.lift (𝟙 X) (nameConst (⊥ : Subobject X)) by
          rw [Limits.prod.comp_lift, Category.comp_id, h1]; rfl,
        Subobject.pullback_comp, pullback_lift_id_nameConst]
    obtain ⟨v₀, _⟩ := (le_pullback_iff_exists_comm a ⊤ (Subobject.mk (initial.to X))).mp
      ((hbot.symm.trans htop).ge)
    exact hom_ext_of_to_initial
      (inv (⊤ : Subobject T).arrow ≫ v₀ ≫ (Subobject.underlyingIso (initial.to X)).hom) m₁ m₂
  have hsplit : ∀ {W : C} (m : W ⟶ (U : C)) [Mono m], (∃ u₁, u₁ ≫ m = i₁) →
      (∃ u₂, u₂ ≫ m = i₂) → ∃ s, s ≫ m = 𝟙 (U : C) := fun m _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ by
    have : Mono (m ≫ U.arrow) := mono_comp _ _
    have hle := (supSub_le_iff _ _ (Subobject.mk (m ≫ U.arrow))).mpr
      ⟨Subobject.mk_le_mk_of_comm u₁ (by rw [← Category.assoc, hu₁, hi₁]),
       Subobject.mk_le_mk_of_comm u₂ (by rw [← Category.assoc, hu₂, hi₂])⟩
    exact ⟨Subobject.ofLE U _ hle ≫ (Subobject.underlyingIso _).hom, (cancel_mono U.arrow).mp (by
      rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
        Subobject.ofLE_arrow, Category.id_comp])⟩
  have hcoprod : ∀ {W : C} (f : X ⟶ W) (g : Y ⟶ W),
      ∃ d : (U : C) ⟶ W, i₁ ≫ d = f ∧ i₂ ≫ d = g := fun {W} f g ↦ by
    let γ₁ := Limits.prod.lift i₁ f; let γ₂ := Limits.prod.lift i₂ g
    have : Mono γ₁ := mono_of_mono_fac (Limits.prod.lift_fst _ _)
    have : Mono γ₂ := mono_of_mono_fac (Limits.prod.lift_fst _ _)
    let Γ := supSub (Subobject.mk γ₁) (Subobject.mk γ₂)
    let p := Γ.arrow ≫ Limits.prod.fst; let q := Γ.arrow ≫ Limits.prod.snd
    let j₁ := (Subobject.underlyingIso γ₁).inv ≫
      Subobject.ofLE _ Γ ((supSub_le_iff _ _ Γ).mp le_rfl).1
    let j₂ := (Subobject.underlyingIso γ₂).inv ≫
      Subobject.ofLE _ Γ ((supSub_le_iff _ _ Γ).mp le_rfl).2
    have hj₁ : j₁ ≫ Γ.arrow = γ₁ := by
      rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
    have hj₂ : j₂ ≫ Γ.arrow = γ₂ := by
      rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
    have hj₁_p : j₁ ≫ p = i₁ := by rw [← Category.assoc, hj₁, Limits.prod.lift_fst]
    have hj₂_p : j₂ ≫ p = i₂ := by rw [← Category.assoc, hj₂, Limits.prod.lift_fst]
    have hp_mono : Mono p := ⟨fun {T} u₁ u₂ hp ↦ by
      suffices hq : u₁ ≫ q = u₂ ≫ q from (cancel_mono Γ.arrow).mp
        (Limits.prod.hom_ext (by simpa [p] using hp) (by simpa [q] using hq))
      let A₁ := (Subobject.pullback (u₁ ≫ Γ.arrow)).obj (Subobject.mk γ₁)
      let A₂ := (Subobject.pullback (u₁ ≫ Γ.arrow)).obj (Subobject.mk γ₂)
      let B₁ := (Subobject.pullback (u₂ ≫ Γ.arrow)).obj (Subobject.mk γ₁)
      let B₂ := (Subobject.pullback (u₂ ≫ Γ.arrow)).obj (Subobject.mk γ₂)
      let EqS := Subobject.mk (equalizer.ι (u₁ ≫ q) (u₂ ≫ q))
      have hdiag : ∀ {A : C} (γ : A ⟶ Limits.prod (U : C) W) [Mono γ]
          (i : A ⟶ (U : C)) (h : A ⟶ W) [Mono i] (h1 : γ ≫ Limits.prod.fst = i)
          (h2 : γ ≫ Limits.prod.snd = h),
          (Subobject.pullback (u₁ ≫ Γ.arrow)).obj (Subobject.mk γ) ⊓
            (Subobject.pullback (u₂ ≫ Γ.arrow)).obj (Subobject.mk γ) ≤ EqS :=
        fun {A} γ _ i h _ h1 h2 ↦ by
          let S := (Subobject.pullback (u₁ ≫ Γ.arrow)).obj (Subobject.mk γ) ⊓
            (Subobject.pullback (u₂ ≫ Γ.arrow)).obj (Subobject.mk γ)
          obtain ⟨a₁, ha₁⟩ := (le_pullback_iff_exists_comm _ S _).mp inf_le_left
          obtain ⟨a₂, ha₂⟩ := (le_pullback_iff_exists_comm _ S _).mp inf_le_right
          have hpr : ∀ {u a} (ha : S.arrow ≫ u ≫ Γ.arrow = a ≫ (Subobject.mk γ).arrow),
              S.arrow ≫ u ≫ p = (a ≫ (Subobject.underlyingIso γ).hom) ≫ i ∧
              S.arrow ≫ u ≫ q = (a ≫ (Subobject.underlyingIso γ).hom) ≫ h := fun ha ↦ by
            rw [← Subobject.underlyingIso_hom_comp_eq_mk γ, ← Category.assoc] at ha
            exact ⟨by simpa only [p, Category.assoc, h1] using ha =≫ Limits.prod.fst,
              by simpa only [q, Category.assoc, h2] using ha =≫ Limits.prod.snd⟩
          obtain ⟨hp1, hq1⟩ := hpr ha₁; obtain ⟨hp2, hq2⟩ := hpr ha₂
          have hx := (cancel_mono i).mp (hp1.symm.trans ((S.arrow ≫= hp).trans hp2))
          exact Subobject.le_of_comm (equalizer.lift S.arrow (by
            simpa only [Category.assoc] using hq1.trans ((congrArg (· ≫ h) hx).trans hq2.symm)) ≫
            (Subobject.underlyingIso _).inv)
            (by rw [Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι])
      have hcross : ∀ (v₁ v₂ : T ⟶ (Γ : C)), v₁ ≫ p = v₂ ≫ p →
          (Subobject.pullback (v₁ ≫ Γ.arrow)).obj (Subobject.mk γ₁) ⊓
            (Subobject.pullback (v₂ ≫ Γ.arrow)).obj (Subobject.mk γ₂) ≤ EqS := fun v₁ v₂ hv ↦ by
        let S := (Subobject.pullback (v₁ ≫ Γ.arrow)).obj (Subobject.mk γ₁) ⊓
          (Subobject.pullback (v₂ ≫ Γ.arrow)).obj (Subobject.mk γ₂)
        obtain ⟨a₁, ha₁⟩ := (le_pullback_iff_exists_comm _ S _).mp inf_le_left
        obtain ⟨b₂, hb₂⟩ := (le_pullback_iff_exists_comm _ S _).mp inf_le_right
        rw [← Subobject.underlyingIso_hom_comp_eq_mk γ₁, ← Category.assoc] at ha₁
        rw [← Subobject.underlyingIso_hom_comp_eq_mk γ₂, ← Category.assoc] at hb₂
        have h1 : S.arrow ≫ v₁ ≫ p = (a₁ ≫ (Subobject.underlyingIso γ₁).hom) ≫ i₁ := by
          simpa only [p, γ₁, Category.assoc, Limits.prod.lift_fst] using ha₁ =≫ Limits.prod.fst
        have h2 : S.arrow ≫ v₂ ≫ p = (b₂ ≫ (Subobject.underlyingIso γ₂).hom) ≫ i₂ := by
          simpa only [p, γ₂, Category.assoc, Limits.prod.lift_fst] using hb₂ =≫ Limits.prod.fst
        exact Subobject.le_of_comm (equalizer.lift S.arrow (by
          simpa only [Category.assoc] using hdisj _ _
            (h1.symm.trans ((S.arrow ≫= hv).trans h2)) (S.arrow ≫ u₁ ≫ q) (S.arrow ≫ u₂ ≫ q)) ≫
          (Subobject.underlyingIso _).inv)
          (by rw [Category.assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι])
      have hpb : ∀ u : T ⟶ (Γ : C), supSub ((Subobject.pullback (u ≫ Γ.arrow)).obj
          (Subobject.mk γ₁)) ((Subobject.pullback (u ≫ Γ.arrow)).obj (Subobject.mk γ₂)) = ⊤ :=
        fun u ↦ by rw [← pullback_supSub, eq_top_iff, le_pullback_iff_exists_comm]
                   exact ⟨(⊤ : Subobject T).arrow ≫ u, (Category.assoc _ _ _).symm⟩
      have hdist : (⊤ : Subobject T) =
          supSub (supSub (A₁ ⊓ B₁) (A₁ ⊓ B₂)) (supSub (A₂ ⊓ B₁) (A₂ ⊓ B₂)) := by
        calc (⊤ : Subobject T) = supSub A₁ A₂ ⊓ supSub B₁ B₂ := by rw [hpb u₁, hpb u₂, top_inf_eq]
          _ = supSub (A₁ ⊓ supSub B₁ B₂) (A₂ ⊓ supSub B₁ B₂) := supSub_inf_distrib _ _ _
          _ = supSub (supSub (B₁ ⊓ A₁) (B₂ ⊓ A₁)) (supSub (B₁ ⊓ A₂) (B₂ ⊓ A₂)) := by
              rw [inf_comm A₁, inf_comm A₂, supSub_inf_distrib, supSub_inf_distrib]
          _ = supSub (supSub (A₁ ⊓ B₁) (A₁ ⊓ B₂)) (supSub (A₂ ⊓ B₁) (A₂ ⊓ B₂)) := by
              rw [inf_comm B₁ A₁, inf_comm B₂ A₁, inf_comm B₁ A₂, inf_comm B₂ A₂]
      refine eq_of_top_le_mk_equalizer (hdist ▸ (supSub_le_iff _ _ EqS).mpr ⟨?_, ?_⟩)
      · exact (supSub_le_iff _ _ EqS).mpr
          ⟨hdiag γ₁ i₁ f (Limits.prod.lift_fst _ _) (Limits.prod.lift_snd _ _), hcross u₁ u₂ hp⟩
      · exact (supSub_le_iff _ _ EqS).mpr ⟨inf_comm A₂ B₁ ▸ hcross u₂ u₁ hp.symm,
          hdiag γ₂ i₂ g (Limits.prod.lift_fst _ _) (Limits.prod.lift_snd _ _)⟩⟩
    obtain ⟨s, hsp⟩ := hsplit p ⟨j₁, hj₁_p⟩ ⟨j₂, hj₂_p⟩
    have hps : p ≫ s = 𝟙 (Γ : C) :=
      (cancel_mono p).mp (by rw [Category.assoc, hsp, Category.comp_id, Category.id_comp])
    exact ⟨s ≫ q,
      by rw [← hj₁_p, Category.assoc, ← Category.assoc p s q, hps, Category.id_comp,
        ← Category.assoc, hj₁, Limits.prod.lift_snd],
      by rw [← hj₂_p, Category.assoc, ← Category.assoc p s q, hps, Category.id_comp,
        ← Category.assoc, hj₂, Limits.prod.lift_snd]⟩
  exact HasColimit.mk ⟨BinaryCofan.mk i₁ i₂, BinaryCofan.IsColimit.mk _
    (fun f g ↦ (hcoprod f g).choose) (fun f g ↦ (hcoprod f g).choose_spec.1)
    (fun f g ↦ (hcoprod f g).choose_spec.2) fun f g m hm₁ hm₂ ↦
      let ⟨s, hs⟩ := hsplit (equalizer.ι m (hcoprod f g).choose)
        ⟨equalizer.lift i₁ (hm₁.trans (hcoprod f g).choose_spec.1.symm), equalizer.lift_ι _ _⟩
        ⟨equalizer.lift i₂ (hm₂.trans (hcoprod f g).choose_spec.2.symm), equalizer.lift_ι _ _⟩
      eq_of_section_equalizer s hs⟩

scoped instance instHasBinaryCoproductsOfIsElementaryTopos : HasBinaryCoproducts C :=
  let _ : ∀ X Y : C, HasColimit (pair X Y) := hasBinaryCoproduct_of_isElementaryTopos
  hasBinaryCoproducts_of_hasColimit_pair C

/-- Internal categorical interpretation of a classical $\mathcal{L}_\in$-formula
`φ : BoundedFormula Empty n` as a subobject in `Subobject (powObj ℳ.obj n)`. -/
noncomputable def subobjectInterp (ℳ : InternalSetModel C) :
    (n : ℕ) → FirstOrder.Language.setTheory.BoundedFormula Empty n → Subobject (powObj ℳ.obj n)
  | _, .falsum => ⊥
  | n, .equal t₁ t₂ =>
      (Subobject.pullback (Limits.prod.lift (termProj ℳ n t₁) (termProj ℳ n t₂))).obj
        (diagSubobject ℳ.obj)
  | n, .rel .mem ts =>
      (Subobject.pullback (Limits.prod.lift (termProj ℳ n (ts 0)) (termProj ℳ n (ts 1)))).obj
        (memSubobject ℳ)
  | n, .imp φ ψ => Subobject.imp (subobjectInterp ℳ n φ) (subobjectInterp ℳ n ψ)
  | n, .all φ => (Subobject.forall (dropLastProj ℳ.obj n)).obj (subobjectInterp ℳ (n + 1) φ)

@[simp] theorem subobjectInterp_falsum (ℳ : InternalSetModel C) (n : ℕ) :
    subobjectInterp ℳ n .falsum = ⊥ := by rfl

@[simp] theorem subobjectInterp_equal (ℳ : InternalSetModel C) (n : ℕ)
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    subobjectInterp ℳ n (.equal t₁ t₂) =
      (Subobject.pullback (Limits.prod.lift (termProj ℳ n t₁) (termProj ℳ n t₂))).obj
        (diagSubobject ℳ.obj) := by rfl

@[simp] theorem subobjectInterp_rel_mem (ℳ : InternalSetModel C) (n : ℕ)
    (ts : Fin 2 → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    subobjectInterp ℳ n (.rel .mem ts) =
      (Subobject.pullback (Limits.prod.lift (termProj ℳ n (ts 0)) (termProj ℳ n (ts 1)))).obj
        (memSubobject ℳ) := by rfl

@[simp] theorem subobjectInterp_imp (ℳ : InternalSetModel C) (n : ℕ)
    (φ ψ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    subobjectInterp ℳ n (.imp φ ψ) =
      Subobject.imp (subobjectInterp ℳ n φ) (subobjectInterp ℳ n ψ) := by rfl

@[simp] theorem subobjectInterp_all (ℳ : InternalSetModel C) (n : ℕ)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    subobjectInterp ℳ n (.all φ) =
      (Subobject.forall (dropLastProj ℳ.obj n)).obj (subobjectInterp ℳ (n + 1) φ) := by rfl

/-- Internal categorical interpretation of an intuitionistic $\mathcal{L}_\in$-formula
`φ : IntFormula n` as a subobject in `Subobject (powObj ℳ.obj n)`. -/
noncomputable def intSubobjectInterp (ℳ : InternalSetModel C) :
    (n : ℕ) → IntFormula n → Subobject (powObj ℳ.obj n)
  | _, .falsum => ⊥
  | _, .top => ⊤
  | _, .equal i j =>
      (Subobject.pullback (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj
        (diagSubobject ℳ.obj)
  | _, .mem i j =>
      (Subobject.pullback (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj
        (memSubobject ℳ)
  | n, .and φ ψ => intSubobjectInterp ℳ n φ ⊓ intSubobjectInterp ℳ n ψ
  | n, .or φ ψ => intSubobjectInterp ℳ n φ ⊔ intSubobjectInterp ℳ n ψ
  | n, .imp φ ψ => Subobject.imp (intSubobjectInterp ℳ n φ) (intSubobjectInterp ℳ n ψ)
  | n, .all φ => (Subobject.forall (dropLastProj ℳ.obj n)).obj (intSubobjectInterp ℳ (n + 1) φ)
  | n, .ex φ => (Subobject.exists (dropLastProj ℳ.obj n)).obj (intSubobjectInterp ℳ (n + 1) φ)

@[simp] theorem intSubobjectInterp_falsum (ℳ : InternalSetModel C) (n : ℕ) :
    intSubobjectInterp ℳ n .falsum = ⊥ := by rfl

@[simp] theorem intSubobjectInterp_top (ℳ : InternalSetModel C) (n : ℕ) :
    intSubobjectInterp ℳ n .top = ⊤ := by rfl

@[simp] theorem intSubobjectInterp_equal (ℳ : InternalSetModel C) (n : ℕ) (i j : Fin n) :
    intSubobjectInterp ℳ n (.equal i j) =
      (Subobject.pullback (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj
        (diagSubobject ℳ.obj) := by rfl

@[simp] theorem intSubobjectInterp_mem (ℳ : InternalSetModel C) (n : ℕ) (i j : Fin n) :
    intSubobjectInterp ℳ n (.mem i j) =
      (Subobject.pullback (Limits.prod.lift (varProj ℳ.obj i) (varProj ℳ.obj j))).obj
        (memSubobject ℳ) := by rfl

@[simp] theorem intSubobjectInterp_and (ℳ : InternalSetModel C) (n : ℕ) (φ ψ : IntFormula n) :
    intSubobjectInterp ℳ n (.and φ ψ) =
      intSubobjectInterp ℳ n φ ⊓ intSubobjectInterp ℳ n ψ := by rfl

@[simp] theorem intSubobjectInterp_or (ℳ : InternalSetModel C) (n : ℕ) (φ ψ : IntFormula n) :
    intSubobjectInterp ℳ n (.or φ ψ) =
      intSubobjectInterp ℳ n φ ⊔ intSubobjectInterp ℳ n ψ := by rfl

@[simp] theorem intSubobjectInterp_imp (ℳ : InternalSetModel C) (n : ℕ) (φ ψ : IntFormula n) :
    intSubobjectInterp ℳ n (.imp φ ψ) =
      Subobject.imp (intSubobjectInterp ℳ n φ) (intSubobjectInterp ℳ n ψ) := by rfl

@[simp] theorem intSubobjectInterp_all (ℳ : InternalSetModel C) (n : ℕ) (φ : IntFormula (n + 1)) :
    intSubobjectInterp ℳ n (.all φ) =
      (Subobject.forall (dropLastProj ℳ.obj n)).obj (intSubobjectInterp ℳ (n + 1) φ) := by rfl

@[simp] theorem intSubobjectInterp_ex (ℳ : InternalSetModel C) (n : ℕ) (φ : IntFormula (n + 1)) :
    intSubobjectInterp ℳ n (.ex φ) =
      (Subobject.exists (dropLastProj ℳ.obj n)).obj (intSubobjectInterp ℳ (n + 1) φ) := by rfl

/-- Embedding `ofBoundedFormula` into `IntFormula` preserves internal subobject semantics. -/
theorem intSubobjectInterp_ofBoundedFormula (ℳ : InternalSetModel C) {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    intSubobjectInterp ℳ n (ofBoundedFormula φ) = subobjectInterp ℳ n φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      rcases t₁ with ⟨e | i⟩ | ⟨f, _⟩; · exact isEmptyElim e
      · rcases t₂ with ⟨e | j⟩ | ⟨f, _⟩; · exact isEmptyElim e
        · rfl
        · exact isEmptyElim f
      · exact isEmptyElim f
  | rel r ts =>
      cases r; rcases h0 : ts 0 with ⟨e | i⟩ | ⟨f, _⟩; · exact isEmptyElim e
      · rcases h1 : ts 1 with ⟨e | j⟩ | ⟨f, _⟩; · exact isEmptyElim e
        · have hmem : ofBoundedFormula (.rel FirstOrder.Language.setTheoryRel.mem ts) =
              IntFormula.mem i j := by
            change (match ts 0, ts 1 with
              | .var (.inl e), _ => isEmptyElim e | _, .var (.inl e) => isEmptyElim e
              | .func f _, _ => isEmptyElim f | _, .func f _ => isEmptyElim f
              | .var (.inr i), .var (.inr j) => IntFormula.mem i j) = IntFormula.mem i j
            rw [h0, h1]
          rw [hmem, intSubobjectInterp_mem, subobjectInterp_rel_mem, h0, h1,
            termProj_var_inr, termProj_var_inr]
        · exact isEmptyElim f
      · exact isEmptyElim f
  | imp _ _ ih₁ ih₂ =>
      change intSubobjectInterp ℳ _ (.imp (ofBoundedFormula _) (ofBoundedFormula _)) = _
      rw [intSubobjectInterp_imp, subobjectInterp_imp, ih₁, ih₂]
  | all _ ih =>
      change intSubobjectInterp ℳ _ (.all (ofBoundedFormula _)) = _
      rw [intSubobjectInterp_all, subobjectInterp_all, ih]

/-- Internal satisfaction `ℳ ⊨ φ` of a closed intuitionistic sentence `φ : IntFormula 0` in the
elementary topos `C`. -/
def InternalSetModel.SatisfiesInt (ℳ : InternalSetModel C) (φ : IntFormula 0) : Prop :=
  intSubobjectInterp ℳ 0 φ = ⊤

@[simp] theorem InternalSetModel.satisfiesInt_iff (ℳ : InternalSetModel C) (φ : IntFormula 0) :
    ℳ.SatisfiesInt φ ↔ intSubobjectInterp ℳ 0 φ = ⊤ := by rfl

/-- Internal satisfaction `ℳ ⊨ σ` of a closed first-order sentence
`σ : FirstOrder.Language.setTheory.Sentence` in the elementary topos `C`. -/
def InternalSetModel.Satisfies (ℳ : InternalSetModel C)
    (σ : FirstOrder.Language.setTheory.Sentence) : Prop :=
  subobjectInterp ℳ 0 σ = ⊤

@[simp] theorem InternalSetModel.satisfies_iff (ℳ : InternalSetModel C)
    (σ : FirstOrder.Language.setTheory.Sentence) :
    ℳ.Satisfies σ ↔ subobjectInterp ℳ 0 σ = ⊤ := by rfl

/-- Equivalence between classical satisfaction `ℳ.Satisfies σ` and intuitionistic satisfaction
`ℳ.SatisfiesInt (ofBoundedFormula σ)`. -/
theorem InternalSetModel.satisfies_iff_satisfiesInt_ofBoundedFormula (ℳ : InternalSetModel C)
    (σ : FirstOrder.Language.setTheory.Sentence) :
    ℳ.Satisfies σ ↔ ℳ.SatisfiesInt (ofBoundedFormula σ) := by
  rw [InternalSetModel.satisfies_iff, InternalSetModel.satisfiesInt_iff,
    intSubobjectInterp_ofBoundedFormula]

end ToposSemantics

end Papers.arxiv_2301_11740
