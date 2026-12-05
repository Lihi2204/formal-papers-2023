module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.HomotopyCokernel
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Natural Nullhomotopies and `Θ`-Strong Colimits

This module formalizes the middle part of Section 3 of *Completion under strong homotopy cokernels*
(Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- natural nullhomotopies `NaturalNullhomotopy` between parallel functors into a category with
  nullhomotopies, with constructors `ofDiscrete`, `whiskerLeftFunctor`, `whiskerNatIsoLeft`,
  `ofCocone`, and functorial image `NullhomotopyFunctor.mapNaturalNullhomotopy`;
- `Θ`-strong colimits `IsStrongColimit`, including `descHom`, invariance under nullhomotopy
  isomorphisms, cocone isomorphisms, diagram natural isomorphisms, and diagram equivalences, plus
  joint nullhomotopy cancellation (`IsStrongColimit.hom_ext_nullhomotopy`);
- `Θ`-strong initial objects `IsStrongInitial`, equivalence with `Θ`-orthogonality and empty
  `Θ`-strong colimits, characterization of `Θ`-strong pushouts both via `PushoutCocone.mk`
  (`isStrongColimit_pushoutCocone_iff`) and explicitly via the mediating morphism `hp.desc x y wxy`
  (`isStrongPushout_iff_desc`), pushout nullhomotopy cancellation
  (`isStrongPushout_hom_ext_nullhomotopy`), and trivial homotopy cokernels out of a `Θ`-strong
  initial object (`isHomotopyCokernel_of_isStrongInitial`,
  `isStrongHomotopyCokernel_of_isStrongInitial`).

## Main declarations

- `Papers.arxiv_2310_00279.NaturalNullhomotopy`, `NaturalNullhomotopy.ofDiscrete`,
  `NaturalNullhomotopy.whiskerLeftFunctor`, `NaturalNullhomotopy.whiskerNatIsoLeft`,
  `NaturalNullhomotopy.ofCocone`, `NullhomotopyFunctor.mapNaturalNullhomotopy`
- `Papers.arxiv_2310_00279.IsStrongColimit`, `isStrongColimit_def`, `isStrongColimit_iff`,
  `isStrongColimit_iff_isColimit_desc`, `IsStrongColimit.descHom`,
  `IsStrongColimit.heq_whiskerLeft_descHom`, `IsStrongColimit.whiskerLeft_descHom`,
  `IsStrongColimit.eq_descHom`, `IsStrongColimit.hom_ext_nullhomotopy`,
  `IsStrongColimit.of_iso`, `IsStrongColimit.of_isoCocone`, `IsStrongColimit.of_natIso`,
  `IsStrongColimit.of_equiv`
- `Papers.arxiv_2310_00279.IsStrongInitial`, `isStrongInitial_def`, `isStrongInitial_iff`,
  `isStrongInitial_iff_isOrthogonal`, `IsStrongInitial.unique`, `isStrongInitial_of_unique`,
  `isStrongInitial_iff_of_iso`, `IsStrongColimit.isStrongInitial_of_isEmpty`,
  `isStrongColimit_of_isInitial`, `isStrongColimit_iff_isStrongInitial_of_isEmpty`
- `Papers.arxiv_2310_00279.isStrongColimit_pushoutCocone_iff`,
  `isStrongPushout_iff_desc`, `isStrongPushout_hom_ext_nullhomotopy`
- `Papers.arxiv_2310_00279.isHomotopyCokernel_of_isStrongInitial`,
  `isStrongHomotopyCokernel_of_isStrongInitial`

## Source correspondence

Corresponds to `main.tex` (`\label{SecHCok}`, `arXiv:2310.00279`):
- `\label{DefNatNull}` -> `NaturalNullhomotopy`
- `\label{DefColimNull}` -> `IsStrongColimit`, `isStrongColimit_iff_isColimit_desc`
- `\label{RemColimNull}` (1) -> `IsStrongInitial`, `isStrongInitial_iff_isOrthogonal`,
  `isStrongColimit_iff_isStrongInitial_of_isEmpty`
- `\label{RemColimNull}` (2) -> `isStrongColimit_pushoutCocone_iff`, `isStrongPushout_iff_desc`
- `\label{RemColimNull}` (3) -> `IsStrongColimit.hom_ext_nullhomotopy`,
  `isStrongPushout_hom_ext_nullhomotopy`
- `\label{ExTrivCof}` -> `isHomotopyCokernel_of_isStrongInitial`,
  `isStrongHomotopyCokernel_of_isStrongInitial`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Natural nullhomotopies -/

section NaturalNullhomotopySection

universe w' w wθ₁ wθ₂ wθ v₂ v₁ u₂ u₁

/-- A natural nullhomotopy `τ : F ⟹ G` between functors `F G : D ⥤ B` into `(B, Θ)` consists of
a natural transformation `toNatTrans : F ⟶ G` together with nullhomotopies
`hom d : Θ.hom (toNatTrans.app d)` satisfying `hom d ∘ G(g) = F(g) ∘ hom d'` for every morphism
`g : d ⟶ d'`. -/
structure NaturalNullhomotopy {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    (Θ : NullhomotopyStructure.{wθ} B) (F G : D ⥤ B) : Type (max w v₁ wθ) where
  /-- Underlying natural transformation `F ⟶ G`. -/
  toNatTrans : F ⟶ G
  /-- Pointwise nullhomotopy on each component `toNatTrans.app d`. -/
  hom : ∀ d : D, Θ.hom (toNatTrans.app d)
  /-- Naturality of nullhomotopies: `hom d ∘ G(g) = F(g) ∘ hom d'`. -/
  naturality_hom {d d' : D} (g : d ⟶ d') :
      Θ.whiskerRight (hom d) (G.map g) =
        Θ.congr (toNatTrans.naturality g) (Θ.whiskerLeft (F.map g) (hom d')) := by
    cat_disch

namespace NaturalNullhomotopy

attribute [simp] naturality_hom

@[ext]
lemma ext {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F G : D ⥤ B} {τ₁ τ₂ : NaturalNullhomotopy Θ F G}
    (hnt : τ₁.toNatTrans = τ₂.toNatTrans) (hhom : ∀ d : D, HEq (τ₁.hom d) (τ₂.hom d)) :
    τ₁ = τ₂ := by
  cases τ₁ with
  | mk nt₁ hom₁ hn₁ =>
    cases τ₂ with
    | mk nt₂ hom₂ hn₂ =>
      dsimp at hnt
      subst hnt
      have hf : hom₁ = hom₂ := funext fun d ↦ eq_of_heq (hhom d)
      subst hf
      rfl

lemma heq_naturality {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F G : D ⥤ B}
    (τ : NaturalNullhomotopy Θ F G) {d d' : D} (g : d ⟶ d') :
    HEq (Θ.whiskerRight (τ.hom d) (G.map g)) (Θ.whiskerLeft (F.map g) (τ.hom d')) := by
  rw [τ.naturality_hom g]
  exact heq_congr_eq _ _

/-- Construct a natural nullhomotopy between functors out of a discrete category `Discrete ι`. -/
@[simps]
def ofDiscrete {ι : Type w} {B : Type u₁} [Category.{v₁} B]
    (Θ : NullhomotopyStructure.{wθ} B) {F G : Discrete ι ⥤ B}
    (app : ∀ i : ι, F.obj ⟨i⟩ ⟶ G.obj ⟨i⟩) (hom : ∀ i : ι, Θ.hom (app i)) :
    NaturalNullhomotopy Θ F G where
  toNatTrans := Discrete.natTrans fun d ↦ app d.as
  hom d := hom d.as
  naturality_hom {x y} u := by
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom u)
    obtain rfl : u = 𝟙 x := Discrete.hom_eq
    apply eq_of_heq
    exact (heq_whiskerRight_congr_eq rfl HEq.rfl (G.map_id x)).trans <|
      (heq_whiskerRight_id _).trans <|
      (heq_whiskerLeft_id _).symm.trans <|
      (heq_whiskerLeft_congr_eq (F.map_id x).symm rfl HEq.rfl).trans
        (heq_congr_eq _ _).symm

/-- Precompose a natural nullhomotopy `F ⟹ G` by a diagram functor `H : D' ⥤ D`. -/
@[simps]
def whiskerLeftFunctor {D' : Type*} [Category D'] {D : Type w} [Category.{w'} D]
    {B : Type u₁} [Category.{v₁} B] {Θ : NullhomotopyStructure.{wθ} B}
    {F G : D ⥤ B} (H : D' ⥤ D) (τ : NaturalNullhomotopy Θ F G) :
    NaturalNullhomotopy Θ (H ⋙ F) (H ⋙ G) where
  toNatTrans := Functor.whiskerLeft H τ.toNatTrans
  hom d' := τ.hom (H.obj d')
  naturality_hom g := τ.naturality_hom (H.map g)

/-- Compose a natural nullhomotopy `F ⟹ G` on the left with a natural isomorphism `e : F' ≅ F`.
-/
@[simps]
def whiskerNatIsoLeft {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F' F G : D ⥤ B} (e : F' ≅ F)
    (τ : NaturalNullhomotopy Θ F G) : NaturalNullhomotopy Θ F' G where
  toNatTrans := e.hom ≫ τ.toNatTrans
  hom d := Θ.whiskerLeft (e.hom.app d) (τ.hom d)
  naturality_hom {d d'} g := by
    apply eq_of_heq
    refine (heq_whiskerRight_whiskerLeft (e.hom.app d) (τ.hom d) (G.map g)).trans ?_
    refine (heq_whiskerLeft_congr_eq rfl (by simp) (τ.heq_naturality g)).trans ?_
    refine (heq_whiskerLeft_comp (e.hom.app d) (F.map g) _).symm.trans ?_
    refine (heq_whiskerLeft_congr_eq (e.hom.naturality g).symm rfl HEq.rfl).trans ?_
    exact (heq_whiskerLeft_comp (F'.map g) (e.hom.app d') _).trans
      (heq_congr_eq _ _).symm

/-- Construct a natural nullhomotopy `F ⟹ (const D).obj c.pt` from pointwise nullhomotopies on
a cocone `c`. -/
def ofCocone {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F : D ⥤ B} (c : Cocone F)
    (hom : ∀ d : D, Θ.hom (c.ι.app d))
    (hnat : ∀ {d d' : D} (g : d ⟶ d'),
      HEq (Θ.whiskerRight (hom d) (𝟙 c.pt)) (Θ.whiskerLeft (F.map g) (hom d'))) :
    NaturalNullhomotopy Θ F ((Functor.const D).obj c.pt) where
  toNatTrans := c.ι
  hom := hom
  naturality_hom g :=
    eq_of_heq ((hnat g).trans (heq_congr_eq (c.ι.naturality g) _).symm)

@[simp]
lemma ofCocone_toNatTrans {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F : D ⥤ B} (c : Cocone F)
    (hom : ∀ d : D, Θ.hom (c.ι.app d))
    (hnat : ∀ {d d' : D} (g : d ⟶ d'),
      HEq (Θ.whiskerRight (hom d) (𝟙 c.pt)) (Θ.whiskerLeft (F.map g) (hom d'))) :
    (ofCocone c hom hnat).toNatTrans = c.ι := rfl

@[simp]
lemma ofCocone_hom {D : Type w} [Category.{w'} D] {B : Type u₁} [Category.{v₁} B]
    {Θ : NullhomotopyStructure.{wθ} B} {F : D ⥤ B} (c : Cocone F)
    (hom : ∀ d : D, Θ.hom (c.ι.app d))
    (hnat : ∀ {d d' : D} (g : d ⟶ d'),
      HEq (Θ.whiskerRight (hom d) (𝟙 c.pt)) (Θ.whiskerLeft (F.map g) (hom d'))) (d : D) :
    (ofCocone c hom hnat).hom d = hom d := rfl

end NaturalNullhomotopy

/-- Image of a natural nullhomotopy under a morphism of categories with nullhomotopies. -/
@[simps]
def NullhomotopyFunctor.mapNaturalNullhomotopy {D : Type w} [Category.{w'} D]
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{wθ₁} A} {Θ₂ : NullhomotopyStructure.{wθ₂} B}
    (M : NullhomotopyFunctor Θ₁ Θ₂) {F G : D ⥤ A} (τ : NaturalNullhomotopy Θ₁ F G) :
    NaturalNullhomotopy Θ₂ (F ⋙ M.toFunctor) (G ⋙ M.toFunctor) where
  toNatTrans := Functor.whiskerRight τ.toNatTrans M.toFunctor
  hom d := M.mapNullhomotopy (τ.hom d)
  naturality_hom {d d'} g := by
    apply eq_of_heq
    have h1 : HEq (M.mapNullhomotopy (Θ₁.whiskerRight (τ.hom d) (G.map g)))
        (Θ₂.whiskerRight (M.mapNullhomotopy (τ.hom d)) (M.toFunctor.map (G.map g))) := by
      rw [M.map_whiskerRight]
      exact heq_congr_eq _ _
    have h2 : HEq (M.mapNullhomotopy (Θ₁.congr (τ.toNatTrans.naturality g)
          (Θ₁.whiskerLeft (F.map g) (τ.hom d'))))
        (Θ₂.whiskerLeft (M.toFunctor.map (F.map g)) (M.mapNullhomotopy (τ.hom d'))) := by
      rw [M.map_congr, M.map_whiskerLeft]
      exact (heq_congr_eq _ _).trans (heq_congr_eq _ _)
    exact h1.symm.trans <|
      (heq_of_eq (congrArg M.mapNullhomotopy (τ.naturality_hom g))).trans <|
      h2.trans (heq_congr_eq _ _).symm

end NaturalNullhomotopySection

/-! ## `Θ`-strong colimits -/

section StrongColimit

universe w' w wθ v₁ u₁

variable {B : Type u₁} [Category.{v₁} B] (Θ : NullhomotopyStructure.{wθ} B)

/-- A cocone `c : Cocone F` is `Θ`-strong if it is a colimit cocone and every natural nullhomotopy
`τ : F ⟹ (Functor.const D).obj X` lifts along `c.ι` to a unique nullhomotopy on the mediating
morphism `c.pt ⟶ X`. -/
def IsStrongColimit {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cocone F) : Prop :=
  Nonempty (IsColimit c) ∧
    ∀ (X : B) (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) (t : c.pt ⟶ X),
      (∀ d : D, c.ι.app d ≫ t = τ.toNatTrans.app d) →
        ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) ψ) (τ.hom d)

lemma isStrongColimit_def {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cocone F) :
    IsStrongColimit Θ c =
      (Nonempty (IsColimit c) ∧
        ∀ (X : B) (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) (t : c.pt ⟶ X),
          (∀ d : D, c.ι.app d ≫ t = τ.toNatTrans.app d) →
            ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) ψ) (τ.hom d)) := rfl

lemma isStrongColimit_iff {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cocone F) :
    IsStrongColimit Θ c ↔
      Nonempty (IsColimit c) ∧
        ∀ (X : B) (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) (t : c.pt ⟶ X),
          (∀ d : D, c.ι.app d ≫ t = τ.toNatTrans.app d) →
            ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) ψ) (τ.hom d) := Iff.rfl

/-- Reformulation of `IsStrongColimit Θ c` using `hc.desc` for a chosen colimit witness `hc`. -/
theorem isStrongColimit_iff_isColimit_desc {D : Type w} [Category.{w'} D] {F : D ⥤ B}
    {c : Cocone F} (hc : IsColimit c) :
    IsStrongColimit Θ c ↔
      ∀ (X : B) (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)),
        ∃! ψ : Θ.hom (hc.desc (Cocone.mk X τ.toNatTrans)),
          ∀ d : D, Θ.whiskerLeft (c.ι.app d) ψ = Θ.congr (hc.fac _ d).symm (τ.hom d) := by
  constructor
  · intro h X τ
    obtain ⟨ψ, hψ, huniq⟩ :=
      h.2 X τ (hc.desc (Cocone.mk X τ.toNatTrans)) (fun d ↦ hc.fac _ d)
    exact ⟨ψ, fun d ↦ eq_of_heq ((hψ d).trans (heq_congr_eq _ _).symm),
      fun ψ' hψ' ↦ huniq ψ' (fun d ↦ (heq_of_eq (hψ' d)).trans (heq_congr_eq _ _))⟩
  · intro h
    refine ⟨⟨hc⟩, fun X τ t ht ↦ ?_⟩
    have ht_eq : t = hc.desc (Cocone.mk X τ.toNatTrans) :=
      hc.uniq (Cocone.mk X τ.toNatTrans) t ht
    subst ht_eq
    obtain ⟨ψ, hψ, huniq⟩ := h X τ
    exact ⟨ψ, fun d ↦ (heq_of_eq (hψ d)).trans (heq_congr_eq _ _),
      fun ψ' hψ' ↦ huniq ψ' (fun d ↦ eq_of_heq ((hψ' d).trans (heq_congr_eq _ _).symm))⟩

namespace IsStrongColimit

variable {Θ}

/-- The unique nullhomotopy on `hc.desc (Cocone.mk X τ.toNatTrans)` induced by a natural
nullhomotopy `τ` out of a `Θ`-strong colimit `c`. -/
noncomputable def descHom {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) (hc : IsColimit c) (X : B)
    (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) :
    Θ.hom (hc.desc (Cocone.mk X τ.toNatTrans)) :=
  (hs.2 X τ (hc.desc (Cocone.mk X τ.toNatTrans)) (fun d ↦ hc.fac _ d)).choose

lemma heq_whiskerLeft_descHom {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) (hc : IsColimit c) (X : B)
    (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) (d : D) :
    HEq (Θ.whiskerLeft (c.ι.app d) (hs.descHom hc X τ)) (τ.hom d) :=
  (hs.2 X τ (hc.desc (Cocone.mk X τ.toNatTrans)) (fun d' ↦ hc.fac _ d')).choose_spec.1 d

@[simp]
lemma whiskerLeft_descHom {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) (hc : IsColimit c) (X : B)
    (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X)) (d : D) :
    Θ.whiskerLeft (c.ι.app d) (hs.descHom hc X τ) = Θ.congr (hc.fac _ d).symm (τ.hom d) :=
  eq_of_heq ((hs.heq_whiskerLeft_descHom hc X τ d).trans (heq_congr_eq _ _).symm)

lemma eq_descHom {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) (hc : IsColimit c) (X : B)
    (τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X))
    {ψ : Θ.hom (hc.desc (Cocone.mk X τ.toNatTrans))}
    (hψ : ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) ψ) (τ.hom d)) :
    ψ = hs.descHom hc X τ :=
  (hs.2 X τ (hc.desc (Cocone.mk X τ.toNatTrans)) (fun d ↦ hc.fac _ d)).choose_spec.2 ψ hψ

/-- Joint cancellation for nullhomotopies on morphisms out of a `Θ`-strong colimit. -/
theorem hom_ext_nullhomotopy {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) {X : B} {t : c.pt ⟶ X} {α β : Θ.hom t}
    (h : ∀ d : D, Θ.whiskerLeft (c.ι.app d) α = Θ.whiskerLeft (c.ι.app d) β) :
    α = β := by
  let τ : NaturalNullhomotopy Θ F ((Functor.const D).obj X) :=
    { toNatTrans := c.ι ≫ (Functor.const D).map t
      hom d := Θ.whiskerLeft (c.ι.app d) α
      naturality_hom {d d'} g := by
        apply eq_of_heq
        exact (heq_whiskerRight_id (Θ.whiskerLeft (c.ι.app d) α)).trans <|
          (heq_whiskerLeft_congr_eq (c.w g).symm rfl HEq.rfl).trans <|
          (heq_whiskerLeft_comp (F.map g) (c.ι.app d') α).trans
            (heq_congr_eq _ _).symm }
  obtain ⟨_, _, huniq⟩ := hs.2 X τ t (fun _ ↦ rfl)
  have ha : ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) α) (τ.hom d) := fun _ ↦ HEq.rfl
  have hb : ∀ d : D, HEq (Θ.whiskerLeft (c.ι.app d) β) (τ.hom d) := fun d ↦
    heq_of_eq (h d).symm
  exact (huniq α ha).trans (huniq β hb).symm

/-- Transport `IsStrongColimit` along an isomorphism `Θ ≅ Θ'` of nullhomotopy structures. -/
theorem of_iso {Θ' : NullhomotopyStructure.{wθ} B} (e : Θ ≅ Θ')
    {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cocone F} (hs : IsStrongColimit Θ c) :
    IsStrongColimit Θ' c := by
  refine ⟨hs.1, fun X τ t ht ↦ ?_⟩
  let τ' : NaturalNullhomotopy Θ F ((Functor.const D).obj X) :=
    { toNatTrans := τ.toNatTrans
      hom d := e.inv.app _ (τ.hom d)
      naturality_hom {d d'} g := by
        apply eq_of_heq
        have hnat := congrArg (e.inv.app _) (τ.naturality_hom g)
        rw [NullhomotopyStructure.Hom.map_whiskerRight, NullhomotopyStructure.Hom.map_congr,
          NullhomotopyStructure.Hom.map_whiskerLeft] at hnat
        exact (heq_of_eq hnat).trans ((heq_congr_eq _ _).trans (heq_congr_eq _ _).symm) }
  obtain ⟨ψ, hψ, huniq⟩ := hs.2 X τ' t ht
  refine ⟨e.hom.app t ψ, fun d ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · have h2 : Θ.congr (ht d) (Θ.whiskerLeft (c.ι.app d) ψ) =
        e.inv.app (τ.toNatTrans.app d) (τ.hom d) :=
      (Θ.congr_eq_iff_heq (ht d)).2 (hψ d)
    have h3 := congrArg (e.hom.app (τ.toNatTrans.app d)) h2
    rw [NullhomotopyStructure.Hom.map_congr, NullhomotopyStructure.Hom.map_whiskerLeft,
      NullhomotopyStructure.iso_hom_inv_app] at h3
    exact (Θ'.congr_eq_iff_heq (ht d)).1 h3
  · have h3 : ∀ d, HEq (Θ.whiskerLeft (c.ι.app d) (e.inv.app t ψ')) (τ'.hom d) := fun d ↦ by
      have h2 := congrArg (e.inv.app (τ.toNatTrans.app d))
        ((Θ'.congr_eq_iff_heq (ht d)).2 (hψ' d))
      rw [NullhomotopyStructure.Hom.map_congr, NullhomotopyStructure.Hom.map_whiskerLeft] at h2
      exact (Θ.congr_eq_iff_heq (ht d)).1 h2
    rw [← NullhomotopyStructure.iso_hom_inv_app e t ψ', huniq (e.inv.app t ψ') h3]

/-- Invariance of `IsStrongColimit` under cocone isomorphisms `c₁ ≅ c₂`. -/
theorem of_isoCocone {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c₁ c₂ : Cocone F}
    (e : c₁ ≅ c₂) (hs : IsStrongColimit Θ c₁) : IsStrongColimit Θ c₂ := by
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 c₂.pt := congrArg CoconeMorphism.hom e.inv_hom_id
  refine ⟨⟨IsColimit.ofIsoColimit hs.1.some e⟩, fun X τ t ht ↦ ?_⟩
  obtain ⟨ψ, hψ, huniq⟩ := hs.2 X τ (e.hom.hom ≫ t)
    (fun d ↦ by rw [← Category.assoc, e.hom.w d, ht d])
  have hinv_t : e.inv.hom ≫ e.hom.hom ≫ t = t := by rw [← Category.assoc, hinv, Category.id_comp]
  refine ⟨Θ.congr hinv_t (Θ.whiskerLeft e.inv.hom ψ), fun d ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · have hleft : c₂.ι.app d ≫ e.inv.hom = c₁.ι.app d := e.inv.w d
    exact (heq_whiskerLeft_congr_eq rfl hinv_t.symm (heq_congr_eq hinv_t _)).trans <|
      (heq_whiskerLeft_comp (c₂.ι.app d) e.inv.hom ψ).symm.trans <|
      (heq_whiskerLeft_congr_eq hleft rfl HEq.rfl).trans (hψ d)
  · have hψ'' : ∀ d, HEq (Θ.whiskerLeft (c₁.ι.app d) (Θ.whiskerLeft e.hom.hom ψ')) (τ.hom d) :=
      fun d ↦
        (heq_whiskerLeft_comp (c₁.ι.app d) e.hom.hom ψ').symm.trans <|
          (heq_whiskerLeft_congr_eq (e.hom.w d) rfl HEq.rfl).trans (hψ' d)
    rw [← huniq (Θ.whiskerLeft e.hom.hom ψ') hψ'']
    exact eq_of_heq ((whiskerLeft_iso_cancel hinv ψ').symm.trans (heq_congr_eq hinv_t _).symm)

/-- Invariance of `IsStrongColimit` under diagram natural isomorphisms `e : F₁ ≅ F₂`. -/
theorem of_natIso {D : Type w} [Category.{w'} D] {F₁ F₂ : D ⥤ B} (e : F₁ ≅ F₂)
    {c₁ : Cocone F₁} {c₂ : Cocone F₂}
    (hc : c₂ ≅ (Cocone.precompose e.inv).obj c₁)
    (hs : IsStrongColimit Θ c₁) : IsStrongColimit Θ c₂ := by
  apply of_isoCocone hc.symm
  refine ⟨⟨(IsColimit.precomposeInvEquiv e c₁).invFun hs.1.some⟩, fun X τ t ht ↦ ?_⟩
  have ht' : ∀ d : D, c₁.ι.app d ≫ t = e.hom.app d ≫ τ.toNatTrans.app d := fun d ↦ by
    have hd := congrArg (e.hom.app d ≫ ·) (ht d)
    simpa [Category.assoc] using hd
  obtain ⟨ψ, hψ, huniq⟩ := hs.2 X (τ.whiskerNatIsoLeft e) t ht'
  refine ⟨ψ, fun d ↦ ?_, fun ψ' hψ' ↦ huniq ψ' fun d ↦ ?_⟩
  · exact (heq_whiskerLeft_comp _ _ _).trans <|
      (heq_whiskerLeft_congr_eq rfl (ht' d) (hψ d)).trans
        (whiskerLeft_iso_cancel (e.inv_hom_id_app d) (τ.hom d))
  · exact (whiskerLeft_iso_cancel (e.hom_inv_id_app d) _).symm.trans <|
      (heq_whiskerLeft_congr_eq rfl (Category.assoc _ _ _).symm
        (heq_whiskerLeft_comp (e.inv.app d) (c₁.ι.app d) ψ').symm).trans
        (heq_whiskerLeft_congr_eq rfl (ht d) (hψ' d))

/-- Invariance of `IsStrongColimit` under equivalences of diagram categories `e : D₁ ≌ D₂`. -/
theorem of_equiv {D₁ : Type*} [Category D₁] {D₂ : Type w} [Category.{w'} D₂]
    (e : D₁ ≌ D₂) {F : D₂ ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ (c.whisker e.functor)) : IsStrongColimit Θ c := by
  refine ⟨⟨IsColimit.ofWhiskerEquivalence e hs.1.some⟩, fun X τ t ht ↦ ?_⟩
  obtain ⟨ψ, hψ, huniq⟩ := hs.2 X (τ.whiskerLeftFunctor e.functor) t
    (fun d₁ ↦ by simpa using ht (e.functor.obj d₁))
  refine ⟨ψ, fun d₂ ↦ ?_, fun ψ' hψ' ↦ huniq ψ' (fun d₁ ↦ hψ' (e.functor.obj d₁))⟩
  have hid : F.map (e.counitInv.app d₂) ≫ c.ι.app (e.functor.obj (e.inverse.obj d₂)) =
      c.ι.app d₂ := c.w (e.counitInv.app d₂)
  exact (heq_whiskerLeft_congr_eq hid.symm rfl HEq.rfl).trans <|
    (heq_whiskerLeft_comp _ _ _).trans <|
    (heq_whiskerLeft_congr_eq rfl (by simpa using ht (e.functor.obj (e.inverse.obj d₂)))
      (hψ (e.inverse.obj d₂))).trans <|
    (τ.heq_naturality (e.counitInv.app d₂)).symm.trans (heq_whiskerRight_id (τ.hom d₂))

end IsStrongColimit

/-! ## Special cases: strong initial objects, strong pushouts, and trivial cokernels -/

/-- An initial object witness `hI : IsInitial I` is `Θ`-strong if every unique arrow
`hI.to X : I ⟶ X` admits a unique nullhomotopy. -/
def IsStrongInitial {I : B} (hI : IsInitial I) : Prop :=
  ∀ X : B, Nonempty (Θ.hom (hI.to X)) ∧ Subsingleton (Θ.hom (hI.to X))

lemma isStrongInitial_def {I : B} (hI : IsInitial I) :
    IsStrongInitial Θ hI =
      (∀ X : B, Nonempty (Θ.hom (hI.to X)) ∧ Subsingleton (Θ.hom (hI.to X))) := rfl

lemma isStrongInitial_iff {I : B} (hI : IsInitial I) :
    IsStrongInitial Θ hI ↔
      ∀ X : B, Nonempty (Θ.hom (hI.to X)) ∧ Subsingleton (Θ.hom (hI.to X)) := Iff.rfl

/-- `IsStrongInitial Θ hI` is equivalent to `I` being `Θ`-orthogonal to every object `X`. -/
theorem isStrongInitial_iff_isOrthogonal {I : B} (hI : IsInitial I) :
    IsStrongInitial Θ hI ↔ ∀ X : B, Θ.IsOrthogonal I X :=
  ⟨fun hs X h ↦ hI.hom_ext h (hI.to X) ▸ hs X, fun hO X ↦ hO X (hI.to X)⟩

/-- Pick the unique nullhomotopy on `hI.to X` when `IsStrongInitial Θ hI`. -/
@[instance_reducible]
noncomputable def IsStrongInitial.unique {Θ : NullhomotopyStructure.{wθ} B} {I : B}
    {hI : IsInitial I} (hs : IsStrongInitial Θ hI) (X : B) : Unique (Θ.hom (hI.to X)) :=
  @Unique.mk' _ ⟨Classical.choice (hs X).1⟩ (hs X).2

lemma isStrongInitial_of_unique {Θ : NullhomotopyStructure.{wθ} B} {I : B}
    {hI : IsInitial I} (h : ∀ X : B, Unique (Θ.hom (hI.to X))) :
    IsStrongInitial Θ hI :=
  fun X ↦ ⟨⟨(h X).default⟩, inferInstance⟩

lemma isStrongInitial_iff_of_iso {Θ : NullhomotopyStructure.{wθ} B} {I I' : B}
    (hI : IsInitial I) (hI' : IsInitial I') (e : I ≅ I') :
    IsStrongInitial Θ hI ↔ IsStrongInitial Θ hI' := by
  rw [isStrongInitial_iff_isOrthogonal, isStrongInitial_iff_isOrthogonal]
  exact forall_congr' fun X ↦ NullhomotopyStructure.isOrthogonal_iff_of_iso_obj Θ e (Iso.refl X)

/-- Every `Θ`-strong empty-diagram colimit has a `Θ`-strong initial cocone point. -/
theorem IsStrongColimit.isStrongInitial_of_isEmpty {Θ : NullhomotopyStructure.{wθ} B}
    {J : Type w} [Category.{w'} J] [IsEmpty J] {F : J ⥤ B} {c : Cocone F}
    (hs : IsStrongColimit Θ c) :
    IsStrongInitial Θ ((isColimitEquivIsInitialOfIsEmpty B c) hs.1.some) := fun X ↦ by
  let hI := (isColimitEquivIsInitialOfIsEmpty B c) hs.1.some
  let τ : NaturalNullhomotopy Θ F ((Functor.const J).obj X) :=
    { toNatTrans :=
        { app d := False.elim (IsEmpty.false d)
          naturality {d} := False.elim (IsEmpty.false d) }
      hom d := False.elim (IsEmpty.false d)
      naturality_hom {d} := False.elim (IsEmpty.false d) }
  obtain ⟨ψ, _, huniq⟩ := hs.2 X τ (hI.to X) (fun d ↦ isEmptyElim d)
  exact ⟨⟨ψ⟩, ⟨fun α β ↦ (huniq α (fun d ↦ isEmptyElim d)).trans
    (huniq β (fun d ↦ isEmptyElim d)).symm⟩⟩

/-- Any colimit cocone over an empty diagram whose point satisfies `IsStrongInitial Θ hI` is a
`Θ`-strong colimit. -/
theorem isStrongColimit_of_isInitial {J : Type w} [Category.{w'} J] [IsEmpty J]
    {F : J ⥤ B} {c : Cocone F} (hc : IsColimit c)
    (hs : IsStrongInitial Θ ((isColimitEquivIsInitialOfIsEmpty B c) hc)) :
    IsStrongColimit Θ c := by
  refine ⟨⟨hc⟩, fun X τ t _ ↦ ?_⟩
  let hI := (isColimitEquivIsInitialOfIsEmpty B c) hc
  have ht : t = hI.to X := hI.hom_ext t (hI.to X)
  subst ht
  exact ⟨(hs X).1.some, fun d ↦ isEmptyElim d, fun ψ' _ ↦ (hs X).2.elim _ _⟩

/-- Over an empty diagram, a colimit cocone is `Θ`-strong if and only if its cocone point is a
`Θ`-strong initial object. -/
theorem isStrongColimit_iff_isStrongInitial_of_isEmpty {J : Type w} [Category.{w'} J] [IsEmpty J]
    {F : J ⥤ B} {c : Cocone F} (hc : IsColimit c) :
    IsStrongColimit Θ c ↔
      IsStrongInitial Θ ((isColimitEquivIsInitialOfIsEmpty B c) hc) :=
  ⟨fun hs ↦ (isStrongInitial_iff_of_iso
      ((isColimitEquivIsInitialOfIsEmpty B c) hs.1.some)
      ((isColimitEquivIsInitialOfIsEmpty B c) hc) (Iso.refl c.pt)).1
      (IsStrongColimit.isStrongInitial_of_isEmpty hs),
    isStrongColimit_of_isInitial Θ hc⟩

/-- Characterization of `Θ`-strong pushout cocones as `Θ.IsStrongPushout`. -/
theorem isStrongColimit_pushoutCocone_iff {Z X Y P : B} (f : Z ⟶ X) (g : Z ⟶ Y)
    (inl : X ⟶ P) (inr : Y ⟶ P) (w : f ≫ inl = g ≫ inr) :
    IsStrongColimit Θ (PushoutCocone.mk inl inr w) ↔ Θ.IsStrongPushout f g inl inr := by
  let c := PushoutCocone.mk inl inr w
  constructor
  · intro ⟨⟨hc⟩, hcol⟩
    refine ⟨⟨⟨w⟩, ⟨hc⟩⟩, fun W h φ ψ hcompat ↦ ?_⟩
    let τ : NaturalNullhomotopy Θ (span f g) ((Functor.const WalkingSpan).obj W) :=
      { toNatTrans :=
          { app
              | WalkingSpan.zero => f ≫ inl ≫ h
              | WalkingSpan.left => inl ≫ h
              | WalkingSpan.right => inr ≫ h
            naturality {j j'} u := by
              cases u with
              | id _ => simp
              | init s => cases s with
                | left => simp
                | right => simp [← Category.assoc, ← w] }
        hom
          | WalkingSpan.zero => Θ.whiskerLeft f φ
          | WalkingSpan.left => φ
          | WalkingSpan.right => ψ
        naturality_hom {j j'} u := by
          apply eq_of_heq
          refine ((heq_congr_eq _ _).trans ?_).symm
          cases u with
          | id j => exact (heq_whiskerLeft_id _).trans (heq_whiskerRight_id _).symm
          | init s =>
            cases s with
            | left => exact (heq_whiskerRight_id (Θ.whiskerLeft f φ)).symm
            | right => exact hcompat.symm.trans (heq_whiskerRight_id (Θ.whiskerLeft f φ)).symm }
    have ht : ∀ d, c.ι.app d ≫ h = τ.toNatTrans.app d
      | WalkingSpan.zero => by simp [c, τ]
      | WalkingSpan.left => by simp [c, τ]
      | WalkingSpan.right => by simp [c, τ]
    obtain ⟨lam, hlam, huniq⟩ := hcol W τ h ht
    refine ⟨lam, ⟨eq_of_heq (hlam WalkingSpan.left),
        eq_of_heq (hlam WalkingSpan.right)⟩, fun lam' ⟨hl, hr⟩ ↦ huniq lam' fun d ↦ ?_⟩
    cases d with
    | none =>
      exact (heq_whiskerLeft_congr_eq rfl (by simp) HEq.rfl).trans <|
        (heq_whiskerLeft_comp f inl lam').trans (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hl))
    | some s =>
      cases s with
      | left => simpa [c, τ] using heq_of_eq hl
      | right => simpa [c, τ] using heq_of_eq hr
  · intro ⟨hp, hpush⟩
    refine ⟨⟨hp.isColimit⟩, fun W τ h ht ↦ ?_⟩
    have hL : inl ≫ h = τ.toNatTrans.app WalkingSpan.left := ht WalkingSpan.left
    have hR : inr ≫ h = τ.toNatTrans.app WalkingSpan.right := ht WalkingSpan.right
    let φ : Θ.hom (inl ≫ h) := Θ.congr hL.symm (τ.hom WalkingSpan.left)
    let ψ : Θ.hom (inr ≫ h) := Θ.congr hR.symm (τ.hom WalkingSpan.right)
    have h1 := (τ.heq_naturality WalkingSpan.Hom.fst).symm.trans
      (heq_whiskerRight_id (τ.hom WalkingSpan.zero))
    have h2 := (τ.heq_naturality WalkingSpan.Hom.snd).symm.trans
      (heq_whiskerRight_id (τ.hom WalkingSpan.zero))
    have hcompat : HEq (Θ.whiskerLeft f φ) (Θ.whiskerLeft g ψ) :=
      (heq_whiskerLeft_congr_eq rfl hL (heq_congr_eq _ _)).trans <|
        h1.trans <| h2.symm.trans (heq_whiskerLeft_congr_eq rfl hR.symm (heq_congr_eq _ _).symm)
    obtain ⟨lam, ⟨hl, hr⟩, huniq⟩ := hpush h φ ψ hcompat
    refine ⟨lam, fun d ↦ ?_, fun lam' hlam' ↦ ?_⟩
    · cases d with
      | none =>
        exact (heq_whiskerLeft_congr_eq rfl (by simp) HEq.rfl).trans <|
          (heq_whiskerLeft_comp f inl lam).trans <|
          (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hl)).trans <|
          (heq_whiskerLeft_congr_eq rfl hL (heq_congr_eq _ _)).trans h1
      | some s =>
        cases s with
        | left => exact (heq_of_eq hl).trans (heq_congr_eq _ _)
        | right => exact (heq_of_eq hr).trans (heq_congr_eq _ _)
    · exact huniq lam'
        ⟨eq_of_heq ((hlam' WalkingSpan.left).trans (heq_congr_eq _ _).symm),
         eq_of_heq ((hlam' WalkingSpan.right).trans (heq_congr_eq _ _).symm)⟩

/-- Explicit mediating-morphism characterization of a `Θ`-strong pushout square: for every
commutative square `wxy : f ≫ x = g ≫ y` and compatible nullhomotopies `φ : Θ.hom x` and
`ψ : Θ.hom y` with `f ∘ φ = g ∘ ψ`, there is a unique nullhomotopy `η` on `hp.desc x y wxy`
satisfying `inl ∘ η = φ` and `inr ∘ η = ψ`. -/
theorem isStrongPushout_iff_desc {Z X Y P : B} {f : Z ⟶ X} {g : Z ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (hp : IsPushout f g inl inr) :
    Θ.IsStrongPushout f g inl inr ↔
      ∀ ⦃D : B⦄ (x : X ⟶ D) (y : Y ⟶ D) (wxy : f ≫ x = g ≫ y)
        (φ : Θ.hom x) (ψ : Θ.hom y),
        HEq (Θ.whiskerLeft f φ) (Θ.whiskerLeft g ψ) →
          ∃! η : Θ.hom (hp.desc x y wxy),
            HEq (Θ.whiskerLeft inl η) φ ∧ HEq (Θ.whiskerLeft inr η) ψ := by
  constructor
  · intro hs D x y wxy φ ψ hcompat
    let φ' : Θ.hom (inl ≫ hp.desc x y wxy) := Θ.congr (hp.inl_desc x y wxy).symm φ
    let ψ' : Θ.hom (inr ≫ hp.desc x y wxy) := Θ.congr (hp.inr_desc x y wxy).symm ψ
    have hcompat' : HEq (Θ.whiskerLeft f φ') (Θ.whiskerLeft g ψ') :=
      (heq_whiskerLeft_congr_eq rfl (hp.inl_desc x y wxy) (heq_congr_eq _ _)).trans <|
        hcompat.trans
          (heq_whiskerLeft_congr_eq rfl (hp.inr_desc x y wxy).symm (heq_congr_eq _ _).symm)
    obtain ⟨η, ⟨hl, hr⟩, huniq⟩ := hs.2 (hp.desc x y wxy) φ' ψ' hcompat'
    refine ⟨η, ⟨(heq_of_eq hl).trans (heq_congr_eq _ _),
      (heq_of_eq hr).trans (heq_congr_eq _ _)⟩, fun η' ⟨hl', hr'⟩ ↦ ?_⟩
    exact huniq η' ⟨eq_of_heq (hl'.trans (heq_congr_eq _ _).symm),
      eq_of_heq (hr'.trans (heq_congr_eq _ _).symm)⟩
  · intro hdesc
    refine ⟨hp, fun D h φ ψ hcompat ↦ ?_⟩
    have wxy : f ≫ (inl ≫ h) = g ≫ (inr ≫ h) := by
      rw [← Category.assoc, hp.w, Category.assoc]
    have hEq : h = hp.desc (inl ≫ h) (inr ≫ h) wxy :=
      hp.hom_ext (by simp) (by simp)
    obtain ⟨η, ⟨hl, hr⟩, huniq⟩ := hdesc (inl ≫ h) (inr ≫ h) wxy φ ψ hcompat
    refine ⟨Θ.congr hEq.symm η, ⟨eq_of_heq ?_, eq_of_heq ?_⟩, fun η' ⟨hl', hr'⟩ ↦ ?_⟩
    · exact (heq_whiskerLeft_congr_eq rfl hEq (heq_congr_eq _ _)).trans hl
    · exact (heq_whiskerLeft_congr_eq rfl hEq (heq_congr_eq _ _)).trans hr
    · have hη' : Θ.congr hEq η' = η := huniq (Θ.congr hEq η')
        ⟨(heq_whiskerLeft_congr_eq rfl hEq.symm (heq_congr_eq _ _)).trans (heq_of_eq hl'),
         (heq_whiskerLeft_congr_eq rfl hEq.symm (heq_congr_eq _ _)).trans (heq_of_eq hr')⟩
      exact (Θ.congr_eq_iff hEq).1 hη'

/-- Cancellation for nullhomotopies out of a `Θ`-strong pushout square. -/
theorem isStrongPushout_hom_ext_nullhomotopy {Θ : NullhomotopyStructure.{wθ} B}
    {Z X Y P : B} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (hs : Θ.IsStrongPushout f g inl inr) {W : B} {h : P ⟶ W} {α β : Θ.hom h}
    (hl : Θ.whiskerLeft inl α = Θ.whiskerLeft inl β)
    (hr : Θ.whiskerLeft inr α = Θ.whiskerLeft inr β) : α = β := by
  have hsC := (isStrongColimit_pushoutCocone_iff Θ f g inl inr hs.1.w).2 hs
  refine hsC.hom_ext_nullhomotopy fun d ↦ ?_
  cases d with
  | none =>
    apply eq_of_heq
    exact (heq_whiskerLeft_congr_eq rfl (by simp) HEq.rfl).trans <|
      (heq_whiskerLeft_comp f inl α).trans <|
      (heq_whiskerLeft_congr_eq rfl rfl (heq_of_eq hl)).trans <|
      (heq_whiskerLeft_comp f inl β).symm.trans (heq_whiskerLeft_congr_eq rfl (by simp) HEq.rfl)
  | some s =>
    cases s with
    | left => exact hl
    | right => exact hr

/-- Any object `X` together with `𝟙 X` and the unique nullhomotopy on `hI.to X` forms a
`Θ`-homotopy cokernel of `hI.to X` whenever `IsStrongInitial Θ hI`. -/
theorem isHomotopyCokernel_of_isStrongInitial {I : B} {hI : IsInitial I}
    (hs : IsStrongInitial Θ hI) (X : B)
    (γ : Θ.hom (hI.to X ≫ 𝟙 X) := Θ.congr (Category.comp_id _).symm (hs.unique X).default) :
    Θ.IsHomotopyCokernel (hI.to X) (𝟙 X) γ := fun Z h ψ ↦ by
  refine ⟨h, ⟨Category.id_comp h, ?_⟩, fun h' ⟨hh', _⟩ ↦ (Category.id_comp h').symm.trans hh'⟩
  have heq : (hI.to X ≫ 𝟙 X) ≫ h = hI.to Z := hI.hom_ext _ _
  have h1 : Θ.congr heq (Θ.whiskerRight γ h) = Θ.congr (hI.hom_ext _ _) ψ :=
    (hs Z).2.elim _ _
  exact (heq_congr_eq heq _).symm.trans (h1 ▸ heq_congr_eq _ _)

/-- Any object `X` together with `𝟙 X` and the unique nullhomotopy on `hI.to X` forms a strong
`Θ`-homotopy cokernel of `hI.to X` whenever `IsStrongInitial Θ hI`. -/
theorem isStrongHomotopyCokernel_of_isStrongInitial {I : B} {hI : IsInitial I}
    (hs : IsStrongInitial Θ hI) (X : B)
    (γ : Θ.hom (hI.to X ≫ 𝟙 X) := Θ.congr (Category.comp_id _).symm (hs.unique X).default) :
    Θ.IsStrongHomotopyCokernel (hI.to X) (𝟙 X) γ := by
  refine ⟨isHomotopyCokernel_of_isStrongInitial Θ hs X γ, fun Z h ψ _ ↦ ?_⟩
  refine ⟨Θ.congr (Category.id_comp h) ψ,
    eq_of_heq ((heq_whiskerLeft_id (Θ.congr (Category.id_comp h) ψ)).trans (heq_congr_eq _ _)),
    fun ψ' hψ' ↦ ?_⟩
  rw [← hψ']
  exact eq_of_heq
    (((heq_congr_eq (Category.id_comp h) (Θ.whiskerLeft (𝟙 X) ψ')).trans
      (heq_whiskerLeft_id ψ')).symm)

end StrongColimit

end Papers.arxiv_2310_00279
