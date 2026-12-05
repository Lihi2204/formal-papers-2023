module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Widesubcategory
public import Papers.arxiv_2305_11303.SievesAndLocalization

/-!
# Dilatations of Categories: Core Definitions

Formalizes Section 2.3 (`L563-621`) of Arnaud Mayeux's "Dilatations of categories"
(`arXiv:2305.11303v2`), working under standard Lean axioms.

## Main declarations

* `Center`, `Center.denoms`, `Center.withSieves`, `Center.topSameDenom`, `Center.topOf`:
  centers `{[N_i, d_i]}_{i ∈ I}` without subcategory assumptions on denominators.
* `IsDilFractionSeq`, `IsDilFraction`, `isDilFraction_iff_exists_seq`: normal-form sequences
  and the multiplicative morphism property of `{[N_i, d_i]}`-fractions in `M.denoms.Localization`.
* `Dilatation`, `Dilatation.toLocalization`, `Dilatation.instFaithfulToLocalization`,
  `Dilatation.instSmallCategory`: the dilatation `C[{(d_i)⁻¹ ∘ N_i}_{i ∈ I}]`, its faithful
  functor to localization, and smallness (`Dil_Cat_12112024arxiv.tex`).

## Formalization notes

None for this module.
-/

public section

universe w v u

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction

section Center

/-- A center in a category `C` is a family `{[N_i, d_i]}_{i ∈ I}` indexed by `index : Type w`,
where each `denom i : dom i ⟶ cod i` is a morphism in `C` and `sieve i : Sieve (cod i)` is a
sieve over its codomain. -/
structure Center.{w', v', u'} (C : Type u') [Category.{v'} C] where
  /-- Index type of the center. -/
  index : Type w'
  /-- Domain object of the `i`-th denominator. -/
  dom : index → C
  /-- Codomain object of the `i`-th denominator. -/
  cod : index → C
  /-- Denominator morphism `d_i : dom i ⟶ cod i`. -/
  denom : ∀ i : index, dom i ⟶ cod i
  /-- Sieve `N_i` over `cod i`. -/
  sieve : ∀ i : index, Sieve (cod i)

/-- Inductive family of denominators `{d_i}_{i ∈ I}` depending only on the index, domains,
codomains, and denominator arrows (and not on the sieves). -/
inductive CenterDenoms {C : Type u} [Category.{v} C] {I : Type w} {dom cod : I → C}
    (denom : ∀ i : I, dom i ⟶ cod i) : MorphismProperty C
  | mk (i : I) : CenterDenoms denom (denom i)

/-- The morphism property `Σ = {d_i}_{i ∈ I}` of denominators of a center `M`. -/
@[expose] def Center.denoms {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C) :
    MorphismProperty C :=
  CenterDenoms M.denom

/-- Constructor for membership of `M.denom i` in `M.denoms`. -/
theorem Center.denoms.mk {C : Type u} [Category.{v} C] {M : Center.{w, v, u} C}
    (i : M.index) : Center.denoms M (M.denom i) :=
  CenterDenoms.mk i

/-- Replace the sieves of a center `M` while keeping its index, domain, codomain, and
denominator morphisms unchanged. -/
@[expose] def Center.withSieves {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C)
    (N : ∀ i : M.index, Sieve (M.cod i)) : Center.{w, v, u} C where
  index := M.index
  dom := M.dom
  cod := M.cod
  denom := M.denom
  sieve := N

section WithSieves

variable {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C)
  (N : ∀ i : M.index, Sieve (M.cod i))

@[simp] theorem Center.withSieves_index : (M.withSieves N).index = M.index := rfl
@[simp] theorem Center.withSieves_dom : (M.withSieves N).dom = M.dom := rfl
@[simp] theorem Center.withSieves_cod : (M.withSieves N).cod = M.cod := rfl
@[simp] theorem Center.withSieves_denom : (M.withSieves N).denom = M.denom := rfl
@[simp] theorem Center.withSieves_sieve : (M.withSieves N).sieve = N := rfl
@[simp] theorem Center.withSieves_denoms : (M.withSieves N).denoms = M.denoms := rfl

end WithSieves

/-- The center with the same denominators as `M` and the maximal sieve `⊤` at each index. -/
@[expose] def Center.topSameDenom {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C) :
    Center.{w, v, u} C :=
  M.withSieves (fun _ ↦ ⊤)

/-- The canonical maximal center associated to a morphism property `W : MorphismProperty C`,
indexed by all morphisms in `W` with maximal sieves `⊤`. -/
@[expose] def Center.topOf {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    Center.{max u v, v, u} C where
  index := Σ (X Y : C), { f : X ⟶ Y // W f }
  dom p := p.1
  cod p := p.2.1
  denom p := p.2.2.1
  sieve _ := ⊤

theorem Center.topOf_denoms {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    (Center.topOf W).denoms = W := by
  funext X Y f
  refine propext ⟨fun ⟨i⟩ ↦ i.2.2.2, fun hf ↦ ?_⟩
  exact Center.denoms.mk (M := Center.topOf W)
    (⟨X, Y, ⟨f, hf⟩⟩ : Σ (X Y : C), { f : X ⟶ Y // W f })

end Center

section Fractions

variable {C : Type u} [Category.{v} C] (M : Center.{w, v, u} C)

/-- Sequence-level normal form of `{[N_i, d_i]}`-fractions in `Paths (LocQuiver M.denoms)`:
finite compositions `(n₁ ≫ l_{d_{i₁}}) ≫ ... ≫ (n_k ≫ l_{d_{i_k}}) ≫ a` with `k ≥ 0`, `a` a
morphism in `C`, and `n_j ∈ M.sieve i_j`. -/
inductive IsDilFractionSeq : ∀ {A B : Paths (LocQuiver M.denoms)}, (A ⟶ B) → Prop
  | base {X Y : C} (a : X ⟶ Y) : IsDilFractionSeq (ψ₁ M.denoms a)
  | cons {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n)
      {B : Paths (LocQuiver M.denoms)} {p : ιPaths M.denoms (M.dom i) ⟶ B} :
      IsDilFractionSeq p →
      IsDilFractionSeq ((ψ₁ M.denoms n ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) ≫ p)

/-- The morphism property on `M.denoms.Localization` of `{[N_i, d_i]}`-fractions, generated by
morphisms `[a]` from `C` and elementary fractions `[n] ≫ l_{d_i}` under composition. -/
inductive IsDilFraction : MorphismProperty M.denoms.Localization
  | ofHom {X Y : C} (a : X ⟶ Y) : IsDilFraction (M.denoms.Q.map a)
  | single {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
      IsDilFraction (M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i))
  | comp {A B D : M.denoms.Localization} {f : A ⟶ B} {g : B ⟶ D} :
      IsDilFraction f → IsDilFraction g → IsDilFraction (f ≫ g)

theorem isDilFraction_ofHom {X Y : C} (a : X ⟶ Y) :
    IsDilFraction M (M.denoms.Q.map a) :=
  IsDilFraction.ofHom a

theorem isDilFraction_single {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    IsDilFraction M (M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i)) :=
  IsDilFraction.single i n hn

theorem isDilFraction_comp {A B D : M.denoms.Localization} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsDilFraction M f) (hg : IsDilFraction M g) : IsDilFraction M (f ≫ g) :=
  IsDilFraction.comp hf hg

theorem isDilFraction_id (A : M.denoms.Localization) : IsDilFraction M (𝟙 A) := by
  rcases A with ⟨⟨X⟩⟩
  change IsDilFraction M (𝟙 (M.denoms.Q.obj X))
  rw [← M.denoms.Q.map_id X]
  exact IsDilFraction.ofHom (𝟙 X)

instance instIsMultiplicativeIsDilFraction : (IsDilFraction M).IsMultiplicative where
  id_mem := isDilFraction_id M
  comp_mem _ _ hf hg := IsDilFraction.comp hf hg

private theorem q_map_comp_wInv_eq_quotient (X : C) (i : M.index) (n : X ⟶ M.cod i) :
    (CategoryTheory.Quotient.functor (relations M.denoms)).map
        (ψ₁ M.denoms n ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) =
      M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i) := by
  rw [Functor.map_comp]
  rfl

private theorem isDilFraction_of_seq {A₀ B₀ : Paths (LocQuiver M.denoms)} {p : A₀ ⟶ B₀}
    (hp : IsDilFractionSeq M p) :
    IsDilFraction M ((CategoryTheory.Quotient.functor (relations M.denoms)).map p) := by
  induction hp with
  | base a => exact IsDilFraction.ofHom a
  | cons i n hn _ ih =>
    rw [Functor.map_comp, q_map_comp_wInv_eq_quotient]
    exact IsDilFraction.comp (IsDilFraction.single i n hn) ih

private theorem exists_seq_comp {A₀ B₀ D₀ : Paths (LocQuiver M.denoms)}
    {p : A₀ ⟶ B₀} {q : B₀ ⟶ D₀} (hp : IsDilFractionSeq M p) (hq : IsDilFractionSeq M q) :
    ∃ r : A₀ ⟶ D₀, IsDilFractionSeq M r ∧
      (CategoryTheory.Quotient.functor (relations M.denoms)).map r =
        (CategoryTheory.Quotient.functor (relations M.denoms)).map p ≫
          (CategoryTheory.Quotient.functor (relations M.denoms)).map q := by
  induction hp with
  | base a =>
    cases hq with
    | base b => exact ⟨ψ₁ M.denoms (a ≫ b), IsDilFractionSeq.base (a ≫ b), M.denoms.Q.map_comp a b⟩
    | @cons _ i n hn _ q' hq' =>
      refine ⟨(ψ₁ M.denoms (a ≫ n) ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) ≫ q',
        IsDilFractionSeq.cons i (a ≫ n) ((M.sieve i).downward_closed hn a) hq', ?_⟩
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        CategoryTheory.Quotient.sound _ (relations.comp a n), Functor.map_comp]
      simp only [Category.assoc]
  | @cons _ i n hn _ p' _ ih =>
    rcases ih hq with ⟨r, hr, hreq⟩
    refine ⟨(ψ₁ M.denoms n ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) ≫ r,
      IsDilFractionSeq.cons i n hn hr, ?_⟩
    simp only [Functor.map_comp, hreq, Category.assoc]

private theorem q_map_single_comp_id (X : C) (i : M.index) (n : X ⟶ M.cod i) :
    (CategoryTheory.Quotient.functor (relations M.denoms)).map
        ((ψ₁ M.denoms n ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) ≫
          ψ₁ M.denoms (𝟙 (M.dom i))) =
      M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i) := by
  rw [Functor.map_comp, q_map_comp_wInv_eq_quotient]
  change (M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i)) ≫
    M.denoms.Q.map (𝟙 (M.dom i)) = _
  rw [M.denoms.Q.map_id, Category.comp_id]

/-- A morphism `f` in `M.denoms.Localization` satisfies `IsDilFraction M` if and only if it
admits a normal-form representative path in `Paths (LocQuiver M.denoms)` satisfying
`IsDilFractionSeq M`. -/
theorem isDilFraction_iff_exists_seq {A B : M.denoms.Localization} (f : A ⟶ B) :
    IsDilFraction M f ↔
      ∃ p : A.as ⟶ B.as, IsDilFractionSeq M p ∧
        (CategoryTheory.Quotient.functor (relations M.denoms)).map p = f := by
  constructor
  · intro hf
    induction hf with
    | ofHom a => exact ⟨ψ₁ M.denoms a, IsDilFractionSeq.base a, rfl⟩
    | single i n hn =>
      exact ⟨(ψ₁ M.denoms n ≫ ψ₂ M.denoms (M.denom i) (Center.denoms.mk i)) ≫
        ψ₁ M.denoms (𝟙 (M.dom i)),
        IsDilFractionSeq.cons i n hn (IsDilFractionSeq.base (𝟙 (M.dom i))),
        q_map_single_comp_id M _ i n⟩
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨p, hp, rfl⟩
      rcases ih₂ with ⟨q, hq, rfl⟩
      exact exists_seq_comp M hp hq
  · rintro ⟨p, hp, rfl⟩
    exact isDilFraction_of_seq M hp

end Fractions

section DilatationCategory

variable {C : Type u} [Category.{v} C]

/-- The dilatation `C[{(d_i)⁻¹ ∘ N_i}_{i ∈ I}]` of `C` with center `M`, defined as the wide
subcategory of `M.denoms.Localization` whose morphisms are `{[N_i, d_i]}`-fractions. -/
abbrev Dilatation (M : Center.{w, v, u} C) : Type u :=
  WideSubcategory (IsDilFraction M)

namespace Dilatation

section Operations

variable (M : Center.{w, v, u} C)

/-- View an object `X : C` as an object of `Dilatation M`. -/
@[expose] def mkObj (X : C) : Dilatation M := ⟨M.denoms.Q.obj X⟩

@[simp] theorem mkObj_obj (X : C) : (mkObj M X).obj = M.denoms.Q.obj X := rfl

/-- Canonical bijection between objects of `Dilatation M` and objects of `C`. -/
@[expose] def objEquiv : Dilatation M ≃ C where
  toFun X := X.obj.as.obj
  invFun X := mkObj M X
  left_inv := by rintro ⟨⟨⟨X⟩⟩⟩; rfl
  right_inv _ := rfl

@[simp] theorem objEquiv_mkObj (X : C) : objEquiv M (mkObj M X) = X := rfl

@[simp] theorem mkObj_objEquiv (X : Dilatation M) : mkObj M (objEquiv M X) = X := by
  rcases X with ⟨⟨⟨X⟩⟩⟩; rfl

/-- The generating fraction `[X --n--> cod i --l_{d_i}--> dom i]` in `Dilatation M` for
`i : M.index` and `n : X ⟶ M.cod i` in `M.sieve i`. -/
@[expose] noncomputable def frac {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    mkObj M X ⟶ mkObj M (M.dom i) :=
  ⟨M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i), IsDilFraction.single i n hn⟩

@[simp] theorem frac_hom {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    (frac M i n hn).hom = M.denoms.Q.map n ≫ wInv (M.denom i) (Center.denoms.mk i) :=
  rfl

/-- Canonical morphism `[a] : mkObj M X ⟶ mkObj M Y` in `Dilatation M` associated to
`a : X ⟶ Y` in `C`. -/
@[expose] noncomputable def ofHom {X Y : C} (a : X ⟶ Y) : mkObj M X ⟶ mkObj M Y :=
  ⟨M.denoms.Q.map a, IsDilFraction.ofHom a⟩

@[simp] theorem ofHom_hom {X Y : C} (a : X ⟶ Y) : (ofHom M a).hom = M.denoms.Q.map a := rfl

@[simp] theorem ofHom_id (X : C) : ofHom M (𝟙 X) = 𝟙 (mkObj M X) := by
  apply WideSubcategory.hom_ext; simp

@[simp] theorem ofHom_comp {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) :
    ofHom M (a ≫ b) = ofHom M a ≫ ofHom M b := by
  apply WideSubcategory.hom_ext; simp

theorem frac_comp_ofHom {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    frac M i n hn ≫ ofHom M (M.denom i) = ofHom M n := by
  apply WideSubcategory.hom_ext
  simp only [WideSubcategory.comp_def, frac_hom, ofHom_hom, mkObj_obj, Category.assoc]
  have hw : wInv (M.denom i) (Center.denoms.mk i) ≫ M.denoms.Q.map (M.denom i) =
      𝟙 (M.denoms.Q.obj (M.cod i)) :=
    (wIso (M.denom i) (Center.denoms.mk i)).inv_hom_id
  rw [hw, Category.comp_id]

private theorem induction_hom_aux {P : ∀ {A B : Dilatation M}, (A ⟶ B) → Prop}
    (hofHom : ∀ {X Y : C} (a : X ⟶ Y), P (ofHom M a))
    (hfrac : ∀ {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n),
      P (frac M i n hn))
    (hcomp : ∀ {A B D : Dilatation M} {f : A ⟶ B} {g : B ⟶ D}, P f → P g → P (f ≫ g))
    {A B : M.denoms.Localization} {f : A ⟶ B} (hf : IsDilFraction M f) :
    P (⟨f, hf⟩ : (⟨A⟩ : Dilatation M) ⟶ ⟨B⟩) := by
  induction hf with
  | ofHom a => exact hofHom a
  | single i n hn => exact hfrac i n hn
  | @comp A' B' D' f' g' hf' hg' ih₁ ih₂ =>
    exact hcomp (f := (⟨f', hf'⟩ : (⟨A'⟩ : Dilatation M) ⟶ ⟨B'⟩))
      (g := (⟨g', hg'⟩ : (⟨B'⟩ : Dilatation M) ⟶ ⟨D'⟩)) ih₁ ih₂

theorem induction_hom {P : ∀ {A B : Dilatation M}, (A ⟶ B) → Prop}
    (hofHom : ∀ {X Y : C} (a : X ⟶ Y), P (ofHom M a))
    (hfrac : ∀ {X : C} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n),
      P (frac M i n hn))
    (hcomp : ∀ {A B D : Dilatation M} {f : A ⟶ B} {g : B ⟶ D}, P f → P g → P (f ≫ g))
    {A B : Dilatation M} (f : A ⟶ B) : P f := by
  rcases A with ⟨A⟩; rcases B with ⟨B⟩; rcases f with ⟨f, hf⟩
  exact induction_hom_aux M hofHom hfrac hcomp hf

/-- The canonical functor from the dilatation `Dilatation M` to `M.denoms.Localization`. -/
@[expose] noncomputable def toLocalization : Dilatation M ⥤ M.denoms.Localization :=
  wideSubcategoryInclusion (IsDilFraction M)

@[simp] theorem toLocalization_obj (X : Dilatation M) : (toLocalization M).obj X = X.obj := rfl

@[simp] theorem toLocalization_map {X Y : Dilatation M} (f : X ⟶ Y) :
    (toLocalization M).map f = f.hom := rfl

/-- The canonical functor `Dilatation M ⥤ M.denoms.Localization` is faithful. -/
instance instFaithfulToLocalization : (toLocalization M).Faithful :=
  wideSubcategory.faithful (IsDilFraction M)

end Operations

/-- If `C` is a small category, then `Dilatation M` is also a small category in the same
universe. -/
noncomputable instance instSmallCategory {C : Type u} [SmallCategory C]
    (M : Center.{w, u, u} C) : SmallCategory (Dilatation M) :=
  inferInstance

theorem smallCategory_dilatation {C : Type u} [SmallCategory C] (M : Center.{w, u, u} C) :
    Nonempty (SmallCategory (Dilatation M)) :=
  ⟨instSmallCategory M⟩

end Dilatation

end DilatationCategory

end Papers.arxiv_2305_11303
