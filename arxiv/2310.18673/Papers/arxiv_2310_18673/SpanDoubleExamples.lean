/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.CrossedProduct
public import Papers.arxiv_2310_18673.IndexingExamples

/-!
# Spans as Crossed-Product Double Categories and Cap / Strictness Analysis

Formalizes Example `\label{ex:spansdoublecats}` of Section 5 in Orendain–Maldonado-Herrera,
*Internalizations of decorated bicategories via $\pi_2$-indexings*
(`main.tex`, lines 3365–3490, `arXiv:2310.18673`):

1. **General and span crossed-product square characterization**:
   `unique_piTwoIndexing_of_forall_subsingleton`, `crossedProduct_totalSq_cases`, and
   `crossedProduct_sq_cases`, specialized to `Span.SpanBicat C ⊤ ⊤`
   (`spanCrossedProduct_sq_cases`, `spanCrossedProduct_totalSq_cases`,
   `spanCrossedProduct_isInternalization`, `spanCrossedProduct_isGlobularlyGenerated`,
   `spanCrossedProduct_verticalLength_eq_one`), with `exists_strict_spanBicat_discretePUnit`.
2. **Concrete 2-cell caps and split-mono counterexample in `Span.SpanBicat C ⊤ ⊤`**:
   `spanTopCap_legs`, `spanTopCapEquiv`, `spanBottomCap_legs`, `spanBottomCapEquiv`,
   `spanBottomCap_l_eq_r_of_epi` (when `Epi φDown.hom`, both legs agree), and the explicit
   `Bool`/`Fin 3` split-mono counterexample (`splitMonoSpan`, `splitMonoCap`,
   `splitMonoCap_isSplitMono`, `splitMonoCap_not_epi`, `splitMonoSpan_l_ne_r`) showing general
   bottom caps need not have equal legs.
3. **Strictness gap (`WalkingIso` and `ChosenPullbacks`)**:
   `isEmpty_strict_spanBicat_of_pullback_ne`,
   `isEmpty_strict_spanBicat_walkingIso_of_pullback_eq_true`, `ChosenPullbacks`,
   `ChosenSpanBicat`, `WalkingIso.constTruePullbacks`,
   `isEmpty_strict_chosenSpanBicat_constTrue`, `WalkingIso.xorPullbacks`, and
   `strict_chosenSpanBicat_xor`.

## Source correspondence & errata

Formalizes Example `\label{ex:spansdoublecats}` of `arXiv:2310.18673`
(`main.tex`, lines 3365–3490).

Source discrepancies: None. (Diagrammatic subcase note: lines 3434–3445 depict both legs of `S'`
equal
to `h`, which holds when `φDown.hom` is epimorphic as in `spanBottomCap_l_eq_r_of_epi`, whereas
general bottom caps only satisfy `s ≫ S'.l = 𝟙 c ∧ s ≫ S'.r = 𝟙 c` and admit distinct legs as
in `splitMonoSpan_l_ne_r`.)
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v v₁ v₂ u u₁ u₂

section GeneralCharacterization

/-- Whenever `PiTwo B b` is subsingleton at every object `b : B`, there is a unique `π₂`-indexing
on `(V, B)` along any object bijection `e : V ≃ B`. -/
theorem unique_piTwoIndexing_of_forall_subsingleton
    {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (h : ∀ b : B, Subsingleton (PiTwo B b)) :
    Nonempty (Unique (PiTwoIndexing V B e)) := by
  refine ⟨⟨⟨fun _ ↦ 1, fun _ ↦ MonoidHom.ext fun _ ↦ (h _).elim _ _,
    fun _ _ ↦ MonoidHom.ext fun _ ↦ (h _).elim _ _⟩, fun Φ ↦ ?_⟩⟩
  refine PiTwoIndexing.ext
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ MonoidHom.ext fun _ ↦ (h _).elim _ _)

/-- Every total square in `CrossedProduct V B e Φ` is either globular or admits a canonical
decomposition. -/
theorem crossedProduct_totalSq_cases
    {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Φ : PiTwoIndexing V B e}
    (s : TotalSq (CrossedProduct V B e Φ)) :
    IsGlobular s ∨ HasCanonicalDecomp s := by
  classical
  by_cases hg : IsGlobular s
  · exact Or.inl hg
  · exact Or.inr (CrossedProduct.hasCanonicalDecomp_of_not_isGlobular s hg)

/-- Every square `α` in `CrossedProduct V B e Φ` is either heterogeneously equal to a globular
2-cell `ofGlobular2Cell η`, or heterogeneously equal to a canonical vertical composite
`vCompCell (vCompCell (ofGlobular2Cell φUp) (ofHId u)) (ofGlobular2Cell φDown)` with `a = b`,
`a' = b'`, and `HEq u v`. -/
theorem crossedProduct_sq_cases
    {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Φ : PiTwoIndexing V B e}
    {a b a' b' : CrossedProduct V B e Φ}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') :
    (∃ (ha : a = a') (hb : b = b')
      (η : (ha ▸ hb ▸ (M : e a.as ⟶ e b.as) : e a'.as ⟶ e b'.as) ⟶ (M' : e a'.as ⟶ e b'.as)),
        HEq u (𝟙 a.as) ∧ HEq v (𝟙 b.as) ∧
          HEq α (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) η)) ∨
    (∃ (hab : a = b) (ha'b' : a' = b') (_huv : HEq u v)
      (φUp : (hab.symm ▸ (M : e a.as ⟶ e b.as)) ⟶ 𝟙 (e a.as))
      (φDown : 𝟙 (e a'.as) ⟶ (ha'b'.symm ▸ (M' : e a'.as ⟶ e b'.as))),
        HEq α (CrossedProduct.vCompCell
          (CrossedProduct.vCompCell (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) φUp)
            (CrossedProduct.ofHId (e := e) (Φ := Φ) u))
          (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) φDown))) := by
  classical
  let M₀ : e a.as ⟶ e b.as := M
  let M₀' : e a'.as ⟶ e b'.as := M'
  let u₀ : a.as ⟶ a'.as := u
  let v₀ : b.as ⟶ b'.as := v
  let α₀ : CrossedProduct.SqCell (e := e) (Φ := Φ) M₀ u₀ v₀ M₀' := α
  by_cases hP : ∃ φ : (⟨e a.as, e b.as, M₀⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M₀'⟩,
      (oneCellToCrossed e Φ).map φ = α₀.val
  · rcases hP with ⟨φ, hφ⟩
    have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
    have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
    subst ha hb
    have hu : u₀ = 𝟙 a.as := by
      have hL := α₀.hL
      rw [← hφ, crossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl] at hL
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    have hv : v₀ = 𝟙 b.as := by
      have hR := α₀.hR
      rw [← hφ, crossedSquareCatFrameHom_oneCell] at hR
      simp only [eqToHom_refl] at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    refine Or.inl ⟨rfl, rfl, φ.hom, heq_of_eq hu, heq_of_eq hv, ?_⟩
    change HEq α₀ (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) (a := a) (b := b) φ.hom)
    refine CrossedProduct.sqCell_heq (B := B) (e := e) (Φ := Φ) rfl hu hv rfl ?_
    have htwo : TwoCellHom.ofHom φ.hom = φ := TwoCellHom.ext_mk rfl
    rw [CrossedProduct.ofGlobular2Cell_val, htwo, hφ]
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ :=
      CrossedProduct.exists_canon_of_not_oneCell α₀ hP
    subst hab ha'b'
    have huv' : u₀ = v₀ := eq_of_heq huv
    have hidUp : TwoCellHom.ofHom φUp.hom = φUp := TwoCellHom.ext_mk rfl
    have hidDown : TwoCellHom.ofHom φDown.hom = φDown := TwoCellHom.ext_mk rfl
    refine Or.inr ⟨rfl, rfl, heq_of_eq huv', φUp.hom, φDown.hom, ?_⟩
    change HEq α₀ (CrossedProduct.vCompCell
      (CrossedProduct.vCompCell (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) φUp.hom)
        (CrossedProduct.ofHId (e := e) (Φ := Φ) u₀))
      (CrossedProduct.ofGlobular2Cell (e := e) (Φ := Φ) φDown.hom))
    refine CrossedProduct.sqCell_heq (B := B) (e := e) (Φ := Φ) rfl
      (by simp only [Category.id_comp, Category.comp_id])
      (by simp only [Category.id_comp, Category.comp_id, huv']) rfl ?_
    refine hαcanon.trans (heq_of_eq ?_)
    rw [CrossedProduct.vCompCell_val, CrossedProduct.vCompCell_val,
      CrossedProduct.ofGlobular2Cell_val, CrossedProduct.ofHId_val,
      CrossedProduct.ofGlobular2Cell_val, hidUp, hidDown, Category.assoc]

end GeneralCharacterization

section SpanCrossedProduct

variable (C : Type u) [Category.{v} C] [Limits.HasPullbacks C]
  [Bicategory.Strict (Span.SpanBicat C ⊤ ⊤)]

/-- Specialization of `crossedProduct_sq_cases` to `Span.SpanBicat C ⊤ ⊤`. -/
theorem spanCrossedProduct_sq_cases
    (Φ : PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C))
    {a b a' b' : CrossedProduct C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) Φ}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') :
    (∃ (ha : a = a') (hb : b = b')
      (η : (ha ▸ hb ▸ (M : (⟨a.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b.as⟩) :
          (⟨a'.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b'.as⟩) ⟶
          (M' : (⟨a'.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b'.as⟩)),
        HEq u (𝟙 a.as) ∧ HEq v (𝟙 b.as) ∧
          HEq α (CrossedProduct.ofGlobular2Cell
            (e := spanBicatObjEquiv C) (Φ := Φ) η)) ∨
    (∃ (hab : a = b) (ha'b' : a' = b') (_huv : HEq u v)
      (φUp : (hab.symm ▸ (M : (⟨a.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b.as⟩)) ⟶
          𝟙 (⟨a.as⟩ : Span.SpanBicat C ⊤ ⊤))
      (φDown : 𝟙 (⟨a'.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶
          (ha'b'.symm ▸ (M' : (⟨a'.as⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b'.as⟩))),
        HEq α (CrossedProduct.vCompCell
          (CrossedProduct.vCompCell
            (CrossedProduct.ofGlobular2Cell (e := spanBicatObjEquiv C) (Φ := Φ) φUp)
            (CrossedProduct.ofHId (e := spanBicatObjEquiv C) (Φ := Φ) u))
          (CrossedProduct.ofGlobular2Cell (e := spanBicatObjEquiv C) (Φ := Φ) φDown))) :=
  crossedProduct_sq_cases α

/-- Specialization of `crossedProduct_totalSq_cases` to `Span.SpanBicat C ⊤ ⊤`. -/
theorem spanCrossedProduct_totalSq_cases
    (Φ : PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C))
    (s : TotalSq (CrossedProduct C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) Φ)) :
    IsGlobular s ∨ HasCanonicalDecomp s :=
  crossedProduct_totalSq_cases s

/-- Specialization of `CrossedProduct.isInternalization` to `Span.SpanBicat C ⊤ ⊤`. -/
theorem spanCrossedProduct_isInternalization
    (Φ : PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C)) :
    IsInternalization (CrossedProduct C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) Φ)
      C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) :=
  CrossedProduct.isInternalization

/-- Specialization of `CrossedProduct.isGlobularlyGenerated` to `Span.SpanBicat C ⊤ ⊤`. -/
theorem spanCrossedProduct_isGlobularlyGenerated
    (Φ : PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C)) :
    IsGlobularlyGenerated
      (CrossedProduct C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) Φ) :=
  CrossedProduct.isGlobularlyGenerated

/-- Specialization of `CrossedProduct.verticalLength_eq_one` to `Span.SpanBicat C ⊤ ⊤`. -/
theorem spanCrossedProduct_verticalLength_eq_one
    (Φ : PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C)) :
    verticalLength (CrossedProduct C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C) Φ) = 1 :=
  CrossedProduct.verticalLength_eq_one

end SpanCrossedProduct

section NonVacuityDiscretePUnit

/-- Non-vacuity of the `Bicategory.Strict (Span.SpanBicat C ⊤ ⊤)` assumption: on
`C := Discrete PUnit`, pullbacks exist and `Span.SpanBicat C ⊤ ⊤` is strict. -/
theorem exists_strict_spanBicat_discretePUnit :
    ∃ (_ : Limits.HasPullbacks (Discrete PUnit.{1})),
      Nonempty (Bicategory.Strict (Span.SpanBicat (Discrete PUnit.{1}) ⊤ ⊤)) := by
  let hpb : Limits.HasPullbacks (Discrete PUnit.{1}) :=
    { has_limit := fun _ ↦ ⟨⟨
        { cone := { pt := ⟨PUnit.unit⟩, π := { app := fun _ ↦ Discrete.eqToHom rfl } }
          isLimit :=
            { lift := fun _ ↦ Discrete.eqToHom rfl
              fac := fun _ _ ↦ Subsingleton.elim _ _
              uniq := fun _ _ _ ↦ Subsingleton.elim _ _ } }⟩⟩ }
  let _ := hpb
  have hspanSub : ∀ X Y : Span.SpanBicat (Discrete PUnit.{1}) ⊤ ⊤, Subsingleton (X ⟶ Y) := by
    rintro X Y
    refine ⟨fun ⟨a₁, l₁, r₁, _, _⟩ ⟨a₂, l₂, r₂, _, _⟩ ↦ ?_⟩
    obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
    obtain rfl : l₁ = l₂ := Subsingleton.elim _ _
    obtain rfl : r₁ = r₂ := Subsingleton.elim _ _
    rfl
  refine ⟨hpb, ⟨{
    id_comp := fun _ ↦ (hspanSub _ _).elim _ _
    comp_id := fun _ ↦ (hspanSub _ _).elim _ _
    assoc := fun _ _ _ ↦ (hspanSub _ _).elim _ _
    leftUnitor_eqToIso := fun _ ↦ Iso.ext (Span.SpanBicat.hom₂_ext (Subsingleton.elim _ _))
    rightUnitor_eqToIso := fun _ ↦ Iso.ext (Span.SpanBicat.hom₂_ext (Subsingleton.elim _ _))
    associator_eqToIso := fun _ _ _ ↦
      Iso.ext (Span.SpanBicat.hom₂_ext (Subsingleton.elim _ _)) }⟩⟩

end NonVacuityDiscretePUnit

section ConcreteSpanCaps

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]

/-- Any top cap `φUp : S ⟶ 𝟙 ⟨b⟩` in `Span.SpanBicat C ⊤ ⊤` forces both legs of `S` to equal
`φUp.hom`. -/
theorem spanTopCap_legs {b : C}
    {S : (⟨b⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b⟩}
    (φUp : S ⟶ 𝟙 (⟨b⟩ : Span.SpanBicat C ⊤ ⊤)) :
    S.l = φUp.hom ∧ S.r = φUp.hom := by
  have hl := φUp.hom_l
  have hr := φUp.hom_r
  simp only [Span.SpanBicat.id_l, Span.SpanBicat.id_apex, Category.comp_id] at hl
  simp only [Span.SpanBicat.id_r, Span.SpanBicat.id_apex, Category.comp_id] at hr
  exact ⟨hl.symm, hr.symm⟩

/-- Top caps `φUp : S ⟶ 𝟙 ⟨b⟩` in `Span.SpanBicat C ⊤ ⊤` are in explicit bijection with
morphisms `f : S.apex ⟶ b` equal to both legs of `S`. -/
@[expose] noncomputable def spanTopCapEquiv {b : C} (S : (⟨b⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b⟩) :
    (S ⟶ 𝟙 (⟨b⟩ : Span.SpanBicat C ⊤ ⊤)) ≃ { f : S.apex ⟶ b // S.l = f ∧ S.r = f } where
  toFun φUp := ⟨φUp.hom, spanTopCap_legs φUp⟩
  invFun p :=
    Span.SpanBicat.mkHom₂ p.1
      (by simp only [Span.SpanBicat.id_l, Span.SpanBicat.id_apex, Category.comp_id, p.2.1])
      (by simp only [Span.SpanBicat.id_r, Span.SpanBicat.id_apex, Category.comp_id, p.2.2])
  left_inv _ := Span.SpanBicat.hom₂_ext rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma spanTopCapEquiv_apply {b : C} {S : (⟨b⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b⟩}
    (φUp : S ⟶ 𝟙 (⟨b⟩ : Span.SpanBicat C ⊤ ⊤)) :
    (spanTopCapEquiv S φUp).1 = φUp.hom :=
  rfl

@[simp, grind =]
lemma spanTopCapEquiv_symm_apply {b : C} {S : (⟨b⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨b⟩}
    (p : { f : S.apex ⟶ b // S.l = f ∧ S.r = f }) :
    ((spanTopCapEquiv S).symm p).hom = p.1 :=
  rfl

/-- Any bottom cap `φDown : 𝟙 ⟨c⟩ ⟶ S'` in `Span.SpanBicat C ⊤ ⊤` satisfies
`φDown.hom ≫ S'.l = 𝟙 c ∧ φDown.hom ≫ S'.r = 𝟙 c`. -/
theorem spanBottomCap_legs {c : C}
    {S' : (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨c⟩}
    (φDown : 𝟙 (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ S') :
    φDown.hom ≫ S'.l = 𝟙 c ∧ φDown.hom ≫ S'.r = 𝟙 c := by
  have hl := φDown.hom_l
  have hr := φDown.hom_r
  simp only [Span.SpanBicat.id_l, Span.SpanBicat.id_apex] at hl
  simp only [Span.SpanBicat.id_r, Span.SpanBicat.id_apex] at hr
  exact ⟨hl, hr⟩

/-- Bottom caps `φDown : 𝟙 ⟨c⟩ ⟶ S'` in `Span.SpanBicat C ⊤ ⊤` are in explicit bijection with
common sections `s : c ⟶ S'.apex` of both legs `S'.l` and `S'.r`. -/
@[expose] noncomputable def spanBottomCapEquiv {c : C}
    (S' : (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨c⟩) :
    (𝟙 (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ S') ≃
      { s : c ⟶ S'.apex // s ≫ S'.l = 𝟙 c ∧ s ≫ S'.r = 𝟙 c } where
  toFun φDown := ⟨φDown.hom, spanBottomCap_legs φDown⟩
  invFun p :=
    Span.SpanBicat.mkHom₂ p.1
      (by simp only [Span.SpanBicat.id_l, Span.SpanBicat.id_apex]; exact p.2.1)
      (by simp only [Span.SpanBicat.id_r, Span.SpanBicat.id_apex]; exact p.2.2)
  left_inv _ := Span.SpanBicat.hom₂_ext rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma spanBottomCapEquiv_apply {c : C} {S' : (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨c⟩}
    (φDown : 𝟙 (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ S') :
    (spanBottomCapEquiv S' φDown).1 = φDown.hom :=
  rfl

@[simp, grind =]
lemma spanBottomCapEquiv_symm_apply {c : C} {S' : (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨c⟩}
    (p : { s : c ⟶ S'.apex // s ≫ S'.l = 𝟙 c ∧ s ≫ S'.r = 𝟙 c }) :
    ((spanBottomCapEquiv S').symm p).hom = p.1 :=
  rfl

/-- Equal-leg epimorphism corollary: when a bottom cap `φDown : 𝟙 ⟨c⟩ ⟶ S'` has an epimorphic
apex map `φDown.hom`, both legs of `S'` are equal (`S'.l = S'.r`). -/
theorem spanBottomCap_l_eq_r_of_epi {c : C}
    {S' : (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ ⟨c⟩}
    (φDown : 𝟙 (⟨c⟩ : Span.SpanBicat C ⊤ ⊤) ⟶ S') [Epi φDown.hom] :
    S'.l = S'.r := by
  obtain ⟨hl, hr⟩ := spanBottomCap_legs φDown
  exact (cancel_epi φDown.hom).mp (hl.trans hr.symm)

end ConcreteSpanCaps

section SplitMonoCounterexample

/-- Explicit counterexample span in `Span.SpanBicat Type ⊤ ⊤` with base `Bool`, apex `Fin 3`,
left leg `0 ↦ false, 1 ↦ true, 2 ↦ false`, and right leg `0 ↦ false, 1 ↦ true, 2 ↦ true`. -/
def splitMonoSpan : (⟨Bool⟩ : Span.SpanBicat Type ⊤ ⊤) ⟶ ⟨Bool⟩ :=
  Span.SpanBicat.mkHom (apex := Fin 3)
    (TypeCat.ofHom fun i : Fin 3 ↦ if i.1 = 0 then false else if i.1 = 1 then true else false)
    (TypeCat.ofHom fun i : Fin 3 ↦ if i.1 = 0 then false else if i.1 = 1 then true else true)
    trivial trivial

/-- Explicit bottom cap `𝟙 ⟨Bool⟩ ⟶ splitMonoSpan` injecting `false ↦ 0` and `true ↦ 1`. -/
noncomputable def splitMonoCap :
    𝟙 (⟨Bool⟩ : Span.SpanBicat Type ⊤ ⊤) ⟶ splitMonoSpan :=
  Span.SpanBicat.mkHom₂
    (TypeCat.ofHom fun b : Bool ↦ if b then (1 : Fin 3) else (0 : Fin 3))
    (by
      rw [Span.SpanBicat.id_l]
      ext b
      cases b <;> simp [splitMonoSpan])
    (by
      rw [Span.SpanBicat.id_r]
      ext b
      cases b <;> simp [splitMonoSpan])

/-- The apex map of `splitMonoCap` is a split monomorphism (retracted by `splitMonoSpan.l`). -/
theorem splitMonoCap_isSplitMono : IsSplitMono splitMonoCap.hom :=
  ⟨⟨splitMonoSpan.l, by
    ext b
    cases b <;> simp [splitMonoCap, splitMonoSpan]⟩⟩

/-- The apex map of `splitMonoCap` is not an epimorphism (`2 : Fin 3` lies outside its image). -/
theorem splitMonoCap_not_epi : ¬ Epi splitMonoCap.hom := by
  intro hepi
  have h := (cancel_epi splitMonoCap.hom).mp (by
    ext b
    cases b <;> simp [splitMonoCap, splitMonoSpan] :
    splitMonoCap.hom ≫ splitMonoSpan.l = splitMonoCap.hom ≫ splitMonoSpan.r)
  exact Bool.noConfusion (congrArg (fun f : Fin 3 ⟶ Bool ↦ f 2) h)

/-- The two legs of `splitMonoSpan` are distinct (`splitMonoSpan.l 2 = false ≠ true`), showing
that the equal-leg depiction of bottom caps in `\label{ex:spansdoublecats}` fails for non-epi
split monomorphisms. -/
theorem splitMonoSpan_l_ne_r : splitMonoSpan.l ≠ splitMonoSpan.r := by
  intro h
  exact Bool.noConfusion (congrArg (fun f : Fin 3 ⟶ Bool ↦ f 2) h)

end SplitMonoCounterexample

section StrictnessGap

/-- In `Span.SpanBicat C ⊤ ⊤`, strictness forces `Limits.pullback (𝟙 c) (𝟙 c) = c` for every
object `c : C`. -/
theorem isEmpty_strict_spanBicat_of_pullback_ne
    {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {c : C} (hne : Limits.pullback (𝟙 c) (𝟙 c) ≠ c) :
    IsEmpty (Bicategory.Strict (Span.SpanBicat C ⊤ ⊤)) := by
  refine ⟨fun hstrict ↦ hne ?_⟩
  exact congrArg Span.apex (hstrict.id_comp (𝟙 (⟨c⟩ : Span.SpanBicat C ⊤ ⊤)))

/-- Specialization to `WalkingIso`: whenever the chosen Mathlib pullback apex of
`𝟙 (false : WalkingIso)` and `𝟙 false` is `true`, `Span.SpanBicat WalkingIso ⊤ ⊤` cannot be
strict. -/
theorem isEmpty_strict_spanBicat_walkingIso_of_pullback_eq_true
    (hpb : Limits.HasPullbacks WalkingIso)
    (htrue : let _ := hpb;
      Limits.pullback (WalkingIso.hom false false) (WalkingIso.hom false false) = true) :
    IsEmpty (Bicategory.Strict (Span.SpanBicat WalkingIso ⊤ ⊤)) :=
  @isEmpty_strict_spanBicat_of_pullback_ne WalkingIso WalkingIso.instGroupoid.toCategory hpb
    (false : WalkingIso) (by
      dsimp only at htrue
      change Limits.pullback (WalkingIso.hom false false) (WalkingIso.hom false false) ≠ false
      rw [htrue]
      decide)

/-- Data-carrying choice of a pullback cone and limit proof for every cospan in `C`, faithfully
modeling the pullback choice required to turn spans in `C` into a bicategory. -/
structure ChosenPullbacks (C : Type u) [Category.{v} C] : Type (max u v) where
  /-- Chosen pullback cone for `f : x ⟶ z` and `g : y ⟶ z`. -/
  cone {x y z : C} (f : x ⟶ z) (g : y ⟶ z) : Limits.PullbackCone f g
  /-- Proof that `cone f g` is a limit cone. -/
  isLimit {x y z : C} (f : x ⟶ z) (g : y ⟶ z) : Limits.IsLimit (cone f g)

/-- Wrapper type for the bicategory of spans built using an explicit `ChosenPullbacks C`. -/
structure ChosenSpanBicat (C : Type u) [Category.{v} C] (P : ChosenPullbacks C) : Type u where
  /-- Underlying object in `C`. -/
  of : C

namespace ChosenSpanBicat

section

variable {C : Type u} [Category.{v} C] {P : ChosenPullbacks C}

/-- `CategoryStruct` on `ChosenSpanBicat C P` using `P.cone` for span composition. -/
instance instCategoryStruct : CategoryStruct (ChosenSpanBicat C P) where
  Hom x y := Span ⊤ ⊤ x.of y.of
  id x := Span.id x.of
  comp S₁ S₂ :=
    { apex := (P.cone S₁.r S₂.l).pt
      l := (P.cone S₁.r S₂.l).fst ≫ S₁.l
      r := (P.cone S₁.r S₂.l).snd ≫ S₂.r
      wl := trivial
      wr := trivial }

/-- Category structure on 1-morphisms `x ⟶ y` in `ChosenSpanBicat C P`. -/
instance instCategoryHom (x y : ChosenSpanBicat C P) : Category (x ⟶ y) :=
  inferInstanceAs (Category (Span ⊤ ⊤ x.of y.of))

@[simp] private lemma id_apex (x : ChosenSpanBicat C P) : (𝟙 x :).apex = x.of := rfl
@[simp] private lemma id_l {x : ChosenSpanBicat C P} : (𝟙 x :).l = 𝟙 x.of := rfl
@[simp] private lemma id_r {x : ChosenSpanBicat C P} : (𝟙 x :).r = 𝟙 x.of := rfl
@[simp] private lemma hom₂_id {x y : ChosenSpanBicat C P} (S : x ⟶ y) :
    (𝟙 S : S ⟶ S).hom = 𝟙 S.apex := rfl
@[simp] private lemma hom₂_comp {x y : ChosenSpanBicat C P} {S₁ S₂ S₃ : x ⟶ y}
    (α : S₁ ⟶ S₂) (β : S₂ ⟶ S₃) : (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Left pullback projection from `(S₁ ≫ S₂).apex` to `S₁.apex`. -/
abbrev πₗ {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) :
    (S₁ ≫ S₂).apex ⟶ S₁.apex := (P.cone S₁.r S₂.l).fst

/-- Right pullback projection from `(S₁ ≫ S₂).apex` to `S₂.apex`. -/
abbrev πᵣ {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) :
    (S₁ ≫ S₂).apex ⟶ S₂.apex := (P.cone S₁.r S₂.l).snd

@[reassoc (attr := simp)]
private lemma comp_comm {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) :
    πₗ S₁ S₂ ≫ S₁.r = πᵣ S₁ S₂ ≫ S₂.l := (P.cone S₁.r S₂.l).condition

@[reassoc]
private lemma comp_l {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) :
    (S₁ ≫ S₂).l = πₗ S₁ S₂ ≫ S₁.l := rfl

@[reassoc]
private lemma comp_r {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) :
    (S₁ ≫ S₂).r = πᵣ S₁ S₂ ≫ S₂.r := rfl

private lemma comp_hom_ext_apex {x y z : ChosenSpanBicat C P} {S₁ : x ⟶ y} {S₂ : y ⟶ z}
    {w : C} {f g : w ⟶ (S₁ ≫ S₂).apex}
    (hl : f ≫ πₗ S₁ S₂ = g ≫ πₗ S₁ S₂) (hr : f ≫ πᵣ S₁ S₂ = g ≫ πᵣ S₁ S₂) : f = g :=
  Limits.PullbackCone.IsLimit.hom_ext (P.isLimit S₁.r S₂.l) hl hr

/-- Universal morphism into the apex of the composed span `S₁ ≫ S₂`. -/
noncomputable def compLiftApex {x y z : ChosenSpanBicat C P}
    (S₁ : x ⟶ y) (S₂ : y ⟶ z) {w : C} (fₗ : w ⟶ S₁.apex) (fᵣ : w ⟶ S₂.apex)
    (hm : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) : w ⟶ (S₁ ≫ S₂).apex :=
  Limits.PullbackCone.IsLimit.lift (P.isLimit S₁.r S₂.l) fₗ fᵣ hm

@[reassoc (attr := simp)]
private lemma compLiftApex_πₗ {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z)
    {w : C} (fₗ : w ⟶ S₁.apex) (fᵣ : w ⟶ S₂.apex) (hm : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) :
    compLiftApex S₁ S₂ fₗ fᵣ hm ≫ πₗ S₁ S₂ = fₗ :=
  Limits.PullbackCone.IsLimit.lift_fst (P.isLimit S₁.r S₂.l) fₗ fᵣ hm

@[reassoc (attr := simp)]
private lemma compLiftApex_πᵣ {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z)
    {w : C} (fₗ : w ⟶ S₁.apex) (fᵣ : w ⟶ S₂.apex) (hm : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) :
    compLiftApex S₁ S₂ fₗ fᵣ hm ≫ πᵣ S₁ S₂ = fᵣ :=
  Limits.PullbackCone.IsLimit.lift_snd (P.isLimit S₁.r S₂.l) fₗ fᵣ hm

/-- Universal span 2-cell into `S₁ ≫ S₂`. -/
noncomputable def compLift {x y z : ChosenSpanBicat C P}
    (S₁ : x ⟶ y) (S₂ : y ⟶ z) {S : x ⟶ z}
    (fₗ : S.apex ⟶ S₁.apex) (fᵣ : S.apex ⟶ S₂.apex)
    (hl : fₗ ≫ S₁.l = S.l) (hm : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) (hr : fᵣ ≫ S₂.r = S.r) :
    S ⟶ (S₁ ≫ S₂) where
  hom := compLiftApex S₁ S₂ fₗ fᵣ hm
  hom_l := by rw [comp_l, compLiftApex_πₗ_assoc, hl]
  hom_r := by rw [comp_r, compLiftApex_πᵣ_assoc, hr]

@[simp]
private lemma compLift_hom {x y z : ChosenSpanBicat C P} (S₁ : x ⟶ y) (S₂ : y ⟶ z) {S : x ⟶ z}
    (fₗ : S.apex ⟶ S₁.apex) (fᵣ : S.apex ⟶ S₂.apex)
    (hl : fₗ ≫ S₁.l = S.l) (hm : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) (hr : fᵣ ≫ S₂.r = S.r) :
    (compLift S₁ S₂ fₗ fᵣ hl hm hr).hom = compLiftApex S₁ S₂ fₗ fᵣ hm := rfl

/-- Explicit associator isomorphism for `ChosenSpanBicat C P`. -/
noncomputable def chosenAssociator {w x y z : ChosenSpanBicat C P}
    (S₁ : w ⟶ x) (S₂ : x ⟶ y) (S₃ : y ⟶ z) :
    (S₁ ≫ S₂) ≫ S₃ ≅ S₁ ≫ (S₂ ≫ S₃) where
  hom := compLift S₁ (S₂ ≫ S₃) (πₗ (S₁ ≫ S₂) S₃ ≫ πₗ S₁ S₂)
    (compLiftApex S₂ S₃ (πₗ (S₁ ≫ S₂) S₃ ≫ πᵣ S₁ S₂) (πᵣ (S₁ ≫ S₂) S₃)
      (by rw [Category.assoc, ← comp_r, comp_comm]))
    (by rw [comp_l, comp_l, Category.assoc])
    (by rw [comp_l S₂ S₃, compLiftApex_πₗ_assoc, Category.assoc,
      comp_comm S₁ S₂, ← Category.assoc])
    (by rw [comp_r S₂ S₃, compLiftApex_πᵣ_assoc, comp_r (S₁ ≫ S₂) S₃])
  inv := compLift (S₁ ≫ S₂) S₃
    (compLiftApex S₁ S₂ (πₗ S₁ (S₂ ≫ S₃)) (πᵣ S₁ (S₂ ≫ S₃) ≫ πₗ S₂ S₃)
      (by rw [Category.assoc, ← comp_l, comp_comm]))
    (πᵣ S₁ (S₂ ≫ S₃) ≫ πᵣ S₂ S₃)
    (by rw [comp_l S₁ S₂, compLiftApex_πₗ_assoc, comp_l S₁ (S₂ ≫ S₃)])
    (by rw [comp_r S₁ S₂, compLiftApex_πᵣ_assoc, Category.assoc,
      comp_comm S₂ S₃, ← Category.assoc])
    (by rw [comp_r S₁ (S₂ ≫ S₃), comp_r S₂ S₃, Category.assoc])
  hom_inv_id := by
    apply Span.hom_ext; apply comp_hom_ext_apex
    · apply comp_hom_ext_apex <;> simp
    · simp
  inv_hom_id := by
    apply Span.hom_ext; apply comp_hom_ext_apex
    · simp
    · apply comp_hom_ext_apex <;> simp

/-- Explicit left unitor isomorphism for `ChosenSpanBicat C P`. -/
noncomputable def chosenLeftUnitor {x y : ChosenSpanBicat C P} (S : x ⟶ y) :
    (𝟙 x) ≫ S ≅ S where
  hom := { hom := πᵣ (𝟙 x) S, hom_l := by rw [comp_l (𝟙 x) S, ← comp_comm, id_r, id_l],
           hom_r := by rw [comp_r] }
  inv := compLift (𝟙 x) S S.l (𝟙 S.apex) (by simp) (by simp) (by simp)
  hom_inv_id := by
    apply Span.hom_ext; apply comp_hom_ext_apex
    · simp only [hom₂_comp, hom₂_id, Category.id_comp, Category.assoc,
        compLift_hom, compLiftApex_πₗ]
      rw [← comp_comm, id_r]
      exact Category.comp_id _
    · simp
  inv_hom_id := by apply Span.hom_ext; simp

/-- Explicit right unitor isomorphism for `ChosenSpanBicat C P`. -/
noncomputable def chosenRightUnitor {x y : ChosenSpanBicat C P} (S : x ⟶ y) :
    S ≫ (𝟙 y) ≅ S where
  hom := { hom := πₗ S (𝟙 y), hom_l := by rw [comp_l],
           hom_r := by rw [comp_r S (𝟙 y), comp_comm, id_l, id_r] }
  inv := compLift S (𝟙 y) (𝟙 S.apex) S.r (by simp) (by simp) (by simp)
  hom_inv_id := by
    apply Span.hom_ext; apply comp_hom_ext_apex
    · simp
    · simp only [hom₂_comp, hom₂_id, Category.id_comp, Category.assoc,
        compLift_hom, compLiftApex_πᵣ]
      rw [comp_comm, id_l]
      exact Category.comp_id _
  inv_hom_id := by apply Span.hom_ext; simp

/-- Bicategory structure on `ChosenSpanBicat C P` using the explicit pullback choice `P`. -/
noncomputable instance instBicategory : Bicategory (ChosenSpanBicat C P) where
  homCategory _ _ := inferInstance
  whiskerLeft {_ _ _} S₀ {g _} f :=
    compLift S₀ _ (πₗ S₀ g) (πᵣ S₀ g ≫ f.hom)
      (by rw [comp_l]) (by rw [Category.assoc, f.hom_l, comp_comm])
      (by rw [comp_r, Category.assoc, f.hom_r])
  whiskerRight {_ _ _} {f _} η S₂ :=
    compLift _ S₂ (πₗ f S₂ ≫ η.hom) (πᵣ f S₂)
      (by rw [comp_l, Category.assoc, η.hom_l]) (by rw [Category.assoc, η.hom_r, comp_comm])
      (by rw [comp_r])
  associator := chosenAssociator
  leftUnitor := chosenLeftUnitor
  rightUnitor := chosenRightUnitor
  whiskerLeft_id := by intros; apply Span.hom_ext; apply comp_hom_ext_apex <;> simp
  whiskerLeft_comp := by intros; apply Span.hom_ext; apply comp_hom_ext_apex <;> simp
  id_whiskerLeft := by
    intros a _ f _ η; apply Span.hom_ext; apply comp_hom_ext_apex
    · simp only [hom₂_comp, chosenLeftUnitor, compLift_hom, compLiftApex_πₗ,
        Category.assoc, η.hom_l, ← comp_comm]
      simp
    · simp [chosenLeftUnitor]
  comp_whiskerLeft := by
    intros; apply Span.hom_ext; apply comp_hom_ext_apex
    · apply comp_hom_ext_apex <;> simp [chosenAssociator]
    · simp [chosenAssociator]
  id_whiskerRight := by intros; apply Span.hom_ext; apply comp_hom_ext_apex <;> simp
  comp_whiskerRight := by intros; apply Span.hom_ext; apply comp_hom_ext_apex <;> simp
  whiskerRight_id := by
    intros _ b f _ η; apply Span.hom_ext; apply comp_hom_ext_apex
    · simp [chosenRightUnitor]
    · simp only [hom₂_comp, chosenRightUnitor, compLift_hom, compLiftApex_πᵣ,
        Category.assoc, η.hom_r, comp_comm]
      simp
  whiskerRight_comp := by
    intros; apply Span.hom_ext; apply comp_hom_ext_apex
    · simp [chosenAssociator]
    · apply comp_hom_ext_apex <;> simp [chosenAssociator]
  whisker_assoc := by
    intros; apply Span.hom_ext; apply comp_hom_ext_apex
    · apply comp_hom_ext_apex <;> simp [chosenAssociator]
    · simp [chosenAssociator]
  whisker_exchange := by intros; apply Span.hom_ext; apply comp_hom_ext_apex <;> simp
  pentagon := by
    intros; apply Span.hom_ext; apply comp_hom_ext_apex
    · simp [chosenAssociator]
    · apply comp_hom_ext_apex
      · simp [chosenAssociator]
      · apply comp_hom_ext_apex <;> simp [chosenAssociator]
  triangle := by
    intros; apply Span.hom_ext; apply comp_hom_ext_apex <;>
      simp [chosenAssociator, chosenRightUnitor, chosenLeftUnitor]

end

end ChosenSpanBicat

namespace WalkingIso

/-- Explicit pullback choice on `WalkingIso` sending every cospan to the object `true`. -/
def constTruePullbacks : ChosenPullbacks WalkingIso where
  cone {x y _} _ _ := Limits.PullbackCone.mk (WalkingIso.hom true x) (WalkingIso.hom true y) rfl
  isLimit {_ _ _} _ _ := Limits.PullbackCone.isLimitAux _
    (fun s ↦ WalkingIso.hom s.pt true) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Under `constTruePullbacks`, `ChosenSpanBicat WalkingIso constTruePullbacks` is provably
non-strict (`(𝟙 ⟨false⟩ ≫ 𝟙 ⟨false⟩).apex = true ≠ false`). -/
theorem isEmpty_strict_chosenSpanBicat_constTrue :
    IsEmpty (Bicategory.Strict (ChosenSpanBicat WalkingIso constTruePullbacks)) := by
  refine ⟨fun hstrict ↦ ?_⟩
  let x : ChosenSpanBicat WalkingIso constTruePullbacks := ⟨false⟩
  have hapex : Span.apex (𝟙 x ≫ 𝟙 x : x ⟶ x) = Span.apex (𝟙 x : x ⟶ x) :=
    congrArg Span.apex (hstrict.id_comp (𝟙 x))
  change (true : Bool) = false at hapex
  exact Bool.noConfusion hapex

/-- Explicit pullback choice on `WalkingIso` sending `x ⟶ z ⟵ y` to
`Bool.xor x (Bool.xor y z)`. -/
def xorPullbacks : ChosenPullbacks WalkingIso where
  cone {x y z} _ _ :=
    Limits.PullbackCone.mk
      (WalkingIso.hom (Bool.xor x (Bool.xor y z)) x)
      (WalkingIso.hom (Bool.xor x (Bool.xor y z)) y) rfl
  isLimit {x y z} _ _ := Limits.PullbackCone.isLimitAux _
    (fun s ↦ WalkingIso.hom s.pt (Bool.xor x (Bool.xor y z)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Under `xorPullbacks`, `ChosenSpanBicat WalkingIso xorPullbacks` is strict, illustrating why
`Prop`-valued `Limits.HasPullbacks` does not fix pullback apices on `WalkingIso`. -/
theorem strict_chosenSpanBicat_xor :
    Nonempty (Bicategory.Strict (ChosenSpanBicat WalkingIso xorPullbacks)) := by
  have hspan_eq : ∀ {x y : ChosenSpanBicat WalkingIso xorPullbacks} (S₁ S₂ : x ⟶ y),
      Span.apex S₁ = Span.apex S₂ → S₁ = S₂ := by
    rintro x y ⟨a₁, l₁, r₁, _, _⟩ ⟨a₂, l₂, r₂, _, _⟩ hapex
    change a₁ = a₂ at hapex
    subst hapex
    cases l₁; cases l₂; cases r₁; cases r₂; rfl
  refine ⟨{
    id_comp := fun {x _} S ↦ hspan_eq _ _ (by
      rcases x with ⟨bx⟩
      rcases S with ⟨a, l, r, _, _⟩
      change Bool.xor bx (Bool.xor a bx) = a
      cases bx <;> cases a <;> rfl)
    comp_id := fun {_ y} S ↦ hspan_eq _ _ (by
      rcases y with ⟨by_⟩
      rcases S with ⟨a, l, r, _, _⟩
      change Bool.xor a (Bool.xor by_ by_) = a
      cases a <;> cases by_ <;> rfl)
    assoc := fun {_ x y _} S₁ S₂ S₃ ↦ hspan_eq _ _ (by
      rcases x with ⟨bx⟩
      rcases y with ⟨by_⟩
      rcases S₁ with ⟨a₁, l₁, r₁, _, _⟩
      rcases S₂ with ⟨a₂, l₂, r₂, _, _⟩
      rcases S₃ with ⟨a₃, l₃, r₃, _, _⟩
      change Bool.xor (Bool.xor a₁ (Bool.xor a₂ bx)) (Bool.xor a₃ by_) =
        Bool.xor a₁ (Bool.xor (Bool.xor a₂ (Bool.xor a₃ by_)) bx)
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases bx <;> cases by_ <;> rfl)
    leftUnitor_eqToIso := fun _ ↦ by
      apply Iso.ext; apply Span.hom_ext; exact Subsingleton.elim (α := Unit) _ _
    rightUnitor_eqToIso := fun _ ↦ by
      apply Iso.ext; apply Span.hom_ext; exact Subsingleton.elim (α := Unit) _ _
    associator_eqToIso := fun _ _ _ ↦ by
      apply Iso.ext; apply Span.hom_ext; exact Subsingleton.elim (α := Unit) _ _ }⟩

end WalkingIso

end StrictnessGap

end Papers.arxiv_2310_18673
