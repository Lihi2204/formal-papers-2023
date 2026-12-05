module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09621.TwoDimTypeElimLaws

/-!
# Syntactically Presented Groupoids and Reducibility (Definitions 20–26)

Formalizes Definitions 20–26 (`main.tex:1077-1135`) and the genuine `CategoryTheory.Groupoid` /
`Grpd.{0, 0}` realizations of syntactically presented contexts, closed types, and type families
for Dmitry Filippov, *Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`),
following Licata–Harper (POPL 2012, Pages 8–10).

## Main definitions

* `Papers.«arxiv-2308.09621».SubQuot`, `SubHom`, `TmQuot`, `TmHom`: syntactic equivalence classes
  `⟪θ⟫`, `⟪δ⟫`, `⟪M⟫`, `⟪α⟫` modulo 2DTT definitional equality.
* `Papers.«arxiv-2308.09621».CtxPres`, `TyPres`, `TyFamPres`: predicate carriers for presented
  groupoids and type families.
* `Papers.«arxiv-2308.09621».PresentedByCtx` (Definition 20, `main.tex:1077-1084`),
  `PresentedByTy` (Definition 21, `main.tex:1086-1093`),
  `PresentedByTerm` (Definition 22, `main.tex:1095-1101`),
  `PresentedByTyFamily` (Definition 23, `main.tex:1103-1109`).
* `Papers.«arxiv-2308.09621».PresCtxGrpd`, `PresTyGrpd`, `PresTyFamFunctor`: genuine
  `CategoryTheory.Groupoid` and functor realizations in `Grpd.{0, 0}` of presented contexts,
  types, and type families.
* `Papers.«arxiv-2308.09621».RedSub` (Definition 24, `main.tex:1111-1118`),
  `RedSubEquiv` (Definition 25, `main.tex:1120-1125`),
  `RedTm` (Definition 26, `main.tex:1127-1135`),
  `RedTmEquiv` (Theorem 27, clause 8, `main.tex:1148`).
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

/-! ### Syntactic Equivalence Classes (`⟪θ⟫`, `⟪δ⟫`, `⟪M⟫`, `⟪α⟫`) -/

/-- Setoid of closed substitutions `• ⊢ θ : Γ` modulo definitional equality `EqSub`. -/
@[expose]
def SubSetoid (Γ : RawCtx) : Setoid { θ : RawSub // WfSub .empty θ Γ } where
  r a b := EqSub .empty a.1 b.1 Γ
  iseqv :=
    { refl := fun a ↦ .eqSub_refl a.2
      symm := fun h ↦ .eqSub_symm h
      trans := fun h1 h2 ↦ .eqSub_trans h1 h2 }

/-- Equivalence classes `⟪θ⟫` of closed substitutions `• ⊢ θ : Γ` (`main.tex:1080`). -/
abbrev SubQuot (Γ : RawCtx) : Type := Quotient (SubSetoid Γ)

/-- Setoid of closed substitution equivalences `• ⊢ δ : θ₁ ≃_Γ θ₂` modulo `EqSubEq`. -/
@[expose]
def SubHomSetoid (Γ : RawCtx) (q₁ q₂ : SubQuot Γ) :
    Setoid { δ : RawSubEq // WfSubEq .empty δ q₁.out.1 q₂.out.1 Γ } where
  r a b := EqSubEq .empty a.1 b.1 q₁.out.1 q₂.out.1 Γ
  iseqv :=
    { refl := fun a ↦ .eqSubEq_refl a.2
      symm := fun h ↦ .eqSubEq_symm h
      trans := fun h1 h2 ↦ .eqSubEq_trans h1 h2 }

/-- Equivalence classes `⟪δ⟫` of closed substitution equivalences (`main.tex:1081`). -/
abbrev SubHom (Γ : RawCtx) (q₁ q₂ : SubQuot Γ) : Type := Quotient (SubHomSetoid Γ q₁ q₂)

/-- Setoid of closed terms `• ⊢ M : A` modulo definitional equality `EqTm`. -/
@[expose]
def TmSetoid (A : RawTy) : Setoid { M : RawTm // WfTm .empty M A } where
  r a b := EqTm .empty a.1 b.1 A
  iseqv :=
    { refl := fun a ↦ .eqTm_refl a.2
      symm := fun h ↦ .eqTm_symm h
      trans := fun h1 h2 ↦ .eqTm_trans h1 h2 }

/-- Equivalence classes `⟪M⟫` of closed terms `• ⊢ M : A` (`main.tex:1089`). -/
abbrev TmQuot (A : RawTy) : Type := Quotient (TmSetoid A)

/-- Setoid of closed term equivalences `• ⊢ α : M₁ ≃_A M₂` modulo `EqTmEq`. -/
@[expose]
def TmHomSetoid (A : RawTy) (q₁ q₂ : TmQuot A) :
    Setoid { α : RawTmEq // WfTmEq .empty α q₁.out.1 q₂.out.1 A } where
  r a b := EqTmEq .empty a.1 b.1 q₁.out.1 q₂.out.1 A
  iseqv :=
    { refl := fun a ↦ .eqTmEq_refl a.2
      symm := fun h ↦ .eqTmEq_symm h
      trans := fun h1 h2 ↦ .eqTmEq_trans h1 h2 }

/-- Equivalence classes `⟪α⟫` of closed term equivalences (`main.tex:1090`). -/
abbrev TmHom (A : RawTy) (q₁ q₂ : TmQuot A) : Type := Quotient (TmHomSetoid A q₁ q₂)

/-! ### Predicate Carriers for Presented Groupoids and Type Families -/

/-- Predicate carrier of a syntactically presented context groupoid `⟨Γ⟩`. -/
@[ext]
structure CtxPres : Type where
  /-- Membership of closed substitutions `• ⊢ θ : Γ`. -/
  obj : RawSub → Prop
  /-- Membership of closed substitution equivalences `• ⊢ δ : θ₁ ≃_Γ θ₂`. -/
  hom : RawSub → RawSub → RawSubEq → Prop

/-- Predicate carrier of a syntactically presented type groupoid `⟨A⟩`. -/
@[ext]
structure TyPres : Type where
  /-- Membership of closed terms `• ⊢ M : A`. -/
  obj : RawTm → Prop
  /-- Membership of closed term equivalences `• ⊢ α : M₁ ≃_A M₂`. -/
  hom : RawTm → RawTm → RawTmEq → Prop

/-- Predicate carrier of a syntactically presented type family `⟨A⟩ : ⟨Γ⟩ → GPD`. -/
@[ext]
structure TyFamPres : Type where
  /-- Fiber groupoid carrier over a closed substitution `θ`. -/
  fiber : RawSub → TyPres

/-- Restrict a type-family carrier `P` to substitutions satisfying `G.obj`. -/
@[expose]
def TyFamPres.restrict (G : CtxPres) (P : TyFamPres) : TyFamPres where
  fiber σ :=
    { obj := fun M ↦ G.obj σ ∧ (P.fiber σ).obj M
      hom := fun M₁ M₂ α ↦ G.obj σ ∧ (P.fiber σ).hom M₁ M₂ α }

/-- Fiber object membership of `P.restrict G`. -/
theorem TyFamPres.restrict_fiber_obj (G : CtxPres) (P : TyFamPres) (σ : RawSub) (M : RawTm) :
    ((P.restrict G).fiber σ).obj M ↔ G.obj σ ∧ (P.fiber σ).obj M :=
  Iff.rfl

/-- Fiber morphism membership of `P.restrict G`. -/
theorem TyFamPres.restrict_fiber_hom (G : CtxPres) (P : TyFamPres) (σ : RawSub)
    (M₁ M₂ : RawTm) (α : RawTmEq) :
    ((P.restrict G).fiber σ).hom M₁ M₂ α ↔ G.obj σ ∧ (P.fiber σ).hom M₁ M₂ α :=
  Iff.rfl

/-- Restriction is idempotent. -/
theorem TyFamPres.restrict_restrict (G : CtxPres) (P : TyFamPres) :
    (P.restrict G).restrict G = P.restrict G := by
  ext σ M
  · simp [TyFamPres.restrict]
  · simp [TyFamPres.restrict]

/-! ### Definitions 20–26 (`main.tex:1077-1135`) and Real `Grpd` Realizations -/

/-- **Definition 20 (`main.tex:1077-1084`)**: `G` is a groupoid presented by context `Γ` iff its
objects form a definitional-equality-invariant subset of closed substitutions `• ⊢ θ : Γ`, its
morphisms form a definitional-equality-invariant subset of closed equivalences `• ⊢ δ : θ₁ ≃_Γ θ₂`,
and identity, composition, and inverses are given by `refl`, `trans`, and `symm`. -/
structure PresentedByCtx (Γ : RawCtx) (G : CtxPres) : Prop where
  /-- Context well-formedness `⊢ Γ ctx`. -/
  wfCtx : WfCtx Γ
  /-- Every object in `G` is a well-typed closed substitution `• ⊢ θ : Γ`. -/
  obj_wf : ∀ {θ}, G.obj θ → WfSub .empty θ Γ
  /-- Object membership respects definitional equality `EqSub`. -/
  obj_resp : ∀ {θ₁ θ₂}, WfSub .empty θ₂ Γ → EqSub .empty θ₁ θ₂ Γ → G.obj θ₁ → G.obj θ₂
  /-- Every morphism in `G` is a well-typed equivalence between objects of `G`. -/
  hom_wf : ∀ {θ₁ θ₂ δ}, G.hom θ₁ θ₂ δ → G.obj θ₁ ∧ G.obj θ₂ ∧ WfSubEq .empty δ θ₁ θ₂ Γ
  /-- Morphism membership respects definitional equality of endpoints and equivalences. -/
  hom_resp : ∀ {θ₁ θ₁' θ₂ θ₂' δ₁ δ₂},
    WfSub .empty θ₁' Γ → WfSub .empty θ₂' Γ → WfSubEq .empty δ₂ θ₁' θ₂' Γ →
    EqSub .empty θ₁ θ₁' Γ → EqSub .empty θ₂ θ₂' Γ → EqSubEq .empty δ₁ δ₂ θ₁ θ₂ Γ →
    G.hom θ₁ θ₂ δ₁ → G.hom θ₁' θ₂' δ₂
  /-- Closure under reflexivity `refl θ`. -/
  hom_refl : ∀ {θ}, G.obj θ → G.hom θ θ (.refl θ)
  /-- Closure under symmetry `symm δ`. -/
  hom_symm : ∀ {θ₁ θ₂ δ}, G.hom θ₁ θ₂ δ → G.hom θ₂ θ₁ (.symm δ)
  /-- Closure under transitivity `trans θ₂ δ₁ δ₂`. -/
  hom_trans : ∀ {θ₁ θ₂ θ₃ δ₁ δ₂}, G.hom θ₁ θ₂ δ₁ → G.hom θ₂ θ₃ δ₂ →
    G.hom θ₁ θ₃ (.trans θ₂ δ₁ δ₂)

/-- **Definition 21 (`main.tex:1086-1093`)**: `G` is a groupoid presented by closed type `A` iff its
objects form a definitional-equality-invariant subset of closed terms `• ⊢ M : A`, its morphisms
form a definitional-equality-invariant subset of closed equivalences `• ⊢ α : M₁ ≃_A M₂`, and
identity, composition, and inverses are given by `refl`, `trans`, and `symm`.
(Note: `main.tex:1090` writes `M₁ ≃_Γ M₂` for `M₁ ≃_A M₂`; see `README.md`.) -/
structure PresentedByTy (A : RawTy) (G : TyPres) : Prop where
  /-- Type well-formedness `• ⊢ A Type`. -/
  wfTy : WfTy .empty A
  /-- Every object in `G` is a well-typed closed term `• ⊢ M : A`. -/
  obj_wf : ∀ {M}, G.obj M → WfTm .empty M A
  /-- Object membership respects definitional equality `EqTm`. -/
  obj_resp : ∀ {M₁ M₂}, WfTm .empty M₂ A → EqTm .empty M₁ M₂ A → G.obj M₁ → G.obj M₂
  /-- Every morphism in `G` is a well-typed equivalence between objects of `G`. -/
  hom_wf : ∀ {M₁ M₂ α}, G.hom M₁ M₂ α → G.obj M₁ ∧ G.obj M₂ ∧ WfTmEq .empty α M₁ M₂ A
  /-- Morphism membership respects definitional equality of endpoints and equivalences. -/
  hom_resp : ∀ {M₁ M₁' M₂ M₂' α₁ α₂},
    WfTm .empty M₁' A → WfTm .empty M₂' A → WfTmEq .empty α₂ M₁' M₂' A →
    EqTm .empty M₁ M₁' A → EqTm .empty M₂ M₂' A → EqTmEq .empty α₁ α₂ M₁ M₂ A →
    G.hom M₁ M₂ α₁ → G.hom M₁' M₂' α₂
  /-- Closure under reflexivity `refl M`. -/
  hom_refl : ∀ {M}, G.obj M → G.hom M M (.refl M)
  /-- Closure under symmetry `symm α`. -/
  hom_symm : ∀ {M₁ M₂ α}, G.hom M₁ M₂ α → G.hom M₂ M₁ (.symm α)
  /-- Closure under transitivity `trans M₂ α₁ α₂`. -/
  hom_trans : ∀ {M₁ M₂ M₃ α₁ α₂}, G.hom M₁ M₂ α₁ → G.hom M₂ M₃ α₂ →
    G.hom M₁ M₃ (.trans M₂ α₁ α₂)

/-- Object carrier of the genuine `CategoryTheory.Groupoid` realized from `PresentedByCtx Γ G`. -/
abbrev PresCtxObj (Γ : RawCtx) (G : CtxPres) : Type :=
  { q : SubQuot Γ // G.obj q.out.1 }

/-- Morphism carrier of the genuine `CategoryTheory.Groupoid` realized from `PresentedByCtx Γ G`. -/
abbrev PresCtxHom (Γ : RawCtx) (G : CtxPres) (x y : PresCtxObj Γ G) : Type :=
  { m : SubHom Γ x.1 y.1 // G.hom x.1.out.1 y.1.out.1 m.out.1 }

private lemma subHom_out_rel {Γ : RawCtx} {q₁ q₂ : SubQuot Γ} (m : SubHom Γ q₁ q₂)
    {δ : RawSubEq} (hδ : WfSubEq .empty δ q₁.out.1 q₂.out.1 Γ) (hm : m = ⟦⟨δ, hδ⟩⟧) :
    EqSubEq .empty m.out.1 δ q₁.out.1 q₂.out.1 Γ := by
  have hq : (⟦m.out⟧ : SubHom Γ q₁ q₂) = ⟦⟨δ, hδ⟩⟧ := (Quotient.out_eq m).trans hm
  exact Quotient.exact hq

/-- Quotient representative of a morphism in `PresentedByCtx` preserves membership in `G.hom`. -/
theorem presCtx_hom_mk_mem {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G)
    {x y : PresCtxObj Γ G} {δ : RawSubEq} (hδ : WfSubEq .empty δ x.1.out.1 y.1.out.1 Γ)
    (hmem : G.hom x.1.out.1 y.1.out.1 δ) :
    G.hom x.1.out.1 y.1.out.1 (⟦⟨δ, hδ⟩⟧ : SubHom Γ x.1 y.1).out.1 := by
  have heq : EqSubEq .empty δ (⟦⟨δ, hδ⟩⟧ : SubHom Γ x.1 y.1).out.1 x.1.out.1 y.1.out.1 Γ :=
    .eqSubEq_symm (subHom_out_rel (⟦⟨δ, hδ⟩⟧ : SubHom Γ x.1 y.1) hδ rfl)
  exact hG.hom_resp x.1.out.2 y.1.out.2 (⟦⟨δ, hδ⟩⟧ : SubHom Γ x.1 y.1).out.2
    (.eqSub_refl x.1.out.2) (.eqSub_refl y.1.out.2) heq hmem

/-- Genuine `CategoryTheory.Groupoid` structure on `PresCtxObj Γ G` (`main.tex:1077-1084`). -/
@[instance_reducible, expose]
noncomputable def instGroupoidPresCtx (Γ : RawCtx) (G : CtxPres) (hG : PresentedByCtx Γ G) :
    Groupoid (PresCtxObj Γ G) where
  Hom x y := PresCtxHom Γ G x y
  id x := ⟨⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧,
    presCtx_hom_mk_mem hG (.wfSubEq_refl x.1.out.2) (hG.hom_refl x.2)⟩
  comp {x y z} f g :=
    ⟨⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1, .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧,
      presCtx_hom_mk_mem hG (.wfSubEq_trans f.1.out.2 g.1.out.2) (hG.hom_trans f.2 g.2)⟩
  inv {x y} f :=
    ⟨⟦⟨.symm f.1.out.1, .wfSubEq_symm f.1.out.2⟩⟧,
      presCtx_hom_mk_mem hG (.wfSubEq_symm f.1.out.2) (hG.hom_symm f.2)⟩
  id_comp {x y} f := by
    apply Subtype.ext
    refine (Quotient.sound ?_).trans (Quotient.out_eq f.1)
    have hid := subHom_out_rel (⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧ : SubHom Γ x.1 x.1)
      (.wfSubEq_refl x.1.out.2) rfl
    exact .eqSubEq_trans (.eqSubEq_trans_cong (.eqSub_refl x.1.out.2) hid (.eqSubEq_refl f.1.out.2))
      (.eqSubEq_id_trans f.1.out.2)
  comp_id {x y} f := by
    apply Subtype.ext
    refine (Quotient.sound ?_).trans (Quotient.out_eq f.1)
    have hid := subHom_out_rel (⟦⟨.refl y.1.out.1, .wfSubEq_refl y.1.out.2⟩⟧ : SubHom Γ y.1 y.1)
      (.wfSubEq_refl y.1.out.2) rfl
    exact .eqSubEq_trans (.eqSubEq_trans_cong (.eqSub_refl y.1.out.2) (.eqSubEq_refl f.1.out.2) hid)
      (.eqSubEq_trans_id f.1.out.2)
  assoc {w x y z} f g h := by
    apply Subtype.ext
    apply Quotient.sound
    have hfg := subHom_out_rel
      (⟦⟨.trans x.1.out.1 f.1.out.1 g.1.out.1, .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧ :
        SubHom Γ w.1 y.1)
      (.wfSubEq_trans f.1.out.2 g.1.out.2) rfl
    have hgh := subHom_out_rel
      (⟦⟨.trans y.1.out.1 g.1.out.1 h.1.out.1, .wfSubEq_trans g.1.out.2 h.1.out.2⟩⟧ :
        SubHom Γ x.1 z.1)
      (.wfSubEq_trans g.1.out.2 h.1.out.2) rfl
    exact .eqSubEq_trans
      (.eqSubEq_trans_cong (.eqSub_refl y.1.out.2) hfg (.eqSubEq_refl h.1.out.2))
      (.eqSubEq_trans (.eqSubEq_trans_assoc f.1.out.2 g.1.out.2 h.1.out.2)
        (.eqSubEq_trans_cong (.eqSub_refl x.1.out.2) (.eqSubEq_refl f.1.out.2) (.eqSubEq_symm hgh)))
  inv_comp {x y} f := by
    apply Subtype.ext
    apply Quotient.sound
    have hinv := subHom_out_rel
      (⟦⟨.symm f.1.out.1, .wfSubEq_symm f.1.out.2⟩⟧ : SubHom Γ y.1 x.1)
      (.wfSubEq_symm f.1.out.2) rfl
    exact .eqSubEq_trans
      (.eqSubEq_trans_cong (.eqSub_refl x.1.out.2) hinv (.eqSubEq_refl f.1.out.2))
      (.eqSubEq_symm_trans f.1.out.2)
  comp_inv {x y} f := by
    apply Subtype.ext
    apply Quotient.sound
    have hinv := subHom_out_rel
      (⟦⟨.symm f.1.out.1, .wfSubEq_symm f.1.out.2⟩⟧ : SubHom Γ y.1 x.1)
      (.wfSubEq_symm f.1.out.2) rfl
    exact .eqSubEq_trans
      (.eqSubEq_trans_cong (.eqSub_refl y.1.out.2) (.eqSubEq_refl f.1.out.2) hinv)
      (.eqSubEq_trans_symm f.1.out.2)

/-- Genuine `Grpd.{0, 0}` groupoid realized by a presented context `⟨Γ⟩` (Definition 20). -/
@[expose]
noncomputable def PresCtxGrpd (Γ : RawCtx) (G : CtxPres) (hG : PresentedByCtx Γ G) :
    Grpd.{0, 0} :=
  @Grpd.of (PresCtxObj Γ G) (instGroupoidPresCtx Γ G hG)

/-- Object carrier of the genuine `CategoryTheory.Groupoid` realized from `PresentedByTy A G`. -/
abbrev PresTyObj (A : RawTy) (G : TyPres) : Type :=
  { q : TmQuot A // G.obj q.out.1 }

/-- Morphism carrier of the genuine `CategoryTheory.Groupoid` realized from `PresentedByTy A G`. -/
abbrev PresTyHom (A : RawTy) (G : TyPres) (x y : PresTyObj A G) : Type :=
  { m : TmHom A x.1 y.1 // G.hom x.1.out.1 y.1.out.1 m.out.1 }

private lemma tmHom_out_rel {A : RawTy} {q₁ q₂ : TmQuot A} (m : TmHom A q₁ q₂)
    {α : RawTmEq} (hα : WfTmEq .empty α q₁.out.1 q₂.out.1 A) (hm : m = ⟦⟨α, hα⟩⟧) :
    EqTmEq .empty m.out.1 α q₁.out.1 q₂.out.1 A := by
  have hq : (⟦m.out⟧ : TmHom A q₁ q₂) = ⟦⟨α, hα⟩⟧ := (Quotient.out_eq m).trans hm
  exact Quotient.exact hq

/-- Quotient representative of a morphism in `PresentedByTy` preserves membership in `G.hom`. -/
theorem presTy_hom_mk_mem {A : RawTy} {G : TyPres} (hG : PresentedByTy A G)
    {x y : PresTyObj A G} {α : RawTmEq} (hα : WfTmEq .empty α x.1.out.1 y.1.out.1 A)
    (hmem : G.hom x.1.out.1 y.1.out.1 α) :
    G.hom x.1.out.1 y.1.out.1 (⟦⟨α, hα⟩⟧ : TmHom A x.1 y.1).out.1 := by
  have heq : EqTmEq .empty α (⟦⟨α, hα⟩⟧ : TmHom A x.1 y.1).out.1 x.1.out.1 y.1.out.1 A :=
    .eqTmEq_symm (tmHom_out_rel (⟦⟨α, hα⟩⟧ : TmHom A x.1 y.1) hα rfl)
  exact hG.hom_resp x.1.out.2 y.1.out.2 (⟦⟨α, hα⟩⟧ : TmHom A x.1 y.1).out.2
    (.eqTm_refl x.1.out.2) (.eqTm_refl y.1.out.2) heq hmem

/-- Genuine `CategoryTheory.Groupoid` structure on `PresTyObj A G` (`main.tex:1086-1093`). -/
@[instance_reducible, expose]
noncomputable def instGroupoidPresTy (A : RawTy) (G : TyPres) (hG : PresentedByTy A G) :
    Groupoid (PresTyObj A G) where
  Hom x y := PresTyHom A G x y
  id x := ⟨⟦⟨.refl x.1.out.1, .wfTmEq_refl x.1.out.2⟩⟧,
    presTy_hom_mk_mem hG (.wfTmEq_refl x.1.out.2) (hG.hom_refl x.2)⟩
  comp {x y z} f g :=
    ⟨⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1, .wfTmEq_trans f.1.out.2 g.1.out.2⟩⟧,
      presTy_hom_mk_mem hG (.wfTmEq_trans f.1.out.2 g.1.out.2) (hG.hom_trans f.2 g.2)⟩
  inv {x y} f :=
    ⟨⟦⟨.symm f.1.out.1, .wfTmEq_symm f.1.out.2⟩⟧,
      presTy_hom_mk_mem hG (.wfTmEq_symm f.1.out.2) (hG.hom_symm f.2)⟩
  id_comp {x y} f := by
    apply Subtype.ext
    refine (Quotient.sound ?_).trans (Quotient.out_eq f.1)
    have hid := tmHom_out_rel (⟦⟨.refl x.1.out.1, .wfTmEq_refl x.1.out.2⟩⟧ : TmHom A x.1 x.1)
      (.wfTmEq_refl x.1.out.2) rfl
    exact .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl x.1.out.2) hid (.eqTmEq_refl f.1.out.2))
      (.eqTmEq_id_trans f.1.out.2)
  comp_id {x y} f := by
    apply Subtype.ext
    refine (Quotient.sound ?_).trans (Quotient.out_eq f.1)
    have hid := tmHom_out_rel (⟦⟨.refl y.1.out.1, .wfTmEq_refl y.1.out.2⟩⟧ : TmHom A y.1 y.1)
      (.wfTmEq_refl y.1.out.2) rfl
    exact .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl y.1.out.2) (.eqTmEq_refl f.1.out.2) hid)
      (.eqTmEq_trans_id f.1.out.2)
  assoc {w x y z} f g h := by
    apply Subtype.ext
    apply Quotient.sound
    have hfg := tmHom_out_rel
      (⟦⟨.trans x.1.out.1 f.1.out.1 g.1.out.1, .wfTmEq_trans f.1.out.2 g.1.out.2⟩⟧ :
        TmHom A w.1 y.1)
      (.wfTmEq_trans f.1.out.2 g.1.out.2) rfl
    have hgh := tmHom_out_rel
      (⟦⟨.trans y.1.out.1 g.1.out.1 h.1.out.1, .wfTmEq_trans g.1.out.2 h.1.out.2⟩⟧ :
        TmHom A x.1 z.1)
      (.wfTmEq_trans g.1.out.2 h.1.out.2) rfl
    exact .eqTmEq_trans
      (.eqTmEq_trans_cong (.eqTm_refl y.1.out.2) hfg (.eqTmEq_refl h.1.out.2))
      (.eqTmEq_trans (.eqTmEq_trans_assoc f.1.out.2 g.1.out.2 h.1.out.2)
        (.eqTmEq_trans_cong (.eqTm_refl x.1.out.2) (.eqTmEq_refl f.1.out.2) (.eqTmEq_symm hgh)))
  inv_comp {x y} f := by
    apply Subtype.ext
    apply Quotient.sound
    have hinv := tmHom_out_rel
      (⟦⟨.symm f.1.out.1, .wfTmEq_symm f.1.out.2⟩⟧ : TmHom A y.1 x.1)
      (.wfTmEq_symm f.1.out.2) rfl
    exact .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl x.1.out.2) hinv (.eqTmEq_refl f.1.out.2))
      (.eqTmEq_symm_trans f.1.out.2)
  comp_inv {x y} f := by
    apply Subtype.ext
    apply Quotient.sound
    have hinv := tmHom_out_rel
      (⟦⟨.symm f.1.out.1, .wfTmEq_symm f.1.out.2⟩⟧ : TmHom A y.1 x.1)
      (.wfTmEq_symm f.1.out.2) rfl
    exact .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl y.1.out.2) (.eqTmEq_refl f.1.out.2) hinv)
      (.eqTmEq_trans_symm f.1.out.2)

/-- Genuine `Grpd.{0, 0}` groupoid realized by a presented closed type `⟨A⟩` (Definition 21). -/
@[expose]
noncomputable def PresTyGrpd (A : RawTy) (G : TyPres) (hG : PresentedByTy A G) : Grpd.{0, 0} :=
  @Grpd.of (PresTyObj A G) (instGroupoidPresTy A G hG)

/-- **Definition 22 (`main.tex:1095-1101`)**: A functor `F : ⟨A⟩ ⥤ ⟨B⟩` between presented type
groupoids is presented by `x : A ⊢ M : B[wk]` iff on every object `⟪N⟫ ∈ Ob(⟨A⟩)`,
`F(⟪N⟫) = ⟪M[N/x]⟫`, and on every morphism `⟪α⟫ : ⟪N₁⟫ → ⟪N₂⟫`,
`F(⟪α⟫) = ⟪M[α/x]⟫` (i.e. `resp M (subEqSingle α)`). -/
structure PresentedByTerm {A B : RawTy} {GA GB : TyPres}
    (hA : PresentedByTy A GA) (hB : PresentedByTy B GB) (M : RawTm)
    (F : PresTyGrpd A GA hA ⥤ PresTyGrpd B GB hB) : Prop where
  /-- Well-typing `•, A ⊢ M : B[wk]`. -/
  wfTm : WfTm (.ext .empty A) M (.substTy .empty B (.wk .empty A))
  /-- Action on objects: `F(⟪N⟫) = ⟪M[N/x]⟫`. -/
  obj_eq : ∀ (x : PresTyGrpd A GA hA),
    EqTm .empty (F.obj x).1.out.1
      (.substTm (.ext .empty A) (.substTy .empty B (.wk .empty A)) M
        (subSingle .empty A x.1.out.1)) B
  /-- Action on morphisms: `F(⟪α⟫) = ⟪resp M (subEqSingle α)⟫`. -/
  map_eq : ∀ {x y : PresTyGrpd A GA hA} (f : x ⟶ y),
    EqTmEq .empty (F.map f).1.out.1
      (.resp (.ext .empty A) (.substTy .empty B (.wk .empty A)) M
        (subEqSingle .empty A x.1.out.1 y.1.out.1 f.1.out.1))
      (F.obj x).1.out.1 (F.obj y).1.out.1 B

/-- **Definition 23 (`main.tex:1103-1109`)**: `P` is a type-family functor `⟨Γ⟩ → GPD` presented by
`Γ ⊢ A Type` iff for every `θ ∈ Ob(⟨Γ⟩)`, `P(θ)` is presented by `A[θ]`, and for every
`δ : θ₁ → θ₂`, `map_A δ` acts functorially from `P(θ₁)` to `P(θ₂)`. -/
structure PresentedByTyFamily (Γ : RawCtx) (G : CtxPres) (A : RawTy) (P : TyFamPres) : Prop where
  /-- Type formation `Γ ⊢ A Type`. -/
  wfTy : WfTy Γ A
  /-- `P` vanishes outside `G.obj`. -/
  restricted : P = P.restrict G
  /-- Each fiber `P.fiber θ` for `θ ∈ Ob(G)` is presented by `A[θ]`. -/
  fiber_pres : ∀ {θ}, G.obj θ → PresentedByTy (.substTy Γ A θ) (P.fiber θ)
  /-- Fibers respect definitional equality of closed substitutions. -/
  fiber_resp : ∀ {θ₁ θ₂}, G.obj θ₁ → G.obj θ₂ → EqSub .empty θ₁ θ₂ Γ →
    P.fiber θ₁ = P.fiber θ₂
  /-- `map_A δ` preserves object membership across `δ : θ₁ →_G θ₂`. -/
  map_obj : ∀ {θ₁ θ₂ δ M}, G.hom θ₁ θ₂ δ → (P.fiber θ₁).obj M →
    (P.fiber θ₂).obj (.map Γ A δ M)
  /-- `mapEq_A δ` preserves morphism membership across `δ : θ₁ →_G θ₂`. -/
  map_hom : ∀ {θ₁ θ₂ δ M₁ M₂ α}, G.hom θ₁ θ₂ δ → (P.fiber θ₁).hom M₁ M₂ α →
    (P.fiber θ₂).hom (.map Γ A δ M₁) (.map Γ A δ M₂) (.mapEq Γ A δ M₁ M₂ α)

private lemma tmQuot_out_rel {A : RawTy} (q : TmQuot A) {M : RawTm} (hM : WfTm .empty M A)
    (hq : q = ⟦⟨M, hM⟩⟧) : EqTm .empty q.out.1 M A :=
  Quotient.exact ((Quotient.out_eq q).trans hq)

private lemma presTy_obj_mk_mem {A : RawTy} {G : TyPres} (hG : PresentedByTy A G)
    {M : RawTm} (hM : WfTm .empty M A) (hmem : G.obj M) :
    G.obj (⟦⟨M, hM⟩⟧ : TmQuot A).out.1 :=
  hG.obj_resp (⟦⟨M, hM⟩⟧ : TmQuot A).out.2
    (.eqTm_symm (tmQuot_out_rel (⟦⟨M, hM⟩⟧ : TmQuot A) hM rfl)) hmem

/-- Functor `⟨A⟩(δ) : ⟨A⟩(θ₁) ⥤ ⟨A⟩(θ₂)` presented by `map_A δ` (`main.tex:1107`). -/
noncomputable def presTyFamMapFunctor {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G)
    {A : RawTy} {P : TyFamPres} (hP : PresentedByTyFamily Γ G A P)
    {x y : PresCtxGrpd Γ G hG} (f : x ⟶ y) :
    PresTyGrpd (.substTy Γ A x.1.out.1) (P.fiber x.1.out.1) (hP.fiber_pres x.2) ⥤
    PresTyGrpd (.substTy Γ A y.1.out.1) (P.fiber y.1.out.1) (hP.fiber_pres y.2) where
  obj m :=
    let hwf : WfTm .empty (.map Γ A f.1.out.1 m.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m.1.out.2
    ⟨⟦⟨.map Γ A f.1.out.1 m.1.out.1, hwf⟩⟧,
      presTy_obj_mk_mem (hP.fiber_pres y.2) hwf (hP.map_obj f.2 m.2)⟩
  map {m₁ m₂} α :=
    let h1 : WfTm .empty (.map Γ A f.1.out.1 m₁.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₁.1.out.2
    let h2 : WfTm .empty (.map Γ A f.1.out.1 m₂.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₂.1.out.2
    let q1 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₁.1.out.1, h1⟩⟧
    let q2 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₂.1.out.1, h2⟩⟧
    let hαm : WfTmEq .empty (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        q1.out.1 q2.out.1 (.substTy Γ A y.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy f.1.out.2 α.1.out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy))
        (.eqTm_symm (tmQuot_out_rel q1 h1 rfl)) (.eqTm_symm (tmQuot_out_rel q2 h2 rfl))
    ⟨⟦⟨.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαm⟩⟧,
      presTy_hom_mk_mem (hP.fiber_pres y.2) hαm
        ((hP.fiber_pres y.2).hom_resp q1.out.2 q2.out.2 hαm
          (.eqTm_symm (tmQuot_out_rel q1 h1 rfl)) (.eqTm_symm (tmQuot_out_rel q2 h2 rfl))
          (.eqTmEq_refl (.wfTmEq_mapEq hP.wfTy f.1.out.2 α.1.out.2))
          (hP.map_hom f.2 α.2))⟩
  map_id m := by
    apply Subtype.ext
    apply Quotient.sound
    have h1 : WfTm .empty (.map Γ A f.1.out.1 m.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m.1.out.2
    let q : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m.1.out.1, h1⟩⟧
    have hq : EqTm .empty q.out.1 (.map Γ A f.1.out.1 m.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel q h1 rfl
    have hrid := tmHom_out_rel
      (⟦⟨.refl m.1.out.1, .wfTmEq_refl m.1.out.2⟩⟧ : TmHom (.substTy Γ A x.1.out.1) m.1 m.1)
      (.wfTmEq_refl m.1.out.2) rfl
    have hstep1 := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
      (.eqSubEq_refl f.1.out.2) (.eqTm_refl m.1.out.2) (.eqTm_refl m.1.out.2) hrid
    have hstep2 := Judge.eqTmEq_mapEq_refl_tm hP.wfTy f.1.out.2 m.1.out.2
    have hstep3 := Judge.eqTmEq_refl_cong (.eqTm_symm hq)
    exact (Judge.eqTmEq_conv (.eqTmEq_trans hstep1 hstep2) (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) (.eqTm_symm hq) (.eqTm_symm hq)).eqTmEq_trans
      (.eqTmEq_conv hstep3 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) (.eqTm_symm hq) (.eqTm_refl q.out.2))
  map_comp {m₁ m₂ m₃} α β := by
    apply Subtype.ext
    apply Quotient.sound
    have h1 : WfTm .empty (.map Γ A f.1.out.1 m₁.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₁.1.out.2
    have h2 : WfTm .empty (.map Γ A f.1.out.1 m₂.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₂.1.out.2
    have h3 : WfTm .empty (.map Γ A f.1.out.1 m₃.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₃.1.out.2
    let q1 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₁.1.out.1, h1⟩⟧
    let q2 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₂.1.out.1, h2⟩⟧
    let q3 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₃.1.out.1, h3⟩⟧
    have hq1 : EqTm .empty q1.out.1 (.map Γ A f.1.out.1 m₁.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel q1 h1 rfl
    have hq2 : EqTm .empty q2.out.1 (.map Γ A f.1.out.1 m₂.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel q2 h2 rfl
    have hq3 : EqTm .empty q3.out.1 (.map Γ A f.1.out.1 m₃.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel q3 h3 rfl
    have htr_ab := tmHom_out_rel
      (⟦⟨.trans m₂.1.out.1 α.1.out.1 β.1.out.1, .wfTmEq_trans α.1.out.2 β.1.out.2⟩⟧ :
        TmHom (.substTy Γ A x.1.out.1) m₁.1 m₃.1)
      (.wfTmEq_trans α.1.out.2 β.1.out.2) rfl
    have hαm_wf : WfTmEq .empty (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        q1.out.1 q2.out.1 (.substTy Γ A y.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy f.1.out.2 α.1.out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy))
        (.eqTm_symm hq1) (.eqTm_symm hq2)
    have hβm_wf : WfTmEq .empty (.mapEq Γ A f.1.out.1 m₂.1.out.1 m₃.1.out.1 β.1.out.1)
        q2.out.1 q3.out.1 (.substTy Γ A y.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy f.1.out.2 β.1.out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy))
        (.eqTm_symm hq2) (.eqTm_symm hq3)
    have hα_out := tmHom_out_rel (⟦⟨.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαm_wf⟩⟧ :
      TmHom (.substTy Γ A y.1.out.1) q1 q2) hαm_wf rfl
    have hβ_out := tmHom_out_rel (⟦⟨.mapEq Γ A f.1.out.1 m₂.1.out.1 m₃.1.out.1 β.1.out.1, hβm_wf⟩⟧ :
      TmHom (.substTy Γ A y.1.out.1) q2 q3) hβm_wf rfl
    have h12 : EqTmEq .empty
        (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₃.1.out.1
          (⟦⟨.trans m₂.1.out.1 α.1.out.1 β.1.out.1, .wfTmEq_trans α.1.out.2 β.1.out.2⟩⟧ :
            TmHom (.substTy Γ A x.1.out.1) m₁.1 m₃.1).out.1)
        (.trans (.map Γ A f.1.out.1 m₂.1.out.1)
          (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
          (.mapEq Γ A f.1.out.1 m₂.1.out.1 m₃.1.out.1 β.1.out.1))
        (.map Γ A f.1.out.1 m₁.1.out.1) (.map Γ A f.1.out.1 m₃.1.out.1)
        (.substTy Γ A y.1.out.1) :=
      .eqTmEq_trans (.eqTmEq_mapEq_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
          (.eqSubEq_refl f.1.out.2) (.eqTm_refl m₁.1.out.2) (.eqTm_refl m₃.1.out.2) htr_ab)
        (.eqTmEq_mapEq_trans_tm hP.wfTy f.1.out.2 α.1.out.2 β.1.out.2)
    have h23 : EqTmEq .empty
        (.trans (.map Γ A f.1.out.1 m₂.1.out.1)
          (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
          (.mapEq Γ A f.1.out.1 m₂.1.out.1 m₃.1.out.1 β.1.out.1))
        (.trans q2.out.1
          (⟦⟨.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαm_wf⟩⟧ :
            TmHom (.substTy Γ A y.1.out.1) q1 q2).out.1
          (⟦⟨.mapEq Γ A f.1.out.1 m₂.1.out.1 m₃.1.out.1 β.1.out.1, hβm_wf⟩⟧ :
            TmHom (.substTy Γ A y.1.out.1) q2 q3).out.1)
        q1.out.1 q3.out.1 (.substTy Γ A y.1.out.1) :=
      .eqTmEq_conv (.eqTmEq_trans_cong (.eqTm_symm hq2)
          (.eqTmEq_conv (.eqTmEq_symm hα_out) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) hq1 hq2)
          (.eqTmEq_conv (.eqTmEq_symm hβ_out) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) hq2 hq3))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy))
        (.eqTm_symm hq1) (.eqTm_symm hq3)
    exact .eqTmEq_trans (.eqTmEq_conv h12 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) (.eqTm_symm hq1) (.eqTm_symm hq3)) h23

/-- Genuine functor `⟨A⟩ : ⟨Γ⟩ ⥤ Grpd.{0, 0}` realized by a presented type family
(`Definition 23`, `main.tex:1103-1109`). -/
noncomputable def PresTyFamFunctor (Γ : RawCtx) (G : CtxPres) (hG : PresentedByCtx Γ G)
    (A : RawTy) (P : TyFamPres) (hP : PresentedByTyFamily Γ G A P) :
    PresCtxGrpd Γ G hG ⥤ Grpd.{0, 0} where
  obj x := PresTyGrpd (.substTy Γ A x.1.out.1) (P.fiber x.1.out.1) (hP.fiber_pres x.2)
  map f := presTyFamMapFunctor hG hP f
  map_id x := by
    refine CategoryTheory.Functor.ext (fun m ↦ ?_) (fun {m₁ m₂} α ↦ ?_)
    · apply Subtype.ext
      refine (Quotient.sound ?_).trans (Quotient.out_eq m.1)
      have hid := subHom_out_rel
        (⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧ : SubHom Γ x.1 x.1)
        (.wfSubEq_refl x.1.out.2) rfl
      exact .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hid
          (.eqTm_refl m.1.out.2))
        (.eqTm_map_refl x.1.out.2 hP.wfTy m.1.out.2)
    · have hobj : ∀ m : PresTyObj (.substTy Γ A x.1.out.1) (P.fiber x.1.out.1),
          (presTyFamMapFunctor hG hP (𝟙 x)).obj m = m := fun m ↦ by
        apply Subtype.ext
        refine (Quotient.sound ?_).trans (Quotient.out_eq m.1)
        have hid := subHom_out_rel
          (⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧ : SubHom Γ x.1 x.1)
          (.wfSubEq_refl x.1.out.2) rfl
        exact .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hid
            (.eqTm_refl m.1.out.2))
          (.eqTm_map_refl x.1.out.2 hP.wfTy m.1.out.2)
      -- Reduce to `EqTmEq` via `HEq` cast on `eqToHom`
      have hcast : ∀ {a₁ a₂ b₁ b₂ : PresTyGrpd (.substTy Γ A x.1.out.1) (P.fiber x.1.out.1)
          (hP.fiber_pres x.2)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂),
          EqTmEq .empty f.1.out.1 g.1.out.1 a₂.1.out.1 b₂.1.out.1 (.substTy Γ A x.1.out.1) →
          f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
        intro a₁ a₂ b₁ b₂ ha hb f g heq
        subst ha; subst hb
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        apply Subtype.ext
        rw [← Quotient.out_eq f.1, ← Quotient.out_eq g.1]
        exact Quotient.sound heq
      refine hcast (hobj m₁) (hobj m₂) _ _ ?_
      let id_out := (⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧ : SubHom Γ x.1 x.1).out
      have hid : EqSubEq .empty id_out.1 (.refl x.1.out.1) x.1.out.1 x.1.out.1 Γ :=
        subHom_out_rel (⟦⟨.refl x.1.out.1, .wfSubEq_refl x.1.out.2⟩⟧ : SubHom Γ x.1 x.1)
          (.wfSubEq_refl x.1.out.2) rfl
      have h1 : WfTm .empty (.map Γ A id_out.1 m₁.1.out.1) (.substTy Γ A x.1.out.1) :=
        .wfTm_map hP.wfTy id_out.2 m₁.1.out.2
      have h2 : WfTm .empty (.map Γ A id_out.1 m₂.1.out.1) (.substTy Γ A x.1.out.1) :=
        .wfTm_map hP.wfTy id_out.2 m₂.1.out.2
      let q1 : TmQuot (.substTy Γ A x.1.out.1) := ⟦⟨.map Γ A id_out.1 m₁.1.out.1, h1⟩⟧
      let q2 : TmQuot (.substTy Γ A x.1.out.1) := ⟦⟨.map Γ A id_out.1 m₂.1.out.1, h2⟩⟧
      have hq1 : EqTm .empty q1.out.1 (.map Γ A id_out.1 m₁.1.out.1) (.substTy Γ A x.1.out.1) :=
        tmQuot_out_rel q1 h1 rfl
      have hq2 : EqTm .empty q2.out.1 (.map Γ A id_out.1 m₂.1.out.1) (.substTy Γ A x.1.out.1) :=
        tmQuot_out_rel q2 h2 rfl
      have hαm_wf : WfTmEq .empty (.mapEq Γ A id_out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
          q1.out.1 q2.out.1 (.substTy Γ A x.1.out.1) :=
        .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy id_out.2 α.1.out.2)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy x.1.out.2 hP.wfTy))
          (.eqTm_symm hq1) (.eqTm_symm hq2)
      have hout := tmHom_out_rel (⟦⟨.mapEq Γ A id_out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαm_wf⟩⟧ :
        TmHom (.substTy Γ A x.1.out.1) q1 q2) hαm_wf rfl
      have hm1 : EqTm .empty (.map Γ A id_out.1 m₁.1.out.1) m₁.1.out.1 (.substTy Γ A x.1.out.1) :=
        .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hid
          (.eqTm_refl m₁.1.out.2)) (.eqTm_map_refl x.1.out.2 hP.wfTy m₁.1.out.2)
      have hm2 : EqTm .empty (.map Γ A id_out.1 m₂.1.out.1) m₂.1.out.1 (.substTy Γ A x.1.out.1) :=
        .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hid
          (.eqTm_refl m₂.1.out.2)) (.eqTm_map_refl x.1.out.2 hP.wfTy m₂.1.out.2)
      have hout' : EqTmEq .empty
          ((presTyFamMapFunctor hG hP (𝟙 x)).map α).1.out.1
          (.mapEq Γ A id_out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
          m₁.1.out.1 m₂.1.out.1 (.substTy Γ A x.1.out.1) :=
        .eqTmEq_conv hout (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl (.wfTy_substTy x.1.out.2 hP.wfTy))
          (.eqTm_trans hq1 hm1) (.eqTm_trans hq2 hm2)
      have hcong := Judge.eqTmEq_conv
        (.eqTmEq_mapEq_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hid
          (.eqTm_refl m₁.1.out.2) (.eqTm_refl m₂.1.out.2) (.eqTmEq_refl α.1.out.2))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy x.1.out.2 hP.wfTy)) hm1 hm2
      exact .eqTmEq_trans hout' (.eqTmEq_trans hcong
        (.eqTmEq_mapEq_refl_sub x.1.out.2 hP.wfTy α.1.out.2))
  map_comp {x y z} f g := by
    have hobj : ∀ m : PresTyObj (.substTy Γ A x.1.out.1) (P.fiber x.1.out.1),
        (presTyFamMapFunctor hG hP (f ≫ g)).obj m =
          (presTyFamMapFunctor hG hP g).obj ((presTyFamMapFunctor hG hP f).obj m) := fun m ↦ by
      apply Subtype.ext
      apply Quotient.sound
      let fg_out := (⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1,
        .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧ : SubHom Γ x.1 z.1).out
      have hfg : EqSubEq .empty fg_out.1 (.trans y.1.out.1 f.1.out.1 g.1.out.1)
          x.1.out.1 z.1.out.1 Γ :=
        subHom_out_rel (⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1,
          .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧ : SubHom Γ x.1 z.1)
          (.wfSubEq_trans f.1.out.2 g.1.out.2) rfl
      have hmf : WfTm .empty (.map Γ A f.1.out.1 m.1.out.1) (.substTy Γ A y.1.out.1) :=
        .wfTm_map hP.wfTy f.1.out.2 m.1.out.2
      let qf : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m.1.out.1, hmf⟩⟧
      have hqf : EqTm .empty qf.out.1 (.map Γ A f.1.out.1 m.1.out.1) (.substTy Γ A y.1.out.1) :=
        tmQuot_out_rel qf hmf rfl
      exact .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hfg
          (.eqTm_refl m.1.out.2))
        (.eqTm_trans (.eqTm_map_trans hP.wfTy f.1.out.2 g.1.out.2 m.1.out.2)
          (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) (.eqSubEq_refl g.1.out.2)
            (.eqTm_symm hqf)))
    refine CategoryTheory.Functor.ext hobj (fun {m₁ m₂} α ↦ ?_)
    have hcast : ∀ {a₁ a₂ b₁ b₂ : PresTyGrpd (.substTy Γ A z.1.out.1) (P.fiber z.1.out.1)
        (hP.fiber_pres z.2)} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂),
        EqTmEq .empty u.1.out.1 v.1.out.1 a₂.1.out.1 b₂.1.out.1 (.substTy Γ A z.1.out.1) →
        u = eqToHom ha ≫ v ≫ eqToHom hb.symm := by
      intro a₁ a₂ b₁ b₂ ha hb u v heq
      subst ha; subst hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Subtype.ext
      rw [← Quotient.out_eq u.1, ← Quotient.out_eq v.1]
      exact Quotient.sound heq
    refine hcast (hobj m₁) (hobj m₂) _ _ ?_
    let fg_out := (⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1,
      .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧ : SubHom Γ x.1 z.1).out
    have hfg : EqSubEq .empty fg_out.1 (.trans y.1.out.1 f.1.out.1 g.1.out.1)
        x.1.out.1 z.1.out.1 Γ :=
      subHom_out_rel (⟦⟨.trans y.1.out.1 f.1.out.1 g.1.out.1,
        .wfSubEq_trans f.1.out.2 g.1.out.2⟩⟧ : SubHom Γ x.1 z.1)
        (.wfSubEq_trans f.1.out.2 g.1.out.2) rfl
    have htyz := Judge.wfTy_substTy z.1.out.2 hP.wfTy
    have hf1 : WfTm .empty (.map Γ A f.1.out.1 m₁.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₁.1.out.2
    have hf2 : WfTm .empty (.map Γ A f.1.out.1 m₂.1.out.1) (.substTy Γ A y.1.out.1) :=
      .wfTm_map hP.wfTy f.1.out.2 m₂.1.out.2
    let qf1 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₁.1.out.1, hf1⟩⟧
    let qf2 : TmQuot (.substTy Γ A y.1.out.1) := ⟦⟨.map Γ A f.1.out.1 m₂.1.out.1, hf2⟩⟧
    have hqf1 : EqTm .empty qf1.out.1 (.map Γ A f.1.out.1 m₁.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel qf1 hf1 rfl
    have hqf2 : EqTm .empty qf2.out.1 (.map Γ A f.1.out.1 m₂.1.out.1) (.substTy Γ A y.1.out.1) :=
      tmQuot_out_rel qf2 hf2 rfl
    have hL1 : WfTm .empty (.map Γ A fg_out.1 m₁.1.out.1) (.substTy Γ A z.1.out.1) :=
      .wfTm_map hP.wfTy fg_out.2 m₁.1.out.2
    have hL2 : WfTm .empty (.map Γ A fg_out.1 m₂.1.out.1) (.substTy Γ A z.1.out.1) :=
      .wfTm_map hP.wfTy fg_out.2 m₂.1.out.2
    let qL1 : TmQuot (.substTy Γ A z.1.out.1) := ⟦⟨.map Γ A fg_out.1 m₁.1.out.1, hL1⟩⟧
    let qL2 : TmQuot (.substTy Γ A z.1.out.1) := ⟦⟨.map Γ A fg_out.1 m₂.1.out.1, hL2⟩⟧
    have hqL1 : EqTm .empty qL1.out.1 (.map Γ A fg_out.1 m₁.1.out.1) (.substTy Γ A z.1.out.1) :=
      tmQuot_out_rel qL1 hL1 rfl
    have hqL2 : EqTm .empty qL2.out.1 (.map Γ A fg_out.1 m₂.1.out.1) (.substTy Γ A z.1.out.1) :=
      tmQuot_out_rel qL2 hL2 rfl
    have hR1 : WfTm .empty (.map Γ A g.1.out.1 qf1.out.1) (.substTy Γ A z.1.out.1) :=
      .wfTm_map hP.wfTy g.1.out.2 qf1.out.2
    have hR2 : WfTm .empty (.map Γ A g.1.out.1 qf2.out.1) (.substTy Γ A z.1.out.1) :=
      .wfTm_map hP.wfTy g.1.out.2 qf2.out.2
    let qR1 : TmQuot (.substTy Γ A z.1.out.1) := ⟦⟨.map Γ A g.1.out.1 qf1.out.1, hR1⟩⟧
    let qR2 : TmQuot (.substTy Γ A z.1.out.1) := ⟦⟨.map Γ A g.1.out.1 qf2.out.1, hR2⟩⟧
    have hqR1 : EqTm .empty qR1.out.1 (.map Γ A g.1.out.1 qf1.out.1) (.substTy Γ A z.1.out.1) :=
      tmQuot_out_rel qR1 hR1 rfl
    have hqR2 : EqTm .empty qR2.out.1 (.map Γ A g.1.out.1 qf2.out.1) (.substTy Γ A z.1.out.1) :=
      tmQuot_out_rel qR2 hR2 rfl
    have he1 : EqTm .empty (.map Γ A fg_out.1 m₁.1.out.1) qR1.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hfg
          (.eqTm_refl m₁.1.out.2))
        (.eqTm_trans (.eqTm_map_trans hP.wfTy f.1.out.2 g.1.out.2 m₁.1.out.2)
          (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
            (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf1)) (.eqTm_symm hqR1)))
    have he2 : EqTm .empty (.map Γ A fg_out.1 m₂.1.out.1) qR2.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hfg
          (.eqTm_refl m₂.1.out.2))
        (.eqTm_trans (.eqTm_map_trans hP.wfTy f.1.out.2 g.1.out.2 m₂.1.out.2)
          (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
            (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf2)) (.eqTm_symm hqR2)))
    have hLwf : WfTmEq .empty (.mapEq Γ A fg_out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        qL1.out.1 qL2.out.1 (.substTy Γ A z.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy fg_out.2 α.1.out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz) (.eqTm_symm hqL1) (.eqTm_symm hqL2)
    have hLout := tmHom_out_rel (⟦⟨.mapEq Γ A fg_out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hLwf⟩⟧ :
      TmHom (.substTy Γ A z.1.out.1) qL1 qL2) hLwf rfl
    have hαf_wf : WfTmEq .empty (.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        qf1.out.1 qf2.out.1 (.substTy Γ A y.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy f.1.out.2 α.1.out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy))
        (.eqTm_symm hqf1) (.eqTm_symm hqf2)
    let αf_out := (⟦⟨.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαf_wf⟩⟧ :
      TmHom (.substTy Γ A y.1.out.1) qf1 qf2).out
    have hαf_eq := tmHom_out_rel (⟦⟨.mapEq Γ A f.1.out.1 m₁.1.out.1 m₂.1.out.1 α.1.out.1, hαf_wf⟩⟧ :
      TmHom (.substTy Γ A y.1.out.1) qf1 qf2) hαf_wf rfl
    have hRwf : WfTmEq .empty (.mapEq Γ A g.1.out.1 qf1.out.1 qf2.out.1 αf_out.1)
        qR1.out.1 qR2.out.1 (.substTy Γ A z.1.out.1) :=
      .wfTmEq_conv (.wfTmEq_mapEq hP.wfTy g.1.out.2 αf_out.2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz) (.eqTm_symm hqR1) (.eqTm_symm hqR2)
    have hRout := tmHom_out_rel (⟦⟨.mapEq Γ A g.1.out.1 qf1.out.1 qf2.out.1 αf_out.1, hRwf⟩⟧ :
      TmHom (.substTy Γ A z.1.out.1) qR1 qR2) hRwf rfl
    have hstep1 : EqTmEq .empty
        ((presTyFamMapFunctor hG hP (f ≫ g)).map α).1.out.1
        (.mapEq Γ A (.trans y.1.out.1 f.1.out.1 g.1.out.1) m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        qR1.out.1 qR2.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTmEq_trans
        (.eqTmEq_conv hLout (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz)
          (.eqTm_trans hqL1 he1) (.eqTm_trans hqL2 he2))
        (.eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy) hfg
            (.eqTm_refl m₁.1.out.2) (.eqTm_refl m₂.1.out.2) (.eqTmEq_refl α.1.out.2))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz) he1 he2)
    have he1' : EqTm .empty (.map Γ A (.trans y.1.out.1 f.1.out.1 g.1.out.1) m₁.1.out.1)
        qR1.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTm_trans (.eqTm_map_trans hP.wfTy f.1.out.2 g.1.out.2 m₁.1.out.2)
        (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
          (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf1)) (.eqTm_symm hqR1))
    have he2' : EqTm .empty (.map Γ A (.trans y.1.out.1 f.1.out.1 g.1.out.1) m₂.1.out.1)
        qR2.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTm_trans (.eqTm_map_trans hP.wfTy f.1.out.2 g.1.out.2 m₂.1.out.2)
        (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
          (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf2)) (.eqTm_symm hqR2))
    have hstep2 : EqTmEq .empty
        (.mapEq Γ A (.trans y.1.out.1 f.1.out.1 g.1.out.1) m₁.1.out.1 m₂.1.out.1 α.1.out.1)
        (.mapEq Γ A g.1.out.1 qf1.out.1 qf2.out.1 αf_out.1)
        qR1.out.1 qR2.out.1 (.substTy Γ A z.1.out.1) :=
      .eqTmEq_trans
        (.eqTmEq_conv (.eqTmEq_mapEq_trans_sub hP.wfTy f.1.out.2 g.1.out.2 α.1.out.2)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz) he1' he2')
        (.eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
            (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf1) (.eqTm_symm hqf2)
            (.eqTmEq_conv (.eqTmEq_symm hαf_eq) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl (.wfTy_substTy y.1.out.2 hP.wfTy)) hqf1 hqf2))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl htyz)
          (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
            (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf1)) (.eqTm_symm hqR1))
          (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl hP.wfTy)
            (.eqSubEq_refl g.1.out.2) (.eqTm_symm hqf2)) (.eqTm_symm hqR2)))
    exact .eqTmEq_trans hstep1 (.eqTmEq_trans hstep2 (.eqTmEq_symm hRout))

/-- **Definition 24 (`main.tex:1111-1118`)**: Reducible substitutions `θ ∈ RedSub(⟨Γ⟩, ⟨Δ⟩)`. -/
structure RedSub (Γ Δ : RawCtx) (G D : CtxPres) (θ : RawSub) : Prop where
  /-- Well-typing `Γ ⊢ θ : Δ`. -/
  wf : WfSub Γ θ Δ
  /-- Action on objects: `σ ∈ Ob(G) → σ ≫ θ ∈ Ob(D)`. -/
  obj : ∀ {σ}, G.obj σ → D.obj (.comp Γ σ θ)
  /-- Action on morphisms: `(δ : σ₁ →_G σ₂) → (δ ◫ refl θ : σ₁ ≫ θ →_D σ₂ ≫ θ)`. -/
  hom : ∀ {σ₁ σ₂ δ}, G.hom σ₁ σ₂ δ →
    D.hom (.comp Γ σ₁ θ) (.comp Γ σ₂ θ) (.compEq Γ δ (.refl θ))

/-- **Definition 25 (`main.tex:1120-1125`)**: Reducible substitution equivalences
`δ ∈ RedEquiv_{⟨Γ⟩}^{⟨Δ⟩}(θ₁, θ₂)`. -/
structure RedSubEquiv (Γ Δ : RawCtx) (G D : CtxPres) (δ : RawSubEq) (θ₁ θ₂ : RawSub) : Prop where
  /-- Well-typing `Γ ⊢ δ : θ₁ ≃_Δ θ₂`. -/
  wf : WfSubEq Γ δ θ₁ θ₂ Δ
  /-- Action on morphisms: `(δ' : σ₁ →_G σ₂) → (δ' ◫ δ : σ₁ ≫ θ₁ →_D σ₂ ≫ θ₂)`. -/
  hom : ∀ {σ₁ σ₂ δ'}, G.hom σ₁ σ₂ δ' →
    D.hom (.comp Γ σ₁ θ₁) (.comp Γ σ₂ θ₂) (.compEq Γ δ' δ)

/-- **Definition 26 (`main.tex:1127-1135`)**: Reducible terms `M ∈ RedTm^{⟨Γ⟩}(⟨A⟩)`. -/
structure RedTm (Γ : RawCtx) (A : RawTy) (G : CtxPres) (P : TyFamPres) (M : RawTm) : Prop where
  /-- Well-typing `Γ ⊢ M : A`. -/
  wf : WfTm Γ M A
  /-- Action on objects: `σ ∈ Ob(G) → M[σ] ∈ Ob(P(σ))`. -/
  obj : ∀ {σ}, G.obj σ → (P.fiber σ).obj (.substTm Γ A M σ)
  /-- Action on morphisms: `(δ : σ₁ →_G σ₂) → resp M δ : map_A δ M[σ₁] →_{P(σ₂)} M[σ₂]`. -/
  resp : ∀ {σ₁ σ₂ δ}, G.hom σ₁ σ₂ δ →
    (P.fiber σ₂).hom (.map Γ A δ (.substTm Γ A M σ₁)) (.substTm Γ A M σ₂) (.resp Γ A M δ)

/-- **Theorem 27, Clause 8 (`main.tex:1148`)**: Reducible term equivalences
`α ∈ RedEquiv_{⟨A⟩}^{⟨Γ⟩}(M₁, M₂)`. -/
structure RedTmEquiv (Γ : RawCtx) (A : RawTy) (G : CtxPres) (P : TyFamPres)
    (α : RawTmEq) (M₁ M₂ : RawTm) : Prop where
  /-- Well-typing `Γ ⊢ α : M₁ ≃_A M₂`. -/
  wf : WfTmEq Γ α M₁ M₂ A
  /-- Pointwise reducibility: `σ ∈ Ob(G) → α[σ] : M₁[σ] →_{P(σ)} M₂[σ]`. -/
  hom : ∀ {σ}, G.obj σ →
    (P.fiber σ).hom (.substTm Γ A M₁ σ) (.substTm Γ A M₂ σ) (.substTmEq Γ A M₁ M₂ α σ)

/-! ### Invariance of Presentation and Reducibility Under Definitional Equality -/

/-- `PresentedByCtx` is invariant under context definitional equality `Γ₁ ≡ Γ₂`. -/
theorem presentedByCtx_of_eqCtx {Γ₁ Γ₂ : RawCtx} {G : CtxPres}
    (hG : PresentedByCtx Γ₁ G) (hΓ₂ : WfCtx Γ₂) (hEq : EqCtx Γ₁ Γ₂) :
    PresentedByCtx Γ₂ G where
  wfCtx := hΓ₂
  obj_wf h := .wfSub_conv (hG.obj_wf h) (.eqCtx_refl .wfCtx_empty) hEq
  obj_resp hwf heq h :=
    hG.obj_resp (.wfSub_conv hwf (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq))
      (.eqSub_conv heq (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq)) h
  hom_wf h :=
    let ⟨h1, h2, hδ⟩ := hG.hom_wf h
    ⟨h1, h2, .wfSubEq_conv hδ (.eqCtx_refl .wfCtx_empty) hEq
      (.eqSub_refl (hG.obj_wf h1)) (.eqSub_refl (hG.obj_wf h2))⟩
  hom_resp h1 h2 hδ e1 e2 eδ h :=
    hG.hom_resp
      (.wfSub_conv h1 (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq))
      (.wfSub_conv h2 (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq))
      (.wfSubEq_conv hδ (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq)
        (.eqSub_refl h1) (.eqSub_refl h2))
      (.eqSub_conv e1 (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq))
      (.eqSub_conv e2 (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq))
      (.eqSubEq_conv eδ (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hEq)
        (.eqSub_refl (.wfSub_conv (hG.obj_wf (hG.hom_wf h).1) (.eqCtx_refl .wfCtx_empty) hEq))
        (.eqSub_refl (.wfSub_conv (hG.obj_wf (hG.hom_wf h).2.1) (.eqCtx_refl .wfCtx_empty) hEq)))
      h
  hom_refl h := hG.hom_refl h
  hom_symm h := hG.hom_symm h
  hom_trans h1 h2 := hG.hom_trans h1 h2

/-- `PresentedByTy` is invariant under closed type definitional equality `A₁ ≡ A₂`. -/
theorem presentedByTy_of_eqTy {A₁ A₂ : RawTy} {G : TyPres}
    (hG : PresentedByTy A₁ G) (hA₂ : WfTy .empty A₂) (hEq : EqTy .empty A₁ A₂) :
    PresentedByTy A₂ G where
  wfTy := hA₂
  obj_wf h := .wfTm_conv (hG.obj_wf h) (.eqCtx_refl .wfCtx_empty) hEq
  obj_resp hwf heq h :=
    hG.obj_resp (.wfTm_conv hwf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq))
      (.eqTm_conv heq (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq)) h
  hom_wf h :=
    let ⟨h1, h2, hα⟩ := hG.hom_wf h
    ⟨h1, h2, .wfTmEq_conv hα (.eqCtx_refl .wfCtx_empty) hEq
      (.eqTm_refl (hG.obj_wf h1)) (.eqTm_refl (hG.obj_wf h2))⟩
  hom_resp h1 h2 hα e1 e2 eα h :=
    hG.hom_resp
      (.wfTm_conv h1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq))
      (.wfTm_conv h2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq))
      (.wfTmEq_conv hα (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq)
        (.eqTm_refl h1) (.eqTm_refl h2))
      (.eqTm_conv e1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq))
      (.eqTm_conv e2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq))
      (.eqTmEq_conv eα (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hEq)
        (.eqTm_refl (.wfTm_conv (hG.obj_wf (hG.hom_wf h).1) (.eqCtx_refl .wfCtx_empty) hEq))
        (.eqTm_refl (.wfTm_conv (hG.obj_wf (hG.hom_wf h).2.1) (.eqCtx_refl .wfCtx_empty) hEq)))
      h
  hom_refl h := hG.hom_refl h
  hom_symm h := hG.hom_symm h
  hom_trans h1 h2 := hG.hom_trans h1 h2

/-- `PresentedByTyFamily` is invariant under `Γ₁ ≡ Γ₂` and `A₁ ≡ A₂`. -/
theorem presentedByTyFamily_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ₁ G) (hP : PresentedByTyFamily Γ₁ G A₁ P)
    (hΓ₂ : WfCtx Γ₂) (hA₂ : WfTy Γ₂ A₂) (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂) :
    PresentedByTyFamily Γ₂ G A₂ P := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  refine ⟨hA₂, hP.restricted, fun {θ} hθ ↦ ?_, fun {θ₁ θ₂} h1 h2 heq ↦ ?_,
    fun {θ₁ θ₂ δ M} hδ hM ↦ ?_, fun {θ₁ θ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · exact presentedByTy_of_eqTy (hP.fiber_pres hθ) (.wfTy_substTy (hG2.obj_wf hθ) hA₂)
      (.eqTy_substTy_cong hΓ (.eqSub_refl (hG.obj_wf hθ)) hA)
  · exact hP.fiber_resp h1 h2 (.eqSub_conv heq (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΓ))
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hm1 := hP.map_obj hδ hM
    have hMwf := (hP.fiber_pres h1).obj_wf hM
    have hMwf2 : WfTm .empty M (.substTy Γ₂ A₂ θ₁) :=
      .wfTm_conv hMwf (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_cong hΓ (.eqSub_refl (hG.obj_wf h1)) hA)
    have hm_eq : EqTm .empty (.map Γ₁ A₁ δ M) (.map Γ₂ A₂ δ M) (.substTy Γ₁ A₁ θ₂) :=
      .eqTm_map_cong hΓ hA (.eqSubEq_refl hδwf) (.eqTm_refl hMwf)
    exact (hP.fiber_pres h2).obj_resp
      (.wfTm_conv (.wfTm_map hA₂ (hG2.hom_wf hδ).2.2 hMwf2) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_substTy_cong hΓ (.eqSub_refl (hG.obj_wf h2)) hA)))
      hm_eq hm1
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    obtain ⟨hm1, hm2, hαwf⟩ := (hP.fiber_pres h1).hom_wf hα
    have hM1wf := (hP.fiber_pres h1).obj_wf hm1
    have hM2wf := (hP.fiber_pres h1).obj_wf hm2
    have hty1 : EqTy .empty (.substTy Γ₁ A₁ θ₁) (.substTy Γ₂ A₂ θ₁) :=
      .eqTy_substTy_cong hΓ (.eqSub_refl (hG.obj_wf h1)) hA
    have hty2 : EqTy .empty (.substTy Γ₁ A₁ θ₂) (.substTy Γ₂ A₂ θ₂) :=
      .eqTy_substTy_cong hΓ (.eqSub_refl (hG.obj_wf h2)) hA
    have hαwf2 : WfTmEq .empty α M₁ M₂ (.substTy Γ₂ A₂ θ₁) :=
      .wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty) hty1 (.eqTm_refl hM1wf) (.eqTm_refl hM2wf)
    have hm1_eq : EqTm .empty (.map Γ₁ A₁ δ M₁) (.map Γ₂ A₂ δ M₁) (.substTy Γ₁ A₁ θ₂) :=
      .eqTm_map_cong hΓ hA (.eqSubEq_refl hδwf) (.eqTm_refl hM1wf)
    have hm2_eq : EqTm .empty (.map Γ₁ A₁ δ M₂) (.map Γ₂ A₂ δ M₂) (.substTy Γ₁ A₁ θ₂) :=
      .eqTm_map_cong hΓ hA (.eqSubEq_refl hδwf) (.eqTm_refl hM2wf)
    have hme_eq : EqTmEq .empty (.mapEq Γ₁ A₁ δ M₁ M₂ α) (.mapEq Γ₂ A₂ δ M₁ M₂ α)
        (.map Γ₁ A₁ δ M₁) (.map Γ₁ A₁ δ M₂) (.substTy Γ₁ A₁ θ₂) :=
      .eqTmEq_mapEq_cong hΓ hA (.eqSubEq_refl hδwf) (.eqTm_refl hM1wf) (.eqTm_refl hM2wf)
        (.eqTmEq_refl hαwf)
    have hM1_2 : WfTm .empty (.map Γ₂ A₂ δ M₁) (.substTy Γ₁ A₁ θ₂) :=
      .wfTm_conv (.wfTm_map hA₂ (hG2.hom_wf hδ).2.2
        (.wfTm_conv hM1wf (.eqCtx_refl .wfCtx_empty) hty1)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm hty2)
    have hM2_2 : WfTm .empty (.map Γ₂ A₂ δ M₂) (.substTy Γ₁ A₁ θ₂) :=
      .wfTm_conv (.wfTm_map hA₂ (hG2.hom_wf hδ).2.2
        (.wfTm_conv hM2wf (.eqCtx_refl .wfCtx_empty) hty1)) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm hty2)
    have hme_2 : WfTmEq .empty (.mapEq Γ₂ A₂ δ M₁ M₂ α) (.map Γ₂ A₂ δ M₁) (.map Γ₂ A₂ δ M₂)
        (.substTy Γ₁ A₁ θ₂) :=
      .wfTmEq_conv (.wfTmEq_mapEq hA₂ (hG2.hom_wf hδ).2.2 hαwf2)
        (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
        (.eqTm_refl (.wfTm_map hA₂ (hG2.hom_wf hδ).2.2
          (.wfTm_conv hM1wf (.eqCtx_refl .wfCtx_empty) hty1)))
        (.eqTm_refl (.wfTm_map hA₂ (hG2.hom_wf hδ).2.2
          (.wfTm_conv hM2wf (.eqCtx_refl .wfCtx_empty) hty1)))
    exact (hP.fiber_pres h2).hom_resp hM1_2 hM2_2 hme_2 hm1_eq hm2_eq hme_eq (hP.map_hom hδ hα)

/-- Helper: `P.fiber θ` is always restricted by `G.obj θ`. -/
theorem presentedByTyFamily_obj_ctx {Γ G A P} (hP : PresentedByTyFamily Γ G A P)
    {θ M} (h : (P.fiber θ).obj M) : G.obj θ := by
  have h' := h; rw [hP.restricted] at h'; exact h'.1

/-- Helper: `P.fiber θ` hom implies `G.obj θ`. -/
theorem presentedByTyFamily_hom_ctx {Γ G A P} (hP : PresentedByTyFamily Γ G A P)
    {θ M₁ M₂ α} (h : (P.fiber θ).hom M₁ M₂ α) : G.obj θ := by
  have h' := h; rw [hP.restricted] at h'; exact h'.1

end

end Papers.arxiv_2308_09621
