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

public import Papers.arxiv_2308_09621.TwoDimDenotation

/-!
# Soundness Proposition and Step Lemmas for 2DTT in `𝒢`

Defines `SoundProp : Judgement → Prop` (all 12 judgement forms interpreted via the syntax-directed
denotation relations `DenCtx`..`DenTmEq` in the pure groupoid model `𝒢`), establishes type-casting
combinators (`denTm_cast`, `denTmEq_cast`, `sound_eqSubEq_of_heq`, `sound_eqTm_of_heq`,
`sound_eqTmEq_of_heq`), and proves the compound step lemmas for substitution, `map`, `resp`, `coeU`,
`Π`, `Σ`, `Id`, and `U` rules used by `groupoid_sound` in `TwoDimSemantics.lean`.
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

/-- Semantic soundness predicate for all 12 judgement forms of 2DTT in the pure groupoid model `𝒢`.
Well-formed judgements have denotations; definitional equalities have identical denotations. -/
@[expose]
def SoundProp : Judgement → Prop
  | .wfCtx Γ => ∃ G, DenCtx Γ G
  | .eqCtx Γ₁ Γ₂ => ∃ G, DenCtx Γ₁ G ∧ DenCtx Γ₂ G
  | .wfSub Γ θ Δ => ∃ G D f, DenCtx Γ G ∧ DenCtx Δ D ∧ DenSub G D θ f
  | .eqSub Γ θ₁ θ₂ Δ =>
      ∃ G D f, DenCtx Γ G ∧ DenCtx Δ D ∧ DenSub G D θ₁ f ∧ DenSub G D θ₂ f
  | .wfSubEq Γ δ θ₁ θ₂ Δ =>
      ∃ (G D : Grpd.{1, 1}) (f₁ f₂ : G ⥤ D) (η : f₁ ⟶ f₂), DenCtx Γ G ∧ DenCtx Δ D ∧
        DenSub G D θ₁ f₁ ∧ DenSub G D θ₂ f₂ ∧ DenSubEq G D δ η
  | .eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ =>
      ∃ (G D : Grpd.{1, 1}) (f₁ f₂ : G ⥤ D) (η : f₁ ⟶ f₂), DenCtx Γ G ∧ DenCtx Δ D ∧
        DenSub G D θ₁ f₁ ∧ DenSub G D θ₂ f₂ ∧ DenSubEq G D δ₁ η ∧ DenSubEq G D δ₂ η
  | .wfTy Γ A => ∃ G P, DenCtx Γ G ∧ DenTy G A P
  | .eqTy Γ A₁ A₂ => ∃ G P, DenCtx Γ G ∧ DenTy G A₁ P ∧ DenTy G A₂ P
  | .wfTm Γ M A => ∃ G P s, DenCtx Γ G ∧ DenTy G A P ∧ DenTm G P M s
  | .eqTm Γ M₁ M₂ A =>
      ∃ G P s, DenCtx Γ G ∧ DenTy G A P ∧ DenTm G P M₁ s ∧ DenTm G P M₂ s
  | .wfTmEq Γ α M₁ M₂ A =>
      ∃ (G : Grpd.{1, 1}) (P : G ⥤ Grpd.{1, 1}) (s₁ s₂ : DepSection G P) (β : DepHomotopy s₁ s₂),
        DenCtx Γ G ∧ DenTy G A P ∧ DenTm G P M₁ s₁ ∧ DenTm G P M₂ s₂ ∧ DenTmEq G P α β
  | .eqTmEq Γ α₁ α₂ M₁ M₂ A =>
      ∃ (G : Grpd.{1, 1}) (P : G ⥤ Grpd.{1, 1}) (s₁ s₂ : DepSection G P) (β : DepHomotopy s₁ s₂),
        DenCtx Γ G ∧ DenTy G A P ∧ DenTm G P M₁ s₁ ∧ DenTm G P M₂ s₂ ∧
          DenTmEq G P α₁ β ∧ DenTmEq G P α₂ β

/-! ### Casting and Soundness-Assembly Combinators -/

/-- Cast a `DenTm` derivation along an equality of type functors `P₁ = P₂`. -/
theorem denTm_cast {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} {M : RawTm}
    {s : DepSection G P₁} (hP : P₁ = P₂) (h : DenTm G P₁ M s) :
    ∃ s' : DepSection G P₂, HEq s' s ∧ DenTm G P₂ M s' := by
  subst hP; exact ⟨s, HEq.rfl, h⟩

/-- Cast a `DenTmEq` derivation along an equality of type functors `P₁ = P₂` and endpoints. -/
theorem denTmEq_cast {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} {α : RawTmEq}
    {s₁ s₂ : DepSection G P₁} {t₁ t₂ : DepSection G P₂} {β : DepHomotopy s₁ s₂}
    (hP : P₁ = P₂) (h1 : HEq t₁ s₁) (h2 : HEq t₂ s₂) (h : DenTmEq G P₁ α β) :
    ∃ β' : DepHomotopy t₁ t₂, HEq β' β ∧ DenTmEq G P₂ α β' := by
  subst hP; cases h1; cases h2; exact ⟨β, HEq.rfl, h⟩

/-- Transport `DenSubEq` across equalities of endpoints and heterogeneous equality of morphisms. -/
theorem denSubEq_of_heq {G D : Grpd.{1, 1}} {δ : RawSubEq}
    {f₁ f₂ g₁ g₂ : G ⥤ D} {η₁ : f₁ ⟶ f₂} {η₂ : g₁ ⟶ g₂}
    (h1 : f₁ = g₁) (h2 : f₂ = g₂) (hη : HEq η₁ η₂) (h : DenSubEq G D δ η₁) :
    DenSubEq G D δ η₂ := by
  subst h1; subst h2; cases hη; exact h

/-- Assemble `SoundProp (.eqSubEq ...)` from heterogeneous equality of natural transformations. -/
theorem sound_eqSubEq_of_heq {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {δ₁ δ₂ : RawSubEq}
    {θ₁ θ₂ : RawSub} {f₁ f₂ g₁ g₂ u₁ u₂ : G ⥤ D}
    {η₁ : f₁ ⟶ f₂} {η₂ : g₁ ⟶ g₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D)
    (hθ₁ : DenSub G D θ₁ u₁) (hθ₂ : DenSub G D θ₂ u₂)
    (hδ₁ : DenSubEq G D δ₁ η₁) (hδ₂ : DenSubEq G D δ₂ η₂)
    (hf1 : f₁ = u₁) (hf2 : f₂ = u₂) (hg1 : g₁ = u₁) (hg2 : g₂ = u₂)
    (hη : HEq η₁ η₂) : SoundProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) := by
  subst hf1; subst hf2; subst hg1; subst hg2; cases hη
  exact ⟨G, D, _, _, _, hG, hD, hθ₁, hθ₂, hδ₁, hδ₂⟩

/-- Assemble `SoundProp (.eqTm ...)` from heterogeneous equality of sections. -/
theorem sound_eqTm_of_heq {G : Grpd.{1, 1}} {Γ : RawCtx} {M₁ M₂ : RawTm} {A : RawTy}
    {P P₁ P₂ : G ⥤ Grpd.{1, 1}} {s₁ : DepSection G P₁} {s₂ : DepSection G P₂}
    (hG : DenCtx Γ G) (hA : DenTy G A P)
    (h1 : DenTm G P₁ M₁ s₁) (h2 : DenTm G P₂ M₂ s₂)
    (hP1 : P₁ = P) (hP2 : P₂ = P) (hs : HEq s₁ s₂) :
    SoundProp (.eqTm Γ M₁ M₂ A) := by
  subst hP1; subst hP2; cases hs
  exact ⟨G, _, _, hG, hA, h1, h2⟩

/-- Assemble `SoundProp (.eqTmEq ...)` from heterogeneous equality of homotopies and endpoints. -/
theorem sound_eqTmEq_of_heq {G : Grpd.{1, 1}} {Γ : RawCtx}
    {α₁ α₂ : RawTmEq} {M₁ M₂ : RawTm} {A : RawTy}
    {P Q₁ Q₂ P₁ P₂ : G ⥤ Grpd.{1, 1}}
    {t₁ : DepSection G Q₁} {t₂ : DepSection G Q₂}
    {u₁ v₁ : DepSection G P₁} {u₂ v₂ : DepSection G P₂}
    {β₁ : DepHomotopy u₁ v₁} {β₂ : DepHomotopy u₂ v₂}
    (hG : DenCtx Γ G) (hA : DenTy G A P)
    (hM₁ : DenTm G Q₁ M₁ t₁) (hM₂ : DenTm G Q₂ M₂ t₂)
    (hα₁ : DenTmEq G P₁ α₁ β₁) (hα₂ : DenTmEq G P₂ α₂ β₂)
    (hQ1 : Q₁ = P) (hQ2 : Q₂ = P) (hP1 : P₁ = P) (hP2 : P₂ = P)
    (hu1 : HEq u₁ t₁) (hv1 : HEq v₁ t₂)
    (hu2 : HEq u₂ t₁) (hv2 : HEq v₂ t₂)
    (hβ : HEq β₁ β₂) : SoundProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A) := by
  subst hQ1; subst hQ2; subst hP1; subst hP2
  cases hu1; cases hv1; cases hu2; cases hv2; cases hβ
  exact ⟨G, _, _, _, _, hG, hA, hM₁, hM₂, hα₁, hα₂⟩

private lemma gSubSingle_lift_ty {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Γ (θ ⋙ A)) :
    gSubSingle a ⋙ (gLiftSub A θ ⋙ B) = gExtSub θ a ⋙ B :=
  congrArg (· ⋙ B) (gSubSingle_comp_gLiftSub θ a)

private lemma gSubst_subSingle_ty {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gExtSub θ (gSubstTm a θ) ⋙ B :=
  congrArg (· ⋙ B) (gExtSub_comp θ (𝟭 Δ) a)

private lemma gSubst_subSingle_lift_ty {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gSubSingle (gSubstTm a θ) ⋙ (gLiftSub A θ ⋙ B) :=
  (gSubst_subSingle_ty A B θ a).trans (gSubSingle_lift_ty A B θ (gSubstTm a θ)).symm

private lemma gMap_pi_app_heq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {B : gExt Δ A ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (f : DepSection Γ (θ₁ ⋙ gPi A B)) (a : DepSection Γ (θ₂ ⋙ A))
    (f₁ : DepSection Γ (gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))) (hf₁ : HEq f₁ f)
    (f₂ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hf₂ : HEq f₂ (gMap (gPi A B) δ f))
    (r : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) a)) a) (hr : HEq r (gRefl a))
    (s₁ : DepSection Γ (gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B))
    (hs₁ : HEq s₁ (gApp f₁ (gMap A (gSubEqSymm δ) a))) :
    HEq (gApp f₂ a) (gMap B (gExtSubEq δ r) s₁) := by
  have hbase := gMap_pi_app δ f a f₁ hf₁ f₂ hf₂ r hr
  have hty : gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B =
      gSubSingle (gMap A (gSubEqSymm δ) a) ⋙ (gLiftSub A θ₁ ⋙ B) :=
    (gSubSingle_lift_ty A B θ₁ _).symm
  have hs_eq : s₁ = hty ▸ gSubstTm (gApp f₁ (gMap A (gSubEqSymm δ) a)) (𝟭 Γ) := by
    apply eq_of_heq
    exact hs₁.trans (by
      have haux : ∀ {P₁ P₂ : Γ ⥤ Grpd.{1, 1}} (h : P₁ = P₂) (u : DepSection Γ P₂),
          HEq u (h ▸ u : DepSection Γ P₁) := by intro _ _ h _; subst h; rfl
      exact haux hty _)
  exact hbase.trans (by subst hs_eq; rfl)

/-! ### Step Lemmas for Compound `eqSubEq` Rules -/

/-- Soundness step for `eqSubEq_extEq_trans`. -/
theorem sound_eqSubEq_extEq_trans {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A : RawTy}
    {θ₁ θ₂ θ₃ : RawSub} {M₁ M₂ M₃ : RawTm} {δ₁ δ₂ : RawSubEq} {α₁ α₂ : RawTmEq}
    {P : D ⥤ Grpd.{1, 1}} {f₁ f₂ f₃ : G ⥤ D} {η₁ : f₁ ⟶ f₂} {η₂ : f₂ ⟶ f₃}
    {s₁ : DepSection G (f₁ ⋙ P)} {s₂ : DepSection G (f₂ ⋙ P)} {s₃ : DepSection G (f₃ ⋙ P)}
    {β₁ : DepHomotopy (gMap P η₁ s₁) s₂} {β₂ : DepHomotopy (gMap P η₂ s₂) s₃}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hθ₃ : DenSub G D θ₃ f₃)
    (hδ₁ : DenSubEq G D δ₁ η₁) (hδ₂ : DenSubEq G D δ₂ η₂)
    (hM₁ : DenTm G (f₁ ⋙ P) M₁ s₁) (hM₂ : DenTm G (f₂ ⋙ P) M₂ s₂) (hM₃ : DenTm G (f₃ ⋙ P) M₃ s₃)
    (hα₁ : DenTmEq G (f₂ ⋙ P) α₁ β₁) (hα₂ : DenTmEq G (f₃ ⋙ P) α₂ β₂) :
    SoundProp (.eqSubEq Γ
      (.trans (.ext Δ A θ₂ M₂) (.extEq Δ A M₁ M₂ δ₁ α₁) (.extEq Δ A M₂ M₃ δ₂ α₂))
      (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂)
        (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂))
      (.ext Δ A θ₁ M₁) (.ext Δ A θ₃ M₃) (.ext Δ A)) := by
  have h1 : DenSubEq G (gExt D P) (.trans (.ext Δ A θ₂ M₂)
      (.extEq Δ A M₁ M₂ δ₁ α₁) (.extEq Δ A M₂ M₃ δ₂ α₂))
      (gExtSubEq η₁ β₁ ≫ gExtSubEq η₂ β₂) :=
    .trans (.ext hD hP hθ₂ hM₂) (.extEq hD hP hδ₁ hM₁ hM₂ hα₁) (.extEq hD hP hδ₂ hM₂ hM₃ hα₂)
  have htr : DenTmEq G (f₃ ⋙ P)
      (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂)
      (gTrans (gMapEq P η₂ β₁) β₂) :=
    .trans (.map hD hP hδ₂ hM₂) (.mapEq hD hP hδ₂ (.map hD hP hδ₁ hM₁) hM₂ hα₁) hα₂
  obtain ⟨γ, hγ, hdγ⟩ := denTmEq_cast rfl (heq_of_eq (gMap_trans P η₁ η₂ s₁)) HEq.rfl htr
  have h2 : DenSubEq G (gExt D P)
      (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂)
        (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂))
      (gExtSubEq (η₁ ≫ η₂) γ) :=
    .extEq hD hP (.trans hθ₂ hδ₁ hδ₂) hM₁ hM₃ hdγ
  exact sound_eqSubEq_of_heq hG (.ext hD hP) (.ext hD hP hθ₁ hM₁) (.ext hD hP hθ₃ hM₃)
    h1 h2 rfl rfl rfl rfl (heq_of_eq (gExtSubEq_trans η₁ η₂ β₁ β₂ γ hγ))

/-- Soundness step for `eqSubEq_extEq_comp_left`. -/
theorem sound_eqSubEq_extEq_comp_left {G' G D : Grpd.{1, 1}} {Γ' Γ Δ : RawCtx} {A : RawTy}
    {σ θ₁ θ₂ : RawSub} {M₁ M₂ : RawTm} {δ : RawSubEq} {α : RawTmEq}
    {P : D ⥤ Grpd.{1, 1}} {fs : G' ⥤ G} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {s₁ : DepSection G (f₁ ⋙ P)} {s₂ : DepSection G (f₂ ⋙ P)}
    {β : DepHomotopy (gMap P η s₁) s₂}
    (hG' : DenCtx Γ' G') (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P)
    (hσ : DenSub G' G σ fs) (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂)
    (hδ : DenSubEq G D δ η) (hM₁ : DenTm G (f₁ ⋙ P) M₁ s₁) (hM₂ : DenTm G (f₂ ⋙ P) M₂ s₂)
    (hα : DenTmEq G (f₂ ⋙ P) α β) :
    SoundProp (.eqSubEq Γ' (.compEq Γ (.refl σ) (.extEq Δ A M₁ M₂ δ α))
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ)
        (.compEq Γ (.refl σ) δ) (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ))
      (.comp Γ σ (.ext Δ A θ₁ M₁)) (.comp Γ σ (.ext Δ A θ₂ M₂)) (.ext Δ A)) := by
  have hL : DenSubEq G' (gExt D P) (.compEq Γ (.refl σ) (.extEq Δ A M₁ M₂ δ α))
      (𝟙 fs ◫ gExtSubEq η β) :=
    .compEq hG (.refl hσ) (.extEq hD hP hδ hM₁ hM₂ hα)
  have hsubα : DenTmEq G' (fs ⋙ f₂ ⋙ P)
      (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ) (gSubstTmEq β fs) :=
    .substTmEq hG (.substTy hD hP hθ₂) hσ (.map hD hP hδ hM₁) hM₂ hα
  obtain ⟨β', hβ', hdβ'⟩ := denTmEq_cast rfl (heq_of_eq (gMap_subst fs P η s₁).symm) HEq.rfl hsubα
  have hR : DenSubEq G' (gExt D P)
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ)
        (.compEq Γ (.refl σ) δ) (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ))
      (gExtSubEq (𝟙 fs ◫ η) β') :=
    .extEq hD hP (.compEq hG (.refl hσ) hδ)
      (.substTm hG (.substTy hD hP hθ₁) hσ hM₁) (.substTm hG (.substTy hD hP hθ₂) hσ hM₂) hdβ'
  exact sound_eqSubEq_of_heq hG' (.ext hD hP)
    (.comp hG hσ (.ext hD hP hθ₁ hM₁)) (.comp hG hσ (.ext hD hP hθ₂ hM₂)) hL hR
    rfl rfl (gExtSub_comp fs f₁ s₁).symm (gExtSub_comp fs f₂ s₂).symm
    (heq_of_eq (gExtSubEq_comp_left fs η β β' hβ'))

/-- Soundness step for `eqSubEq_ext_compEq`. -/
theorem sound_eqSubEq_ext_compEq {G' G D : Grpd.{1, 1}} {Γ' Γ Δ : RawCtx} {A : RawTy}
    {σ₁ σ₂ θ : RawSub} {M : RawTm} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {fs₁ fs₂ : G' ⥤ G} {η : fs₁ ⟶ fs₂}
    {f : G ⥤ D} {s : DepSection G (f ⋙ P)}
    (hG' : DenCtx Γ' G') (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P)
    (hσ₁ : DenSub G' G σ₁ fs₁) (hσ₂ : DenSub G' G σ₂ fs₂) (hδ : DenSubEq G' G δ η)
    (hθ : DenSub G D θ f) (hM : DenTm G (f ⋙ P) M s) :
    SoundProp (.eqSubEq Γ' (.compEq Γ δ (.refl (.ext Δ A θ M)))
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTm Γ (.substTy Δ A θ) M σ₂)
        (.compEq Γ δ (.refl θ)) (.resp Γ (.substTy Δ A θ) M δ))
      (.comp Γ σ₁ (.ext Δ A θ M)) (.comp Γ σ₂ (.ext Δ A θ M)) (.ext Δ A)) := by
  have hL : DenSubEq G' (gExt D P) (.compEq Γ δ (.refl (.ext Δ A θ M)))
      (η ◫ 𝟙 (gExtSub f s)) :=
    .compEq hG hδ (.refl (.ext hD hP hθ hM))
  have hresp : DenTmEq G' (fs₂ ⋙ f ⋙ P) (.resp Γ (.substTy Δ A θ) M δ)
      (gResp (f ⋙ P) s η) :=
    .resp hG (.substTy hD hP hθ) hM hδ
  obtain ⟨β', hβ', hdβ'⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_substTy f P η (gSubstTm s fs₁)).symm) HEq.rfl hresp
  have hR : DenSubEq G' (gExt D P)
      (.extEq Δ A (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTm Γ (.substTy Δ A θ) M σ₂)
        (.compEq Γ δ (.refl θ)) (.resp Γ (.substTy Δ A θ) M δ))
      (gExtSubEq (η ◫ 𝟙 f) β') :=
    .extEq hD hP (.compEq hG hδ (.refl hθ))
      (.substTm hG (.substTy hD hP hθ) hσ₁ hM) (.substTm hG (.substTy hD hP hθ) hσ₂ hM) hdβ'
  exact sound_eqSubEq_of_heq hG' (.ext hD hP)
    (.comp hG hσ₁ (.ext hD hP hθ hM)) (.comp hG hσ₂ (.ext hD hP hθ hM)) hL hR
    rfl rfl (gExtSub_comp fs₁ f s).symm (gExtSub_comp fs₂ f s).symm
    (heq_of_eq (gExtSub_compEq_right η f s β' hβ'))

/-! ### Step Lemmas for Compound `eqTm` Rules -/

/-- Soundness step for `eqTm_boolInd_subst`. -/
theorem sound_eqTm_boolInd_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {C : RawTy}
    {t f b : RawTm} {θ : RawSub} {fθ : G ⥤ D} {PC : gExt D (gConst D gBool) ⥤ Grpd.{1, 1}}
    {st : DepSection D (gSubSingle (gTrue D) ⋙ PC)}
    {sf : DepSection D (gSubSingle (gFalse D) ⋙ PC)}
    {sb : DepSection D (gConst D gBool)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hC : DenTy (gExt D (gConst D gBool)) C PC)
    (ht : DenTm D (gSubSingle (gTrue D) ⋙ PC) t st)
    (hf : DenTm D (gSubSingle (gFalse D) ⋙ PC) f sf)
    (hb : DenTm D (gConst D gBool) b sb) :
    SoundProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ)
      (.boolInd (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ)
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ)
        (.substTm Δ .bool b θ))
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ)))) := by
  have hL : DenTm G (fθ ⋙ gSubSingle sb ⋙ PC) _ (gSubstTm (gBoolInd PC st sf sb) fθ) :=
    .substTm hD (.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool hb)) hθ
      (.boolInd hC ht hf hb)
  have hC' : DenTy (gExt G (gConst G gBool)) (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
      (gLiftSub (gConst D gBool) fθ ⋙ PC) :=
    .substTy (.ext hD .bool) hC (denSub_liftSub hG hD .bool hθ)
  obtain ⟨st', hst', hdt'⟩ := denTm_cast
    (gSubst_subSingle_lift_ty (gConst D gBool) PC fθ (gTrue D))
    (.substTm hD (.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool .true)) hθ ht)
  obtain ⟨sf', hsf', hdf'⟩ := denTm_cast
    (gSubst_subSingle_lift_ty (gConst D gBool) PC fθ (gFalse D))
    (.substTm hD (.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool .false)) hθ hf)
  have hR : DenTm G (gSubSingle (gSubstTm sb fθ) ⋙ gLiftSub (gConst D gBool) fθ ⋙ PC) _
      (gBoolInd (gLiftSub (gConst D gBool) fθ ⋙ PC) st' sf' (gSubstTm sb fθ)) :=
    .boolInd hC' hdt' hdf' (.substTm hD .bool hθ hb)
  have hTy : DenTy G (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ)))
      (gExtSub fθ (gSubstTm sb fθ) ⋙ PC) :=
    .substTy (.ext hD .bool) hC (.ext hD .bool hθ (.substTm hD .bool hθ hb))
  exact sound_eqTm_of_heq hG hTy hL hR
    (gSubst_subSingle_ty (gConst D gBool) PC fθ sb)
    (gSubSingle_lift_ty (gConst D gBool) PC fθ (gSubstTm sb fθ))
    (gBoolInd_subst fθ PC st sf sb st' hst' sf' hsf')

/-- Soundness step for `eqTm_app_subst`. -/
theorem sound_eqTm_app_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {f a : RawTm} {θ : RawSub} {fθ : G ⥤ D} {P : D ⥤ Grpd.{1, 1}}
    {Q : gExt D P ⥤ Grpd.{1, 1}} {sf : DepSection D (gPi P Q)} {sa : DepSection D P}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hf : DenTm D (gPi P Q) f sf) (ha : DenTm D P a sa) :
    SoundProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ)
      (.app (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f θ) (.substTm Δ A a θ))
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ)))) := by
  have hL : DenTm G (fθ ⋙ gSubSingle sa ⋙ Q) _ (gSubstTm (gApp sf sa) fθ) :=
    .substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha)) hθ (.app hP hQ hf ha)
  obtain ⟨sf', hsf', hdf'⟩ := denTm_cast (gPi_subst fθ P Q).symm
    (.substTm hD (.pi hP hQ) hθ hf)
  have hR : DenTm G (gSubSingle (gSubstTm sa fθ) ⋙ gLiftSub P fθ ⋙ Q) _
      (gApp sf' (gSubstTm sa fθ)) :=
    .app (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      hdf' (.substTm hD hP hθ ha)
  have hTy : DenTy G (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ)))
      (gExtSub fθ (gSubstTm sa fθ) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ (.substTm hD hP hθ ha))
  exact sound_eqTm_of_heq hG hTy hL hR (gSubst_subSingle_ty P Q fθ sa)
    (gSubSingle_lift_ty P Q fθ (gSubstTm sa fθ)) (gApp_subst fθ sf sa sf' hsf')

/-- Soundness step for `eqTm_pair_subst`. -/
theorem sound_eqTm_pair_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {a b : RawTm} {θ : RawSub} {fθ : G ⥤ D} {P : D ⥤ Grpd.{1, 1}}
    {Q : gExt D P ⥤ Grpd.{1, 1}} {sa : DepSection D P}
    {sb : DepSection D (gSubSingle sa ⋙ Q)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (ha : DenTm D P a sa) (hb : DenTm D (gSubSingle sa ⋙ Q) b sb) :
    SoundProp (.eqTm Γ (.substTm Δ (.sigma A B) (.pair A B a b) θ)
      (.pair (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ A a θ) (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) b θ))
      (.substTy Δ (.sigma A B) θ)) := by
  have hL : DenTm G (fθ ⋙ gSigma P Q) _ (gSubstTm (gPair sa sb) fθ) :=
    .substTm hD (.sigma hP hQ) hθ (.pair hP hQ ha hb)
  obtain ⟨sb', hsb', hdb'⟩ := denTm_cast (gSubst_subSingle_lift_ty P Q fθ sa)
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha)) hθ hb)
  have hR : DenTm G (gSigma (fθ ⋙ P) (gLiftSub P fθ ⋙ Q)) _
      (gPair (gSubstTm sa fθ) sb') :=
    .pair (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      (.substTm hD hP hθ ha) hdb'
  exact sound_eqTm_of_heq hG (.substTy hD (.sigma hP hQ) hθ) hL hR rfl
    (gSigma_subst fθ P Q) (gPair_subst fθ sa sb sb' hsb')

/-- Soundness step for `eqTm_snd_subst`. -/
theorem sound_eqTm_snd_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {p : RawTm} {θ : RawSub} {fθ : G ⥤ D} {P : D ⥤ Grpd.{1, 1}}
    {Q : gExt D P ⥤ Grpd.{1, 1}} {sp : DepSection D (gSigma P Q)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hp : DenTm D (gSigma P Q) p sp) :
    SoundProp (.eqTm Γ
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ)
      (.snd (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p θ))
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ)))) := by
  have hL : DenTm G (fθ ⋙ gSubSingle (gFst sp) ⋙ Q) _ (gSubstTm (gSnd sp) fθ) :=
    .substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP (.fst hP hQ hp))) hθ
      (.snd hP hQ hp)
  obtain ⟨sp', hsp', hdp'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ hp)
  have hR : DenTm G (gSubSingle (gFst sp') ⋙ gLiftSub P fθ ⋙ Q) _ (gSnd sp') :=
    .snd (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ)) hdp'
  have hTy : DenTy G (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ)))
      (gExtSub fθ (gSubstTm (gFst sp) fθ) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ (.substTm hD hP hθ (.fst hP hQ hp)))
  have hfst : gFst sp' = gSubstTm (gFst sp) fθ := (gFst_subst fθ sp sp' hsp').symm
  have hR_ty : gSubSingle (gFst sp') ⋙ gLiftSub P fθ ⋙ Q =
      gExtSub fθ (gSubstTm (gFst sp) fθ) ⋙ Q :=
    (gSubSingle_lift_ty P Q fθ (gFst sp')).trans
      (congrArg (fun u ↦ gExtSub fθ u ⋙ Q) hfst)
  exact sound_eqTm_of_heq hG hTy hL hR (gSubst_subSingle_ty P Q fθ (gFst sp))
    hR_ty (gSnd_subst fθ sp sp' hsp')

/-- Soundness step for `eqTm_map_pi_app`. -/
theorem sound_eqTm_map_pi_app {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {f a : RawTm}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sf : DepSection G (f₁ ⋙ gPi P Q)} {sa : DepSection G (f₂ ⋙ P)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hf : DenTm G (f₁ ⋙ gPi P Q) f sf) (ha : DenTm G (f₂ ⋙ P) a sa) :
    SoundProp (.eqTm Γ
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f) a)
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f (.map Δ A (.symm δ) a)))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a))) := by
  obtain ⟨sf₁, hsf₁, hdf₁⟩ := denTm_cast (gPi_subst f₁ P Q).symm hf
  obtain ⟨sf₂, hsf₂, hdf₂⟩ := denTm_cast (gPi_subst f₂ P Q).symm
    (.map hD (.pi hP hQ) hδ hf)
  have hL : DenTm G (gSubSingle sa ⋙ gLiftSub P f₂ ⋙ Q) _ (gApp sf₂ sa) :=
    .app (.substTy hD hP hθ₂) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)) hdf₂ ha
  have hma : DenTm G (f₁ ⋙ P) (.map Δ A (.symm δ) a) (gMap P (gSubEqSymm η) sa) :=
    .map hD hP (.symm hδ) ha
  have happ1 : DenTm G (gSubSingle (gMap P (gSubEqSymm η) sa) ⋙ gLiftSub P f₁ ⋙ Q) _
      (gApp sf₁ (gMap P (gSubEqSymm η) sa)) :=
    .app (.substTy hD hP hθ₁) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₁)) hdf₁ hma
  obtain ⟨s₁, hs₁, hds₁⟩ := denTm_cast (gSubSingle_lift_ty P Q f₁ _) happ1
  obtain ⟨r, hr, hdr⟩ := denTmEq_cast rfl (heq_of_eq (gMap_symm_cancel P η sa)) HEq.rfl (.refl ha)
  have hR : DenTm G (gExtSub f₂ sa ⋙ Q) _ (gMap Q (gExtSubEq η r) s₁) :=
    .map (.ext hD hP) hQ (.extEq hD hP hδ hma ha hdr) hds₁
  have hTy : DenTy G (.substTy (.ext Δ A) B (.ext Δ A θ₂ a)) (gExtSub f₂ sa ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ ha)
  exact sound_eqTm_of_heq hG hTy hL hR (gSubSingle_lift_ty P Q f₂ sa) rfl
    (gMap_pi_app_heq η sf sa sf₁ hsf₁ sf₂ hsf₂ r hr s₁ hs₁)

/-- Soundness step for `eqTm_map_sigma_snd`. -/
theorem sound_eqTm_map_sigma_snd {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {p : RawTm}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂} {sp : DepSection G (f₁ ⋙ gSigma P Q)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hp : DenTm G (f₁ ⋙ gSigma P Q) p sp) :
    SoundProp (.eqTm Γ
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p))
      (.map (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
          δ (.refl (.map Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))) := by
  obtain ⟨sp₁, hsp₁, hdp₁⟩ := denTm_cast (gSigma_subst f₁ P Q).symm hp
  obtain ⟨sp₂, hsp₂, hdp₂⟩ := denTm_cast (gSigma_subst f₂ P Q).symm
    (.map hD (.sigma hP hQ) hδ hp)
  have hA1 := DenTy.substTy hD hP hθ₁
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB1 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₁)
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  have hL : DenTm G (gSubSingle (gFst sp₂) ⋙ gLiftSub P f₂ ⋙ Q) _ (gSnd sp₂) :=
    .snd hA2 hB2 hdp₂
  have hfst1 : DenTm G (f₁ ⋙ P) _ (gFst sp₁) := .fst hA1 hB1 hdp₁
  have hmfst1 : DenTm G (f₂ ⋙ P) _ (gMap P η (gFst sp₁)) := .map hD hP hδ hfst1
  obtain ⟨s₁, hs₁, hds₁⟩ := denTm_cast (gSubSingle_lift_ty P Q f₁ (gFst sp₁)) (.snd hA1 hB1 hdp₁)
  have hR : DenTm G (gExtSub f₂ (gMap P η (gFst sp₁)) ⋙ Q) _
      (gMap Q (gExtSubEq η (gRefl (gMap P η (gFst sp₁)))) s₁) :=
    .map (.ext hD hP) hQ (.extEq hD hP hδ hfst1 hmfst1 (.refl hmfst1)) hds₁
  have hTy : DenTy G _ (gExtSub f₂ (gMap P η (gFst sp₁)) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ hmfst1)
  have hL_ty : gSubSingle (gFst sp₂) ⋙ gLiftSub P f₂ ⋙ Q =
      gExtSub f₂ (gMap P η (gFst sp₁)) ⋙ Q :=
    (gSubSingle_lift_ty P Q f₂ (gFst sp₂)).trans
      (congrArg (fun u ↦ gExtSub f₂ u ⋙ Q) (gMap_sigma_fst η sp sp₁ hsp₁ sp₂ hsp₂))
  exact sound_eqTm_of_heq hG hTy hL hR hL_ty rfl (gMap_sigma_snd η sp sp₁ hsp₁ sp₂ hsp₂ s₁ hs₁)

/-- Soundness step for `eqTm_map_idTy`. -/
theorem sound_eqTm_map_idTy {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A : RawTy}
    {M N p : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {sM sN : DepSection D P} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sp : DepSection G (f₁ ⋙ gIdTy P sM sN)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P)
    (hM : DenTm D P M sM) (hN : DenTm D P N sN)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hp : DenTm G (f₁ ⋙ gIdTy P sM sN) p sp) :
    SoundProp (.eqTm Γ (.map Δ (.idTy A M N) δ p)
      (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
        (.trans (.map Δ A δ (.substTm Δ A M θ₁))
          (.symm (.resp Δ A M δ))
          (.trans (.map Δ A δ (.substTm Δ A N θ₁))
            (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
              (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) p))
            (.resp Δ A N δ))))
      (.substTy Δ (.idTy A M N) θ₂)) := by
  have hL : DenTm G (f₂ ⋙ gIdTy P sM sN) _ (gMap (gIdTy P sM sN) η sp) :=
    .map hD (.idTy hP hM hN) hδ hp
  obtain ⟨sp₁, hsp₁, hdp₁⟩ := denTm_cast (gIdTy_subst f₁ P sM sN).symm hp
  have hM1 := DenTm.substTm hD hP hθ₁ hM
  have hN1 := DenTm.substTm hD hP hθ₁ hN
  have hM2 := DenTm.substTm hD hP hθ₂ hM
  have hN2 := DenTm.substTm hD hP hθ₂ hN
  have hα : DenTmEq G (f₂ ⋙ P) _
      (gTrans (gSymm (gResp P sM η)) (gTrans (gMapEq P η (gHomElim sp₁)) (gResp P sN η))) :=
    .trans (.map hD hP hδ hM1) (.symm (.resp hD hP hM hδ))
      (.trans (.map hD hP hδ hN1)
        (.mapEq hD hP hδ hM1 hN1 (.homElim (.substTy hD hP hθ₁) hM1 hN1 hdp₁))
        (.resp hD hP hN hδ))
  have hR : DenTm G (gIdTy (f₂ ⋙ P) (gSubstTm sM f₂) (gSubstTm sN f₂)) _
      (gHomIntro (gTrans (gSymm (gResp P sM η))
        (gTrans (gMapEq P η (gHomElim sp₁)) (gResp P sN η)))) :=
    .homIntro (.substTy hD hP hθ₂) hM2 hN2 hα
  exact sound_eqTm_of_heq hG (.substTy hD (.idTy hP hM hN) hθ₂) hL hR rfl
    (gIdTy_subst f₂ P sM sN) (gMap_idTy P sM sN η sp sp₁ hsp₁)

/-- Soundness step for `eqTm_map_el`. -/
theorem sound_eqTm_map_el {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {c M : RawTm}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {sc : DepSection D (gConst D gUnivGrpd)}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂} {sM : DepSection G (gEl (gSubstTm sc f₁))}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hc : DenTm D (gConst D gUnivGrpd) c sc)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hM : DenTm G (gEl (gSubstTm sc f₁)) M sM) :
    SoundProp (.eqTm Γ (.map Δ (.el c) δ M)
      (coeU Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M)
      (.el (.substTm Δ .univ c θ₂))) := by
  obtain ⟨sM', hsM', hdM'⟩ := denTm_cast (gEl_subst f₁ sc) hM
  have hL : DenTm G (f₂ ⋙ gEl sc) _ (gMap (gEl sc) η sM') := .map hD (.el hc) hδ hdM'
  have hresp : DenTmEq G (f₂ ⋙ gConst D gUnivGrpd) (.resp Δ .univ c δ)
      (gResp (gConst D gUnivGrpd) sc η) := .resp hD .univ hc hδ
  obtain ⟨r, hr, hdr⟩ := denTmEq_cast (P₁ := f₂ ⋙ gConst D gUnivGrpd) (P₂ := gConst G gUnivGrpd)
    rfl (heq_of_eq (gMap_const gUnivGrpd η (gSubstTm sc f₁)).symm) HEq.rfl hresp
  have hR : DenTm G (gEl (gSubstTm sc f₂)) _ (gCoeU r sM) :=
    denTm_coeU hG (.substTm hD .univ hθ₁ hc) (.substTm hD .univ hθ₂ hc) hdr hM
  exact sound_eqTm_of_heq hG (.el (.substTm hD .univ hθ₂ hc)) hL hR
    (gEl_subst f₂ sc).symm rfl (gMap_el sc η sM' sM hsM'.symm r hr)

/-- Soundness step for `eqTm_coeU_ua`. -/
theorem sound_eqTm_coeU_ua {G : Grpd.{1, 1}} {Γ : RawCtx} {a b f g fg gf M : RawTm}
    {sa sb : DepSection G (gConst G gUnivGrpd)}
    {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
    {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
    {R₁ R₂ : G ⥤ Grpd.{1, 1}} {sfg : DepSection G R₁} {sgf : DepSection G R₂}
    {sM : DepSection G (gEl sa)}
    (hG : DenCtx Γ G)
    (ha : DenTm G (gConst G gUnivGrpd) a sa) (hb : DenTm G (gConst G gUnivGrpd) b sb)
    (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
    (hR₁ : DenTy G (uaRightInvTy Γ a b f g) R₁) (hfg : DenTm G R₁ fg sfg)
    (hR₂ : DenTy G (uaLeftInvTy Γ a b f g) R₂) (hgf : DenTm G R₂ gf sgf)
    (hM : DenTm G (gEl sa) M sM) :
    SoundProp (.eqTm Γ (coeU Γ a b (.ua a b f g fg gf) M)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M) (.el b)) := by
  have h1 := uaRightInv_extract hG ha hb hf hg hR₁ hfg
  have h2 := uaRightInv_extract hG hb ha hg hf hR₂ hgf
  have hL : DenTm G (gEl sb) (coeU Γ a b (.ua a b f g fg gf) M) (gCoeU (gUa sf sg h1 h2) sM) :=
    denTm_coeU hG ha hb (.ua (fg := fg) (gf := gf) ha hb hf hg h1 h2) hM
  have hR : DenTm G (gSubSingle sM ⋙ gWk G (gEl sa) ⋙ gEl sb) _ (gApp sf sM) :=
    .app (.el ha) (.substTy hG (.el hb) (.wk hG (.el ha))) hf hM
  have hR_ty : gSubSingle sM ⋙ gWk G (gEl sa) ⋙ gEl sb = gEl sb :=
    congrArg (· ⋙ gEl sb) (gExtSub_wk (A := gEl sa) (𝟭 G) sM)
  exact sound_eqTm_of_heq hG (.el hb) hL hR rfl hR_ty (heq_of_eq (gCoeU_gUa sf sg h1 h2 sM))

/-- Soundness step for `eqTm_coeU_symm_ua`. -/
theorem sound_eqTm_coeU_symm_ua {G : Grpd.{1, 1}} {Γ : RawCtx} {a b f g fg gf N : RawTm}
    {sa sb : DepSection G (gConst G gUnivGrpd)}
    {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
    {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
    {R₁ R₂ : G ⥤ Grpd.{1, 1}} {sfg : DepSection G R₁} {sgf : DepSection G R₂}
    {sN : DepSection G (gEl sb)}
    (hG : DenCtx Γ G)
    (ha : DenTm G (gConst G gUnivGrpd) a sa) (hb : DenTm G (gConst G gUnivGrpd) b sb)
    (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
    (hR₁ : DenTy G (uaRightInvTy Γ a b f g) R₁) (hfg : DenTm G R₁ fg sfg)
    (hR₂ : DenTy G (uaLeftInvTy Γ a b f g) R₂) (hgf : DenTm G R₂ gf sgf)
    (hN : DenTm G (gEl sb) N sN) :
    SoundProp (.eqTm Γ (coeU Γ b a (.symm (.ua a b f g fg gf)) N)
      (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N) (.el a)) := by
  have h1 := uaRightInv_extract hG ha hb hf hg hR₁ hfg
  have h2 := uaRightInv_extract hG hb ha hg hf hR₂ hgf
  have hL : DenTm G (gEl sa) (coeU Γ b a (.symm (.ua a b f g fg gf)) N)
      (gCoeU (gSymm (gUa sf sg h1 h2)) sN) :=
    denTm_coeU hG hb ha (.symm (.ua (fg := fg) (gf := gf) ha hb hf hg h1 h2)) hN
  have hR : DenTm G (gSubSingle sN ⋙ gWk G (gEl sb) ⋙ gEl sa) _ (gApp sg sN) :=
    .app (.el hb) (.substTy hG (.el ha) (.wk hG (.el hb))) hg hN
  have hR_ty : gSubSingle sN ⋙ gWk G (gEl sb) ⋙ gEl sa = gEl sa :=
    congrArg (· ⋙ gEl sa) (gExtSub_wk (A := gEl sb) (𝟭 G) sN)
  exact sound_eqTm_of_heq hG (.el ha) hL hR rfl hR_ty (heq_of_eq (gCoeU_symm_gUa sf sg h1 h2 sN))

/-! ### Step Lemmas for Compound `eqTmEq` Rules -/

/-- Soundness step for `eqTmEq_mapEq_el`. -/
theorem sound_eqTmEq_mapEq_el {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {c M₁ M₂ : RawTm}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {α : RawTmEq}
    {sc : DepSection D (gConst D gUnivGrpd)} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sM₁ sM₂ : DepSection G (gEl (gSubstTm sc f₁))} {hα : DepHomotopy sM₁ sM₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hc : DenTm D (gConst D gUnivGrpd) c sc)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hM₁ : DenTm G (gEl (gSubstTm sc f₁)) M₁ sM₁)
    (hM₂ : DenTm G (gEl (gSubstTm sc f₁)) M₂ sM₂)
    (hαd : DenTmEq G (gEl (gSubstTm sc f₁)) α hα) :
    SoundProp (.eqTmEq Γ (.mapEq Δ (.el c) δ M₁ M₂ α)
      (coeUEq Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M₁ M₂ α)
      (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ M₂) (.el (.substTm Δ .univ c θ₂))) := by
  obtain ⟨sM₁', hsM₁', hdM₁'⟩ := denTm_cast (gEl_subst f₁ sc) hM₁
  obtain ⟨sM₂', hsM₂', hdM₂'⟩ := denTm_cast (gEl_subst f₁ sc) hM₂
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gEl_subst f₁ sc) hsM₁' hsM₂' hαd
  have hL : DenTmEq G (f₂ ⋙ gEl sc) _ (gMapEq (gEl sc) η hα') :=
    .mapEq hD (.el hc) hδ hdM₁' hdM₂' hdα'
  have hresp : DenTmEq G (f₂ ⋙ gConst D gUnivGrpd) (.resp Δ .univ c δ)
      (gResp (gConst D gUnivGrpd) sc η) := .resp hD .univ hc hδ
  obtain ⟨r, hr, hdr⟩ := denTmEq_cast (P₁ := f₂ ⋙ gConst D gUnivGrpd) (P₂ := gConst G gUnivGrpd)
    rfl (heq_of_eq (gMap_const gUnivGrpd η (gSubstTm sc f₁)).symm) HEq.rfl hresp
  have hR : DenTmEq G (gEl (gSubstTm sc f₂)) _ (gCoeUEq r hα) :=
    denTmEq_coeUEq hG (.substTm hD .univ hθ₁ hc) (.substTm hD .univ hθ₂ hc) hdr hM₁ hM₂ hαd
  exact sound_eqTmEq_of_heq hG (.el (.substTm hD .univ hθ₂ hc))
    (.map hD (.el hc) hδ hdM₁') (.map hD (.el hc) hδ hdM₂') hL hR
    (gEl_subst f₂ sc).symm (gEl_subst f₂ sc).symm (gEl_subst f₂ sc).symm rfl
    HEq.rfl HEq.rfl (gMap_el sc η sM₁' sM₁ hsM₁'.symm r hr).symm
    (gMap_el sc η sM₂' sM₂ hsM₂'.symm r hr).symm
    (gMapEq_el sc η hα' hsM₁'.symm hsM₂'.symm hα r hr)

/-- Soundness step for `eqTmEq_coeUEq_ua`. -/
theorem sound_eqTmEq_coeUEq_ua {G : Grpd.{1, 1}} {Γ : RawCtx}
    {a b f g fg gf M₁ M₂ : RawTm} {β : RawTmEq}
    {sa sb : DepSection G (gConst G gUnivGrpd)}
    {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
    {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
    {R₁ R₂ : G ⥤ Grpd.{1, 1}} {sfg : DepSection G R₁} {sgf : DepSection G R₂}
    {sM₁ sM₂ : DepSection G (gEl sa)} {hβ : DepHomotopy sM₁ sM₂}
    (hG : DenCtx Γ G)
    (ha : DenTm G (gConst G gUnivGrpd) a sa) (hb : DenTm G (gConst G gUnivGrpd) b sb)
    (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
    (hR₁ : DenTy G (uaRightInvTy Γ a b f g) R₁) (hfg : DenTm G R₁ fg sfg)
    (hR₂ : DenTy G (uaLeftInvTy Γ a b f g) R₂) (hgf : DenTm G R₂ gf sgf)
    (hM₁ : DenTm G (gEl sa) M₁ sM₁) (hM₂ : DenTm G (gEl sa) M₂ sM₂)
    (hβd : DenTmEq G (gEl sa) β hβ) :
    SoundProp (.eqTmEq Γ (coeUEq Γ a b (.ua a b f g fg gf) M₁ M₂ β)
      (.appEq (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β)
      (coeU Γ a b (.ua a b f g fg gf) M₁) (coeU Γ a b (.ua a b f g fg gf) M₂) (.el b)) := by
  have h1 := uaRightInv_extract hG ha hb hf hg hR₁ hfg
  have h2 := uaRightInv_extract hG hb ha hg hf hR₂ hgf
  have hua : DenTmEq G (gConst G gUnivGrpd) (.ua a b f g fg gf) (gUa sf sg h1 h2) :=
    .ua ha hb hf hg h1 h2
  have hL := denTmEq_coeUEq hG ha hb hua hM₁ hM₂ hβd
  have hR : DenTmEq G (gSubSingle sM₂ ⋙ gWk G (gEl sa) ⋙ gEl sb) _
      (gAppEq (gRefl sf) hβ) :=
    .appEq (.el ha) (.substTy hG (.el hb) (.wk hG (.el ha))) hf hf hM₁ hM₂ (.refl hf) hβd
  have hR_ty : gSubSingle sM₂ ⋙ gWk G (gEl sa) ⋙ gEl sb = gEl sb :=
    congrArg (· ⋙ gEl sb) (gExtSub_wk (A := gEl sa) (𝟭 G) sM₂)
  have hsrc : HEq (gMap (gWk G (gEl sa) ⋙ gEl sb) (gSubEqSingle hβ) (gApp sf sM₁))
      (gCoeU (gUa sf sg h1 h2) sM₁) := by
    have hwk_eq : gMap (gWk G (gEl sa) ⋙ gEl sb) (gSubEqSingle hβ) (gApp sf sM₁) =
        gMap (gEl sb) (gSubEqSingle hβ ◫ 𝟙 (gWk G (gEl sa))) (gApp sf sM₁) :=
      gMap_substTy (gWk G (gEl sa)) (gEl sb) (gSubEqSingle hβ) (gApp sf sM₁)
    have hid : (gSubEqSingle hβ ◫ 𝟙 (gWk G (gEl sa)) :
        gSubSingle sM₁ ⋙ gWk G (gEl sa) ⟶ gSubSingle sM₂ ⋙ gWk G (gEl sa)) = 𝟙 (𝟭 G) := by
      ext x; exact hcomp_id_right_app (gSubEqSingle hβ) (gWk G (gEl sa)) x
    have haux : ∀ {f₁ f₂ : G ⥤ G} (h1 : f₁ = 𝟭 G) (h2 : f₂ = 𝟭 G)
        (η : f₁ ⟶ f₂) (hη : HEq η (𝟙 (𝟭 G))) (u : DepSection G (f₁ ⋙ gEl sb)),
        HEq (gMap (gEl sb) η u) u := by
      intro f₁ f₂ h1 h2 η hη u; subst h1; subst h2; cases hη; exact heq_of_eq (gMap_refl _ _ u)
    have hm := haux (gExtSub_wk (A := gEl sa) (𝟭 G) sM₁) (gExtSub_wk (A := gEl sa) (𝟭 G) sM₂)
      (gSubEqSingle hβ ◫ 𝟙 (gWk G (gEl sa))) (heq_of_eq hid) (gApp sf sM₁)
    exact (heq_of_eq hwk_eq).trans (hm.trans (heq_of_eq (gCoeU_gUa sf sg h1 h2 sM₁).symm))
  exact sound_eqTmEq_of_heq hG (.el hb) (denTm_coeU hG ha hb hua hM₁) (denTm_coeU hG ha hb hua hM₂)
    hL hR rfl rfl rfl hR_ty HEq.rfl HEq.rfl hsrc (heq_of_eq (gCoeU_gUa sf sg h1 h2 sM₂).symm)
    (gCoeUEq_gUa sf sg h1 h2 hβ)

/-- Soundness step for `eqTmEq_coeUEq_symm_ua`. -/
theorem sound_eqTmEq_coeUEq_symm_ua {G : Grpd.{1, 1}} {Γ : RawCtx}
    {a b f g fg gf N₁ N₂ : RawTm} {β : RawTmEq}
    {sa sb : DepSection G (gConst G gUnivGrpd)}
    {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
    {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
    {R₁ R₂ : G ⥤ Grpd.{1, 1}} {sfg : DepSection G R₁} {sgf : DepSection G R₂}
    {sN₁ sN₂ : DepSection G (gEl sb)} {hβ : DepHomotopy sN₁ sN₂}
    (hG : DenCtx Γ G)
    (ha : DenTm G (gConst G gUnivGrpd) a sa) (hb : DenTm G (gConst G gUnivGrpd) b sb)
    (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
    (hR₁ : DenTy G (uaRightInvTy Γ a b f g) R₁) (hfg : DenTm G R₁ fg sfg)
    (hR₂ : DenTy G (uaLeftInvTy Γ a b f g) R₂) (hgf : DenTm G R₂ gf sgf)
    (hN₁ : DenTm G (gEl sb) N₁ sN₁) (hN₂ : DenTm G (gEl sb) N₂ sN₂)
    (hβd : DenTmEq G (gEl sb) β hβ) :
    SoundProp (.eqTmEq Γ (coeUEq Γ b a (.symm (.ua a b f g fg gf)) N₁ N₂ β)
      (.appEq (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁)
      (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) (.el a)) := by
  have h1 := uaRightInv_extract hG ha hb hf hg hR₁ hfg
  have h2 := uaRightInv_extract hG hb ha hg hf hR₂ hgf
  have hsua : DenTmEq G (gConst G gUnivGrpd) (.symm (.ua a b f g fg gf))
      (gSymm (gUa sf sg h1 h2)) := .symm (.ua ha hb hf hg h1 h2)
  have hL := denTmEq_coeUEq hG hb ha hsua hN₁ hN₂ hβd
  have hR : DenTmEq G (gSubSingle sN₂ ⋙ gWk G (gEl sb) ⋙ gEl sa) _
      (gAppEq (gRefl sg) hβ) :=
    .appEq (.el hb) (.substTy hG (.el ha) (.wk hG (.el hb))) hg hg hN₁ hN₂ (.refl hg) hβd
  have hR_ty : gSubSingle sN₂ ⋙ gWk G (gEl sb) ⋙ gEl sa = gEl sa :=
    congrArg (· ⋙ gEl sa) (gExtSub_wk (A := gEl sb) (𝟭 G) sN₂)
  have hsrc : HEq (gMap (gWk G (gEl sb) ⋙ gEl sa) (gSubEqSingle hβ) (gApp sg sN₁))
      (gCoeU (gSymm (gUa sf sg h1 h2)) sN₁) := by
    have hwk_eq := gMap_substTy (gWk G (gEl sb)) (gEl sa) (gSubEqSingle hβ) (gApp sg sN₁)
    have hid : (gSubEqSingle hβ ◫ 𝟙 (gWk G (gEl sb)) :
        gSubSingle sN₁ ⋙ gWk G (gEl sb) ⟶ gSubSingle sN₂ ⋙ gWk G (gEl sb)) = 𝟙 (𝟭 G) := by
      ext x; exact hcomp_id_right_app (gSubEqSingle hβ) (gWk G (gEl sb)) x
    have haux : ∀ {f₁ f₂ : G ⥤ G} (h1 : f₁ = 𝟭 G) (h2 : f₂ = 𝟭 G)
        (η : f₁ ⟶ f₂) (hη : HEq η (𝟙 (𝟭 G))) (u : DepSection G (f₁ ⋙ gEl sa)),
        HEq (gMap (gEl sa) η u) u := by
      intro f₁ f₂ h1 h2 η hη u; subst h1; subst h2; cases hη; exact heq_of_eq (gMap_refl _ _ u)
    have hm := haux (gExtSub_wk (A := gEl sb) (𝟭 G) sN₁) (gExtSub_wk (A := gEl sb) (𝟭 G) sN₂)
      (gSubEqSingle hβ ◫ 𝟙 (gWk G (gEl sb))) (heq_of_eq hid) (gApp sg sN₁)
    exact (heq_of_eq hwk_eq).trans (hm.trans (heq_of_eq (gCoeU_symm_gUa sf sg h1 h2 sN₁).symm))
  exact sound_eqTmEq_of_heq hG (.el ha) (denTm_coeU hG hb ha hsua hN₁)
    (denTm_coeU hG hb ha hsua hN₂) hL hR rfl rfl rfl hR_ty HEq.rfl HEq.rfl hsrc
    (heq_of_eq (gCoeU_symm_gUa sf sg h1 h2 sN₂).symm) (gCoeUEq_symm_gUa sf sg h1 h2 hβ)

private lemma gMap_boolSubSingle_heq {G D : Grpd.{1, 1}}
    (PC : gExt D (gConst D gBool) ⥤ Grpd.{1, 1})
    (sb b₀ : DepSection D (gConst D gBool)) {f₁ f₂ : G ⥤ D} (η : f₁ ⟶ f₂)
    (hb₁ : gSubstTm sb f₁ = gSubstTm b₀ f₁) (hb₂ : gSubstTm sb f₂ = gSubstTm b₀ f₂)
    {s₁ : DepSection G (f₁ ⋙ gSubSingle sb ⋙ PC)}
    {s₂ : DepSection G (f₁ ⋙ gSubSingle b₀ ⋙ PC)} (hs : HEq s₁ s₂) :
    HEq (gMap (gSubSingle sb ⋙ PC) η s₁) (gMap (gSubSingle b₀ ⋙ PC) η s₂) := by
  have h1 := gMap_substTy (gSubSingle sb) PC η s₁
  have h2 := gMap_substTy (gSubSingle b₀) PC η s₂
  have hf1_eq : f₁ ⋙ gSubSingle sb = f₁ ⋙ gSubSingle b₀ :=
    (gExtSub_comp (A := gConst D gBool) f₁ (𝟭 D) sb).trans
      ((congrArg (gExtSub (A := gConst D gBool) f₁) hb₁).trans
        (gExtSub_comp (A := gConst D gBool) f₁ (𝟭 D) b₀).symm)
  have hf2_eq : f₂ ⋙ gSubSingle sb = f₂ ⋙ gSubSingle b₀ :=
    (gExtSub_comp (A := gConst D gBool) f₂ (𝟭 D) sb).trans
      ((congrArg (gExtSub (A := gConst D gBool) f₂) hb₂).trans
        (gExtSub_comp (A := gConst D gBool) f₂ (𝟭 D) b₀).symm)
  have hsub : (η ◫ 𝟙 (gSubSingle sb) : f₁ ⋙ gSubSingle sb ⟶ f₂ ⋙ gSubSingle sb) ≍
      (η ◫ 𝟙 (gSubSingle b₀) : f₁ ⋙ gSubSingle b₀ ⟶ f₂ ⋙ gSubSingle b₀) := by
    have haux : ∀ {u₁ v₁ u₂ v₂ : G ⥤ gExt D (gConst D gBool)} (h1 : u₁ = u₂) (h2 : v₁ = v₂)
        (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂), (∀ x, HEq (m₁.app x) (m₂.app x)) → HEq m₁ m₂ := by
      intro u₁ v₁ u₂ v₂ h1 h2 m₁ m₂ h; subst h1; subst h2
      exact heq_of_eq (by ext x; exact eq_of_heq (h x))
    refine haux hf1_eq hf2_eq _ _ (fun x ↦ ?_)
    have hbx : sb.obj (f₁.obj x) = b₀.obj (f₁.obj x) := congrArg (·.obj x) hb₁
    have hbx2 : sb.obj (f₂.obj x) = b₀.obj (f₂.obj x) := congrArg (·.obj x) hb₂
    have hm1 := hcomp_id_right_app η (gSubSingle sb) x
    have hm2 := hcomp_id_right_app η (gSubSingle b₀) x
    have hgh : ∀ {a₁ a₂ b₁ b₂ : gBool} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (p : GrothendieckObj.mk (P := gConst D gBool) (f₁.obj x) a₁ ⟶
          GrothendieckObj.mk (P := gConst D gBool) (f₂.obj x) b₁)
        (q : GrothendieckObj.mk (P := gConst D gBool) (f₁.obj x) a₂ ⟶
          GrothendieckObj.mk (P := gConst D gBool) (f₂.obj x) b₂),
        p.base = q.base → HEq p q := by
      intro a₁ a₂ b₁ b₂ ha hb p q hbase; subst ha; subst hb
      exact heq_of_eq (GrothendieckHom.ext hbase (heq_of_eq (gDiscrete_hom_eq _ _)))
    exact (heq_of_eq hm1).trans ((hgh hbx hbx2 _ _ rfl).trans (heq_of_eq hm2.symm))
  have haux_map : ∀ {u₁ v₁ u₂ v₂ : G ⥤ gExt D (gConst D gBool)} (h1 : u₁ = u₂) (h2 : v₁ = v₂)
      (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂)
      (u : DepSection G (u₁ ⋙ PC)) (v : DepSection G (u₂ ⋙ PC)) (huv : HEq u v),
      HEq (gMap PC m₁ u) (gMap PC m₂ v) := by
    intro _ _ _ _ h1 h2 _ _ hm _ _ huv; subst h1; subst h2; cases hm; cases huv; rfl
  exact (heq_of_eq h1).trans ((haux_map hf1_eq hf2_eq _ _ hsub _ _ hs).trans (heq_of_eq h2.symm))

private lemma gBoolInd_subst_eq_branch {G D : Grpd.{1, 1}}
    (PC : gExt D (gConst D gBool) ⥤ Grpd.{1, 1})
    (st : DepSection D (gSubSingle (gTrue D) ⋙ PC))
    (sf : DepSection D (gSubSingle (gFalse D) ⋙ PC))
    (sb : DepSection D (gConst D gBool)) (fθ : G ⥤ D) :
    (gSubstTm sb fθ = gTrue G → HEq (gSubstTm (gBoolInd PC st sf sb) fθ) (gSubstTm st fθ)) ∧
    (gSubstTm sb fθ = gFalse G → HEq (gSubstTm (gBoolInd PC st sf sb) fθ) (gSubstTm sf fθ)) := by
  have et := gSubst_subSingle_lift_ty (gConst D gBool) PC fθ (gTrue D)
  have ef := gSubst_subSingle_lift_ty (gConst D gBool) PC fθ (gFalse D)
  let st' : DepSection G (gSubSingle (gTrue G) ⋙ gLiftSub (gConst D gBool) fθ ⋙ PC) :=
    et ▸ gSubstTm st fθ
  let sf' : DepSection G (gSubSingle (gFalse G) ⋙ gLiftSub (gConst D gBool) fθ ⋙ PC) :=
    ef ▸ gSubstTm sf fθ
  have hst' : HEq st' (gSubstTm st fθ) := by dsimp only [st']; generalize et = e; cases e; rfl
  have hsf' : HEq sf' (gSubstTm sf fθ) := by dsimp only [sf']; generalize ef = e; cases e; rfl
  have hsub := gBoolInd_subst fθ PC st sf sb st' hst' sf' hsf'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hbr : HEq (gBoolInd (gLiftSub (gConst D gBool) fθ ⋙ PC) st' sf' (gSubstTm sb fθ)) st' := by
      have haux : ∀ {u : DepSection G (gConst G gBool)} (hu : u = gTrue G),
          HEq (gBoolInd (gLiftSub (gConst D gBool) fθ ⋙ PC) st' sf' u) st' := by
        intro u hu; subst hu; exact heq_of_eq (gBoolInd_true _ st' sf')
      exact haux h
    exact hsub.trans (hbr.trans hst')
  · have hbr : HEq (gBoolInd (gLiftSub (gConst D gBool) fθ ⋙ PC) st' sf' (gSubstTm sb fθ)) sf' := by
      have haux : ∀ {u : DepSection G (gConst G gBool)} (hu : u = gFalse G),
          HEq (gBoolInd (gLiftSub (gConst D gBool) fθ ⋙ PC) st' sf' u) sf' := by
        intro u hu; subst hu; exact heq_of_eq (gBoolInd_false _ st' sf')
      exact haux h
    exact hsub.trans (hbr.trans hsf')

/-- Soundness step for `eqTmEq_resp_boolInd_true`. -/
theorem sound_eqTmEq_resp_boolInd_true {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {C : RawTy}
    {t f b : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {PC : gExt D (gConst D gBool) ⥤ Grpd.{1, 1}}
    {st : DepSection D (gSubSingle (gTrue D) ⋙ PC)}
    {sf : DepSection D (gSubSingle (gFalse D) ⋙ PC)}
    {sb : DepSection D (gConst D gBool)} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂)
    (hδ : DenSubEq G D δ η) (hC : DenTy (gExt D (gConst D gBool)) C PC)
    (ht : DenTm D (gSubSingle (gTrue D) ⋙ PC) t st)
    (hf : DenTm D (gSubSingle (gFalse D) ⋙ PC) f sf)
    (hb : DenTm D (gConst D gBool) b sb)
    (hb₁ : gSubstTm sb f₁ = gTrue G) (hb₂ : gSubstTm sb f₂ = gTrue G) :
    SoundProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .true))) := by
  have hCb := DenTy.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool hb)
  have hCt := DenTy.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool .true)
  have hTy : DenTy G _ (gExtSub (A := gConst D gBool) f₂ (gTrue G) ⋙ PC) :=
    .substTy (.ext hD .bool) hC (.ext hD .bool hθ₂ .true)
  have hP1 : f₂ ⋙ gSubSingle sb ⋙ PC = gExtSub (A := gConst D gBool) f₂ (gTrue G) ⋙ PC :=
    (gSubst_subSingle_ty (gConst D gBool) PC f₂ sb).trans
      (congrArg (fun u ↦ gExtSub (A := gConst D gBool) f₂ u ⋙ PC) hb₂)
  have hP2 : f₂ ⋙ gSubSingle (gTrue D) ⋙ PC = gExtSub (A := gConst D gBool) f₂ (gTrue G) ⋙ PC :=
    gSubst_subSingle_ty (gConst D gBool) PC f₂ (gTrue D)
  have hs_t1 := (gBoolInd_subst_eq_branch PC st sf sb f₁).1 hb₁
  have hs_t2 := (gBoolInd_subst_eq_branch PC st sf sb f₂).1 hb₂
  have hmap_eq := gMap_boolSubSingle_heq PC sb (gTrue D) η hb₁ hb₂ hs_t1
  exact sound_eqTmEq_of_heq hG hTy (.map hD hCt hδ (.substTm hD hCt hθ₁ ht))
    (.substTm hD hCt hθ₂ ht) (.resp hD hCb (.boolInd hC ht hf hb) hδ) (.resp hD hCt ht hδ)
    hP2 hP2 hP1 hP2 hmap_eq hs_t2 HEq.rfl HEq.rfl (gResp_boolInd_true PC st sf sb η hb₁ hb₂)

/-- Soundness step for `eqTmEq_resp_boolInd_false`. -/
theorem sound_eqTmEq_resp_boolInd_false {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {C : RawTy}
    {t f b : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {PC : gExt D (gConst D gBool) ⥤ Grpd.{1, 1}}
    {st : DepSection D (gSubSingle (gTrue D) ⋙ PC)}
    {sf : DepSection D (gSubSingle (gFalse D) ⋙ PC)}
    {sb : DepSection D (gConst D gBool)} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂)
    (hδ : DenSubEq G D δ η) (hC : DenTy (gExt D (gConst D gBool)) C PC)
    (ht : DenTm D (gSubSingle (gTrue D) ⋙ PC) t st)
    (hf : DenTm D (gSubSingle (gFalse D) ⋙ PC) f sf)
    (hb : DenTm D (gConst D gBool) b sb)
    (hb₁ : gSubstTm sb f₁ = gFalse G) (hb₂ : gSubstTm sb f₂ = gFalse G) :
    SoundProp (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
        (.boolInd C t f b) δ)
      (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f δ)
      (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) δ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₁))
      (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₂)
      (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .false))) := by
  have hCb := DenTy.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool hb)
  have hCf := DenTy.substTy (.ext hD .bool) hC (denSub_subSingle hD .bool .false)
  have hTy : DenTy G _ (gExtSub (A := gConst D gBool) f₂ (gFalse G) ⋙ PC) :=
    .substTy (.ext hD .bool) hC (.ext hD .bool hθ₂ .false)
  have hP1 : f₂ ⋙ gSubSingle sb ⋙ PC = gExtSub (A := gConst D gBool) f₂ (gFalse G) ⋙ PC :=
    (gSubst_subSingle_ty (gConst D gBool) PC f₂ sb).trans
      (congrArg (fun u ↦ gExtSub (A := gConst D gBool) f₂ u ⋙ PC) hb₂)
  have hP2 : f₂ ⋙ gSubSingle (gFalse D) ⋙ PC =
      gExtSub (A := gConst D gBool) f₂ (gFalse G) ⋙ PC :=
    gSubst_subSingle_ty (gConst D gBool) PC f₂ (gFalse D)
  have hs_f1 := (gBoolInd_subst_eq_branch PC st sf sb f₁).2 hb₁
  have hs_f2 := (gBoolInd_subst_eq_branch PC st sf sb f₂).2 hb₂
  have hmap_eq := gMap_boolSubSingle_heq PC sb (gFalse D) η hb₁ hb₂ hs_f1
  exact sound_eqTmEq_of_heq hG hTy (.map hD hCf hδ (.substTm hD hCf hθ₁ hf))
    (.substTm hD hCf hθ₂ hf) (.resp hD hCb (.boolInd hC ht hf hb) hδ) (.resp hD hCf hf hδ)
    hP2 hP2 hP1 hP2 hmap_eq hs_f2 HEq.rfl HEq.rfl (gResp_boolInd_false PC st sf sb η hb₁ hb₂)

end

end Papers.arxiv_2308_09621
