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

public import Papers.arxiv_2308_09621.TwoDimSoundnessSteps

/-!
# Compound `eqTmEq` Soundness Step Lemmas for 2DTT in `𝒢`

Proves the remaining compound soundness step lemmas for `eqTmEq` substitution, `Π`/`Σ`/`U`
compatibility, `mapEq`, and `resp` rules in the pure groupoid model `𝒢`, completing the helper
suite consumed by `groupoid_sound` in `TwoDimSemantics.lean`.
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

private lemma gSubSingle_lift_ty' {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Γ (θ ⋙ A)) :
    gSubSingle a ⋙ (gLiftSub A θ ⋙ B) = gExtSub θ a ⋙ B :=
  congrArg (· ⋙ B) (gSubSingle_comp_gLiftSub θ a)

private lemma gSubst_subSingle_ty' {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gExtSub θ (gSubstTm a θ) ⋙ B :=
  congrArg (· ⋙ B) (gExtSub_comp θ (𝟭 Δ) a)

private lemma gSubst_subSingle_lift_ty' {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gSubSingle (gSubstTm a θ) ⋙ (gLiftSub A θ ⋙ B) :=
  (gSubst_subSingle_ty' A B θ a).trans (gSubSingle_lift_ty' A B θ (gSubstTm a θ)).symm

private lemma depHom_app_heq' {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {u₁ u₂ v₁ v₂ : DepSection Γ A} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {α : DepHomotopy u₁ v₁} {β : DepHomotopy u₂ v₂} (hαβ : HEq α β) (x : Γ) :
    HEq (α.app x) (β.app x) := by
  subst hu; subst hv; cases hαβ; rfl

private lemma gNatTrans_heq_of_app {Γ Δ : Grpd.{1, 1}} {F₁ F₂ G₁ G₂ : Γ ⥤ Δ}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (η₁ : F₁ ⟶ G₁) (η₂ : F₂ ⟶ G₂)
    (hpt : ∀ x, HEq (η₁.app x) (η₂.app x)) : HEq η₁ η₂ := by
  subst hF; subst hG
  exact heq_of_eq (NatTrans.ext (funext fun x ↦ eq_of_heq (hpt x)))

private lemma gMap_heq_of_natTrans {Γ Δ : Grpd.{1, 1}} (B : Δ ⥤ Grpd.{1, 1})
    {F₁ F₂ G₁ G₂ : Γ ⥤ Δ} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂} (hη : HEq η₁ η₂)
    {u₁ : DepSection Γ (F₁ ⋙ B)} {u₂ : DepSection Γ (F₂ ⋙ B)} (hu : HEq u₁ u₂) :
    HEq (gMap B η₁ u₁) (gMap B η₂ u₂) := by
  subst hF; subst hG; cases hη; cases hu; rfl

private lemma depSec_obj_heq' {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}} (hAB : A = B)
    {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N) (x : Γ) :
    HEq (M.obj x) (N.obj x) := by
  subst hAB; cases hMN; rfl

private lemma eqToHom_left_heq_s {C : Type*} [Category C] {a b c : C}
    (h : a = b) (m : b ⟶ c) : HEq (eqToHom h ≫ m) m := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma depHom_cast_src_heq' {G : Grpd.{1, 1}} {P : G ⥤ Grpd.{1, 1}}
    {s₁ s₁' s₂ : DepSection G P} (h : s₁ = s₁') (α : DepHomotopy s₁ s₂) :
    HEq (h ▸ α : DepHomotopy s₁' s₂) α := by
  subst h; rfl

private lemma gExtSubEq_comp_id_right {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {a₁ : DepSection Γ (θ₁ ⋙ A)} {a₂ a₃ : DepSection Γ (θ₂ ⋙ A)}
    (ha1 : gMap A δ a₁ = a₂)
    (r : DepHomotopy (gMap A δ a₁) a₂) (hr : HEq r (gRefl a₂))
    (q : DepHomotopy (gMap A (𝟙 θ₂) a₂) a₃)
    (q' : DepHomotopy (gMap A δ a₁) a₃) (hq : HEq q q') :
    gExtSubEq δ r ≫ gExtSubEq (𝟙 θ₂) q = gExtSubEq δ q' := by
  have hγ : HEq q' (gTrans (gMapEq A (𝟙 θ₂) r) q) := by
    have h1 : HEq (gMapEq A (𝟙 θ₂) r) (gRefl a₂) := (gMapEq_refl_sub A θ₂ r).trans hr
    have h2 : HEq (gTrans (gMapEq A (𝟙 θ₂) r) q) q := by
      have haux : ∀ {u v : DepSection Γ (θ₂ ⋙ A)} (hu : u = a₂) (hv : v = a₂)
          (m : DepHomotopy u v) (hm : HEq m (gRefl a₂)) (k : DepHomotopy v a₃),
          HEq (gTrans m k) k := by
        intro _ _ hu hv m hm k; subst hu; subst hv; cases hm; exact heq_of_eq (gRefl_trans k)
      exact haux ((gMap_refl A θ₂ (gMap A δ a₁)).trans ha1) (gMap_refl A θ₂ a₂)
        (gMapEq A (𝟙 θ₂) r) h1 q
    exact hq.symm.trans h2.symm
  have haux_tr : ∀ {e : θ₁ ⟶ θ₂} (he : e = δ) (γ : DepHomotopy (gMap A e a₁) a₃)
      (hγ' : HEq γ (gTrans (gMapEq A (𝟙 θ₂) r) q)),
      gExtSubEq δ r ≫ gExtSubEq (𝟙 θ₂) q = gExtSubEq e γ →
      HEq γ q' → gExtSubEq δ r ≫ gExtSubEq (𝟙 θ₂) q = gExtSubEq δ q' := by
    intro e he γ _ htr hqq; subst he; cases hqq; exact htr
  have hcomp : δ ≫ 𝟙 θ₂ = δ := Category.comp_id δ
  let γ : DepHomotopy (gMap A (δ ≫ 𝟙 θ₂) a₁) a₃ :=
    (congrArg (fun u ↦ gMap A u a₁) hcomp).symm ▸ q'
  have hγq : HEq γ q' := depHom_cast_src_heq' (congrArg (fun u ↦ gMap A u a₁) hcomp).symm q'
  exact haux_tr hcomp γ (hγq.trans hγ)
    (gExtSubEq_trans δ (𝟙 θ₂) r q γ (hγq.trans hγ)) hγq

private lemma gExtSubEq_id_left_comp {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {a₁ a₂ : DepSection Γ (θ₁ ⋙ A)} {a₃ : DepSection Γ (θ₂ ⋙ A)}
    (ha2 : gMap A δ a₂ = a₃)
    (q : DepHomotopy (gMap A (𝟙 θ₁) a₁) a₂)
    (r : DepHomotopy (gMap A δ a₂) a₃) (hr : HEq r (gRefl a₃))
    (q' : DepHomotopy (gMap A δ a₁) a₃) (hq : HEq (gMapEq A δ q) q') :
    gExtSubEq (𝟙 θ₁) q ≫ gExtSubEq δ r = gExtSubEq δ q' := by
  have hγ : HEq q' (gTrans (gMapEq A δ q) r) := by
    have h2 : HEq (gTrans (gMapEq A δ q) r) (gMapEq A δ q) := by
      have haux : ∀ {v : DepSection Γ (θ₂ ⋙ A)} (hv : v = a₃)
          (k : DepHomotopy (gMap A δ (gMap A (𝟙 θ₁) a₁)) v)
          (m : DepHomotopy v a₃) (hm : HEq m (gRefl a₃)),
          HEq (gTrans k m) k := by
        intro _ hv k m hm; subst hv; cases hm; exact heq_of_eq (gTrans_refl k)
      exact haux ha2 (gMapEq A δ q) r hr
    exact hq.symm.trans h2.symm
  have haux_tr : ∀ {e : θ₁ ⟶ θ₂} (he : e = δ) (γ : DepHomotopy (gMap A e a₁) a₃)
      (hγ' : HEq γ (gTrans (gMapEq A δ q) r)),
      gExtSubEq (𝟙 θ₁) q ≫ gExtSubEq δ r = gExtSubEq e γ →
      HEq γ q' → gExtSubEq (𝟙 θ₁) q ≫ gExtSubEq δ r = gExtSubEq δ q' := by
    intro e he γ _ htr hqq; subst he; cases hqq; exact htr
  have hcomp : 𝟙 θ₁ ≫ δ = δ := Category.id_comp δ
  let γ : DepHomotopy (gMap A (𝟙 θ₁ ≫ δ) a₁) a₃ :=
    (congrArg (fun u ↦ gMap A u a₁) hcomp).symm ▸ q'
  have hγq : HEq γ q' := depHom_cast_src_heq' (congrArg (fun u ↦ gMap A u a₁) hcomp).symm q'
  exact haux_tr hcomp γ (hγq.trans hγ)
    (gExtSubEq_trans (𝟙 θ₁) δ q r γ (hγq.trans hγ)) hγq

private lemma gExtSubEq_resp_eq_hcomp_gSubSingle {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (a : DepSection Δ A) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    HEq (gExtSubEq δ (gResp A a δ)) (δ ◫ 𝟙 (gSubSingle a)) := by
  refine gNatTrans_heq_of_app (gExtSub_comp θ₁ (𝟭 Δ) a).symm (gExtSub_comp θ₂ (𝟭 Δ) a).symm
    _ _ (fun x ↦ ?_)
  have happ : (δ ◫ 𝟙 (gSubSingle a)).app x = (gSubSingle a).map (δ.app x) :=
    hcomp_id_right_app δ (gSubSingle a) x
  have hbase : ((gExtSubEq δ (gResp A a δ)).app x).base = ((gSubSingle a).map (δ.app x)).base := rfl
  have hfib : HEq ((gExtSubEq δ (gResp A a δ)).app x).fiber
      ((gSubSingle a).map (δ.app x)).fiber := HEq.rfl
  exact (heq_of_eq (GrothendieckHom.ext hbase hfib)).trans (heq_of_eq happ.symm)

private lemma gMap_subEqSingle_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) {a₁ a₂ : DepSection Δ A}
    (β : DepHomotopy a₁ a₂)
    (β' : DepHomotopy (gMap A (𝟙 θ) (gSubstTm a₁ θ)) (gSubstTm a₂ θ))
    (hβ' : HEq β' (gSubstTmEq β θ))
    (M : DepSection Δ (gSubSingle a₁ ⋙ B))
    (M' : DepSection Γ (gExtSub θ (gSubstTm a₁ θ) ⋙ B)) (hM' : HEq M' (gSubstTm M θ)) :
    HEq (gSubstTm (gMap B (gSubEqSingle β) M) θ) (gMap B (gExtSubEq (𝟙 θ) β') M') := by
  have h1 := gMap_subst θ B (gSubEqSingle β) M
  have hf1 : θ ⋙ gSubSingle a₁ = gExtSub θ (gSubstTm a₁ θ) := gExtSub_comp θ (𝟭 Δ) a₁
  have hf2 : θ ⋙ gSubSingle a₂ = gExtSub θ (gSubstTm a₂ θ) := gExtSub_comp θ (𝟭 Δ) a₂
  have hη : HEq (𝟙 θ ◫ gSubEqSingle β) (gExtSubEq (𝟙 θ) β') := by
    refine gNatTrans_heq_of_app hf1 hf2 _ _ (fun x ↦ ?_)
    have happ := hcomp_id_left_app θ (gSubEqSingle β) x
    have hbase : ((𝟙 θ ◫ gSubEqSingle β).app x).base = 𝟙 (θ.obj x) :=
      congrArg GrothendieckHom.base happ
    have hfib : HEq ((𝟙 θ ◫ gSubEqSingle β).app x).fiber ((gExtSubEq (𝟙 θ) β').app x).fiber := by
      have h1f : HEq ((𝟙 θ ◫ gSubEqSingle β).app x).fiber (β.app (θ.obj x)) := by
        rw [happ]; exact eqToHom_left_heq_s _ (β.app (θ.obj x))
      have h2f : HEq (β'.app x) (β.app (θ.obj x)) :=
        depHom_app_heq' (gMap_refl A θ (gSubstTm a₁ θ)) rfl hβ' x
      exact h1f.trans h2f.symm
    exact heq_of_eq (GrothendieckHom.ext hbase hfib)
  exact (heq_of_eq h1).trans (gMap_heq_of_natTrans B hf1 hf2 hη hM'.symm)

private lemma gSubEqSingle_comp_eq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {a₁ a₂ a₃ : DepSection Γ A} (β₁ : DepHomotopy a₁ a₂) (β₂ : DepHomotopy a₂ a₃) :
    gSubEqSingle β₁ ≫ gSubEqSingle β₂ = gSubEqSingle (gTrans β₁ β₂) := by
  ext x
  refine GrothendieckHom.ext (Category.id_comp _) ?_
  have hf1 : ∀ {u v w : A.obj x} (p : u ⟶ v) (q : v ⟶ w),
      HEq ((A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x u) ≫ p) ≫
        (eqToHom (grpd_map_id_obj A x v) ≫ q)) (eqToHom (grpd_map_id_obj A x u) ≫ (p ≫ q)) := by
    intro u v w p q
    have hmap_comp := (A.map (𝟙 x)).map_comp (eqToHom (grpd_map_id_obj A x u)) p
    have hmp := grpd_map_id_map A x p
    have hme : (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x u)) =
        eqToHom (congrArg (A.map (𝟙 x)).obj (grpd_map_id_obj A x u)) :=
      gFunctor_map_eqToHom (A.map (𝟙 x)) _
    have hlhs : (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x u) ≫ p) ≫
        (eqToHom (grpd_map_id_obj A x v) ≫ q) =
        eqToHom (grpd_map_id_obj A x ((A.map (𝟙 x)).obj u)) ≫
          eqToHom (grpd_map_id_obj A x u) ≫ p ≫ q := by
      rw [hmap_comp, hme, hmp, Category.assoc, Category.assoc, Category.assoc]
      have hcancel : eqToHom (grpd_map_id_obj A x v).symm ≫
          (eqToHom (grpd_map_id_obj A x v) ≫ q) = q := by
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rw [hcancel]
    exact (heq_of_eq hlhs).trans (eqToHom_left_heq_s _ _)
  change HEq (eqToHom _ ≫ (A.map (𝟙 x)).map (eqToHom _ ≫ β₁.app x) ≫ (eqToHom _ ≫ β₂.app x))
    (eqToHom _ ≫ (β₁.app x ≫ β₂.app x))
  exact (eqToHom_left_heq_s _ _).trans (hf1 (β₁.app x) (β₂.app x))

/-- Soundness step for `eqTmEq_funext_subst`. -/
theorem sound_eqTmEq_funext_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {f₁ f₂ : RawTm} {α : RawTmEq} {θ : RawSub} {fθ : G ⥤ D} {P : D ⥤ Grpd.{1, 1}}
    {Q : gExt D P ⥤ Grpd.{1, 1}} {sf₁ sf₂ : DepSection D (gPi P Q)}
    {hα : DepHomotopy (gWkApp sf₁) (gWkApp sf₂)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hf₁ : DenTm D (gPi P Q) f₁ sf₁) (hf₂ : DenTm D (gPi P Q) f₂ sf₂)
    (hαd : DenTmEq (gExt D P) Q α hα) :
    SoundProp (.eqTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) θ)
      (.funext (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
        (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ)))
      (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTy Δ (.pi A B) θ)) := by
  have hL : DenTmEq G (fθ ⋙ gPi P Q) _ (gSubstTmEq (gFunext hα) fθ) :=
    .substTmEq hD (.pi hP hQ) hθ hf₁ hf₂ (.funext hP hQ hf₁ hf₂ hαd)
  obtain ⟨sf₁', hsf₁', hdf₁'⟩ := denTm_cast (gPi_subst fθ P Q).symm
    (.substTm hD (.pi hP hQ) hθ hf₁)
  obtain ⟨sf₂', hsf₂', hdf₂'⟩ := denTm_cast (gPi_subst fθ P Q).symm
    (.substTm hD (.pi hP hQ) hθ hf₂)
  have hsubα : DenTmEq (gExt G (fθ ⋙ P)) (gLiftSub P fθ ⋙ Q) _
      (gSubstTmEq hα (gLiftSub P fθ)) :=
    .substTmEq (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ)
      (denTm_wkApp hD hP hQ hf₁) (denTm_wkApp hD hP hQ hf₂) hαd
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast rfl
    (heq_of_eq (gWkApp_subst fθ sf₁ sf₁' hsf₁'))
    (heq_of_eq (gWkApp_subst fθ sf₂ sf₂' hsf₂')) hsubα
  have hR : DenTmEq G (gPi (fθ ⋙ P) (gLiftSub P fθ ⋙ Q)) _ (gFunext hα') :=
    .funext (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      hdf₁' hdf₂' hdα'
  exact sound_eqTmEq_of_heq hG (.substTy hD (.pi hP hQ) hθ)
    (.substTm hD (.pi hP hQ) hθ hf₁) (.substTm hD (.pi hP hQ) hθ hf₂) hL hR
    rfl rfl rfl (gPi_subst fθ P Q) HEq.rfl HEq.rfl hsf₁' hsf₂'
    (gFunext_subst fθ hα hsf₁' hsf₂' hα' hhα')

/-- Soundness step for `eqTmEq_appEq_subst`. -/
theorem sound_eqTmEq_appEq_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {f₁ f₂ a₁ a₂ : RawTm} {α β : RawTmEq} {θ : RawSub} {fθ : G ⥤ D}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sf₁ sf₂ : DepSection D (gPi P Q)} {sa₁ sa₂ : DepSection D P}
    {hα : DepHomotopy sf₁ sf₂} {hβ : DepHomotopy sa₁ sa₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hf₁ : DenTm D (gPi P Q) f₁ sf₁) (hf₂ : DenTm D (gPi P Q) f₂ sf₂)
    (ha₁ : DenTm D P a₁ sa₁) (ha₂ : DenTm D P a₂ sa₂)
    (hαd : DenTmEq D (gPi P Q) α hα) (hβd : DenTmEq D P β hβ) :
    SoundProp (.eqTmEq Γ
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
        (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂)
        (.appEq A B f₁ f₂ a₁ a₂ α β) θ)
      (.appEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
        (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
        (.substTmEq Δ (.pi A B) f₁ f₂ α θ) (.substTmEq Δ A a₁ a₂ β θ))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
          (.substTmEq Δ A a₁ a₂ β θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ)
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ)))) := by
  have hL : DenTmEq G (fθ ⋙ gSubSingle sa₂ ⋙ Q) _ (gSubstTmEq (gAppEq hα hβ) fθ) :=
    .substTmEq hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₂)) hθ
      (.map (.ext hD hP) hQ (denSubEq_subEqSingle hD hP ha₁ ha₂ hβd) (.app hP hQ hf₁ ha₁))
      (.app hP hQ hf₂ ha₂) (.appEq hP hQ hf₁ hf₂ ha₁ ha₂ hαd hβd)
  obtain ⟨sf₁', hsf₁', hdf₁'⟩ := denTm_cast (gPi_subst fθ P Q).symm
    (.substTm hD (.pi hP hQ) hθ hf₁)
  obtain ⟨sf₂', hsf₂', hdf₂'⟩ := denTm_cast (gPi_subst fθ P Q).symm
    (.substTm hD (.pi hP hQ) hθ hf₂)
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gPi_subst fθ P Q).symm hsf₁' hsf₂'
    (.substTmEq hD (.pi hP hQ) hθ hf₁ hf₂ hαd)
  have hR : DenTmEq G (gSubSingle (gSubstTm sa₂ fθ) ⋙ gLiftSub P fθ ⋙ Q) _
      (gAppEq hα' (gSubstTmEq hβ fθ)) :=
    .appEq (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      hdf₁' hdf₂' (.substTm hD hP hθ ha₁) (.substTm hD hP hθ ha₂) hdα'
      (.substTmEq hD hP hθ ha₁ ha₂ hβd)
  obtain ⟨hβ', hhβ', hdβ'⟩ := denTmEq_cast rfl (heq_of_eq (gMap_refl P fθ (gSubstTm sa₁ fθ)))
    HEq.rfl (.substTmEq hD hP hθ ha₁ ha₂ hβd)
  obtain ⟨sM1, hsM1, hdM1⟩ := denTm_cast (gSubst_subSingle_ty' P Q fθ sa₁)
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₁)) hθ (.app hP hQ hf₁ ha₁))
  have hM1 : DenTm G (gExtSub fθ (gSubstTm sa₂ fθ) ⋙ Q) _ (gMap Q (gExtSubEq (𝟙 fθ) hβ') sM1) :=
    .map (.ext hD hP) hQ
      (.extEq hD hP (.refl hθ) (.substTm hD hP hθ ha₁) (.substTm hD hP hθ ha₂) hdβ') hdM1
  have hM2 : DenTm G (fθ ⋙ gSubSingle sa₂ ⋙ Q) _ (gSubstTm (gApp sf₂ sa₂) fθ) :=
    .substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₂)) hθ (.app hP hQ hf₂ ha₂)
  have hTy : DenTy G _ (gExtSub fθ (gSubstTm sa₂ fθ) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ (.substTm hD hP hθ ha₂))
  have hu1 := gMap_subEqSingle_subst Q fθ hβ hβ' hhβ' (gApp sf₁ sa₁) sM1 hsM1
  have hu2 := gMap_hcomp_gLiftSub Q fθ (gSubstTmEq hβ fθ) hβ' hhβ'
    (gApp sf₁' (gSubstTm sa₁ fθ)) sM1 (hsM1.trans (gApp_subst fθ sf₁ sa₁ sf₁' hsf₁'))
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR
    rfl (gSubst_subSingle_ty' P Q fθ sa₂) (gSubst_subSingle_ty' P Q fθ sa₂)
    (gSubSingle_lift_ty' P Q fθ (gSubstTm sa₂ fθ))
    hu1 HEq.rfl hu2 (gApp_subst fθ sf₂ sa₂ sf₂' hsf₂').symm
    (gAppEq_subst fθ hα hβ hsf₁' hsf₂' hα' hhα')

/-- Soundness step for `eqTmEq_pairEq_subst`. -/
theorem sound_eqTmEq_pairEq_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {a₁ a₂ b₁ b₂ : RawTm} {α β : RawTmEq} {θ : RawSub} {fθ : G ⥤ D}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sa₁ sa₂ : DepSection D P} {sb₁ : DepSection D (gSubSingle sa₁ ⋙ Q)}
    {sb₂ : DepSection D (gSubSingle sa₂ ⋙ Q)}
    {hα : DepHomotopy sa₁ sa₂} {hβ : DepHomotopy (gMap Q (gSubEqSingle hα) sb₁) sb₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (ha₁ : DenTm D P a₁ sa₁) (ha₂ : DenTm D P a₂ sa₂)
    (hb₁ : DenTm D (gSubSingle sa₁ ⋙ Q) b₁ sb₁) (hb₂ : DenTm D (gSubSingle sa₂ ⋙ Q) b₂ sb₂)
    (hαd : DenTmEq D P α hα) (hβd : DenTmEq D (gSubSingle sa₂ ⋙ Q) β hβ) :
    SoundProp (.eqTmEq Γ
      (.substTmEq Δ (.sigma A B) (.pair A B a₁ b₁) (.pair A B a₂ b₂)
        (.pairEq A B a₁ a₂ b₁ b₂ α β) θ)
      (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ)
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
        (.substTmEq Δ A a₁ a₂ α θ)
        (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
          (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ β θ))
      (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ)
      (.substTm Δ (.sigma A B) (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ)) := by
  have hL : DenTmEq G (fθ ⋙ gSigma P Q) _ (gSubstTmEq (gPairEq hα hβ) fθ) :=
    .substTmEq hD (.sigma hP hQ) hθ (.pair hP hQ ha₁ hb₁) (.pair hP hQ ha₂ hb₂)
      (.pairEq hP hQ ha₁ ha₂ hb₁ hb₂ hαd hβd)
  obtain ⟨sb₁', hsb₁', hdb₁'⟩ := denTm_cast (gSubst_subSingle_lift_ty' P Q fθ sa₁)
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₁)) hθ hb₁)
  obtain ⟨sb₂', hsb₂', hdb₂'⟩ := denTm_cast (gSubst_subSingle_lift_ty' P Q fθ sa₂)
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₂)) hθ hb₂)
  obtain ⟨hα', hhα', _⟩ := denTmEq_cast rfl (heq_of_eq (gMap_refl P fθ (gSubstTm sa₁ fθ)))
    HEq.rfl (.substTmEq hD hP hθ ha₁ ha₂ hαd)
  obtain ⟨sb₁_e, hsb₁_e, _⟩ := denTm_cast (gSubst_subSingle_ty' P Q fθ sa₁)
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₁)) hθ hb₁)
  have hsrc : HEq (gMap (gLiftSub P fθ ⋙ Q) (gSubEqSingle (gSubstTmEq hα fθ)) sb₁')
      (gSubstTm (gMap Q (gSubEqSingle hα) sb₁) fθ) :=
    (gMap_hcomp_gLiftSub Q fθ (gSubstTmEq hα fθ) hα' hhα' sb₁' sb₁_e
      (hsb₁_e.trans hsb₁'.symm)).trans
      (gMap_subEqSingle_subst Q fθ hα hα' hhα' sb₁ sb₁_e hsb₁_e).symm
  obtain ⟨hβ', hhβ', hdβ'⟩ := denTmEq_cast (gSubst_subSingle_lift_ty' P Q fθ sa₂) hsrc hsb₂'
    (.substTmEq hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha₂)) hθ
      (.map (.ext hD hP) hQ (denSubEq_subEqSingle hD hP ha₁ ha₂ hαd) hb₁) hb₂ hβd)
  have hR : DenTmEq G (gSigma (fθ ⋙ P) (gLiftSub P fθ ⋙ Q)) _
      (gPairEq (gSubstTmEq hα fθ) hβ') :=
    .pairEq (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      (.substTm hD hP hθ ha₁) (.substTm hD hP hθ ha₂) hdb₁' hdb₂'
      (.substTmEq hD hP hθ ha₁ ha₂ hαd) hdβ'
  exact sound_eqTmEq_of_heq hG (.substTy hD (.sigma hP hQ) hθ)
    (.substTm hD (.sigma hP hQ) hθ (.pair hP hQ ha₁ hb₁))
    (.substTm hD (.sigma hP hQ) hθ (.pair hP hQ ha₂ hb₂)) hL hR
    rfl rfl rfl (gSigma_subst fθ P Q) HEq.rfl HEq.rfl
    (gPair_subst fθ sa₁ sb₁ sb₁' hsb₁').symm (gPair_subst fθ sa₂ sb₂ sb₂' hsb₂').symm
    (gPairEq_subst fθ hα sb₁ sb₂ hβ sb₁' hsb₁' sb₂' hsb₂' hβ' hhβ')

/-- Soundness step for `eqTmEq_fstEq_subst`. -/
theorem sound_eqTmEq_fstEq_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {p₁ p₂ : RawTm} {α : RawTmEq} {θ : RawSub} {fθ : G ⥤ D}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sp₁ sp₂ : DepSection D (gSigma P Q)} {hα : DepHomotopy sp₁ sp₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hp₁ : DenTm D (gSigma P Q) p₁ sp₁) (hp₂ : DenTm D (gSigma P Q) p₂ sp₂)
    (hαd : DenTmEq D (gSigma P Q) α hα) :
    SoundProp (.eqTmEq Γ (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ)
      (.fstEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
        (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
      (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.substTy Δ A θ)) := by
  have hL : DenTmEq G (fθ ⋙ P) _ (gSubstTmEq (gFstEq hα) fθ) :=
    .substTmEq hD hP hθ (.fst hP hQ hp₁) (.fst hP hQ hp₂) (.fstEq hP hQ hp₁ hp₂ hαd)
  obtain ⟨sp₁', hsp₁', hdp₁'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ hp₁)
  obtain ⟨sp₂', hsp₂', hdp₂'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ hp₂)
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gSigma_subst fθ P Q).symm hsp₁' hsp₂'
    (.substTmEq hD (.sigma hP hQ) hθ hp₁ hp₂ hαd)
  have hR : DenTmEq G (fθ ⋙ P) _ (gFstEq hα') :=
    .fstEq (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      hdp₁' hdp₂' hdα'
  exact sound_eqTmEq_of_heq hG (.substTy hD hP hθ)
    (.substTm hD hP hθ (.fst hP hQ hp₁)) (.substTm hD hP hθ (.fst hP hQ hp₂)) hL hR
    rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (gFst_subst fθ sp₁ sp₁' hsp₁').symm)
    (heq_of_eq (gFst_subst fθ sp₂ sp₂' hsp₂').symm)
    (gFstEq_subst fθ hα hsp₁' hsp₂' hα' hhα')

/-- Soundness step for `eqTmEq_sndEq_subst`. -/
theorem sound_eqTmEq_sndEq_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {p₁ p₂ : RawTm} {α : RawTmEq} {θ : RawSub} {fθ : G ⥤ D}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sp₁ sp₂ : DepSection D (gSigma P Q)} {hα : DepHomotopy sp₁ sp₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hp₁ : DenTm D (gSigma P Q) p₁ sp₁) (hp₂ : DenTm D (gSigma P Q) p₂ sp₂)
    (hαd : DenTmEq D (gSigma P Q) α hα) :
    SoundProp (.eqTmEq Γ
      (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂)))
        (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
          (.snd A B p₁))
        (.snd A B p₂) (.sndEq A B p₁ p₂ α) θ)
      (.sndEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
        (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
        (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
      (.map (.ext Δ A) B
        (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
          (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B p₂) θ)
      (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ)))) := by
  have hL : DenTmEq G (fθ ⋙ gSubSingle (gFst sp₂) ⋙ Q) _ (gSubstTmEq (gSndEq hα) fθ) :=
    .substTmEq hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP (.fst hP hQ hp₂))) hθ
      (.map (.ext hD hP) hQ
        (denSubEq_subEqSingle hD hP (.fst hP hQ hp₁) (.fst hP hQ hp₂) (.fstEq hP hQ hp₁ hp₂ hαd))
        (.snd hP hQ hp₁))
      (.snd hP hQ hp₂) (.sndEq hP hQ hp₁ hp₂ hαd)
  obtain ⟨sp₁', hsp₁', hdp₁'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ hp₁)
  obtain ⟨sp₂', hsp₂', hdp₂'⟩ := denTm_cast (gSigma_subst fθ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ hp₂)
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gSigma_subst fθ P Q).symm hsp₁' hsp₂'
    (.substTmEq hD (.sigma hP hQ) hθ hp₁ hp₂ hαd)
  have hR : DenTmEq G (gSubSingle (gFst sp₂') ⋙ gLiftSub P fθ ⋙ Q) _ (gSndEq hα') :=
    .sndEq (.substTy hD hP hθ) (.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ))
      hdp₁' hdp₂' hdα'
  obtain ⟨hfst_eq', hhfst_eq', hdfst_eq'⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_refl P fθ (gSubstTm (gFst sp₁) fθ))) HEq.rfl
    (.substTmEq hD hP hθ (.fst hP hQ hp₁) (.fst hP hQ hp₂) (.fstEq hP hQ hp₁ hp₂ hαd))
  obtain ⟨sM1, hsM1, hdM1⟩ := denTm_cast (gSubst_subSingle_ty' P Q fθ (gFst sp₁))
    (.substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP (.fst hP hQ hp₁))) hθ
      (.snd hP hQ hp₁))
  have hM1 : DenTm G (gExtSub fθ (gSubstTm (gFst sp₂) fθ) ⋙ Q) _
      (gMap Q (gExtSubEq (𝟙 fθ) hfst_eq') sM1) :=
    .map (.ext hD hP) hQ
      (.extEq hD hP (.refl hθ) (.substTm hD hP hθ (.fst hP hQ hp₁))
        (.substTm hD hP hθ (.fst hP hQ hp₂)) hdfst_eq') hdM1
  have hM2 : DenTm G (fθ ⋙ gSubSingle (gFst sp₂) ⋙ Q) _ (gSubstTm (gSnd sp₂) fθ) :=
    .substTm hD (.substTy (.ext hD hP) hQ (denSub_subSingle hD hP (.fst hP hQ hp₂))) hθ
      (.snd hP hQ hp₂)
  have hTy : DenTy G _ (gExtSub fθ (gSubstTm (gFst sp₂) fθ) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ (.substTm hD hP hθ (.fst hP hQ hp₂)))
  have hfst1 : gFst sp₁' = gSubstTm (gFst sp₁) fθ := (gFst_subst fθ sp₁ sp₁' hsp₁').symm
  have hfst2 : gFst sp₂' = gSubstTm (gFst sp₂) fθ := (gFst_subst fθ sp₂ sp₂' hsp₂').symm
  have hP2 : gSubSingle (gFst sp₂') ⋙ gLiftSub P fθ ⋙ Q =
      gExtSub fθ (gSubstTm (gFst sp₂) fθ) ⋙ Q :=
    (gSubSingle_lift_ty' P Q fθ (gFst sp₂')).trans
      (congrArg (fun u ↦ gExtSub fθ u ⋙ Q) hfst2)
  have hu1 := gMap_subEqSingle_subst Q fθ (gFstEq hα) hfst_eq' hhfst_eq' (gSnd sp₁) sM1 hsM1
  have hu2 : HEq (gMap (gLiftSub P fθ ⋙ Q) (gSubEqSingle (gFstEq hα')) (gSnd sp₁'))
      (gMap Q (gExtSubEq (𝟙 fθ) hfst_eq') sM1) := by
    have haux : ∀ {u₁ u₂ : DepSection G (fθ ⋙ P)} (hu1 : u₁ = gSubstTm (gFst sp₁) fθ)
        (hu2 : u₂ = gSubstTm (gFst sp₂) fθ) (γ : DepHomotopy u₁ u₂)
        (hγ : HEq γ (gSubstTmEq (gFstEq hα) fθ))
        (v : DepSection G (gSubSingle u₁ ⋙ gLiftSub P fθ ⋙ Q)) (hv : HEq v sM1),
        HEq (gMap (gLiftSub P fθ ⋙ Q) (gSubEqSingle γ) v)
          (gMap Q (gExtSubEq (𝟙 fθ) hfst_eq') sM1) := by
      intro _ _ hu1 hu2 γ hγ v hv; subst hu1; subst hu2; cases hγ
      exact gMap_hcomp_gLiftSub Q fθ (gSubstTmEq (gFstEq hα) fθ) hfst_eq' hhfst_eq' v sM1 hv.symm
    exact haux hfst1 hfst2 (gFstEq hα') (gFstEq_subst fθ hα hsp₁' hsp₂' hα' hhα').symm (gSnd sp₁')
      ((gSnd_subst fθ sp₁ sp₁' hsp₁').symm.trans hsM1.symm)
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR
    rfl (gSubst_subSingle_ty' P Q fθ (gFst sp₂)) (gSubst_subSingle_ty' P Q fθ (gFst sp₂)) hP2
    hu1 HEq.rfl hu2 (gSnd_subst fθ sp₂ sp₂' hsp₂').symm
    (gSndEq_subst fθ hα hsp₁' hsp₂' hα' hhα')

/-- Soundness step for `eqTmEq_ua_subst`. -/
theorem sound_eqTmEq_ua_subst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx}
    {a b f g fg gf : RawTm} {θ : RawSub} {fθ : G ⥤ D}
    {sa sb : DepSection D (gConst D gUnivGrpd)}
    {sf : DepSection D (gPi (gEl sa) (gWk D (gEl sa) ⋙ gEl sb))}
    {sg : DepSection D (gPi (gEl sb) (gWk D (gEl sb) ⋙ gEl sa))}
    {R₁ R₂ : D ⥤ Grpd.{1, 1}} {sfg : DepSection D R₁} {sgf : DepSection D R₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hθ : DenSub G D θ fθ)
    (ha : DenTm D (gConst D gUnivGrpd) a sa) (hb : DenTm D (gConst D gUnivGrpd) b sb)
    (hf : DenTm D (gPi (gEl sa) (gWk D (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm D (gPi (gEl sb) (gWk D (gEl sb) ⋙ gEl sa)) g sg)
    (hR₁ : DenTy D (uaRightInvTy Δ a b f g) R₁) (hfg : DenTm D R₁ fg sfg)
    (hR₂ : DenTy D (uaLeftInvTy Δ a b f g) R₂) (hgf : DenTm D R₂ gf sgf) :
    SoundProp (.eqTmEq Γ (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ)
      (.ua (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
        (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ)
        (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)
        (.substTm Δ (uaRightInvTy Δ a b f g) fg θ)
        (.substTm Δ (uaLeftInvTy Δ a b f g) gf θ))
      (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) .univ) := by
  have h1 := uaRightInv_extract hD ha hb hf hg hR₁ hfg
  have h2 := uaRightInv_extract hD hb ha hg hf hR₂ hgf
  have hL : DenTmEq G (fθ ⋙ gConst D gUnivGrpd) _ (gSubstTmEq (gUa sf sg h1 h2) fθ) :=
    .substTmEq hD .univ hθ ha hb (.ua (fg := fg) (gf := gf) ha hb hf hg h1 h2)
  have hpi_ab : fθ ⋙ gPi (gEl sa) (gWk D (gEl sa) ⋙ gEl sb) =
      gPi (gEl (gSubstTm sa fθ)) (gWk G (gEl (gSubstTm sa fθ)) ⋙ gEl (gSubstTm sb fθ)) := by
    have h1 := (gPi_subst fθ (gEl sa) (gWk D (gEl sa) ⋙ gEl sb)).symm
    have h2 : gLiftSub (gEl sa) fθ ⋙ gWk D (gEl sa) ⋙ gEl sb =
        gWk G (fθ ⋙ gEl sa) ⋙ (fθ ⋙ gEl sb) :=
      congrArg (· ⋙ gEl sb) (gLiftSub_comp_gWk (gEl sa) fθ)
    have h3 : gPi (fθ ⋙ gEl sa) (gLiftSub (gEl sa) fθ ⋙ gWk D (gEl sa) ⋙ gEl sb) =
        gPi (fθ ⋙ gEl sa) (gWk G (fθ ⋙ gEl sa) ⋙ (fθ ⋙ gEl sb)) :=
      congrArg (gPi (fθ ⋙ gEl sa)) h2
    have haux : ∀ {A₁ A₂ B₁ B₂ : G ⥤ Grpd.{1, 1}} (hA : A₁ = A₂) (hB : B₁ = B₂),
        gPi A₁ (gWk G A₁ ⋙ B₁) = gPi A₂ (gWk G A₂ ⋙ B₂) := by
      intro _ _ _ _ hA hB; subst hA; subst hB; rfl
    exact h1.trans (h3.trans (haux (gEl_subst fθ sa).symm (gEl_subst fθ sb).symm))
  have hpi_ba : fθ ⋙ gPi (gEl sb) (gWk D (gEl sb) ⋙ gEl sa) =
      gPi (gEl (gSubstTm sb fθ)) (gWk G (gEl (gSubstTm sb fθ)) ⋙ gEl (gSubstTm sa fθ)) := by
    have h1 := (gPi_subst fθ (gEl sb) (gWk D (gEl sb) ⋙ gEl sa)).symm
    have h2 : gLiftSub (gEl sb) fθ ⋙ gWk D (gEl sb) ⋙ gEl sa =
        gWk G (fθ ⋙ gEl sb) ⋙ (fθ ⋙ gEl sa) :=
      congrArg (· ⋙ gEl sa) (gLiftSub_comp_gWk (gEl sb) fθ)
    have h3 : gPi (fθ ⋙ gEl sb) (gLiftSub (gEl sb) fθ ⋙ gWk D (gEl sb) ⋙ gEl sa) =
        gPi (fθ ⋙ gEl sb) (gWk G (fθ ⋙ gEl sb) ⋙ (fθ ⋙ gEl sa)) :=
      congrArg (gPi (fθ ⋙ gEl sb)) h2
    have haux : ∀ {A₁ A₂ B₁ B₂ : G ⥤ Grpd.{1, 1}} (hA : A₁ = A₂) (hB : B₁ = B₂),
        gPi A₁ (gWk G A₁ ⋙ B₁) = gPi A₂ (gWk G A₂ ⋙ B₂) := by
      intro _ _ _ _ hA hB; subst hA; subst hB; rfl
    exact h1.trans (h3.trans (haux (gEl_subst fθ sb).symm (gEl_subst fθ sa).symm))
  obtain ⟨sf', hsf', hdf'⟩ := denTm_cast hpi_ab
    (.substTm hD (denTy_arrTy hD (.el ha) (.el hb)) hθ hf)
  obtain ⟨sg', hsg', hdg'⟩ := denTm_cast hpi_ba
    (.substTm hD (denTy_arrTy hD (.el hb) (.el ha)) hθ hg)
  have heq_conj : ∀ {X Y : Grpd.{1, 1}} (m : X ⟶ Y),
      m = eqToHom rfl ≫ m ≫ eqToHom rfl := fun m ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hP_ba : ∀ x, gFiber (gWk G (gEl (gSubstTm sb fθ)) ⋙ gEl (gSubstTm sa fθ)) x =
      gFiber (gWk D (gEl sb) ⋙ gEl sa) (fθ.obj x) := fun x ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
      ((gEl (gSubstTm sa fθ)).map_id x).trans (((gEl sa).map_id (fθ.obj x)).symm.trans
        (heq_conj ((gEl sa).map (𝟙 (fθ.obj x))))))
  have hP_ab : ∀ x, gFiber (gWk G (gEl (gSubstTm sa fθ)) ⋙ gEl (gSubstTm sb fθ)) x =
      gFiber (gWk D (gEl sa) ⋙ gEl sb) (fθ.obj x) := fun x ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
      ((gEl (gSubstTm sb fθ)).map_id x).trans (((gEl sb).map_id (fθ.obj x)).symm.trans
        (heq_conj ((gEl sb).map (𝟙 (fθ.obj x))))))
  have h1' : ∀ (x : G) (v : ((gSubstTm sb fθ).obj x).carrier),
      ((sf'.obj x).obj (Discrete.mk (ULift.up
        (((sg'.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v := by
    intro x v
    have hfo : HEq (sf'.obj x) (sf.obj (fθ.obj x)) :=
      depSec_obj_heq' hpi_ab.symm hsf' x
    have hgo : HEq (sg'.obj x) (sg.obj (fθ.obj x)) :=
      depSec_obj_heq' hpi_ba.symm hsg' x
    have haux : ∀ {P₁ P₂ : ((gEl (gSubstTm sb fθ)).obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {u₁ : DepSection _ P₁} {u₂ : DepSection _ P₂} (hu : HEq u₁ u₂)
        (w : (gEl (gSubstTm sb fθ)).obj x), HEq (u₁.obj w) (u₂.obj w) := by
      intro _ _ hP _ _ hu _; subst hP; cases hu; rfl
    have haux2 : ∀ {P₁ P₂ : ((gEl (gSubstTm sa fθ)).obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {u₁ : DepSection _ P₁} {u₂ : DepSection _ P₂} (hu : HEq u₁ u₂)
        (w : (gEl (gSubstTm sa fθ)).obj x), HEq (u₁.obj w) (u₂.obj w) := by
      intro _ _ hP _ _ hu _; subst hP; cases hu; rfl
    have hgv : (sg'.obj x).obj (Discrete.mk (ULift.up v)) =
        (sg.obj (fθ.obj x)).obj (Discrete.mk (ULift.up v)) :=
      eq_of_heq (haux (hP_ba x) hgo (Discrete.mk (ULift.up v)))
    have he1 := eq_of_heq (haux2 (hP_ab x) hfo ((sg'.obj x).obj (Discrete.mk (ULift.up v))))
    have hcong : ∀ {u₁ u₂ : (gEl sa).obj (fθ.obj x)}, u₁ = u₂ →
        ((sf.obj (fθ.obj x)).obj u₁).as.down = ((sf.obj (fθ.obj x)).obj u₂).as.down :=
      fun h ↦ by subst h; rfl
    exact ((congrArg (fun z : (gEl sb).obj (fθ.obj x) ↦ z.as.down) he1).trans
      (hcong hgv)).trans (h1 (fθ.obj x) v)
  have h2' : ∀ (x : G) (u : ((gSubstTm sa fθ).obj x).carrier),
      ((sg'.obj x).obj (Discrete.mk (ULift.up
        (((sf'.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u := by
    intro x u
    have hfo : HEq (sf'.obj x) (sf.obj (fθ.obj x)) :=
      depSec_obj_heq' hpi_ab.symm hsf' x
    have hgo : HEq (sg'.obj x) (sg.obj (fθ.obj x)) :=
      depSec_obj_heq' hpi_ba.symm hsg' x
    have haux : ∀ {P₁ P₂ : ((gEl (gSubstTm sa fθ)).obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {u₁ : DepSection _ P₁} {u₂ : DepSection _ P₂} (hu : HEq u₁ u₂)
        (w : (gEl (gSubstTm sa fθ)).obj x), HEq (u₁.obj w) (u₂.obj w) := by
      intro _ _ hP _ _ hu _; subst hP; cases hu; rfl
    have haux2 : ∀ {P₁ P₂ : ((gEl (gSubstTm sb fθ)).obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {u₁ : DepSection _ P₁} {u₂ : DepSection _ P₂} (hu : HEq u₁ u₂)
        (w : (gEl (gSubstTm sb fθ)).obj x), HEq (u₁.obj w) (u₂.obj w) := by
      intro _ _ hP _ _ hu _; subst hP; cases hu; rfl
    have hfu : (sf'.obj x).obj (Discrete.mk (ULift.up u)) =
        (sf.obj (fθ.obj x)).obj (Discrete.mk (ULift.up u)) :=
      eq_of_heq (haux (hP_ab x) hfo (Discrete.mk (ULift.up u)))
    have he1 := eq_of_heq (haux2 (hP_ba x) hgo ((sf'.obj x).obj (Discrete.mk (ULift.up u))))
    have hcong : ∀ {u₁ u₂ : (gEl sb).obj (fθ.obj x)}, u₁ = u₂ →
        ((sg.obj (fθ.obj x)).obj u₁).as.down = ((sg.obj (fθ.obj x)).obj u₂).as.down :=
      fun h ↦ by subst h; rfl
    exact ((congrArg (fun z : (gEl sa).obj (fθ.obj x) ↦ z.as.down) he1).trans
      (hcong hfu)).trans (h2 (fθ.obj x) u)
  have hR : DenTmEq G (gConst G gUnivGrpd)
      (.ua (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
        (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ)
        (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)
        (.substTm Δ (uaRightInvTy Δ a b f g) fg θ)
        (.substTm Δ (uaLeftInvTy Δ a b f g) gf θ))
      (gUa sf' sg' h1' h2') :=
    .ua (.substTm hD .univ hθ ha) (.substTm hD .univ hθ hb) hdf' hdg' h1' h2'
  exact sound_eqTmEq_of_heq hG .univ (.substTm hD .univ hθ ha) (.substTm hD .univ hθ hb)
    hL hR rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (gUa_subst fθ sf sg h1 h2 sf' hsf' sg' h1' h2'))

/-- Soundness step for `eqTmEq_appEq_mapEq_pi`. -/
theorem sound_eqTmEq_appEq_mapEq_pi {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {f₁ f₂ a₁ a₂ : RawTm} {α β : RawTmEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {fsub₁ fsub₂ : G ⥤ D} {η : fsub₁ ⟶ fsub₂}
    {sf₁ sf₂ : DepSection G (fsub₁ ⋙ gPi P Q)} {hα : DepHomotopy sf₁ sf₂}
    {sa₁ sa₂ : DepSection G (fsub₂ ⋙ P)} {hβ : DepHomotopy sa₁ sa₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hθ₁ : DenSub G D θ₁ fsub₁) (hθ₂ : DenSub G D θ₂ fsub₂) (hδ : DenSubEq G D δ η)
    (hf₁ : DenTm G (fsub₁ ⋙ gPi P Q) f₁ sf₁) (hf₂ : DenTm G (fsub₁ ⋙ gPi P Q) f₂ sf₂)
    (hαd : DenTmEq G (fsub₁ ⋙ gPi P Q) α hα)
    (ha₁ : DenTm G (fsub₂ ⋙ P) a₁ sa₁) (ha₂ : DenTm G (fsub₂ ⋙ P) a₂ sa₂)
    (hβd : DenTmEq G (fsub₂ ⋙ P) β hβ) :
    SoundProp (.eqTmEq Γ
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂
        (.mapEq Δ (.pi A B) δ f₁ f₂ α) β)
      (.mapEq (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₂) a₂ δ (.refl a₂))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁) (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
            (.mapEq Δ A (.symm δ) a₁ a₂ β))
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f₁ (.map Δ A (.symm δ) a₁)))
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₂ (.map Δ A (.symm δ) a₂))
        (.appEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₁ f₂ (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
          α (.mapEq Δ A (.symm δ) a₁ a₂ β)))
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₁) a₂ δ β)
        (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          f₁ (.map Δ A (.symm δ) a₁)))
      (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ f₂) a₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂))) := by
  have hA1 := DenTy.substTy hD hP hθ₁
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB1 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₁)
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  obtain ⟨sf₁', hsf₁', hdf₁'⟩ := denTm_cast (gPi_subst fsub₁ P Q).symm hf₁
  obtain ⟨sf₂', hsf₂', hdf₂'⟩ := denTm_cast (gPi_subst fsub₁ P Q).symm hf₂
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gPi_subst fsub₁ P Q).symm hsf₁' hsf₂' hαd
  obtain ⟨g₁, hg₁, hdg₁⟩ := denTm_cast (gPi_subst fsub₂ P Q).symm (.map hD (.pi hP hQ) hδ hf₁)
  obtain ⟨g₂, hg₂, hdg₂⟩ := denTm_cast (gPi_subst fsub₂ P Q).symm (.map hD (.pi hP hQ) hδ hf₂)
  obtain ⟨mα, hmα, hdmα⟩ := denTmEq_cast (gPi_subst fsub₂ P Q).symm hg₁ hg₂
    (.mapEq hD (.pi hP hQ) hδ hf₁ hf₂ hαd)
  have hL : DenTmEq G (gSubSingle sa₂ ⋙ gLiftSub P fsub₂ ⋙ Q) _ (gAppEq mα hβ) :=
    .appEq hA2 hB2 hdg₁ hdg₂ ha₁ ha₂ hdmα hβd
  have hma₁ := DenTm.map hD hP (.symm hδ) ha₁
  have hma₂ := DenTm.map hD hP (.symm hδ) ha₂
  have hmβ := DenTmEq.mapEq hD hP (.symm hδ) ha₁ ha₂ hβd
  obtain ⟨r₂, hr₂, hdr₂⟩ := denTmEq_cast rfl (heq_of_eq (gMap_symm_cancel P η sa₂)) HEq.rfl
    (.refl ha₂)
  obtain ⟨hβ_ext, hhβ_ext, hdβ_ext⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_symm_cancel P η sa₁)) HEq.rfl hβd
  obtain ⟨s₁_rhs, hs₁_rhs, hds₁_rhs⟩ := denTm_cast (gSubSingle_lift_ty' P Q fsub₁ _)
    (.map (.ext hG hA1) hB1 (denSubEq_subEqSingle hG hA1 hma₁ hma₂ hmβ)
      (.app hA1 hB1 hdf₁' hma₁))
  obtain ⟨s₂_rhs, hs₂_rhs, hds₂_rhs⟩ := denTm_cast (gSubSingle_lift_ty' P Q fsub₁ _)
    (.app hA1 hB1 hdf₂' hma₂)
  obtain ⟨γ, hγ, hdγ⟩ := denTmEq_cast (gSubSingle_lift_ty' P Q fsub₁ _) hs₁_rhs hs₂_rhs
    (.appEq hA1 hB1 hdf₁' hdf₂' hma₁ hma₂ hdα' hmβ)
  have hR : DenTmEq G (gExtSub fsub₂ sa₂ ⋙ Q) _ (gMapEq Q (gExtSubEq η r₂) γ) :=
    .mapEq (.ext hD hP) hQ (.extEq hD hP hδ hma₂ ha₂ hdr₂) hds₁_rhs hds₂_rhs hdγ
  obtain ⟨s₁_m, hs₁_m, hds₁_m⟩ := denTm_cast (gSubSingle_lift_ty' P Q fsub₁ _)
    (.app hA1 hB1 hdf₁' hma₁)
  have hM1 : DenTm G (gExtSub fsub₂ sa₂ ⋙ Q) _ (gMap Q (gExtSubEq η hβ_ext) s₁_m) :=
    .map (.ext hD hP) hQ (.extEq hD hP hδ hma₁ ha₂ hdβ_ext) hds₁_m
  have hM2 : DenTm G (gSubSingle sa₂ ⋙ gLiftSub P fsub₂ ⋙ Q) _ (gApp g₂ sa₂) :=
    .app hA2 hB2 hdg₂ ha₂
  have hTy : DenTy G _ (gExtSub fsub₂ sa₂ ⋙ Q) := .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ ha₂)
  -- Match LHS source with `gMap Q (gExtSubEq η hβ_ext) s₁_m`
  obtain ⟨r₁, hr₁, _⟩ := denTmEq_cast rfl (heq_of_eq (gMap_symm_cancel P η sa₁)) HEq.rfl (.refl ha₁)
  obtain ⟨hβ_id, hhβ_id, _⟩ := denTmEq_cast rfl (heq_of_eq (gMap_refl P fsub₂ sa₁)) HEq.rfl hβd
  have hga1 : HEq (gApp g₁ sa₁) (gMap Q (gExtSubEq η r₁) s₁_m) := by
    have hbase := gMap_pi_app η sf₁ sa₁ sf₁' hsf₁' g₁ hg₁ r₁ hr₁
    have hty1 : gExtSub fsub₁ (gMap P (gSubEqSymm η) sa₁) ⋙ Q =
        gSubSingle (gMap P (gSubEqSymm η) sa₁) ⋙ gLiftSub P fsub₁ ⋙ Q :=
      (gSubSingle_lift_ty' P Q fsub₁ _).symm
    have hsm_eq : s₁_m = hty1 ▸ gSubstTm (gApp sf₁' (gMap P (gSubEqSymm η) sa₁)) (𝟭 G) := by
      apply eq_of_heq
      exact hs₁_m.trans (by
        have haux : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (h : R₁ = R₂) (u : DepSection G R₂),
            HEq u (h ▸ u : DepSection G R₁) := by intro _ _ h _; subst h; rfl
        exact haux hty1 _)
    exact hbase.trans (by subst hsm_eq; rfl)
  have hu1 : HEq (gMap (gLiftSub P fsub₂ ⋙ Q) (gSubEqSingle hβ) (gApp g₁ sa₁))
      (gMap Q (gExtSubEq η hβ_ext) s₁_m) := by
    have h1 := gMap_hcomp_gLiftSub Q fsub₂ hβ hβ_id hhβ_id (gApp g₁ sa₁)
      (gMap Q (gExtSubEq η r₁) s₁_m) hga1.symm
    have h2 : gMap Q (gExtSubEq (𝟙 fsub₂) hβ_id) (gMap Q (gExtSubEq η r₁) s₁_m) =
        gMap Q (gExtSubEq η r₁ ≫ gExtSubEq (𝟙 fsub₂) hβ_id) s₁_m :=
      (gMap_trans Q (gExtSubEq η r₁) (gExtSubEq (𝟙 fsub₂) hβ_id) s₁_m).symm
    have hcomp : gExtSubEq η r₁ ≫ gExtSubEq (𝟙 fsub₂) hβ_id = gExtSubEq η hβ_ext :=
      gExtSubEq_comp_id_right η (gMap_symm_cancel P η sa₁) r₁ hr₁ hβ_id hβ_ext
        (hhβ_id.trans hhβ_ext.symm)
    exact h1.trans (heq_of_eq (h2.trans (congrArg (fun u ↦ gMap Q u s₁_m) hcomp)))
  -- Match RHS source with `gMap Q (gExtSubEq η hβ_ext) s₁_m`
  obtain ⟨mβ_id, hmβ_id, _⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_refl P fsub₁ (gMap P (gSubEqSymm η) sa₁))) HEq.rfl hmβ
  have hu2 : HEq (gMap Q (gExtSubEq η r₂) s₁_rhs) (gMap Q (gExtSubEq η hβ_ext) s₁_m) := by
    have hs1_eq : s₁_rhs = gMap Q (gExtSubEq (𝟙 fsub₁) mβ_id) s₁_m :=
      eq_of_heq (hs₁_rhs.trans (gMap_hcomp_gLiftSub Q fsub₁ (gMapEq P (gSubEqSymm η) hβ)
        mβ_id hmβ_id _ s₁_m hs₁_m))
    have h2 : gMap Q (gExtSubEq η r₂) (gMap Q (gExtSubEq (𝟙 fsub₁) mβ_id) s₁_m) =
        gMap Q (gExtSubEq (𝟙 fsub₁) mβ_id ≫ gExtSubEq η r₂) s₁_m :=
      (gMap_trans Q (gExtSubEq (𝟙 fsub₁) mβ_id) (gExtSubEq η r₂) s₁_m).symm
    have hmap_mβ : HEq (gMapEq P η mβ_id) hβ_ext := by
      have h1 : HEq (gMapEq P η mβ_id) (gMapEq P η (gMapEq P (gSubEqSymm η) hβ)) := by
        have haux : ∀ {u : DepSection G (fsub₁ ⋙ P)} (hu : u = gMap P (gSubEqSymm η) sa₁)
            (m : DepHomotopy u (gMap P (gSubEqSymm η) sa₂))
            (hm : HEq m (gMapEq P (gSubEqSymm η) hβ)),
            HEq (gMapEq P η m) (gMapEq P η (gMapEq P (gSubEqSymm η) hβ)) := by
          intro _ hu _ hm; subst hu; cases hm; rfl
        exact haux (gMap_refl P fsub₁ _) mβ_id hmβ_id
      have hcanc : HEq (gMapEq P η (gMapEq P (gSubEqSymm η) hβ)) hβ := by
        have hauxg : ∀ {e : fsub₂ ⟶ fsub₂} (he : e = 𝟙 fsub₂), HEq (gMapEq P e hβ) hβ := by
          intro e he; subst he; exact gMapEq_refl_sub P fsub₂ hβ
        exact (gMapEq_trans_sub P (gSubEqSymm η) η hβ).symm.trans (hauxg (gSubEqSymm_trans η))
      exact h1.trans (hcanc.trans hhβ_ext.symm)
    have hcomp : gExtSubEq (𝟙 fsub₁) mβ_id ≫ gExtSubEq η r₂ = gExtSubEq η hβ_ext :=
      gExtSubEq_id_left_comp η (gMap_symm_cancel P η sa₂) mβ_id r₂ hr₂ hβ_ext hmap_mβ
    exact heq_of_eq (by rw [hs1_eq, h2, hcomp])
  -- Match RHS target `gMap Q (gExtSubEq η r₂) s₂_rhs` with `gApp g₂ sa₂`
  have hv2 : HEq (gMap Q (gExtSubEq η r₂) s₂_rhs) (gApp g₂ sa₂) := by
    have hbase := gMap_pi_app η sf₂ sa₂ sf₂' hsf₂' g₂ hg₂ r₂ hr₂
    have hty2 : gExtSub fsub₁ (gMap P (gSubEqSymm η) sa₂) ⋙ Q =
        gSubSingle (gMap P (gSubEqSymm η) sa₂) ⋙ gLiftSub P fsub₁ ⋙ Q :=
      (gSubSingle_lift_ty' P Q fsub₁ _).symm
    have hs2_eq : s₂_rhs = hty2 ▸ gSubstTm (gApp sf₂' (gMap P (gSubEqSymm η) sa₂)) (𝟭 G) := by
      apply eq_of_heq
      exact hs₂_rhs.trans (by
        have haux : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (h : R₁ = R₂) (u : DepSection G R₂),
            HEq u (h ▸ u : DepSection G R₁) := by intro _ _ h _; subst h; rfl
        exact haux hty2 _)
    exact (hbase.trans (by subst hs2_eq; rfl)).symm
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR
    rfl (gSubSingle_lift_ty' P Q fsub₂ sa₂) (gSubSingle_lift_ty' P Q fsub₂ sa₂) rfl
    hu1 HEq.rfl hu2 hv2 (gAppEq_mapEq_pi η hα hβ hsf₁' hsf₂' hα' hhα' hg₁ hg₂ mα hmα
      r₂ hr₂ hs₁_rhs hs₂_rhs γ hγ)

/-- Soundness step for `eqTmEq_appEq_resp_lam`. -/
theorem sound_eqTmEq_appEq_resp_lam {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {b a : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sb : DepSection (gExt D P) Q} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sa : DepSection G (f₂ ⋙ P)}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hb : DenTm (gExt D P) Q b sb)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (ha : DenTm G (f₂ ⋙ P) a sa) :
    SoundProp (.eqTmEq Γ
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁))
        (.substTm Δ (.pi A B) (.lam A B b) θ₂) a a
        (.resp Δ (.pi A B) (.lam A B b) δ) (.refl a))
      (.resp (.ext Δ A) B b (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a)))
      (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
        (.substTm (.ext Δ A) B b (.ext Δ A θ₁ (.map Δ A (.symm δ) a))))
      (.substTm (.ext Δ A) B b (.ext Δ A θ₂ a))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ a))) := by
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  obtain ⟨g₁, hg₁, hdg₁⟩ := denTm_cast (gPi_subst f₂ P Q).symm
    (.map hD (.pi hP hQ) hδ (.substTm hD (.pi hP hQ) hθ₁ (.lam hP hQ hb)))
  obtain ⟨g₂, hg₂, hdg₂⟩ := denTm_cast (gPi_subst f₂ P Q).symm
    (.substTm hD (.pi hP hQ) hθ₂ (.lam hP hQ hb))
  obtain ⟨hα, hhα, hdα⟩ := denTmEq_cast (gPi_subst f₂ P Q).symm hg₁ hg₂
    (.resp hD (.pi hP hQ) (.lam hP hQ hb) hδ)
  have hL : DenTmEq G (gSubSingle sa ⋙ gLiftSub P f₂ ⋙ Q) _ (gAppEq hα (gRefl sa)) :=
    .appEq hA2 hB2 hdg₁ hdg₂ ha ha hdα (.refl ha)
  have hma := DenTm.map hD hP (.symm hδ) ha
  obtain ⟨r, hr, hdr⟩ := denTmEq_cast rfl (heq_of_eq (gMap_symm_cancel P η sa)) HEq.rfl (.refl ha)
  have hR : DenTmEq G (gExtSub f₂ sa ⋙ Q) _ (gResp Q sb (gExtSubEq η r)) :=
    .resp (.ext hD hP) hQ hb (.extEq hD hP hδ hma ha hdr)
  have hM1 : DenTm G (gExtSub f₂ sa ⋙ Q) _
      (gMap Q (gExtSubEq η r) (gSubstTm sb (gExtSub f₁ (gMap P (gSubEqSymm η) sa)))) :=
    .map (.ext hD hP) hQ (.extEq hD hP hδ hma ha hdr)
      (.substTm (.ext hD hP) hQ (.ext hD hP hθ₁ hma) hb)
  have hM2 : DenTm G (gExtSub f₂ sa ⋙ Q) _ (gSubstTm sb (gExtSub f₂ sa)) :=
    .substTm (.ext hD hP) hQ (.ext hD hP hθ₂ ha) hb
  have hTy : DenTy G _ (gExtSub f₂ sa ⋙ Q) := .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ ha)
  -- Match LHS endpoints
  have hlam2 : g₂ = gLam (gSubstTm sb (gLiftSub P f₂)) :=
    eq_of_heq (hg₂.trans (gLam_subst f₂ sb))
  have hv1 : HEq (gApp g₂ sa) (gSubstTm sb (gExtSub f₂ sa)) := by
    have h1 : gApp g₂ sa = gSubstTm (gSubstTm sb (gLiftSub P f₂)) (gSubSingle sa) := by
      rw [hlam2]; exact gApp_gLam _ sa
    have h2 : HEq (gSubstTm (gSubstTm sb (gLiftSub P f₂)) (gSubSingle sa))
        (gSubstTm sb (gExtSub f₂ sa)) := by
      have haux : ∀ {u₁ u₂ : G ⥤ gExt D P} (hu : u₁ = u₂),
          HEq (gSubstTm sb u₁) (gSubstTm sb u₂) := by intro _ _ hu; subst hu; rfl
      exact haux (gSubSingle_comp_gLiftSub f₂ sa)
    exact (heq_of_eq h1).trans h2
  have hu1 : HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle (gRefl sa)) (gApp g₁ sa))
      (gMap Q (gExtSubEq η r) (gSubstTm sb (gExtSub f₁ (gMap P (gSubEqSymm η) sa)))) := by
    have hmr : gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle (gRefl sa)) (gApp g₁ sa) = gApp g₁ sa := by
      rw [gSubEqSingle_refl sa]; exact gMap_refl _ _ _
    have hlam1 : HEq (gLam (gSubstTm sb (gLiftSub P f₁))) (gSubstTm (gLam sb) f₁) :=
      (gLam_subst f₁ sb).symm
    have hga1 := gMap_pi_app η (gSubstTm (gLam sb) f₁) sa
      (gLam (gSubstTm sb (gLiftSub P f₁))) hlam1 g₁ hg₁ r hr
    have hbeta : HEq (gApp (gLam (gSubstTm sb (gLiftSub P f₁))) (gMap P (gSubEqSymm η) sa))
        (gSubstTm sb (gExtSub f₁ (gMap P (gSubEqSymm η) sa))) := by
      have h1 := gApp_gLam (gSubstTm sb (gLiftSub P f₁)) (gMap P (gSubEqSymm η) sa)
      have haux : ∀ {u₁ u₂ : G ⥤ gExt D P} (hu : u₁ = u₂),
          HEq (gSubstTm sb u₁) (gSubstTm sb u₂) := by intro _ _ hu; subst hu; rfl
      exact (heq_of_eq h1).trans (haux (gSubSingle_comp_gLiftSub f₁ _))
    have hty1 : gExtSub f₁ (gMap P (gSubEqSymm η) sa) ⋙ Q =
        gSubSingle (gMap P (gSubEqSymm η) sa) ⋙ gLiftSub P f₁ ⋙ Q :=
      (gSubSingle_lift_ty' P Q f₁ _).symm
    have hs1_eq : gSubstTm sb (gExtSub f₁ (gMap P (gSubEqSymm η) sa)) =
        hty1 ▸ gSubstTm (gApp (gLam (gSubstTm sb (gLiftSub P f₁)))
          (gMap P (gSubEqSymm η) sa)) (𝟭 G) := by
      apply eq_of_heq
      exact hbeta.symm.trans (by
        have haux : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (h : R₁ = R₂) (u : DepSection G R₂),
            HEq u (h ▸ u : DepSection G R₁) := by intro _ _ h _; subst h; rfl
        exact haux hty1 _)
    exact (heq_of_eq hmr).trans
      (hga1.trans (heq_of_eq (congrArg (gMap Q (gExtSubEq η r)) hs1_eq.symm)))
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR rfl rfl (gSubSingle_lift_ty' P Q f₂ sa) rfl
    hu1 hv1 HEq.rfl HEq.rfl (gAppEq_resp_lam sb η sa g₁ hg₁ g₂ hg₂ hα hhα r hr)

/-- Soundness step for `eqTmEq_fstEq_mapEq_sigma`. -/
theorem sound_eqTmEq_fstEq_mapEq_sigma {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {p₁ p₂ : RawTm} {α : RawTmEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sp₁ sp₂ : DepSection G (f₁ ⋙ gSigma P Q)} {hα : DepHomotopy sp₁ sp₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hp₁ : DenTm G (f₁ ⋙ gSigma P Q) p₁ sp₁) (hp₂ : DenTm G (f₁ ⋙ gSigma P Q) p₂ sp₂)
    (hαd : DenTmEq G (f₁ ⋙ gSigma P Q) α hα) :
    SoundProp (.eqTmEq Γ
      (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
        (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
      (.mapEq Δ A δ
        (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
        (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
        (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
      (.substTy Δ A θ₂)) := by
  have hA1 := DenTy.substTy hD hP hθ₁
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB1 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₁)
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  obtain ⟨sp₁', hsp₁', hdp₁'⟩ := denTm_cast (gSigma_subst f₁ P Q).symm hp₁
  obtain ⟨sp₂', hsp₂', hdp₂'⟩ := denTm_cast (gSigma_subst f₁ P Q).symm hp₂
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gSigma_subst f₁ P Q).symm hsp₁' hsp₂' hαd
  obtain ⟨q₁, hq₁, hdq₁⟩ := denTm_cast (gSigma_subst f₂ P Q).symm (.map hD (.sigma hP hQ) hδ hp₁)
  obtain ⟨q₂, hq₂, hdq₂⟩ := denTm_cast (gSigma_subst f₂ P Q).symm (.map hD (.sigma hP hQ) hδ hp₂)
  obtain ⟨mα, hmα, hdmα⟩ := denTmEq_cast (gSigma_subst f₂ P Q).symm hq₁ hq₂
    (.mapEq hD (.sigma hP hQ) hδ hp₁ hp₂ hαd)
  have hL : DenTmEq G (f₂ ⋙ P) _ (gFstEq mα) := .fstEq hA2 hB2 hdq₁ hdq₂ hdmα
  have hR : DenTmEq G (f₂ ⋙ P) _ (gMapEq P η (gFstEq hα')) :=
    .mapEq hD hP hδ (.fst hA1 hB1 hdp₁') (.fst hA1 hB1 hdp₂') (.fstEq hA1 hB1 hdp₁' hdp₂' hdα')
  exact sound_eqTmEq_of_heq hG hA2
    (.map hD hP hδ (.fst hA1 hB1 hdp₁')) (.map hD hP hδ (.fst hA1 hB1 hdp₂')) hL hR
    rfl rfl rfl rfl
    (heq_of_eq (gMap_sigma_fst η sp₁ sp₁' hsp₁' q₁ hq₁))
    (heq_of_eq (gMap_sigma_fst η sp₂ sp₂' hsp₂' q₂ hq₂))
    HEq.rfl HEq.rfl
    (gFstEq_mapEq_sigma η hα hsp₁' hsp₂' hα' hhα' hq₁ hq₂ mα hmα)

/-- Soundness step for `eqTmEq_sndEq_mapEq_sigma`. -/
theorem sound_eqTmEq_sndEq_mapEq_sigma {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {θ₁ θ₂ : RawSub} {δ : RawSubEq} {p₁ p₂ : RawTm} {α : RawTmEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    {sp₁ sp₂ : DepSection G (f₁ ⋙ gSigma P Q)} {hα : DepHomotopy sp₁ sp₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η)
    (hp₁ : DenTm G (f₁ ⋙ gSigma P Q) p₁ sp₁) (hp₂ : DenTm G (f₁ ⋙ gSigma P Q) p₂ sp₂)
    (hαd : DenTmEq G (f₁ ⋙ gSigma P Q) α hα) :
    SoundProp (.eqTmEq Γ
      (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
        (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
      (.mapEq (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
          δ (.refl (.map Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))))
        (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
          (subEqSingle Γ (.substTy Δ A θ₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
        (.sndEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
      (.map (.ext Δ A) B
        (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
          δ (.mapEq Δ A δ
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
            (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
            (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
        (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
      (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ p₂))
      (.substTy (.ext Δ A) B (.ext Δ A θ₂
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))))) := by
  have hA1 := DenTy.substTy hD hP hθ₁
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB1 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₁)
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  obtain ⟨sp₁', hsp₁', hdp₁'⟩ := denTm_cast (gSigma_subst f₁ P Q).symm hp₁
  obtain ⟨sp₂', hsp₂', hdp₂'⟩ := denTm_cast (gSigma_subst f₁ P Q).symm hp₂
  obtain ⟨hα', hhα', hdα'⟩ := denTmEq_cast (gSigma_subst f₁ P Q).symm hsp₁' hsp₂' hαd
  obtain ⟨q₁, hq₁, hdq₁⟩ := denTm_cast (gSigma_subst f₂ P Q).symm (.map hD (.sigma hP hQ) hδ hp₁)
  obtain ⟨q₂, hq₂, hdq₂⟩ := denTm_cast (gSigma_subst f₂ P Q).symm (.map hD (.sigma hP hQ) hδ hp₂)
  obtain ⟨mα, hmα, hdmα⟩ := denTmEq_cast (gSigma_subst f₂ P Q).symm hq₁ hq₂
    (.mapEq hD (.sigma hP hQ) hδ hp₁ hp₂ hαd)
  have hL : DenTmEq G (gSubSingle (gFst q₂) ⋙ gLiftSub P f₂ ⋙ Q) _ (gSndEq mα) :=
    .sndEq hA2 hB2 hdq₁ hdq₂ hdmα
  have hfst1 := DenTm.fst hA1 hB1 hdp₁'
  have hfst2 := DenTm.fst hA1 hB1 hdp₂'
  have hmfst2 := DenTm.map hD hP hδ hfst2
  have hfstEq := DenTmEq.fstEq hA1 hB1 hdp₁' hdp₂' hdα'
  obtain ⟨s₁_r, hs₁_r, hds₁_r⟩ := denTm_cast (gSubSingle_lift_ty' P Q f₁ (gFst sp₂'))
    (.map (.ext hG hA1) hB1 (denSubEq_subEqSingle hG hA1 hfst1 hfst2 hfstEq) (.snd hA1 hB1 hdp₁'))
  obtain ⟨s₂_r, hs₂_r, hds₂_r⟩ := denTm_cast (gSubSingle_lift_ty' P Q f₁ (gFst sp₂'))
    (.snd hA1 hB1 hdp₂')
  obtain ⟨γ, hγ, hdγ⟩ := denTmEq_cast (gSubSingle_lift_ty' P Q f₁ (gFst sp₂')) hs₁_r hs₂_r
    (.sndEq hA1 hB1 hdp₁' hdp₂' hdα')
  have hR : DenTmEq G (gExtSub f₂ (gMap P η (gFst sp₂')) ⋙ Q) _
      (gMapEq Q (gExtSubEq η (gRefl (gMap P η (gFst sp₂')))) γ) :=
    .mapEq (.ext hD hP) hQ (.extEq hD hP hδ hfst2 hmfst2 (.refl hmfst2)) hds₁_r hds₂_r hdγ
  obtain ⟨s₁_m, hs₁_m, hds₁_m⟩ := denTm_cast (gSubSingle_lift_ty' P Q f₁ (gFst sp₁'))
    (.snd hA1 hB1 hdp₁')
  have hM1 : DenTm G (gExtSub f₂ (gMap P η (gFst sp₂')) ⋙ Q) _
      (gMap Q (gExtSubEq η (gMapEq P η (gFstEq hα'))) s₁_m) :=
    .map (.ext hD hP) hQ
      (.extEq hD hP hδ hfst1 hmfst2 (.mapEq hD hP hδ hfst1 hfst2 hfstEq)) hds₁_m
  have hM2 : DenTm G (gSubSingle (gFst q₂) ⋙ gLiftSub P f₂ ⋙ Q) _ (gSnd q₂) :=
    .snd hA2 hB2 hdq₂
  have hTy : DenTy G _ (gExtSub f₂ (gMap P η (gFst sp₂')) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ hmfst2)
  have hf1_eq := gMap_sigma_fst η sp₁ sp₁' hsp₁' q₁ hq₁
  have hf2_eq := gMap_sigma_fst η sp₂ sp₂' hsp₂' q₂ hq₂
  have hP_q2 : gSubSingle (gFst q₂) ⋙ gLiftSub P f₂ ⋙ Q =
      gExtSub f₂ (gMap P η (gFst sp₂')) ⋙ Q :=
    (gSubSingle_lift_ty' P Q f₂ (gFst q₂)).trans (congrArg (fun u ↦ gExtSub f₂ u ⋙ Q) hf2_eq)
  -- Match LHS source
  obtain ⟨mf_id, hmf_id, _⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_refl P f₂ (gMap P η (gFst sp₁')))) HEq.rfl (.mapEq hD hP hδ hfst1 hfst2 hfstEq)
  have hu1 : HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle (gFstEq mα)) (gSnd q₁))
      (gMap Q (gExtSubEq η (gMapEq P η (gFstEq hα'))) s₁_m) := by
    have haux : ∀ {u₁ u₂ : DepSection G (f₂ ⋙ P)} (h1 : u₁ = gMap P η (gFst sp₁'))
        (h2 : u₂ = gMap P η (gFst sp₂')) (k : DepHomotopy u₁ u₂)
        (hk : HEq k (gMapEq P η (gFstEq hα')))
        (w : DepSection G (gSubSingle u₁ ⋙ gLiftSub P f₂ ⋙ Q))
        (hw : HEq w (gMap Q (gExtSubEq η (gRefl (gMap P η (gFst sp₁')))) s₁_m)),
        HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle k) w)
          (gMap Q (gExtSubEq η (gMapEq P η (gFstEq hα'))) s₁_m) := by
      intro _ _ h1 h2 k hk w hw; subst h1; subst h2; cases hk
      have h1 := gMap_hcomp_gLiftSub Q f₂ (gMapEq P η (gFstEq hα')) mf_id hmf_id w _ hw.symm
      have h2 := (gMap_trans Q (gExtSubEq η (gRefl (gMap P η (gFst sp₁'))))
        (gExtSubEq (𝟙 f₂) mf_id) s₁_m).symm
      have hcomp : gExtSubEq η (gRefl (gMap P η (gFst sp₁'))) ≫ gExtSubEq (𝟙 f₂) mf_id =
          gExtSubEq η (gMapEq P η (gFstEq hα')) :=
        gExtSubEq_comp_id_right η rfl _ HEq.rfl mf_id _ hmf_id
      exact h1.trans (heq_of_eq (h2.trans (congrArg (fun z ↦ gMap Q z s₁_m) hcomp)))
    exact haux hf1_eq hf2_eq (gFstEq mα)
      (gFstEq_mapEq_sigma η hα hsp₁' hsp₂' hα' hhα' hq₁ hq₂ mα hmα)
      (gSnd q₁) (gMap_sigma_snd η sp₁ sp₁' hsp₁' q₁ hq₁ s₁_m hs₁_m)
  -- Match RHS source
  obtain ⟨f1_id, hf1_id, _⟩ := denTmEq_cast rfl (heq_of_eq (gMap_refl P f₁ (gFst sp₁'))) HEq.rfl
    hfstEq
  have hu2 : HEq (gMap Q (gExtSubEq η (gRefl (gMap P η (gFst sp₂')))) s₁_r)
      (gMap Q (gExtSubEq η (gMapEq P η (gFstEq hα'))) s₁_m) := by
    have hs1_eq : s₁_r = gMap Q (gExtSubEq (𝟙 f₁) f1_id) s₁_m :=
      eq_of_heq (hs₁_r.trans (gMap_hcomp_gLiftSub Q f₁ (gFstEq hα') f1_id hf1_id _ s₁_m hs₁_m))
    have h2 := (gMap_trans Q (gExtSubEq (𝟙 f₁) f1_id)
      (gExtSubEq η (gRefl (gMap P η (gFst sp₂')))) s₁_m).symm
    have hmap_f1 : HEq (gMapEq P η f1_id) (gMapEq P η (gFstEq hα')) := by
      have haux : ∀ {u : DepSection G (f₁ ⋙ P)} (hu : u = gFst sp₁')
          (m : DepHomotopy u (gFst sp₂')) (hm : HEq m (gFstEq hα')),
          HEq (gMapEq P η m) (gMapEq P η (gFstEq hα')) := by
        intro _ hu _ hm; subst hu; cases hm; rfl
      exact haux (gMap_refl P f₁ _) f1_id hf1_id
    have hcomp : gExtSubEq (𝟙 f₁) f1_id ≫ gExtSubEq η (gRefl (gMap P η (gFst sp₂'))) =
        gExtSubEq η (gMapEq P η (gFstEq hα')) :=
      gExtSubEq_id_left_comp η rfl f1_id _ HEq.rfl _ hmap_f1
    exact heq_of_eq (by rw [hs1_eq, h2, hcomp])
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR rfl hP_q2 hP_q2 rfl
    hu1 HEq.rfl hu2 (gMap_sigma_snd η sp₂ sp₂' hsp₂' q₂ hq₂ s₂_r hs₂_r).symm
    (gSndEq_mapEq_sigma η hα hsp₁' hsp₂' hα' hhα' hq₁ hq₂ mα hmα hs₁_r hs₂_r γ hγ)

/-- Soundness step for `eqTmEq_resp_app`. -/
theorem sound_eqTmEq_resp_app {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {f a : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sf : DepSection D (gPi P Q)} {sa : DepSection D P}
    {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hf : DenTm D (gPi P Q) f sf) (ha : DenTm D P a sa)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η) :
    SoundProp (.eqTmEq Γ
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) δ)
      (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) (.substTm Δ (.pi A B) f θ₂)
        (.map Δ A δ (.substTm Δ A a θ₁)) (.substTm Δ A a θ₂)
        (.resp Δ (.pi A B) f δ) (.resp Δ A a δ))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂)))) := by
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  have hBa := DenTy.substTy (.ext hD hP) hQ (denSub_subSingle hD hP ha)
  have hL : DenTmEq G (f₂ ⋙ gSubSingle sa ⋙ Q) _ (gResp (gSubSingle sa ⋙ Q) (gApp sf sa) η) :=
    .resp hD hBa (.app hP hQ hf ha) hδ
  obtain ⟨g₁, hg₁, hdg₁⟩ := denTm_cast (gPi_subst f₂ P Q).symm
    (.map hD (.pi hP hQ) hδ (.substTm hD (.pi hP hQ) hθ₁ hf))
  obtain ⟨g₂, hg₂, hdg₂⟩ := denTm_cast (gPi_subst f₂ P Q).symm
    (.substTm hD (.pi hP hQ) hθ₂ hf)
  obtain ⟨rf, hrf, hdrf⟩ := denTmEq_cast (gPi_subst f₂ P Q).symm hg₁ hg₂
    (.resp hD (.pi hP hQ) hf hδ)
  have hR : DenTmEq G (gSubSingle (gSubstTm sa f₂) ⋙ gLiftSub P f₂ ⋙ Q) _
      (gAppEq rf (gResp P sa η)) :=
    .appEq hA2 hB2 hdg₁ hdg₂ (.map hD hP hδ (.substTm hD hP hθ₁ ha))
      (.substTm hD hP hθ₂ ha) hdrf (.resp hD hP ha hδ)
  have hM1 := DenTm.map hD hBa hδ (.substTm hD hBa hθ₁ (.app hP hQ hf ha))
  have hM2 := DenTm.substTm hD hBa hθ₂ (.app hP hQ hf ha)
  have hTy : DenTy G _ (gExtSub f₂ (gSubstTm sa f₂) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ (.substTm hD hP hθ₂ ha))
  -- Match RHS source with LHS source via `gMap_pi_app` + `gExtSub_compEq_right`
  obtain ⟨f₁', hf₁', _⟩ := denTm_cast (gPi_subst f₁ P Q).symm (.substTm hD (.pi hP hQ) hθ₁ hf)
  obtain ⟨s₁_m, hs₁_m, _⟩ := denTm_cast (gSubst_subSingle_ty' P Q f₁ sa)
    (.substTm hD hBa hθ₁ (.app hP hQ hf ha))
  obtain ⟨r, hr, _⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_symm_cancel P η (gMap P η (gSubstTm sa f₁)))) HEq.rfl
    (.refl (.map hD hP hδ (.substTm hD hP hθ₁ ha)))
  obtain ⟨ra_id, hra_id, _⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_refl P f₂ (gMap P η (gSubstTm sa f₁)))) HEq.rfl (.resp hD hP ha hδ)
  have hu2 : HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle (gResp P sa η))
        (gApp g₁ (gMap P η (gSubstTm sa f₁))))
      (gMap (gSubSingle sa ⋙ Q) η (gSubstTm (gApp sf sa) f₁)) := by
    have hga1 : HEq (gApp g₁ (gMap P η (gSubstTm sa f₁)))
        (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm sa f₁)))) s₁_m) := by
      have hbase := gMap_pi_app η (gSubstTm sf f₁) (gMap P η (gSubstTm sa f₁))
        f₁' hf₁' g₁ hg₁ r hr
      have hcanc : gMap P (gSubEqSymm η) (gMap P η (gSubstTm sa f₁)) = gSubstTm sa f₁ :=
        gMap_cancel_symm P η (gSubstTm sa f₁)
      have haux : ∀ {u : DepSection G (f₁ ⋙ P)} (hu : u = gSubstTm sa f₁)
          (r' : DepHomotopy (gMap P η u) (gMap P η (gSubstTm sa f₁)))
          (hr' : HEq r' (gRefl (gMap P η (gSubstTm sa f₁))))
          (v : DepSection G (gExtSub f₁ u ⋙ Q)) (hv : HEq v (gApp f₁' u)),
          HEq (gMap Q (gExtSubEq η r') v)
            (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm sa f₁)))) s₁_m) := by
        intro u hu r' hr' v hv; subst hu; cases hr'
        have hveq : v = s₁_m := eq_of_heq (hv.trans ((gApp_subst f₁ sf sa f₁' hf₁').symm.trans
          hs₁_m.symm))
        subst hveq; rfl
      have hty1 : gExtSub f₁ (gMap P (gSubEqSymm η) (gMap P η (gSubstTm sa f₁))) ⋙ Q =
          gSubSingle (gMap P (gSubEqSymm η) (gMap P η (gSubstTm sa f₁))) ⋙ gLiftSub P f₁ ⋙ Q :=
        (gSubSingle_lift_ty' P Q f₁ _).symm
      exact hbase.trans (haux hcanc r hr _ (by
        have haux2 : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (h : R₁ = R₂) (u : DepSection G R₂),
            HEq (h ▸ u : DepSection G R₁) u := by intro _ _ h _; subst h; rfl
        exact haux2 hty1 _))
    have h1 := gMap_hcomp_gLiftSub Q f₂ (gResp P sa η) ra_id hra_id
      (gApp g₁ (gMap P η (gSubstTm sa f₁)))
      (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm sa f₁)))) s₁_m) hga1.symm
    have h2 := (gMap_trans Q (gExtSubEq η (gRefl (gMap P η (gSubstTm sa f₁))))
      (gExtSubEq (𝟙 f₂) ra_id) s₁_m).symm
    have hcomp : gExtSubEq η (gRefl (gMap P η (gSubstTm sa f₁))) ≫ gExtSubEq (𝟙 f₂) ra_id =
        gExtSubEq η (gResp P sa η) :=
      gExtSubEq_comp_id_right η rfl _ HEq.rfl ra_id _ hra_id
    have hwhisk := gExtSubEq_resp_eq_hcomp_gSubSingle sa η
    have hfin := gMap_heq_of_natTrans Q (gExtSub_comp f₁ (𝟭 D) sa).symm
      (gExtSub_comp f₂ (𝟭 D) sa).symm hwhisk hs₁_m
    exact h1.trans ((heq_of_eq (h2.trans (congrArg (fun z ↦ gMap Q z s₁_m) hcomp))).trans
      (hfin.trans (heq_of_eq (gMap_substTy (gSubSingle sa) Q η _).symm)))
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR
    (gSubst_subSingle_ty' P Q f₂ sa) (gSubst_subSingle_ty' P Q f₂ sa)
    (gSubst_subSingle_ty' P Q f₂ sa) (gSubSingle_lift_ty' P Q f₂ (gSubstTm sa f₂))
    HEq.rfl HEq.rfl hu2 (gApp_subst f₂ sf sa g₂ hg₂).symm
    (gResp_app sf sa η g₁ g₂ hg₁ hg₂ rf hrf)

/-- Soundness step for `eqTmEq_resp_fst`. -/
theorem sound_eqTmEq_resp_fst {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {p : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sp : DepSection D (gSigma P Q)} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hp : DenTm D (gSigma P Q) p sp)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η) :
    SoundProp (.eqTmEq Γ (.resp Δ A (.fst A B p) δ)
      (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁))
        (.substTm Δ (.sigma A B) p θ₂)
        (.resp Δ (.sigma A B) p δ))
      (.map Δ A δ (.substTm Δ A (.fst A B p) θ₁))
      (.substTm Δ A (.fst A B p) θ₂) (.substTy Δ A θ₂)) := by
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  have hL : DenTmEq G (f₂ ⋙ P) _ (gResp P (gFst sp) η) := .resp hD hP (.fst hP hQ hp) hδ
  obtain ⟨q₁, hq₁, hdq₁⟩ := denTm_cast (gSigma_subst f₂ P Q).symm
    (.map hD (.sigma hP hQ) hδ (.substTm hD (.sigma hP hQ) hθ₁ hp))
  obtain ⟨q₂, hq₂, hdq₂⟩ := denTm_cast (gSigma_subst f₂ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ₂ hp)
  obtain ⟨rp, hrp, hdrp⟩ := denTmEq_cast (gSigma_subst f₂ P Q).symm hq₁ hq₂
    (.resp hD (.sigma hP hQ) hp hδ)
  have hR : DenTmEq G (f₂ ⋙ P) _ (gFstEq rp) := .fstEq hA2 hB2 hdq₁ hdq₂ hdrp
  obtain ⟨p₁', hp₁', _⟩ := denTm_cast (gSigma_subst f₁ P Q).symm (.substTm hD (.sigma hP hQ) hθ₁ hp)
  have hu2 : gFst q₁ = gMap P η (gSubstTm (gFst sp) f₁) :=
    (gMap_sigma_fst η (gSubstTm sp f₁) p₁' hp₁' q₁ hq₁).trans
      (congrArg (gMap P η) (gFst_subst f₁ sp p₁' hp₁').symm)
  exact sound_eqTmEq_of_heq hG hA2
    (.map hD hP hδ (.substTm hD hP hθ₁ (.fst hP hQ hp)))
    (.substTm hD hP hθ₂ (.fst hP hQ hp)) hL hR rfl rfl rfl rfl
    HEq.rfl HEq.rfl (heq_of_eq hu2) (heq_of_eq (gFst_subst f₂ sp q₂ hq₂).symm)
    (gResp_fst sp η q₁ q₂ hq₁ hq₂ rp hrp)

/-- Soundness step for `eqTmEq_resp_snd`. -/
theorem sound_eqTmEq_resp_snd {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A B : RawTy}
    {p : RawTm} {θ₁ θ₂ : RawSub} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {Q : gExt D P ⥤ Grpd.{1, 1}}
    {sp : DepSection D (gSigma P Q)} {f₁ f₂ : G ⥤ D} {η : f₁ ⟶ f₂}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P) (hQ : DenTy (gExt D P) B Q)
    (hp : DenTm D (gSigma P Q) p sp)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδ : DenSubEq G D δ η) :
    SoundProp (.eqTmEq Γ
      (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) δ)
      (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
        (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁))
        (.substTm Δ (.sigma A B) p θ₂)
        (.resp Δ (.sigma A B) p δ))
      (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
      (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂)
      (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂)))) := by
  have hA2 := DenTy.substTy hD hP hθ₂
  have hB2 := DenTy.substTy (.ext hD hP) hQ (denSub_liftSub hG hD hP hθ₂)
  have hBf := DenTy.substTy (.ext hD hP) hQ (denSub_subSingle hD hP (.fst hP hQ hp))
  have hL : DenTmEq G (f₂ ⋙ gSubSingle (gFst sp) ⋙ Q) _
      (gResp (gSubSingle (gFst sp) ⋙ Q) (gSnd sp) η) :=
    .resp hD hBf (.snd hP hQ hp) hδ
  obtain ⟨q₁, hq₁, hdq₁⟩ := denTm_cast (gSigma_subst f₂ P Q).symm
    (.map hD (.sigma hP hQ) hδ (.substTm hD (.sigma hP hQ) hθ₁ hp))
  obtain ⟨q₂, hq₂, hdq₂⟩ := denTm_cast (gSigma_subst f₂ P Q).symm
    (.substTm hD (.sigma hP hQ) hθ₂ hp)
  obtain ⟨rp, hrp, hdrp⟩ := denTmEq_cast (gSigma_subst f₂ P Q).symm hq₁ hq₂
    (.resp hD (.sigma hP hQ) hp hδ)
  have hR : DenTmEq G (gSubSingle (gFst q₂) ⋙ gLiftSub P f₂ ⋙ Q) _ (gSndEq rp) :=
    .sndEq hA2 hB2 hdq₁ hdq₂ hdrp
  have hM1 := DenTm.map hD hBf hδ (.substTm hD hBf hθ₁ (.snd hP hQ hp))
  have hM2 := DenTm.substTm hD hBf hθ₂ (.snd hP hQ hp)
  have hTy : DenTy G _ (gExtSub f₂ (gSubstTm (gFst sp) f₂) ⋙ Q) :=
    .substTy (.ext hD hP) hQ (.ext hD hP hθ₂ (.substTm hD hP hθ₂ (.fst hP hQ hp)))
  have hfst2 : gFst q₂ = gSubstTm (gFst sp) f₂ := (gFst_subst f₂ sp q₂ hq₂).symm
  have hP2 : gSubSingle (gFst q₂) ⋙ gLiftSub P f₂ ⋙ Q =
      gExtSub f₂ (gSubstTm (gFst sp) f₂) ⋙ Q :=
    (gSubSingle_lift_ty' P Q f₂ (gFst q₂)).trans (congrArg (fun u ↦ gExtSub f₂ u ⋙ Q) hfst2)
  obtain ⟨p₁', hp₁', _⟩ := denTm_cast (gSigma_subst f₁ P Q).symm (.substTm hD (.sigma hP hQ) hθ₁ hp)
  have hfst1_s : gFst p₁' = gSubstTm (gFst sp) f₁ := (gFst_subst f₁ sp p₁' hp₁').symm
  have hfst1 : gFst q₁ = gMap P η (gSubstTm (gFst sp) f₁) :=
    (gMap_sigma_fst η (gSubstTm sp f₁) p₁' hp₁' q₁ hq₁).trans (congrArg (gMap P η) hfst1_s)
  obtain ⟨s₁_m, hs₁_m, _⟩ := denTm_cast (gSubst_subSingle_ty' P Q f₁ (gFst sp))
    (.substTm hD hBf hθ₁ (.snd hP hQ hp))
  obtain ⟨rf_id, hrf_id, _⟩ := denTmEq_cast rfl
    (heq_of_eq (gMap_refl P f₂ (gMap P η (gSubstTm (gFst sp) f₁)))) HEq.rfl
    (.resp hD hP (.fst hP hQ hp) hδ)
  have hu2 : HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle (gFstEq rp)) (gSnd q₁))
      (gMap (gSubSingle (gFst sp) ⋙ Q) η (gSubstTm (gSnd sp) f₁)) := by
    have hsnd_q1 : HEq (gSnd q₁)
        (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm (gFst sp) f₁)))) s₁_m) := by
      have haux : ∀ {u : DepSection G (f₁ ⋙ P)} (hu : u = gSubstTm (gFst sp) f₁)
          (v : DepSection G (gExtSub f₁ u ⋙ Q)) (hv : HEq v (gSnd p₁')),
          HEq (gMap Q (gExtSubEq η (gRefl (gMap P η u))) v)
            (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm (gFst sp) f₁)))) s₁_m) := by
        intro u hu v hv; subst hu
        have hveq : v = s₁_m := eq_of_heq (hv.trans ((gSnd_subst f₁ sp p₁' hp₁').symm.trans
          hs₁_m.symm))
        subst hveq; rfl
      have hs1' : ∃ v : DepSection G (gExtSub f₁ (gFst p₁') ⋙ Q), HEq v (gSnd p₁') := by
        have e := gSubSingle_lift_ty' P Q f₁ (gFst p₁')
        exact ⟨e ▸ gSnd p₁', by generalize e = e'; cases e'; rfl⟩
      obtain ⟨v, hv⟩ := hs1'
      exact (gMap_sigma_snd η (gSubstTm sp f₁) p₁' hp₁' q₁ hq₁ v hv).trans (haux hfst1_s v hv)
    have haux2 : ∀ {u₁ u₂ : DepSection G (f₂ ⋙ P)} (h1 : u₁ = gMap P η (gSubstTm (gFst sp) f₁))
        (h2 : u₂ = gSubstTm (gFst sp) f₂) (k : DepHomotopy u₁ u₂)
        (hk : HEq k (gResp P (gFst sp) η))
        (w : DepSection G (gSubSingle u₁ ⋙ gLiftSub P f₂ ⋙ Q))
        (hw : HEq w (gMap Q (gExtSubEq η (gRefl (gMap P η (gSubstTm (gFst sp) f₁)))) s₁_m)),
        HEq (gMap (gLiftSub P f₂ ⋙ Q) (gSubEqSingle k) w)
          (gMap (gSubSingle (gFst sp) ⋙ Q) η (gSubstTm (gSnd sp) f₁)) := by
      intro _ _ h1 h2 k hk w hw; subst h1; subst h2; cases hk
      have h1 := gMap_hcomp_gLiftSub Q f₂ (gResp P (gFst sp) η) rf_id hrf_id w _ hw.symm
      have h2 := (gMap_trans Q (gExtSubEq η (gRefl (gMap P η (gSubstTm (gFst sp) f₁))))
        (gExtSubEq (𝟙 f₂) rf_id) s₁_m).symm
      have hcomp : gExtSubEq η (gRefl (gMap P η (gSubstTm (gFst sp) f₁))) ≫
          gExtSubEq (𝟙 f₂) rf_id = gExtSubEq η (gResp P (gFst sp) η) :=
        gExtSubEq_comp_id_right η rfl _ HEq.rfl rf_id _ hrf_id
      have hwhisk := gExtSubEq_resp_eq_hcomp_gSubSingle (gFst sp) η
      have hfin := gMap_heq_of_natTrans Q (gExtSub_comp f₁ (𝟭 D) (gFst sp)).symm
        (gExtSub_comp f₂ (𝟭 D) (gFst sp)).symm hwhisk hs₁_m
      exact h1.trans ((heq_of_eq (h2.trans (congrArg (fun z ↦ gMap Q z s₁_m) hcomp))).trans
        (hfin.trans (heq_of_eq (gMap_substTy (gSubSingle (gFst sp)) Q η _).symm)))
    exact haux2 hfst1 hfst2 (gFstEq rp) (gResp_fst sp η q₁ q₂ hq₁ hq₂ rp hrp).symm
      (gSnd q₁) hsnd_q1
  exact sound_eqTmEq_of_heq hG hTy hM1 hM2 hL hR
    (gSubst_subSingle_ty' P Q f₂ (gFst sp)) (gSubst_subSingle_ty' P Q f₂ (gFst sp))
    (gSubst_subSingle_ty' P Q f₂ (gFst sp)) hP2
    HEq.rfl HEq.rfl hu2 (gSnd_subst f₂ sp q₂ hq₂).symm
    (gResp_snd sp η q₁ q₂ hq₁ hq₂ rp hrp)

/-- Soundness step for `eqTmEq_resp_map`. -/
theorem sound_eqTmEq_resp_map {G' G D : Grpd.{1, 1}} {Γ' Γ Δ : RawCtx} {A : RawTy}
    {θ₁ θ₂ σ₁ σ₂ : RawSub} {γ δ : RawSubEq} {M : RawTm}
    {P : D ⥤ Grpd.{1, 1}} {fs₁ fs₂ : G' ⥤ G} {hγ : fs₁ ⟶ fs₂}
    {f₁ f₂ : G ⥤ D} {hδ : f₁ ⟶ f₂} {sM : DepSection G (f₁ ⋙ P)}
    (hG' : DenCtx Γ' G') (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hP : DenTy D A P)
    (hσ₁ : DenSub G' G σ₁ fs₁) (hσ₂ : DenSub G' G σ₂ fs₂) (hγd : DenSubEq G' G γ hγ)
    (hθ₁ : DenSub G D θ₁ f₁) (hθ₂ : DenSub G D θ₂ f₂) (hδd : DenSubEq G D δ hδ)
    (hM : DenTm G (f₁ ⋙ P) M sM) :
    SoundProp (.eqTmEq Γ' (.resp Γ (.substTy Δ A θ₂) (.map Δ A δ M) γ)
      (.mapEq Δ A (.compEq Γ (.refl σ₂) δ)
        (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁))
        (.substTm Γ (.substTy Δ A θ₁) M σ₂) (.resp Γ (.substTy Δ A θ₁) M γ))
      (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
      (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₂) (.substTy Δ A (.comp Γ σ₂ θ₂))) := by
  have hL : DenTmEq G' (fs₂ ⋙ f₂ ⋙ P) _ (gResp (f₂ ⋙ P) (gMap P hδ sM) hγ) :=
    .resp hG (.substTy hD hP hθ₂) (.map hD hP hδd hM) hγd
  have hR : DenTmEq G' ((fs₂ ⋙ f₂) ⋙ P) _
      (gMapEq P (𝟙 fs₂ ◫ hδ) (gResp (f₁ ⋙ P) sM hγ)) :=
    .mapEq hD hP (.compEq hG (.refl hσ₂) hδd)
      (.map hG (.substTy hD hP hθ₁) hγd (.substTm hG (.substTy hD hP hθ₁) hσ₁ hM))
      (.substTm hG (.substTy hD hP hθ₁) hσ₂ hM)
      (.resp hG (.substTy hD hP hθ₁) hM hγd)
  have hM1 : DenTm G' (fs₂ ⋙ f₂ ⋙ P) _
      (gMap (f₂ ⋙ P) hγ (gSubstTm (gMap P hδ sM) fs₁)) :=
    .map hG (.substTy hD hP hθ₂) hγd
      (.substTm hG (.substTy hD hP hθ₂) hσ₁ (.map hD hP hδd hM))
  have hM2 : DenTm G' (fs₂ ⋙ f₂ ⋙ P) _ (gSubstTm (gMap P hδ sM) fs₂) :=
    .substTm hG (.substTy hD hP hθ₂) hσ₂ (.map hD hP hδd hM)
  have hu2 : gMap P (𝟙 fs₂ ◫ hδ) (gMap (f₁ ⋙ P) hγ (gSubstTm sM fs₁)) =
      gMap (f₂ ⋙ P) hγ (gSubstTm (gMap P hδ sM) fs₁) := by
    rw [gMap_substTy f₁ P hγ (gSubstTm sM fs₁), gMap_substTy f₂ P hγ,
      gMap_subst fs₁ P hδ sM, ← gMap_trans P (hγ ◫ 𝟙 f₁) (𝟙 fs₂ ◫ hδ),
      ← gMap_trans P (𝟙 fs₁ ◫ hδ) (hγ ◫ 𝟙 f₂)]
    have hnat : (hγ ◫ 𝟙 f₁) ≫ (𝟙 fs₂ ◫ hδ) = (𝟙 fs₁ ◫ hδ) ≫ (hγ ◫ 𝟙 f₂) := by
      have h1 := (NatTrans.exchange hγ (𝟙 fs₂) (𝟙 f₁) hδ).symm
      have h2 := (NatTrans.exchange (𝟙 fs₁) hγ hδ (𝟙 f₂)).symm
      rw [Category.comp_id, Category.id_comp] at h1
      rw [Category.id_comp, Category.comp_id] at h2
      exact h1.trans h2.symm
    rw [hnat]
  exact sound_eqTmEq_of_heq hG' (.substTy hD hP (.comp hG hσ₂ hθ₂)) hM1 hM2 hL hR
    rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hu2)
    (heq_of_eq (gMap_subst fs₂ P hδ sM).symm) (gResp_map P hδ hγ sM)

/-- Soundness step for `eqTmEq_appEq_trans`. -/
theorem sound_eqTmEq_appEq_trans {G : Grpd.{1, 1}} {Γ : RawCtx} {A B : RawTy}
    {f₁ f₂ f₃ a₁ a₂ a₃ : RawTm} {α₁ α₂ β₁ β₂ : RawTmEq}
    {P : G ⥤ Grpd.{1, 1}} {Q : gExt G P ⥤ Grpd.{1, 1}}
    {sf₁ sf₂ sf₃ : DepSection G (gPi P Q)} {sa₁ sa₂ sa₃ : DepSection G P}
    {hα₁ : DepHomotopy sf₁ sf₂} {hα₂ : DepHomotopy sf₂ sf₃}
    {hβ₁ : DepHomotopy sa₁ sa₂} {hβ₂ : DepHomotopy sa₂ sa₃}
    (hG : DenCtx Γ G) (hP : DenTy G A P) (hQ : DenTy (gExt G P) B Q)
    (hf₁ : DenTm G (gPi P Q) f₁ sf₁) (hf₂ : DenTm G (gPi P Q) f₂ sf₂)
    (hf₃ : DenTm G (gPi P Q) f₃ sf₃)
    (ha₁ : DenTm G P a₁ sa₁) (ha₂ : DenTm G P a₂ sa₂) (ha₃ : DenTm G P a₃ sa₃)
    (hα₁d : DenTmEq G (gPi P Q) α₁ hα₁) (hα₂d : DenTmEq G (gPi P Q) α₂ hα₂)
    (hβ₁d : DenTmEq G P β₁ hβ₁) (hβ₂d : DenTmEq G P β₂ hβ₂) :
    SoundProp (.eqTmEq Γ
      (.appEq A B f₁ f₃ a₁ a₃ (.trans f₂ α₁ α₂) (.trans a₂ β₁ β₂))
      (.trans (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂) (.app A B f₂ a₂))
        (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂)
          (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)) (.app A B f₂ a₂)
          (.appEq A B f₁ f₂ a₁ a₂ α₁ β₁))
        (.appEq A B f₂ f₃ a₂ a₃ α₂ β₂))
      (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂)) (.app A B f₁ a₁))
      (.app A B f₃ a₃) (.substTy (.ext Γ A) B (subSingle Γ A a₃))) := by
  have hL : DenTmEq G (gSubSingle sa₃ ⋙ Q) _ (gAppEq (gTrans hα₁ hα₂) (gTrans hβ₁ hβ₂)) :=
    .appEq hP hQ hf₁ hf₃ ha₁ ha₃ (.trans hf₂ hα₁d hα₂d) (.trans ha₂ hβ₁d hβ₂d)
  have hR : DenTmEq G (gSubSingle sa₃ ⋙ Q) _
      (gTrans (gMapEq Q (gSubEqSingle hβ₂) (gAppEq hα₁ hβ₁)) (gAppEq hα₂ hβ₂)) :=
    .trans (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha₂ ha₃ hβ₂d) (.app hP hQ hf₂ ha₂))
      (.mapEq (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha₂ ha₃ hβ₂d)
        (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha₁ ha₂ hβ₁d) (.app hP hQ hf₁ ha₁))
        (.app hP hQ hf₂ ha₂) (.appEq hP hQ hf₁ hf₂ ha₁ ha₂ hα₁d hβ₁d))
      (.appEq hP hQ hf₂ hf₃ ha₂ ha₃ hα₂d hβ₂d)
  have hu2 : gMap Q (gSubEqSingle hβ₂) (gMap Q (gSubEqSingle hβ₁) (gApp sf₁ sa₁)) =
      gMap Q (gSubEqSingle (gTrans hβ₁ hβ₂)) (gApp sf₁ sa₁) :=
    (gMap_trans Q (gSubEqSingle hβ₁) (gSubEqSingle hβ₂) (gApp sf₁ sa₁)).symm.trans
      (congrArg (fun u ↦ gMap Q u (gApp sf₁ sa₁)) (gSubEqSingle_comp_eq hβ₁ hβ₂))
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP ha₃))
    (.map (.ext hG hP) hQ (denSubEq_subEqSingle hG hP ha₁ ha₃ (.trans ha₂ hβ₁d hβ₂d))
      (.app hP hQ hf₁ ha₁))
    (.app hP hQ hf₃ ha₃) hL hR rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hu2) HEq.rfl
    (gAppEq_trans hα₁ hα₂ hβ₁ hβ₂)

/-- Soundness step for `eqTmEq_sndEq_trans`. -/
theorem sound_eqTmEq_sndEq_trans {G : Grpd.{1, 1}} {Γ : RawCtx} {A B : RawTy}
    {p₁ p₂ p₃ : RawTm} {α₁ α₂ : RawTmEq}
    {P : G ⥤ Grpd.{1, 1}} {Q : gExt G P ⥤ Grpd.{1, 1}}
    {sp₁ sp₂ sp₃ : DepSection G (gSigma P Q)}
    {hα₁ : DepHomotopy sp₁ sp₂} {hα₂ : DepHomotopy sp₂ sp₃}
    (hG : DenCtx Γ G) (hP : DenTy G A P) (hQ : DenTy (gExt G P) B Q)
    (hp₁ : DenTm G (gSigma P Q) p₁ sp₁) (hp₂ : DenTm G (gSigma P Q) p₂ sp₂)
    (hp₃ : DenTm G (gSigma P Q) p₃ sp₃)
    (hα₁d : DenTmEq G (gSigma P Q) α₁ hα₁) (hα₂d : DenTmEq G (gSigma P Q) α₂ hα₂) :
    SoundProp (.eqTmEq Γ (.sndEq A B p₁ p₃ (.trans p₂ α₁ α₂))
      (.trans (.map (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂)) (.snd A B p₂))
        (.mapEq (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂))
          (.map (.ext Γ A) B
            (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α₁)) (.snd A B p₁))
          (.snd A B p₂) (.sndEq A B p₁ p₂ α₁))
        (.sndEq A B p₂ p₃ α₂))
      (.map (.ext Γ A) B
        (subEqSingle Γ A (.fst A B p₁) (.fst A B p₃) (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)))
        (.snd A B p₁))
      (.snd A B p₃) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₃)))) := by
  have hL : DenTmEq G (gSubSingle (gFst sp₃) ⋙ Q) _ (gSndEq (gTrans hα₁ hα₂)) :=
    .sndEq hP hQ hp₁ hp₃ (.trans hp₂ hα₁d hα₂d)
  have hR : DenTmEq G (gSubSingle (gFst sp₃) ⋙ Q) _
      (gTrans (gMapEq Q (gSubEqSingle (gFstEq hα₂)) (gSndEq hα₁)) (gSndEq hα₂)) :=
    .trans (.map (.ext hG hP) hQ
        (denSubEq_subEqSingle hG hP (.fst hP hQ hp₂) (.fst hP hQ hp₃) (.fstEq hP hQ hp₂ hp₃ hα₂d))
        (.snd hP hQ hp₂))
      (.mapEq (.ext hG hP) hQ
        (denSubEq_subEqSingle hG hP (.fst hP hQ hp₂) (.fst hP hQ hp₃) (.fstEq hP hQ hp₂ hp₃ hα₂d))
        (.map (.ext hG hP) hQ
          (denSubEq_subEqSingle hG hP (.fst hP hQ hp₁) (.fst hP hQ hp₂)
            (.fstEq hP hQ hp₁ hp₂ hα₁d))
          (.snd hP hQ hp₁))
        (.snd hP hQ hp₂) (.sndEq hP hQ hp₁ hp₂ hα₁d))
      (.sndEq hP hQ hp₂ hp₃ hα₂d)
  have hu2 : gMap Q (gSubEqSingle (gFstEq hα₂))
        (gMap Q (gSubEqSingle (gFstEq hα₁)) (gSnd sp₁)) =
      gMap Q (gSubEqSingle (gFstEq (gTrans hα₁ hα₂))) (gSnd sp₁) := by
    rw [← gMap_trans Q (gSubEqSingle (gFstEq hα₁)) (gSubEqSingle (gFstEq hα₂)),
      gSubEqSingle_comp_eq, ← gFstEq_trans hα₁ hα₂]
  exact sound_eqTmEq_of_heq hG (.substTy (.ext hG hP) hQ (denSub_subSingle hG hP (.fst hP hQ hp₃)))
    (.map (.ext hG hP) hQ
      (denSubEq_subEqSingle hG hP (.fst hP hQ hp₁) (.fst hP hQ hp₃)
        (.fstEq hP hQ hp₁ hp₃ (.trans hp₂ hα₁d hα₂d)))
      (.snd hP hQ hp₁))
    (.snd hP hQ hp₃) hL hR rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hu2) HEq.rfl
    (gSndEq_trans hα₁ hα₂)

/-- Groupoid soundness rule for `Judge.eqTmEq_refl`. -/
theorem sound_rule_eqTmEq_refl {Γ A M₁ M₂ α} (ih : SoundProp (.wfTmEq Γ α M₁ M₂ A)) : SoundProp
    (.eqTmEq Γ α α M₁ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ⟩ := ih
  exact ⟨G, P, s1, s2, β, hG, hP, h1, h2, hβ, hβ⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_symm`. -/
theorem sound_rule_eqTmEq_symm {Γ A M₁ M₂ α₁ α₂} (ih : SoundProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A)) :
    SoundProp (.eqTmEq Γ α₂ α₁ M₁ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hα1, hα2⟩ := ih
  exact ⟨G, P, s1, s2, β, hG, hP, h1, h2, hα2, hα1⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_trans`. -/
theorem sound_rule_eqTmEq_trans {Γ A M₁ M₂ α₁ α₂ α₃} (ih1 : SoundProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A))
    (ih2 : SoundProp (.eqTmEq Γ α₂ α₃ M₁ M₂ A)) : SoundProp (.eqTmEq Γ α₁ α₃ M₁ M₂ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, ha, hb⟩ := ih1
  obtain ⟨G', P', s1', s2', β', hG', hP', h1', h2', hb', hc⟩ := ih2
  have eG := denCtx_unique hG hG'; subst eG; have eP := denTy_unique hP hP'; subst eP
  obtain ⟨_, e1, e2, eβ⟩ := denTmEq_unique hb hb'; cases e1; cases e2; cases eβ
  exact ⟨G, P, s1, s2, β, hG, hP, h1, h2, ha, hc⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_conv`. -/
theorem sound_rule_eqTmEq_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂} (ih : SoundProp (.eqTmEq Γ₁ α₁ α₂
    M₁ M₂ A₁)) (ihΓ : SoundProp (.eqCtx Γ₁ Γ₂)) (ihA : SoundProp (.eqTy Γ₁ A₁ A₂)) (ih1 : SoundProp
    (.eqTm Γ₁ M₁ M₁' A₁)) (ih2 : SoundProp (.eqTm Γ₁ M₂ M₂' A₁)) : SoundProp (.eqTmEq Γ₂ α₁ α₂ M₁'
    M₂' A₂) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hd1, hd2⟩ := ih
  obtain ⟨G', hG1, hG2⟩ := ihΓ; have eG := denCtx_unique hG hG1; subst eG
  obtain ⟨G2, P', hG2', hA1, hA2⟩ := ihA; have eG2 := denCtx_unique hG hG2'; subst eG2
  have eP := denTy_unique hP hA1; subst eP
  obtain ⟨G3, P3, s1', hG3, hP3, ha1, hb1⟩ := ih1
  have e3 := denCtx_unique hG hG3; subst e3; have eP3 := denTy_unique hP hP3; subst eP3
  have es1 := eq_of_heq (denTm_unique h1 ha1).2; subst es1
  obtain ⟨G4, P4, s2', hG4, hP4, ha2, hb2⟩ := ih2
  have e4 := denCtx_unique hG hG4; subst e4; have eP4 := denTy_unique hP hP4; subst eP4
  have es2 := eq_of_heq (denTm_unique h2 ha2).2; subst es2
  exact ⟨G, P, s1, s2, β, hG2, hA2, hb1, hb2, hd1, hd2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_refl_cong`. -/
theorem sound_rule_eqTmEq_refl_cong {Γ A M₁ M₂} (ih : SoundProp (.eqTm Γ M₁ M₂ A)) : SoundProp
    (.eqTmEq Γ (.refl M₁) (.refl M₂) M₁ M₂ A) := by
  obtain ⟨G, P, s, hG, hP, h1, h2⟩ := ih
  exact ⟨G, P, s, s, gRefl s, hG, hP, h1, h2, .refl h1, .refl h2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_symm_cong`. -/
theorem sound_rule_eqTmEq_symm_cong {Γ A M₁ M₂ α₁ α₂} (ih : SoundProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A)) :
    SoundProp (.eqTmEq Γ (.symm α₁) (.symm α₂) M₂ M₁ A) := by
  obtain ⟨G, P, s1, s2, β, hG, hP, h1, h2, hd1, hd2⟩ := ih
  exact ⟨G, P, s2, s1, gSymm β, hG, hP, h2, h1, .symm hd1, .symm hd2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_trans_cong`. -/
theorem sound_rule_eqTmEq_trans_cong {Γ A M₁ M₂ M₂' M₃ α₁ α₁' α₂ α₂'}
    (ihM : SoundProp (.eqTm Γ M₂ M₂' A)) (ih1 : SoundProp (.eqTmEq Γ α₁ α₁' M₁ M₂ A))
    (ih2 : SoundProp (.eqTmEq Γ α₂ α₂' M₂ M₃ A)) :
    SoundProp (.eqTmEq Γ (.trans M₂ α₁ α₂) (.trans M₂' α₁' α₂') M₁ M₃ A) := by
  obtain ⟨G, P, s1, s2, β1, hG, hP, h1, h2, ha1, hb1⟩ := ih1
  obtain ⟨G0, P0, s20, hG0, hP0, hm2a, hm2b⟩ := ihM
  have eG0 := denCtx_unique hG hG0; subst eG0; have eP0 := denTy_unique hP hP0; subst eP0
  have es0 := eq_of_heq (denTm_unique h2 hm2a).2; subst es0
  obtain ⟨G', P', s2', s3, β2, hG', hP', h2', h3, ha2, hb2⟩ := ih2
  have eG := denCtx_unique hG hG'; subst eG; have eP := denTy_unique hP hP'; subst eP
  have es := eq_of_heq (denTm_unique h2 h2').2; subst es
  exact ⟨G, P, s1, s3, gTrans β1 β2, hG, hP, h1, h3, .trans h2 ha1 ha2, .trans hm2b hb1 hb2⟩

/-- Groupoid soundness rule for `Judge.eqTmEq_substTmEq_cong`. -/
theorem sound_rule_eqTmEq_substTmEq_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂ θ₁ θ₂}
    (ihΔ : SoundProp (.eqCtx Δ₁ Δ₂)) (ihA : SoundProp (.eqTy Δ₁ A₁ A₂))
    (ihM1 : SoundProp (.eqTm Δ₁ M₁ M₁' A₁)) (ihM2 : SoundProp (.eqTm Δ₁ M₂ M₂' A₁))
    (ihθ : SoundProp (.eqSub Γ θ₁ θ₂ Δ₁)) (ihα : SoundProp (.eqTmEq Δ₁ α₁ α₂ M₁ M₂ A₁)) :
    SoundProp (.eqTmEq Γ (.substTmEq Δ₁ A₁ M₁ M₂ α₁ θ₁) (.substTmEq Δ₂ A₂ M₁' M₂' α₂ θ₂)
      (.substTm Δ₁ A₁ M₁ θ₁) (.substTm Δ₁ A₁ M₂ θ₁) (.substTy Δ₁ A₁ θ₁)) := by
  obtain ⟨D, hD1, hD2⟩ := ihΔ
  obtain ⟨D', P, hD', hA1, hA2⟩ := ihA; have eD := denCtx_unique hD1 hD'; subst eD
  obtain ⟨D1, P1, s1, hD1', hP1, hm1a, hm1b⟩ := ihM1
  have e1 := denCtx_unique hD1 hD1'; subst e1; have eP1 := denTy_unique hA1 hP1; subst eP1
  obtain ⟨D2, P2, s2, hD2', hP2, hm2a, hm2b⟩ := ihM2
  have e2 := denCtx_unique hD1 hD2'; subst e2; have eP2 := denTy_unique hA1 hP2; subst eP2
  obtain ⟨G, D3, f, hG, hD3, hθ1, hθ2⟩ := ihθ; have e3 := denCtx_unique hD1 hD3; subst e3
  obtain ⟨D4, P4, u1, u2, β, hD4, hP4, hu1, hu2, hα1, hα2⟩ := ihα
  have e4 := denCtx_unique hD1 hD4; subst e4; have eP4 := denTy_unique hA1 hP4; subst eP4
  have eu1 := eq_of_heq (denTm_unique hm1a hu1).2; subst eu1
  have eu2 := eq_of_heq (denTm_unique hm2a hu2).2; subst eu2
  exact ⟨G, f ⋙ P, gSubstTm s1 f, gSubstTm s2 f, gSubstTmEq β f, hG, .substTy hD1 hA1 hθ1,
    .substTm hD1 hA1 hθ1 hm1a, .substTm hD1 hA1 hθ1 hm2a,
    .substTmEq hD1 hA1 hθ1 hm1a hm2a hα1, .substTmEq hD2 hA2 hθ2 hm1b hm2b hα2⟩

end

end Papers.arxiv_2308_09621
