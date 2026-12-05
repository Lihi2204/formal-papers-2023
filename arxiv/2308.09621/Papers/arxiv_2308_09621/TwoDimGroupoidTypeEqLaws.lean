module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 Dmitry Filippov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09621.TwoDimGroupoidEqLaws

/-!
# Type-Former Term-Equivalence Coherence Laws in the Pure Groupoid Model `𝒢`

Proves the pointwise `DepHomotopy` coherence laws for `Π`, `Σ`, `Id`, and `U` term-equivalence
rules of 2DTT in the pure groupoid model `𝒢` (Section 4 of Dmitry Filippov, *Canonicity and
Computability in Homotopy Type Theory*, `arXiv:2308.09621`).
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

private lemma cast_heq_t {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private lemma depSec_cast_heq {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}} (h : A = B)
    (M : DepSection Γ A) : HEq (h ▸ M : DepSection Γ B) M := by
  subst h; rfl

private lemma depHom_cast_src_heq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {M₁ M₂ N : DepSection Γ A} (h : M₁ = M₂) (α : DepHomotopy M₁ N) :
    HEq (h ▸ α : DepHomotopy M₂ N) α := by
  subst h; rfl

private lemma eqToHom_heq_id_t {C : Type*} [Category C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 b) := by
  subst h; simp only [eqToHom_refl, heq_eq_eq]

private lemma eqToHom_rfl_conj_eq_t {C : Type*} [Category C] {a b : C} (m : a ⟶ b) :
    m = eqToHom rfl ≫ m ≫ eqToHom rfl := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_left_heq_t {C : Type*} [Category C] {a b c : C}
    (h : a = b) (m : b ⟶ c) : HEq (eqToHom h ≫ m) m := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_conj_heq_t {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) (m : b ⟶ c) : HEq (eqToHom h1 ≫ m ≫ eqToHom h2) m := by
  subst h1; subst h2; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma depSection_obj_heq_t {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N) (x : Γ) :
    HEq (M.obj x) (N.obj x) := by
  subst hAB; cases hMN; rfl

private lemma depSection_map_heq_eq_t {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (M : DepSection Γ A) {x y : Γ} {p q : x ⟶ y} (h : p = q) : HEq (M.map p) (M.map q) := by
  subst h; rfl

private lemma depHomotopy_app_heq_t {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M₁ M₂ : DepSection Γ A} {N₁ N₂ : DepSection Γ B}
    (h1 : HEq M₁ N₁) (h2 : HEq M₂ N₂) {α : DepHomotopy M₁ M₂} {β : DepHomotopy N₁ N₂}
    (hαβ : HEq α β) (x : Γ) : HEq (α.app x) (β.app x) := by
  subst hAB; cases h1; cases h2; cases hαβ; rfl

private lemma gFunctor_map_heq_t {G₁ G₂ : Grpd.{1, 1}} (F : G₁ ⥤ G₂) {u₁ u₂ v₁ v₂ : G₁}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} (hm : HEq m₁ m₂) :
    HEq (F.map m₁) (F.map m₂) := by
  subst hu; subst hv; cases hm; rfl

private lemma gComp_heq_t {C : Type*} [Category C] {u₁ u₂ v₁ v₂ w₁ w₂ : C}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} {n₁ : v₁ ⟶ w₁} {n₂ : v₂ ⟶ w₂}
    (hm : HEq m₁ m₂) (hn : HEq n₁ n₂) : HEq (m₁ ≫ n₁) (m₂ ≫ n₂) := by
  subst hu; subst hv; subst hw; cases hm; cases hn; rfl

private lemma gSubSingle_liftSub_eq_t {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gSubSingle (gSubstTm a θ) ⋙ (gLiftSub A θ ⋙ B) :=
  congrArg (· ⋙ B)
    ((gExtSub_comp (A := A) θ (𝟭 Δ) a).trans (gSubSingle_comp_gLiftSub θ (gSubstTm a θ)).symm)

private lemma gExtSub_comp_gLiftSub_eq_t {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Γ (θ ⋙ A)) :
    gSubSingle a ⋙ (gLiftSub A θ ⋙ B) = gExtSub θ a ⋙ B :=
  congrArg (· ⋙ B) (gSubSingle_comp_gLiftSub θ a)

private lemma gMap_inv_cancel_map_t {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {a₁ a₂ : DepSection Γ (θ₂ ⋙ A)} (β : DepHomotopy a₁ a₂) (x : Γ) :
    HEq ((A.map (δ.app x)).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x))) (β.app x) := by
  have h1 := (heq_of_eq (grpd_map_comp_map A (Groupoid.inv (δ.app x)) (δ.app x) (β.app x))).trans
    (eqToHom_conj_heq_t _ _ _)
  have h2 := (heq_of_eq (grpd_map_eq_map A (Groupoid.inv_comp (δ.app x)) (β.app x))).trans
    (eqToHom_conj_heq_t _ _ _)
  have h3 := (heq_of_eq (grpd_map_id_map A (θ₂.obj x) (β.app x))).trans (eqToHom_conj_heq_t _ _ _)
  exact h1.symm.trans (h2.trans h3)

private lemma depSec_obj_at_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {u₁ : DepSection X P₁} {u₂ : DepSection X P₂} (hu : HEq u₁ u₂) (a : X) :
    HEq (u₁.obj a) (u₂.obj a) := by
  subst hP; cases hu; rfl

private lemma depSec_map_at_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {u₁ : DepSection X P₁} {u₂ : DepSection X P₂} (hu : HEq u₁ u₂) {a₁ a₂ : X} (k : a₁ ⟶ a₂) :
    HEq (u₁.map k) (u₂.map k) := by
  subst hP; cases hu; rfl

private lemma depSec_fmap_obj_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {u₁ : DepSection X P₁} {u₂ : DepSection X P₂} (hu : HEq u₁ u₂) {a₁ a₂ : X} (k : a₁ ⟶ a₂) :
    HEq ((P₁.map k).obj (u₁.obj a₁)) ((P₂.map k).obj (u₂.obj a₁)) := by
  subst hP; cases hu; rfl

private lemma depHom_app_at_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {u₁ v₁ : DepSection X P₁} {u₂ v₂ : DepSection X P₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
    {k₁ : u₁ ⟶ v₁} {k₂ : u₂ ⟶ v₂} (hk : HEq k₁ k₂) (a : X) :
    HEq (k₁.app a) (k₂.app a) := by
  subst hP; cases hu; cases hv; cases hk; rfl

private lemma gObj_fst_eq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {z₁ : GrothendieckObj X P₁} {z₂ : GrothendieckObj X P₂} (hz : HEq z₁ z₂) :
    z₁.fst = z₂.fst := by
  subst hP; cases hz; rfl

private lemma gObj_snd_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {z₁ : GrothendieckObj X P₁} {z₂ : GrothendieckObj X P₂} (hz : HEq z₁ z₂) :
    HEq z₁.snd z₂.snd := by
  subst hP; cases hz; rfl

private lemma gHom_base_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {z₁ w₁ : GrothendieckObj X P₁} {z₂ w₂ : GrothendieckObj X P₂}
    (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) {m₁ : z₁ ⟶ w₁} {m₂ : z₂ ⟶ w₂} (hm : HEq m₁ m₂) :
    HEq m₁.base m₂.base := by
  subst hP; cases hz; cases hw; cases hm; rfl

private lemma gHom_fiber_heq {X : Grpd.{1, 1}} {P₁ P₂ : X ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
    {z₁ w₁ : GrothendieckObj X P₁} {z₂ w₂ : GrothendieckObj X P₂}
    (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) {m₁ : z₁ ⟶ w₁} {m₂ : z₂ ⟶ w₂} (hm : HEq m₁ m₂) :
    HEq m₁.fiber m₂.fiber := by
  subst hP; cases hz; cases hw; cases hm; rfl

private lemma gMap_congr_heq {Γ Δ : Grpd.{1, 1}} (B : Δ ⥤ Grpd.{1, 1})
    {F₁ F₂ G₁ G₂ : Γ ⥤ Δ} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂} (hη : HEq η₁ η₂)
    {u₁ : DepSection Γ (F₁ ⋙ B)} {u₂ : DepSection Γ (F₂ ⋙ B)} (hu : HEq u₁ u₂) :
    HEq (gMap B η₁ u₁) (gMap B η₂ u₂) := by
  subst hF; subst hG; cases hη; cases hu; rfl

private lemma natTrans_heq_of_app {Γ Δ : Grpd.{1, 1}} {F₁ F₂ G₁ G₂ : Γ ⥤ Δ}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (η₁ : F₁ ⟶ G₁) (η₂ : F₂ ⟶ G₂)
    (hpt : ∀ x, HEq (η₁.app x) (η₂.app x)) : HEq η₁ η₂ := by
  subst hF; subst hG
  exact heq_of_eq (NatTrans.ext (funext fun x ↦ eq_of_heq (hpt x)))

private lemma gLiftSub_map_gVert {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} (θ : Γ ⥤ Δ)
    {x : Γ} {a₁ a₂ : A.obj (θ.obj x)} (k : a₁ ⟶ a₂) :
    (gLiftSub A θ).map (gVert (A := θ ⋙ A) k) = gVert (A := A) k :=
  GrothendieckHom.ext (θ.map_id x) ((eqToHom_left_heq_t _ k).trans (eqToHom_left_heq_t _ k).symm)

private lemma hcomp_id_gSubEqSingle {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {a₁ a₂ : DepSection Δ A} (β : DepHomotopy a₁ a₂)
    (β' : DepHomotopy (gMap A (𝟙 θ) (gSubstTm a₁ θ)) (gSubstTm a₂ θ))
    (hβ' : HEq β' (gSubstTmEq β θ)) :
    HEq (𝟙 θ ◫ gSubEqSingle β) (gExtSubEq (𝟙 θ) β') := by
  have hF1 : θ ⋙ gSubSingle a₁ = gExtSub θ (gSubstTm a₁ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₁
  have hF2 : θ ⋙ gSubSingle a₂ = gExtSub θ (gSubstTm a₂ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₂
  refine natTrans_heq_of_app hF1 hF2 _ _ (fun x ↦ ?_)
  have happ : (𝟙 θ ◫ gSubEqSingle β).app x = gVert (A := A) (β.app (θ.obj x)) :=
    hcomp_id_left_app θ (gSubEqSingle β) x
  have hbase : ((𝟙 θ ◫ gSubEqSingle β).app x).base = ((gExtSubEq (𝟙 θ) β').app x).base :=
    (congrArg GrothendieckHom.base happ).trans rfl
  have hfib1 : HEq ((𝟙 θ ◫ gSubEqSingle β).app x).fiber (β.app (θ.obj x)) := by
    have hf0 : HEq ((𝟙 θ ◫ gSubEqSingle β).app x).fiber
        (gVert (A := A) (β.app (θ.obj x))).fiber := by rw [happ]; rfl
    exact hf0.trans (eqToHom_left_heq_t _ (β.app (θ.obj x)))
  have hfib2 : HEq ((gExtSubEq (𝟙 θ) β').app x).fiber (β.app (θ.obj x)) :=
    depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ (gSubstTm a₁ θ))) HEq.rfl hβ' x
  exact heq_of_eq (GrothendieckHom.ext hbase (hfib1.trans hfib2.symm))

/-! ### `Π`-Type Term-Equivalence Laws -/

/-- `gAppEq (gFunext α) (gRefl a) ≍ gSubstTmEq α' (gSubSingle a)` in `𝒢`. -/
theorem gAppEq_gFunext {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} (α : DepHomotopy (gWkApp f₁) (gWkApp f₂))
    (a : DepSection Γ A)
    {w₁ w₂ : DepSection (gExt Γ A) B} (hw₁ : HEq w₁ (gWkApp f₁)) (hw₂ : HEq w₂ (gWkApp f₂))
    (α' : DepHomotopy w₁ w₂) (hα' : HEq α' α) :
    HEq (gAppEq (gFunext α) (gRefl a)) (gSubstTmEq α' (gSubSingle a)) := by
  have h1 : gMap B (gSubEqSingle (gRefl a)) (gApp f₁ a) = gSubstTm w₁ (gSubSingle a) := by
    rw [gSubEqSingle_refl, gMap_refl]
    exact congrArg (fun s ↦ gSubstTm s (gSubSingle a)) (eq_of_heq hw₁).symm
  have h2 : gApp f₂ a = gSubstTm w₂ (gSubSingle a) :=
    congrArg (fun s ↦ gSubstTm s (gSubSingle a)) (eq_of_heq hw₂).symm
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) (heq_of_eq h2) _ _ (fun x ↦ ?_)
  have hαx := depHomotopy_app_heq_t rfl hw₁ hw₂ hα' ⟨x, a.obj x⟩
  refine (heq_of_eq (gAppEq_app_alt (gFunext α) (gRefl a) x)).trans ?_
  change HEq ((f₁.obj x).map (𝟙 (a.obj x)) ≫ α.app ⟨x, a.obj x⟩) (α'.app ⟨x, a.obj x⟩)
  rw [(f₁.obj x).map_id]
  exact (eqToHom_left_heq_t _ _).trans hαx.symm

/-- `gAppEq (gRefl (gLam b)) β ≍ gResp B b (gSubEqSingle β)` in `𝒢`. -/
theorem gAppEq_refl_gLam {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) {a₁ a₂ : DepSection Γ A} (β : DepHomotopy a₁ a₂) :
    HEq (gAppEq (gRefl (gLam b)) β) (gResp B b (gSubEqSingle β)) := by
  have h1 : gMap B (gSubEqSingle β) (gApp (gLam b) a₁) =
      gMap B (gSubEqSingle β) (gSubstTm b (gSubSingle a₁)) :=
    congrArg (gMap B (gSubEqSingle β)) (gApp_gLam b a₁)
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) (heq_of_eq (gApp_gLam b a₂)) _ _ (fun x ↦ ?_)
  refine (heq_of_eq (gAppEq_app_alt (gRefl (gLam b)) β x)).trans ?_
  change HEq (b.map (gVert (β.app x)) ≫ 𝟙 (b.obj ⟨x, a₂.obj x⟩)) (b.map (gVert (β.app x)))
  rw [Category.comp_id]

/-- `gAppEq (gRefl f) (gRefl a) ≍ gRefl (gApp f a)` in `𝒢`. -/
theorem gAppEq_refl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) (a : DepSection Γ A) :
    HEq (gAppEq (gRefl f) (gRefl a)) (gRefl (gApp f a)) := by
  have h1 : gMap B (gSubEqSingle (gRefl a)) (gApp f a) = gApp f a := by
    rw [gSubEqSingle_refl]; exact gMap_refl B (gSubSingle a) (gApp f a)
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) HEq.rfl _ _ (fun x ↦ ?_)
  refine (heq_of_eq (gAppEq_app_alt (gRefl f) (gRefl a) x)).trans ?_
  change HEq ((f.obj x).map (𝟙 (a.obj x)) ≫ 𝟙 ((f.obj x).obj (a.obj x)))
    (𝟙 ((f.obj x).obj (a.obj x)))
  rw [(f.obj x).map_id, Category.comp_id]
  exact eqToHom_heq_id_t _

/-- Functoriality of `gAppEq` under transitivity in `𝒢`. -/
theorem gAppEq_trans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ f₃ : DepSection Γ (gPi A B)} {a₁ a₂ a₃ : DepSection Γ A}
    (α₁ : DepHomotopy f₁ f₂) (α₂ : DepHomotopy f₂ f₃)
    (β₁ : DepHomotopy a₁ a₂) (β₂ : DepHomotopy a₂ a₃) :
    HEq (gAppEq (gTrans α₁ α₂) (gTrans β₁ β₂))
      (gTrans (gMapEq B (gSubEqSingle β₂) (gAppEq α₁ β₁)) (gAppEq α₂ β₂)) := by
  have hsub : gSubEqSingle (gTrans β₁ β₂) = gSubEqSingle β₁ ≫ gSubEqSingle β₂ := by
    ext x
    refine GrothendieckHom.ext (Category.id_comp _).symm ?_
    change HEq (eqToHom _ ≫ β₁.app x ≫ β₂.app x)
      (eqToHom _ ≫ (A.map (𝟙 x)).map (eqToHom _ ≫ β₁.app x) ≫ eqToHom _ ≫ β₂.app x)
    have hL1 : HEq ((A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x (a₁.obj x)) ≫ β₁.app x))
        (β₁.app x) := by
      rw [(A.map (𝟙 x)).map_comp, gFunctor_map_eqToHom]
      exact (eqToHom_left_heq_t _ _).trans
        ((heq_of_eq (grpd_map_id_map A x (β₁.app x))).trans (eqToHom_conj_heq_t _ _ _))
    have hdom1 : (A.map (𝟙 x)).obj ((A.map (𝟙 x)).obj (a₁.obj x)) = a₁.obj x := by
      rw [grpd_map_id_obj, grpd_map_id_obj]
    have hL : HEq (eqToHom (grpd_map_id_obj A x (a₁.obj x)) ≫ β₁.app x ≫ β₂.app x)
        (β₁.app x ≫ β₂.app x) := eqToHom_left_heq_t _ _
    have hR : HEq (eqToHom (grpd_map_comp_obj A (𝟙 x) (𝟙 x) (a₁.obj x)) ≫
        (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x (a₁.obj x)) ≫ β₁.app x) ≫
        eqToHom (grpd_map_id_obj A x (a₂.obj x)) ≫ β₂.app x) (β₁.app x ≫ β₂.app x) :=
      (eqToHom_left_heq_t _ _).trans
        (gComp_heq_t hdom1 (grpd_map_id_obj A x (a₂.obj x)) rfl hL1 (eqToHom_left_heq_t _ _))
    exact hL.trans hR.symm
  have h1 : gMap B (gSubEqSingle (gTrans β₁ β₂)) (gApp f₁ a₁) =
      gMap B (gSubEqSingle β₂) (gMap B (gSubEqSingle β₁) (gApp f₁ a₁)) := by
    rw [hsub]; exact gMap_trans B (gSubEqSingle β₁) (gSubEqSingle β₂) (gApp f₁ a₁)
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) HEq.rfl _ _ (fun x ↦ ?_)
  have hL : (gAppEq (gTrans α₁ α₂) (gTrans β₁ β₂)).app x =
      (f₁.obj x).map (β₁.app x ≫ β₂.app x) ≫ (α₁.app x).app (a₃.obj x) ≫
        (α₂.app x).app (a₃.obj x) :=
    gAppEq_app_alt (gTrans α₁ α₂) (gTrans β₁ β₂) x
  have hR : (gTrans (gMapEq B (gSubEqSingle β₂) (gAppEq α₁ β₁)) (gAppEq α₂ β₂)).app x =
      ((gFiber B x).map (β₂.app x)).map
        ((f₁.obj x).map (β₁.app x) ≫ (α₁.app x).app (a₂.obj x)) ≫
        ((f₂.obj x).map (β₂.app x) ≫ (α₂.app x).app (a₃.obj x)) := by
    change ((gFiber B x).map (β₂.app x)).map ((gAppEq α₁ β₁).app x) ≫ (gAppEq α₂ β₂).app x = _
    rw [gAppEq_app_alt α₁ β₁ x, gAppEq_app_alt α₂ β₂ x]; rfl
  rw [hL, hR, (f₁.obj x).map_comp, ((gFiber B x).map (β₂.app x)).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((f₁.obj x).map (β₂.app x)) ((α₁.app x).app (a₃.obj x)),
    ← (α₁.app x).naturality (β₂.app x), Category.assoc]
  exact eqToHom_left_heq_t _ _

/-- `gAppEq` commutes with `gMapEq` on `Π`-types in `𝒢`. -/
theorem gAppEq_mapEq_pi {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {f₁ f₂ : DepSection Γ (θ₁ ⋙ gPi A B)} (α : DepHomotopy f₁ f₂)
    {a₁ a₂ : DepSection Γ (θ₂ ⋙ A)} (β : DepHomotopy a₁ a₂)
    {f₁' f₂' : DepSection Γ (gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))}
    (hf₁' : HEq f₁' f₁) (hf₂' : HEq f₂' f₂) (α' : DepHomotopy f₁' f₂') (hα' : HEq α' α)
    {g₁ g₂ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B))}
    (hg₁ : HEq g₁ (gMap (gPi A B) δ f₁)) (hg₂ : HEq g₂ (gMap (gPi A B) δ f₂))
    (mα : DepHomotopy g₁ g₂) (hmα : HEq mα (gMapEq (gPi A B) δ α))
    (r₂ : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) a₂)) a₂) (hr₂ : HEq r₂ (gRefl a₂))
    {s₁ : DepSection Γ (gExtSub θ₁ (gMap A (gSubEqSymm δ) a₂) ⋙ B)}
    (hs₁ : HEq s₁ (gMap (gLiftSub A θ₁ ⋙ B) (gSubEqSingle (gMapEq A (gSubEqSymm δ) β))
      (gApp f₁' (gMap A (gSubEqSymm δ) a₁))))
    {s₂ : DepSection Γ (gExtSub θ₁ (gMap A (gSubEqSymm δ) a₂) ⋙ B)}
    (hs₂ : HEq s₂ (gApp f₂' (gMap A (gSubEqSymm δ) a₂)))
    (γ : DepHomotopy s₁ s₂)
    (hγ : HEq γ (gAppEq α' (gMapEq A (gSubEqSymm δ) β))) :
    HEq (gAppEq mα β) (gMapEq B (gExtSubEq δ r₂) γ) := by
  have hty2 := gExtSub_comp_gLiftSub_eq_t B θ₂ a₂
  have hty1 := gExtSub_comp_gLiftSub_eq_t B θ₁ (gMap A (gSubEqSymm δ) a₂)
  have hrep : ∀ x, (gExtSubEq δ r₂).app x = gLiftBase (δ.app x) (a₂.obj x) := fun x ↦ by
    have hrx : HEq (r₂.app x) (𝟙 (a₂.obj x)) :=
      depHomotopy_app_heq_t rfl (heq_of_eq (gMap_symm_cancel A δ a₂)) HEq.rfl hr₂ x
    exact GrothendieckHom.ext rfl
      (hrx.trans (eqToHom_heq_id_t (grpd_map_inv_comp_obj' A (δ.app x) (a₂.obj x))).symm)
  have hend2 : HEq (gApp g₂ a₂) (gMap B (gExtSubEq δ r₂) s₂) := by
    have h := gMap_pi_app δ f₂ a₂ f₂' hf₂' g₂ hg₂ r₂ hr₂
    have hsc : s₂ = hty1.symm ▸ gSubstTm (gApp f₂' (gMap A (gSubEqSymm δ) a₂)) (𝟭 Γ) :=
      eq_of_heq (hs₂.trans (cast_heq_t hty1.symm _).symm)
    exact h.trans (heq_of_eq (congrArg (gMap B (gExtSubEq δ r₂)) hsc.symm))
  have hend1 : HEq (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle β) (gApp g₁ a₁))
      (gMap B (gExtSubEq δ r₂) s₁) := by
    let r₁ : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) a₁)) a₁ :=
      (gMap_symm_cancel A δ a₁).symm ▸ gRefl a₁
    have hr₁ : HEq r₁ (gRefl a₁) := depHom_cast_src_heq (gMap_symm_cancel A δ a₁).symm (gRefl a₁)
    have hpi1 := gMap_pi_app δ f₁ a₁ f₁' hf₁' g₁ hg₁ r₁ hr₁
    have hty1a := gExtSub_comp_gLiftSub_eq_t B θ₁ (gMap A (gSubEqSymm δ) a₁)
    let w₁ : DepSection Γ (gExtSub θ₁ (gMap A (gSubEqSymm δ) a₁) ⋙ B) :=
      hty1a.symm ▸ gSubstTm (gApp f₁' (gMap A (gSubEqSymm δ) a₁)) (𝟭 Γ)
    have hw₁ : HEq w₁ (gApp f₁' (gMap A (gSubEqSymm δ) a₁)) := cast_heq_t hty1a.symm _
    let β' : DepHomotopy (gMap A (𝟙 θ₂) a₁) a₂ := (gMap_refl A θ₂ a₁).symm ▸ β
    have hβ' : HEq β' β := depHom_cast_src_heq (gMap_refl A θ₂ a₁).symm β
    let β₁' : DepHomotopy (gMap A (𝟙 θ₁) (gMap A (gSubEqSymm δ) a₁))
        (gMap A (gSubEqSymm δ) a₂) :=
      (gMap_refl A θ₁ (gMap A (gSubEqSymm δ) a₁)).symm ▸ gMapEq A (gSubEqSymm δ) β
    have hβ₁' : HEq β₁' (gMapEq A (gSubEqSymm δ) β) :=
      depHom_cast_src_heq (gMap_refl A θ₁ (gMap A (gSubEqSymm δ) a₁)).symm _
    have hL : HEq (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle β) (gApp g₁ a₁))
        (gMap B (gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) β') w₁) :=
      (gMap_hcomp_gLiftSub B θ₂ β β' hβ' (gApp g₁ a₁) (gMap B (gExtSubEq δ r₁) w₁)
        hpi1.symm).trans (heq_of_eq (gMap_trans B (gExtSubEq δ r₁) (gExtSubEq (𝟙 θ₂) β') w₁).symm)
    have hs1_eq : s₁ = gMap B (gExtSubEq (𝟙 θ₁) β₁') w₁ :=
      eq_of_heq (hs₁.trans (gMap_hcomp_gLiftSub B θ₁ (gMapEq A (gSubEqSymm δ) β) β₁' hβ₁'
        (gApp f₁' (gMap A (gSubEqSymm δ) a₁)) w₁ hw₁))
    have hR : gMap B (gExtSubEq δ r₂) s₁ =
        gMap B (gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ r₂) w₁ :=
      (congrArg (gMap B (gExtSubEq δ r₂)) hs1_eq).trans
        (gMap_trans B (gExtSubEq (𝟙 θ₁) β₁') (gExtSubEq δ r₂) w₁).symm
    have hη : gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) β' =
        gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ r₂ := by
      ext x
      have hbase : ((gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) β').app x).base =
          ((gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ r₂).app x).base :=
        (Category.comp_id (δ.app x)).trans (Category.id_comp (δ.app x)).symm
      refine GrothendieckHom.ext hbase ?_
      have hr1x : HEq (r₁.app x) (𝟙 (a₁.obj x)) :=
        depHomotopy_app_heq_t rfl (heq_of_eq (gMap_symm_cancel A δ a₁)) HEq.rfl hr₁ x
      have hr2x : HEq (r₂.app x) (𝟙 (a₂.obj x)) :=
        depHomotopy_app_heq_t rfl (heq_of_eq (gMap_symm_cancel A δ a₂)) HEq.rfl hr₂ x
      have hβx : HEq (β'.app x) (β.app x) :=
        depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ₂ a₁)) HEq.rfl hβ' x
      have hβ1x : HEq (β₁'.app x) ((A.map (Groupoid.inv (δ.app x))).map (β.app x)) :=
        depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ₁ _)) HEq.rfl hβ₁' x
      have hLf : HEq ((gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) β').app x).fiber (β.app x) := by
        change HEq (eqToHom _ ≫ (A.map (𝟙 (θ₂.obj x))).map (r₁.app x) ≫ β'.app x) (β.app x)
        refine (eqToHom_left_heq_t _ _).trans ?_
        have hstep1 : HEq ((A.map (𝟙 (θ₂.obj x))).map (r₁.app x)) (𝟙 (a₁.obj x)) :=
          (heq_of_eq (grpd_map_id_map A (θ₂.obj x) (r₁.app x))).trans
            ((eqToHom_conj_heq_t _ _ _).trans hr1x)
        have hdom1 : (A.map (𝟙 (θ₂.obj x))).obj ((gMap A δ (gMap A (gSubEqSymm δ) a₁)).obj x) =
            a₁.obj x := by
          have h0 : (gMap A δ (gMap A (gSubEqSymm δ) a₁)).obj x = a₁.obj x :=
            congrArg (fun s : DepSection Γ (θ₂ ⋙ A) ↦ s.obj x) (gMap_symm_cancel A δ a₁)
          rw [h0, grpd_map_id_obj]
        exact (gComp_heq_t hdom1 (grpd_map_id_obj A (θ₂.obj x) (a₁.obj x)) rfl
          hstep1 hβx).trans (heq_of_eq (Category.id_comp (β.app x)))
      have hRf : HEq ((gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ r₂).app x).fiber (β.app x) := by
        change HEq (eqToHom _ ≫ (A.map (δ.app x)).map (β₁'.app x) ≫ r₂.app x) (β.app x)
        refine (eqToHom_left_heq_t _ _).trans ?_
        have hdom1 : (gMap A (𝟙 θ₁) (gMap A (gSubEqSymm δ) a₁)).obj x =
            (A.map (Groupoid.inv (δ.app x))).obj (a₁.obj x) :=
          congrArg (fun s : DepSection Γ (θ₁ ⋙ A) ↦ s.obj x) (gMap_refl A θ₁ _)
        have hstep1 : HEq ((A.map (δ.app x)).map (β₁'.app x)) (β.app x) :=
          (gFunctor_map_heq_t (A.map (δ.app x)) hdom1 rfl hβ1x).trans
            (gMap_inv_cancel_map_t A δ β x)
        have hu : (A.map (δ.app x)).obj ((gMap A (𝟙 θ₁) (gMap A (gSubEqSymm δ) a₁)).obj x) =
            a₁.obj x := by
          rw [hdom1]; exact congrArg (fun s : DepSection Γ (θ₂ ⋙ A) ↦ s.obj x)
            (gMap_symm_cancel A δ a₁)
        have hv : (A.map (δ.app x)).obj ((gMap A (gSubEqSymm δ) a₂).obj x) = a₂.obj x :=
          congrArg (fun s : DepSection Γ (θ₂ ⋙ A) ↦ s.obj x) (gMap_symm_cancel A δ a₂)
        exact (gComp_heq_t hu hv rfl hstep1 hr2x).trans (heq_of_eq (Category.comp_id (β.app x)))
      exact hLf.trans hRf.symm
    exact hL.trans ((heq_of_eq (congrArg (fun η ↦ gMap B η w₁) hη)).trans (heq_of_eq hR.symm))
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have hg1x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₁ x
  have hg2x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₂ x
  have hf1x := depSection_obj_heq_t (gPi_subst θ₁ A B) hf₁' x
  have hf2x := depSection_obj_heq_t (gPi_subst θ₁ A B) hf₂' x
  have hmαx := depHomotopy_app_heq_t (gPi_subst θ₂ A B) hg₁ hg₂ hmα x
  have hαx := depHomotopy_app_heq_t (gPi_subst θ₁ A B) hf₁' hf₂' hα' x
  have hγx := depHomotopy_app_heq_t hty1.symm hs₁ hs₂ hγ x
  have h1 : HEq ((g₁.obj x).map (β.app x))
      ((B.map (gLiftBase (δ.app x) (a₂.obj x))).map
        ((f₁.obj x).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x)))) :=
    (depSec_map_at_heq (gFiber_liftSub A B θ₂ x) hg1x (β.app x)).trans (eqToHom_left_heq_t _ _)
  have h2 : HEq ((mα.app x).app (a₂.obj x))
      ((B.map (gLiftBase (δ.app x) (a₂.obj x))).map
        ((α.app x).app ((A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)))) :=
    depHom_app_at_heq (gFiber_liftSub A B θ₂ x) hg1x hg2x hmαx (a₂.obj x)
  have h3 : HEq (γ.app x)
      ((f₁.obj x).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x)) ≫
        (α.app x).app ((A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x))) := by
    refine hγx.trans ((heq_of_eq (gAppEq_app_alt α' (gMapEq A (gSubEqSymm δ) β) x)).trans ?_)
    exact gComp_heq_t
      (eq_of_heq (depSec_fmap_obj_heq (gFiber_liftSub A B θ₁ x) hf1x
        ((A.map (Groupoid.inv (δ.app x))).map (β.app x))))
      (eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₁ x) hf1x _))
      (eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₁ x) hf2x _))
      (depSec_map_at_heq (gFiber_liftSub A B θ₁ x) hf1x _)
      (depHom_app_at_heq (gFiber_liftSub A B θ₁ x) hf1x hf2x hαx _)
  have ho1 : (((gFiber (gLiftSub A θ₂ ⋙ B) x).map (β.app x)).obj ((g₁.obj x).obj (a₁.obj x))) =
      ((B.map (gLiftBase (δ.app x) (a₂.obj x))).obj
        (((gFiber B (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x))).obj
          ((f₁.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj (a₁.obj x))))) :=
    eq_of_heq ((depSec_fmap_obj_heq (gFiber_liftSub A B θ₂ x) hg1x (β.app x)).trans
      (heq_of_eq (congrArg (fun F : B.obj _ ⥤ B.obj _ ↦
        F.obj ((f₁.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj (a₁.obj x))))
        (gPi_lift_comm B (δ.app x) (β.app x)))))
  have ho2 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₂ x) hg1x (a₂.obj x))
  have ho3 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₂ x) hg2x (a₂.obj x))
  have hL : HEq ((gAppEq mα β).app x)
      ((B.map (gLiftBase (δ.app x) (a₂.obj x))).map
        ((f₁.obj x).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x)) ≫
          (α.app x).app ((A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)))) :=
    (heq_of_eq (gAppEq_app_alt mα β x)).trans
      ((gComp_heq_t ho1 ho2 ho3 h1 h2).trans
        (heq_of_eq ((B.map (gLiftBase (δ.app x) (a₂.obj x))).map_comp _ _).symm))
  have hR : HEq ((gMapEq B (gExtSubEq δ r₂) γ).app x)
      ((B.map (gLiftBase (δ.app x) (a₂.obj x))).map
        ((f₁.obj x).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x)) ≫
          (α.app x).app ((A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)))) := by
    have hauxB : ∀ {g₁ g₂ : (⟨θ₁.obj x, (A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)⟩ :
          gExt Δ A) ⟶ ⟨θ₂.obj x, a₂.obj x⟩} (hg : g₁ = g₂)
        {u₁ u₂ v₁ v₂ : B.obj ⟨θ₁.obj x, (A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)⟩}
        (hu : u₁ = u₂) (hv : v₁ = v₂) {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} (hm : HEq m₁ m₂),
        HEq ((B.map g₁).map m₁) ((B.map g₂).map m₂) := by
      intro g₁ g₂ hg u₁ u₂ v₁ v₂ hu hv m₁ m₂ hm; subst hg; subst hu; subst hv; cases hm; rfl
    have hso1 : s₁.obj x =
        ((gFiber B (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map (β.app x))).obj
          ((f₁.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj (a₁.obj x))) := by
      have haux0 := depSection_obj_heq_t hty1.symm hs₁ x
      have hv1 := gLiftSub_map_gVert θ₁ ((A.map (Groupoid.inv (δ.app x))).map (β.app x))
      have hstep : ∀ {z₁ z₂ : gExt Δ A} {g₁ g₂ : z₁ ⟶ z₂} (hg : g₁ = g₂)
          {u₁ u₂ : B.obj z₁} (hu : u₁ = u₂), (B.map g₁).obj u₁ = (B.map g₂).obj u₂ := by
        intro z₁ z₂ g₁ g₂ hg u₁ u₂ hu; subst hg; subst hu; rfl
      exact eq_of_heq (haux0.trans (heq_of_eq (hstep hv1
        (eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₁ x) hf1x _)))))
    have hso2 : s₂.obj x = (f₂.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj (a₂.obj x)) :=
      eq_of_heq ((depSection_obj_heq_t hty1.symm hs₂ x).trans
        (depSec_obj_at_heq (gFiber_liftSub A B θ₁ x) hf2x _))
    exact hauxB (hrep x) hso1 hso2 h3
  exact hL.trans hR.symm

/-- `gAppEq` on `gResp` of `gLam b` computes to `gResp` of `b` in `𝒢`. -/
theorem gAppEq_resp_lam {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Δ A) B) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (a : DepSection Γ (θ₂ ⋙ A))
    (g₁ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hg₁ : HEq g₁ (gMap (gPi A B) δ (gSubstTm (gLam b) θ₁)))
    (g₂ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hg₂ : HEq g₂ (gSubstTm (gLam b) θ₂))
    (α : DepHomotopy g₁ g₂) (hα : HEq α (gResp (gPi A B) (gLam b) δ))
    (r : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) a)) a) (hr : HEq r (gRefl a)) :
    HEq (gAppEq α (gRefl a)) (gResp B b (gExtSubEq δ r)) := by
  have hty2 := gExtSub_comp_gLiftSub_eq_t B θ₂ a
  have hrep : ∀ x, (gExtSubEq δ r).app x = gLiftBase (δ.app x) (a.obj x) := fun x ↦ by
    have hrx : HEq (r.app x) (𝟙 (a.obj x)) :=
      depHomotopy_app_heq_t rfl (heq_of_eq (gMap_symm_cancel A δ a)) HEq.rfl hr x
    exact GrothendieckHom.ext rfl
      (hrx.trans (eqToHom_heq_id_t (grpd_map_inv_comp_obj' A (δ.app x) (a.obj x))).symm)
  have hend2 : HEq (gApp g₂ a) (gSubstTm b (gExtSub θ₂ a)) := by
    have h2 : g₂ = gLam (gSubstTm b (gLiftSub A θ₂)) :=
      eq_of_heq (hg₂.trans (gLam_subst θ₂ b))
    rw [h2, gApp_gLam]
    exact depSection_heq_of_obj hty2 _ _ (fun _ ↦ HEq.rfl)
      (fun {x y} p ↦ depSection_map_heq_eq_t b (GrothendieckHom.ext rfl HEq.rfl))
  have hend1 : HEq (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle (gRefl a)) (gApp g₁ a))
      (gMap B (gExtSubEq δ r) (gSubstTm b (gExtSub θ₁ (gMap A (gSubEqSymm δ) a)))) := by
    rw [gSubEqSingle_refl, gMap_refl]
    let f₁' : DepSection Γ (gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B)) :=
      gLam (gSubstTm b (gLiftSub A θ₁))
    have hpi := gMap_pi_app δ (gSubstTm (gLam b) θ₁) a f₁' (gLam_subst θ₁ b).symm g₁ hg₁ r hr
    refine hpi.trans ?_
    have hty := gExtSub_comp_gLiftSub_eq_t B θ₁ (gMap A (gSubEqSymm δ) a)
    have h2 : HEq (gSubstTm (gApp f₁' (gMap A (gSubEqSymm δ) a)) (𝟭 Γ))
        (gSubstTm b (gExtSub θ₁ (gMap A (gSubEqSymm δ) a))) := by
      rw [gSubstTm_id, gApp_gLam]
      exact depSection_heq_of_obj hty _ _ (fun _ ↦ HEq.rfl)
        (fun {x y} p ↦ depSection_map_heq_eq_t b (GrothendieckHom.ext rfl HEq.rfl))
    exact heq_of_eq (congrArg (gMap B (gExtSubEq δ r))
      (eq_of_heq ((cast_heq_t hty.symm _).trans h2)))
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have hg1x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₁ x
  have hg2x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₂ x
  have hαx := depHomotopy_app_heq_t (gPi_subst θ₂ A B) hg₁ hg₂ hα x
  have happ := depHom_app_at_heq (gFiber_liftSub A B θ₂ x) hg1x hg2x hαx (a.obj x)
  refine (heq_of_eq (gAppEq_app_alt α (gRefl a) x)).trans ?_
  change HEq ((g₁.obj x).map (𝟙 (a.obj x)) ≫ (α.app x).app (a.obj x))
    (b.map ((gExtSubEq δ r).app x))
  rw [(g₁.obj x).map_id]
  exact (eqToHom_left_heq_t _ _).trans (happ.trans (depSection_map_heq_eq_t b (hrep x).symm))

/-- `gResp` commutes with `gApp`: `gResp (gApp f a) δ ≍ gAppEq (gResp f δ) (gResp a δ)` in `𝒢`. -/
theorem gResp_app {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (f : DepSection Δ (gPi A B)) (a : DepSection Δ A) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (g₁ g₂ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hg₁ : HEq g₁ (gMap (gPi A B) δ (gSubstTm f θ₁))) (hg₂ : HEq g₂ (gSubstTm f θ₂))
    (rf : DepHomotopy g₁ g₂) (hrf : HEq rf (gResp (gPi A B) f δ)) :
    HEq (gResp (gSubSingle a ⋙ B) (gApp f a) δ) (gAppEq rf (gResp A a δ)) := by
  have hty2 := gSubSingle_liftSub_eq_t B θ₂ a
  have hend2 : HEq (gSubstTm (gApp f a) θ₂) (gApp g₂ (gSubstTm a θ₂)) :=
    gApp_subst θ₂ f a g₂ hg₂
  have hend1 : HEq (gMap (gSubSingle a ⋙ B) δ (gSubstTm (gApp f a) θ₁))
      (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle (gResp A a δ))
        (gApp g₁ (gMap A δ (gSubstTm a θ₁)))) := by
    let f₁' : DepSection Γ (gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B)) :=
      (gPi_subst θ₁ A B).symm ▸ gSubstTm f θ₁
    have hf₁' : HEq f₁' (gSubstTm f θ₁) := cast_heq_t (gPi_subst θ₁ A B).symm _
    let r₁ : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁))))
        (gMap A δ (gSubstTm a θ₁)) :=
      (gMap_symm_cancel A δ (gMap A δ (gSubstTm a θ₁))).symm ▸ gRefl (gMap A δ (gSubstTm a θ₁))
    have hr₁ : HEq r₁ (gRefl (gMap A δ (gSubstTm a θ₁))) :=
      depHom_cast_src_heq (gMap_symm_cancel A δ (gMap A δ (gSubstTm a θ₁))).symm _
    have hpi := gMap_pi_app δ (gSubstTm f θ₁) (gMap A δ (gSubstTm a θ₁)) f₁' hf₁' g₁ hg₁ r₁ hr₁
    let ra' : DepHomotopy (gMap A (𝟙 θ₂) (gMap A δ (gSubstTm a θ₁))) (gSubstTm a θ₂) :=
      (gMap_refl A θ₂ (gMap A δ (gSubstTm a θ₁))).symm ▸ gResp A a δ
    have hra' : HEq ra' (gResp A a δ) := depHom_cast_src_heq (gMap_refl A θ₂ _).symm _
    have hty1a := gExtSub_comp_gLiftSub_eq_t B θ₁ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))
    let w₁ : DepSection Γ (gExtSub θ₁ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁))) ⋙ B) :=
      hty1a.symm ▸ gSubstTm (gApp f₁' (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))) (𝟭 Γ)
    have hR : HEq (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle (gResp A a δ))
          (gApp g₁ (gMap A δ (gSubstTm a θ₁))))
        (gMap B (gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) ra') w₁) :=
      (gMap_hcomp_gLiftSub B θ₂ (gResp A a δ) ra' hra' _ (gMap B (gExtSubEq δ r₁) w₁)
        hpi.symm).trans (heq_of_eq (gMap_trans B (gExtSubEq δ r₁) (gExtSubEq (𝟙 θ₂) ra') w₁).symm)
    have hL := gMap_substTy (gSubSingle a) B δ (gSubstTm (gApp f a) θ₁)
    have ha_can : gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)) = gSubstTm a θ₁ :=
      gMap_cancel_symm A δ (gSubstTm a θ₁)
    have hF1 : θ₁ ⋙ gSubSingle a =
        gExtSub θ₁ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁))) := by
      rw [ha_can]; exact gExtSub_comp (A := A) θ₁ (𝟭 Δ) a
    have hF2 : θ₂ ⋙ gSubSingle a = gExtSub θ₂ (gSubstTm a θ₂) := gExtSub_comp (A := A) θ₂ (𝟭 Δ) a
    have hw1_eq : HEq (gSubstTm (gApp f a) θ₁) w₁ := by
      have hsub := gApp_subst θ₁ f a f₁' hf₁'
      have hcast : HEq w₁ (gApp f₁' (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))) :=
        cast_heq_t hty1a.symm _
      have hstep : HEq (gApp f₁' (gSubstTm a θ₁))
          (gApp f₁' (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))) := by rw [ha_can]
      exact hsub.trans (hstep.trans hcast.symm)
    have hη : HEq (δ ◫ 𝟙 (gSubSingle a)) (gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) ra') := by
      refine natTrans_heq_of_app hF1 hF2 _ _ (fun x ↦ ?_)
      have hax : (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁))).obj x = a.obj (θ₁.obj x) :=
        congrArg (fun s : DepSection Γ (θ₁ ⋙ A) ↦ s.obj x) ha_can
      have hauxm : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
          {m₁ : (⟨θ₁.obj x, u₁⟩ : gExt Δ A) ⟶ ⟨θ₂.obj x, a.obj (θ₂.obj x)⟩}
          {m₂ : (⟨θ₁.obj x, u₂⟩ : gExt Δ A) ⟶ ⟨θ₂.obj x, a.obj (θ₂.obj x)⟩}
          (hb : m₁.base = m₂.base) (hf : HEq m₁.fiber m₂.fiber), HEq m₁ m₂ := by
        intro u₁ u₂ hu m₁ m₂ hb hf; subst hu; exact heq_of_eq (GrothendieckHom.ext hb hf)
      have happ := hcomp_id_right_app δ (gSubSingle a) x
      refine hauxm hax.symm
        ((congrArg GrothendieckHom.base happ).trans (Category.comp_id _).symm) ?_
      have hLf : HEq ((δ ◫ 𝟙 (gSubSingle a)).app x).fiber (a.map (δ.app x)) := by
        rw [happ]; rfl
      have hRf : HEq ((gExtSubEq δ r₁ ≫ gExtSubEq (𝟙 θ₂) ra').app x).fiber (a.map (δ.app x)) := by
        change HEq (eqToHom _ ≫ (A.map (𝟙 (θ₂.obj x))).map (r₁.app x) ≫ ra'.app x) _
        refine (eqToHom_left_heq_t _ _).trans ?_
        have hr1x : HEq (r₁.app x) (𝟙 ((A.map (δ.app x)).obj (a.obj (θ₁.obj x)))) :=
          depHomotopy_app_heq_t rfl (heq_of_eq (gMap_symm_cancel A δ _)) HEq.rfl hr₁ x
        have hrax : HEq (ra'.app x) (a.map (δ.app x)) :=
          depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ₂ _)) HEq.rfl hra' x
        have hstep1 : HEq ((A.map (𝟙 (θ₂.obj x))).map (r₁.app x))
            (𝟙 ((A.map (δ.app x)).obj (a.obj (θ₁.obj x)))) :=
          (heq_of_eq (grpd_map_id_map A (θ₂.obj x) (r₁.app x))).trans
            ((eqToHom_conj_heq_t _ _ _).trans hr1x)
        have hdom1 : (A.map (𝟙 (θ₂.obj x))).obj
            ((gMap A δ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))).obj x) =
            (A.map (δ.app x)).obj (a.obj (θ₁.obj x)) := by
          have h0 : (gMap A δ (gMap A (gSubEqSymm δ) (gMap A δ (gSubstTm a θ₁)))).obj x =
              (A.map (δ.app x)).obj (a.obj (θ₁.obj x)) :=
            congrArg (fun s : DepSection Γ (θ₂ ⋙ A) ↦ s.obj x) (gMap_symm_cancel A δ _)
          rw [h0, grpd_map_id_obj]
        exact (gComp_heq_t hdom1 (grpd_map_id_obj A (θ₂.obj x) _) rfl
          hstep1 hrax).trans (heq_of_eq (Category.id_comp (a.map (δ.app x))))
      exact hLf.trans hRf.symm
    exact (heq_of_eq hL).trans ((gMap_congr_heq B hF1 hF2 hη hw1_eq).trans hR.symm)
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have hg1x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₁ x
  have hg2x := depSection_obj_heq_t (gPi_subst θ₂ A B) hg₂ x
  have hrfx := depHomotopy_app_heq_t (gPi_subst θ₂ A B) hg₁ hg₂ hrf x
  have h1 : HEq ((g₁.obj x).map (a.map (δ.app x)))
      ((B.map (gLiftBase (δ.app x) (a.obj (θ₂.obj x)))).map
        ((f.obj (θ₁.obj x)).map (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x))))) := by
    have hstep1 := (depSec_map_at_heq (gFiber_liftSub A B θ₂ x) hg1x (a.map (δ.app x))).trans
      (eqToHom_left_heq_t _ _)
    have hfib : HEq ((A.map (Groupoid.inv (δ.app x))).map (a.map (δ.app x)))
        (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x))) := (eqToHom_left_heq_t _ _).symm
    have hdom := gMap_comp_inv_obj A (δ.app x) (a.obj (θ₁.obj x))
    have hfm : HEq ((f.obj (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map (a.map (δ.app x))))
        ((f.obj (θ₁.obj x)).map (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x)))) := by
      have haux2 : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
          {m₁ : u₁ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))}
          {m₂ : u₂ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))} (hm : HEq m₁ m₂),
          HEq ((f.obj (θ₁.obj x)).map m₁) ((f.obj (θ₁.obj x)).map m₂) := by
        intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
      exact haux2 hdom hfib
    have hdomB : (((gFiber B (θ₁.obj x)).map
          ((A.map (Groupoid.inv (δ.app x))).map (a.map (δ.app x)))).obj
          ((f.obj (θ₁.obj x)).obj
            ((A.map (Groupoid.inv (δ.app x))).obj ((A.map (δ.app x)).obj (a.obj (θ₁.obj x)))))) =
        (((gFiber B (θ₁.obj x)).map (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x)))).obj
          ((f.obj (θ₁.obj x)).obj (a.obj (θ₁.obj x)))) := by
      have haux2 : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
          {m₁ : u₁ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))}
          {m₂ : u₂ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))} (hm : HEq m₁ m₂),
          (((gFiber B (θ₁.obj x)).map m₁).obj ((f.obj (θ₁.obj x)).obj u₁)) =
            (((gFiber B (θ₁.obj x)).map m₂).obj ((f.obj (θ₁.obj x)).obj u₂)) := by
        intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
      exact haux2 hdom hfib
    exact hstep1.trans (gFunctor_map_heq_t
      (B.map (gLiftBase (δ.app x) (a.obj (θ₂.obj x)))) hdomB rfl hfm)
  have h2 := depHom_app_at_heq (gFiber_liftSub A B θ₂ x) hg1x hg2x hrfx (a.obj (θ₂.obj x))
  have hL : HEq ((gApp f a).map (δ.app x))
      ((B.map (gLiftBase (δ.app x) (a.obj (θ₂.obj x)))).map
          ((f.obj (θ₁.obj x)).map (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x)))) ≫
        (f.map (δ.app x)).app (a.obj (θ₂.obj x))) :=
    eqToHom_left_heq_t _ _
  have ho1 : (((gFiber (gLiftSub A θ₂ ⋙ B) x).map (a.map (δ.app x))).obj
        ((g₁.obj x).obj ((A.map (δ.app x)).obj (a.obj (θ₁.obj x))))) =
      (B.map (gLiftBase (δ.app x) (a.obj (θ₂.obj x)))).obj
        (((gFiber B (θ₁.obj x)).map (gHomFibMor (A := A) ((gSubSingle a).map (δ.app x)))).obj
          ((f.obj (θ₁.obj x)).obj (a.obj (θ₁.obj x)))) := by
    have hstep1 := (eq_of_heq (depSec_fmap_obj_heq (gFiber_liftSub A B θ₂ x) hg1x
        (a.map (δ.app x)))).trans
      (congrArg (fun F : B.obj _ ⥤ B.obj _ ↦ F.obj ((f.obj (θ₁.obj x)).obj
        ((A.map (Groupoid.inv (δ.app x))).obj ((A.map (δ.app x)).obj (a.obj (θ₁.obj x))))))
        (gPi_lift_comm B (δ.app x) (a.map (δ.app x))))
    have hdom := gMap_comp_inv_obj A (δ.app x) (a.obj (θ₁.obj x))
    have haux2 : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
        {m₁ : u₁ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))}
        {m₂ : u₂ ⟶ (A.map (Groupoid.inv (δ.app x))).obj (a.obj (θ₂.obj x))} (hm : HEq m₁ m₂),
        (((gFiber B (θ₁.obj x)).map m₁).obj ((f.obj (θ₁.obj x)).obj u₁)) =
          (((gFiber B (θ₁.obj x)).map m₂).obj ((f.obj (θ₁.obj x)).obj u₂)) := by
      intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
    exact hstep1.trans (congrArg (B.map (gLiftBase (δ.app x) (a.obj (θ₂.obj x)))).obj
      (haux2 hdom (eqToHom_left_heq_t _ _).symm))
  have ho2 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₂ x) hg1x (a.obj (θ₂.obj x)))
  have ho3 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ₂ x) hg2x (a.obj (θ₂.obj x)))
  exact hL.trans ((heq_of_eq (gAppEq_app_alt rf (gResp A a δ) x)).trans
    (gComp_heq_t ho1 ho2 ho3 h1 h2)).symm

/-- Substitution law for `gFunext` in `𝒢`. -/
theorem gFunext_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {f₁ f₂ : DepSection Δ (gPi A B)} (α : DepHomotopy (gWkApp f₁) (gWkApp f₂))
    {f₁' f₂' : DepSection Γ (gPi (θ ⋙ A) (gLiftSub A θ ⋙ B))}
    (hf₁' : HEq f₁' (gSubstTm f₁ θ)) (hf₂' : HEq f₂' (gSubstTm f₂ θ))
    (α' : DepHomotopy (gWkApp f₁') (gWkApp f₂')) (hα' : HEq α' (gSubstTmEq α (gLiftSub A θ))) :
    HEq (gSubstTmEq (gFunext α) θ) (gFunext α') := by
  refine depHomotopy_heq_of_app (gPi_subst θ A B).symm hf₁'.symm hf₂'.symm _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gPi_subst θ A B).symm hf₁'.symm x
  have h2x := depSection_obj_heq_t (gPi_subst θ A B).symm hf₂'.symm x
  refine depHomotopy_heq_of_app (gFiber_liftSub A B θ x).symm h1x h2x _ _ (fun a ↦ ?_)
  exact (depHomotopy_app_heq_t rfl (heq_of_eq (gWkApp_subst θ f₁ f₁' hf₁'))
    (heq_of_eq (gWkApp_subst θ f₂ f₂' hf₂')) hα' ⟨x, a⟩).symm

/-- Substitution law for `gAppEq` in `𝒢`. -/
theorem gAppEq_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {f₁ f₂ : DepSection Δ (gPi A B)} {a₁ a₂ : DepSection Δ A}
    (α : DepHomotopy f₁ f₂) (β : DepHomotopy a₁ a₂)
    {f₁' f₂' : DepSection Γ (gPi (θ ⋙ A) (gLiftSub A θ ⋙ B))}
    (hf₁' : HEq f₁' (gSubstTm f₁ θ)) (hf₂' : HEq f₂' (gSubstTm f₂ θ))
    (α' : DepHomotopy f₁' f₂') (hα' : HEq α' (gSubstTmEq α θ)) :
    HEq (gSubstTmEq (gAppEq α β) θ) (gAppEq α' (gSubstTmEq β θ)) := by
  have hty2 := gSubSingle_liftSub_eq_t B θ a₂
  have hend2 : HEq (gSubstTm (gApp f₂ a₂) θ) (gApp f₂' (gSubstTm a₂ θ)) :=
    gApp_subst θ f₂ a₂ f₂' hf₂'
  have hend1 : HEq (gSubstTm (gMap B (gSubEqSingle β) (gApp f₁ a₁)) θ)
      (gMap (gLiftSub A θ ⋙ B) (gSubEqSingle (gSubstTmEq β θ)) (gApp f₁' (gSubstTm a₁ θ))) := by
    let β' : DepHomotopy (gMap A (𝟙 θ) (gSubstTm a₁ θ)) (gSubstTm a₂ θ) :=
      (gMap_refl A θ (gSubstTm a₁ θ)).symm ▸ gSubstTmEq β θ
    have hβ' : HEq β' (gSubstTmEq β θ) := depHom_cast_src_heq (gMap_refl A θ _).symm _
    have hL := gMap_subst θ B (gSubEqSingle β) (gApp f₁ a₁)
    have hF1 : θ ⋙ gSubSingle a₁ = gExtSub θ (gSubstTm a₁ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₁
    have hF2 : θ ⋙ gSubSingle a₂ = gExtSub θ (gSubstTm a₂ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₂
    let u₂ : DepSection Γ (gExtSub θ (gSubstTm a₁ θ) ⋙ B) :=
      (congrArg (· ⋙ B) hF1) ▸ gSubstTm (gApp f₁ a₁) θ
    have hu₂ : HEq u₂ (gSubstTm (gApp f₁ a₁) θ) := cast_heq_t (congrArg (· ⋙ B) hF1) _
    have hR := gMap_hcomp_gLiftSub B θ (gSubstTmEq β θ) β' hβ' (gApp f₁' (gSubstTm a₁ θ)) u₂
      (hu₂.trans (gApp_subst θ f₁ a₁ f₁' hf₁'))
    exact (heq_of_eq hL).trans
      ((gMap_congr_heq B hF1 hF2 (hcomp_id_gSubEqSingle θ β β' hβ') hu₂.symm).trans hR.symm)
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have hf1x := depSection_obj_heq_t (gPi_subst θ A B) hf₁' x
  have hf2x := depSection_obj_heq_t (gPi_subst θ A B) hf₂' x
  have hαx := depHomotopy_app_heq_t (gPi_subst θ A B) hf₁' hf₂' hα' x
  have h1 := depSec_map_at_heq (gFiber_liftSub A B θ x) hf1x (β.app (θ.obj x))
  have h2 := depHom_app_at_heq (gFiber_liftSub A B θ x) hf1x hf2x hαx (a₂.obj (θ.obj x))
  have ho1 := eq_of_heq (depSec_fmap_obj_heq (gFiber_liftSub A B θ x) hf1x (β.app (θ.obj x)))
  have ho2 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ x) hf1x (a₂.obj (θ.obj x)))
  have ho3 := eq_of_heq (depSec_obj_at_heq (gFiber_liftSub A B θ x) hf2x (a₂.obj (θ.obj x)))
  exact (heq_of_eq (gAppEq_app_alt α β (θ.obj x))).trans
    ((gComp_heq_t ho1 ho2 ho3 h1 h2).symm.trans
      (heq_of_eq (gAppEq_app_alt α' (gSubstTmEq β θ) x)).symm)

/-! ### `Σ`, `Id`, and `U` Term-Equivalence Laws -/

/-- Substitution law for `gPairEq` in `𝒢`. -/
theorem gPairEq_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {a₁ a₂ : DepSection Δ A} (α : DepHomotopy a₁ a₂)
    (b₁ : DepSection Δ (gSubSingle a₁ ⋙ B)) (b₂ : DepSection Δ (gSubSingle a₂ ⋙ B))
    (β : DepHomotopy (gMap B (gSubEqSingle α) b₁) b₂)
    (b₁' : DepSection Γ (gSubSingle (gSubstTm a₁ θ) ⋙ (gLiftSub A θ ⋙ B)))
    (hb₁' : HEq b₁' (gSubstTm b₁ θ))
    (b₂' : DepSection Γ (gSubSingle (gSubstTm a₂ θ) ⋙ (gLiftSub A θ ⋙ B)))
    (hb₂' : HEq b₂' (gSubstTm b₂ θ))
    (β' : DepHomotopy (gMap (gLiftSub A θ ⋙ B) (gSubEqSingle (gSubstTmEq α θ)) b₁') b₂')
    (hβ' : HEq β' (gSubstTmEq β θ)) :
    HEq (gSubstTmEq (gPairEq α β) θ) (gPairEq (gSubstTmEq α θ) β') := by
  have hp1 := gPair_subst θ a₁ b₁ b₁' hb₁'
  have hp2 := gPair_subst θ a₂ b₂ b₂' hb₂'
  refine depHomotopy_heq_of_app (gSigma_subst θ A B).symm hp1 hp2 _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gSigma_subst θ A B).symm hp1 x
  have h2x := depSection_obj_heq_t (gSigma_subst θ A B).symm hp2 x
  have hβx : HEq (β'.app x) (β.app (θ.obj x)) := by
    have hty2 := (gSubSingle_liftSub_eq_t B θ a₂).symm
    have hL := gMap_subst θ B (gSubEqSingle α) b₁
    have hF1 : θ ⋙ gSubSingle a₁ = gExtSub θ (gSubstTm a₁ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₁
    have hF2 : θ ⋙ gSubSingle a₂ = gExtSub θ (gSubstTm a₂ θ) := gExtSub_comp (A := A) θ (𝟭 Δ) a₂
    let α' : DepHomotopy (gMap A (𝟙 θ) (gSubstTm a₁ θ)) (gSubstTm a₂ θ) :=
      (gMap_refl A θ (gSubstTm a₁ θ)).symm ▸ gSubstTmEq α θ
    have hα' : HEq α' (gSubstTmEq α θ) := depHom_cast_src_heq (gMap_refl A θ _).symm _
    let u₂ : DepSection Γ (gExtSub θ (gSubstTm a₁ θ) ⋙ B) :=
      (congrArg (· ⋙ B) hF1) ▸ gSubstTm b₁ θ
    have hu₂ : HEq u₂ (gSubstTm b₁ θ) := cast_heq_t (congrArg (· ⋙ B) hF1) _
    have hm1 : HEq (gMap (gLiftSub A θ ⋙ B) (gSubEqSingle (gSubstTmEq α θ)) b₁')
        (gSubstTm (gMap B (gSubEqSingle α) b₁) θ) :=
      (gMap_hcomp_gLiftSub B θ (gSubstTmEq α θ) α' hα' b₁' u₂ (hu₂.trans hb₁'.symm)).trans
        ((gMap_congr_heq B hF1 hF2 (hcomp_id_gSubEqSingle θ α α' hα') hu₂.symm).symm.trans
          (heq_of_eq hL.symm))
    exact depHomotopy_app_heq_t hty2 hm1 hb₂' hβ' x
  have hmk : ∀ {P₁ P₂ : A.obj (θ.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
      {z₁ w₁ : GrothendieckObj (A.obj (θ.obj x)) P₁}
      {z₂ w₂ : GrothendieckObj (A.obj (θ.obj x)) P₂}
      (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂)
      (hb : HEq m₁.base m₂.base) (hf : HEq m₁.fiber m₂.fiber), HEq m₁ m₂ := by
    intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hb hf
    subst hP; cases hz; cases hw; exact heq_of_eq (GrothendieckHom.ext (eq_of_heq hb) hf)
  exact hmk (gFiber_liftSub A B θ x).symm h1x h2x _ _ HEq.rfl hβx.symm

/-- `gFstEq (gRefl p) = gRefl (gFst p)` in `𝒢`. -/
theorem gFstEq_refl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (p : DepSection Γ (gSigma A B)) : gFstEq (gRefl p) = gRefl (gFst p) := by
  apply DepHomotopy.ext; funext x; rfl

/-- `gFstEq (gTrans α₁ α₂) = gTrans (gFstEq α₁) (gFstEq α₂)` in `𝒢`. -/
theorem gFstEq_trans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {p₁ p₂ p₃ : DepSection Γ (gSigma A B)} (α₁ : DepHomotopy p₁ p₂) (α₂ : DepHomotopy p₂ p₃) :
    gFstEq (gTrans α₁ α₂) = gTrans (gFstEq α₁) (gFstEq α₂) := by
  apply DepHomotopy.ext; funext x; rfl

/-- Substitution law for `gFstEq` in `𝒢`. -/
theorem gFstEq_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {p₁ p₂ : DepSection Δ (gSigma A B)} (α : DepHomotopy p₁ p₂)
    {p₁' p₂' : DepSection Γ (gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B))}
    (hp₁' : HEq p₁' (gSubstTm p₁ θ)) (hp₂' : HEq p₂' (gSubstTm p₂ θ))
    (α' : DepHomotopy p₁' p₂') (hα' : HEq α' (gSubstTmEq α θ)) :
    HEq (gSubstTmEq (gFstEq α) θ) (gFstEq α') := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gFst_subst θ p₁ p₁' hp₁'))
    (heq_of_eq (gFst_subst θ p₂ p₂' hp₂')) _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gSigma_subst θ A B) hp₁' x
  have h2x := depSection_obj_heq_t (gSigma_subst θ A B) hp₂' x
  have hαx := depHomotopy_app_heq_t (gSigma_subst θ A B) hp₁' hp₂' hα' x
  exact (gHom_base_heq (gFiber_liftSub A B θ x) h1x h2x hαx).symm

/-- `gFstEq` commutes with `gMapEq` on `Σ`-types in `𝒢`. -/
theorem gFstEq_mapEq_sigma {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {p₁ p₂ : DepSection Γ (θ₁ ⋙ gSigma A B)} (α : DepHomotopy p₁ p₂)
    {p₁' p₂' : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))}
    (hp₁' : HEq p₁' p₁) (hp₂' : HEq p₂' p₂) (α' : DepHomotopy p₁' p₂') (hα' : HEq α' α)
    {q₁ q₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B))}
    (hq₁ : HEq q₁ (gMap (gSigma A B) δ p₁)) (hq₂ : HEq q₂ (gMap (gSigma A B) δ p₂))
    (mα : DepHomotopy q₁ q₂) (hmα : HEq mα (gMapEq (gSigma A B) δ α)) :
    HEq (gFstEq mα) (gMapEq A δ (gFstEq α')) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_sigma_fst δ p₁ p₁' hp₁' q₁ hq₁))
    (heq_of_eq (gMap_sigma_fst δ p₂ p₂' hp₂' q₂ hq₂)) _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gSigma_subst θ₁ A B) hp₁' x
  have h2x := depSection_obj_heq_t (gSigma_subst θ₁ A B) hp₂' x
  have hq1x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₁ x
  have hq2x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₂ x
  have hαx := depHomotopy_app_heq_t (gSigma_subst θ₁ A B) hp₁' hp₂' hα' x
  have hmαx := depHomotopy_app_heq_t (gSigma_subst θ₂ A B) hq₁ hq₂ hmα x
  exact (gHom_base_heq (gFiber_liftSub A B θ₂ x) hq1x hq2x hmαx).trans
    (gFunctor_map_heq_t (A.map (δ.app x))
      (gObj_fst_eq (gFiber_liftSub A B θ₁ x) h1x).symm
      (gObj_fst_eq (gFiber_liftSub A B θ₁ x) h2x).symm
      (gHom_base_heq (gFiber_liftSub A B θ₁ x) h1x h2x hαx).symm)

/-- `gResp` commutes with `gFst` in `𝒢`. -/
theorem gResp_fst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (p : DepSection Δ (gSigma A B)) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (q₁ q₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hq₁ : HEq q₁ (gMap (gSigma A B) δ (gSubstTm p θ₁))) (hq₂ : HEq q₂ (gSubstTm p θ₂))
    (rp : DepHomotopy q₁ q₂) (hrp : HEq rp (gResp (gSigma A B) p δ)) :
    HEq (gResp A (gFst p) δ) (gFstEq rp) := by
  let p₁' : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B)) :=
    (gSigma_subst θ₁ A B).symm ▸ gSubstTm p θ₁
  have hp₁' : HEq p₁' (gSubstTm p θ₁) := cast_heq_t (gSigma_subst θ₁ A B).symm _
  have hend1 : gMap A δ (gSubstTm (gFst p) θ₁) = gFst q₁ :=
    (congrArg (gMap A δ) (gFst_subst θ₁ p p₁' hp₁')).trans
      (gMap_sigma_fst δ (gSubstTm p θ₁) p₁' hp₁' q₁ hq₁).symm
  refine depHomotopy_heq_of_app rfl (heq_of_eq hend1) (heq_of_eq (gFst_subst θ₂ p q₂ hq₂)) _ _
    (fun x ↦ ?_)
  have hq1x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₁ x
  have hq2x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₂ x
  have hrpx := depHomotopy_app_heq_t (gSigma_subst θ₂ A B) hq₁ hq₂ hrp x
  exact (gHom_base_heq (gFiber_liftSub A B θ₂ x) hq1x hq2x hrpx).symm

/-- `gSndEq (gRefl p) ≍ gRefl (gSnd p)` in `𝒢`. -/
theorem gSndEq_refl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (p : DepSection Γ (gSigma A B)) : HEq (gSndEq (gRefl p)) (gRefl (gSnd p)) := by
  have h1 : gMap B (gSubEqSingle (gFstEq (gRefl p))) (gSnd p) = gSnd p := by
    rw [gFstEq_refl, gSubEqSingle_refl]; exact gMap_refl B (gSubSingle (gFst p)) (gSnd p)
  exact depHomotopy_heq_of_app rfl (heq_of_eq h1) HEq.rfl _ _
    (fun x ↦ eqToHom_heq_id_t (grpd_map_id_obj (gFiber B x) (p.obj x).fst (p.obj x).snd))

/-- `gSndEq` respects transitivity in `𝒢`. -/
theorem gSndEq_trans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {p₁ p₂ p₃ : DepSection Γ (gSigma A B)} (α₁ : DepHomotopy p₁ p₂) (α₂ : DepHomotopy p₂ p₃) :
    HEq (gSndEq (gTrans α₁ α₂))
      (gTrans (gMapEq B (gSubEqSingle (gFstEq α₂)) (gSndEq α₁)) (gSndEq α₂)) := by
  have hsub : gSubEqSingle (gFstEq (gTrans α₁ α₂)) =
      gSubEqSingle (gFstEq α₁) ≫ gSubEqSingle (gFstEq α₂) := by
    ext x
    refine GrothendieckHom.ext (Category.id_comp _).symm ?_
    change HEq (eqToHom _ ≫ (α₁.app x).base ≫ (α₂.app x).base)
      (eqToHom _ ≫ (A.map (𝟙 x)).map (eqToHom _ ≫ (α₁.app x).base) ≫ eqToHom _ ≫ (α₂.app x).base)
    have hL1 : HEq ((A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x (p₁.obj x).fst) ≫
        (α₁.app x).base)) (α₁.app x).base := by
      rw [(A.map (𝟙 x)).map_comp, gFunctor_map_eqToHom]
      exact (eqToHom_left_heq_t _ _).trans
        ((heq_of_eq (grpd_map_id_map A x (α₁.app x).base)).trans (eqToHom_conj_heq_t _ _ _))
    have hdom1 : (A.map (𝟙 x)).obj ((A.map (𝟙 x)).obj (p₁.obj x).fst) = (p₁.obj x).fst := by
      rw [grpd_map_id_obj, grpd_map_id_obj]
    have hL : HEq (eqToHom (grpd_map_id_obj A x (p₁.obj x).fst) ≫
        (α₁.app x).base ≫ (α₂.app x).base) ((α₁.app x).base ≫ (α₂.app x).base) :=
      eqToHom_left_heq_t _ _
    have hR : HEq (eqToHom (grpd_map_comp_obj A (𝟙 x) (𝟙 x) (p₁.obj x).fst) ≫
        (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x (p₁.obj x).fst) ≫ (α₁.app x).base) ≫
        eqToHom (grpd_map_id_obj A x (p₂.obj x).fst) ≫ (α₂.app x).base)
        ((α₁.app x).base ≫ (α₂.app x).base) :=
      (eqToHom_left_heq_t _ _).trans
        (gComp_heq_t hdom1 (grpd_map_id_obj A x (p₂.obj x).fst) rfl hL1 (eqToHom_left_heq_t _ _))
    exact hL.trans hR.symm
  have h1 : gMap B (gSubEqSingle (gFstEq (gTrans α₁ α₂))) (gSnd p₁) =
      gMap B (gSubEqSingle (gFstEq α₂)) (gMap B (gSubEqSingle (gFstEq α₁)) (gSnd p₁)) := by
    rw [hsub]; exact gMap_trans B (gSubEqSingle (gFstEq α₁)) (gSubEqSingle (gFstEq α₂)) (gSnd p₁)
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) HEq.rfl _ _ (fun x ↦ ?_)
  exact eqToHom_left_heq_t _ _

/-- Substitution law for `gSndEq` in `𝒢`. -/
theorem gSndEq_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {p₁ p₂ : DepSection Δ (gSigma A B)} (α : DepHomotopy p₁ p₂)
    {p₁' p₂' : DepSection Γ (gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B))}
    (hp₁' : HEq p₁' (gSubstTm p₁ θ)) (hp₂' : HEq p₂' (gSubstTm p₂ θ))
    (α' : DepHomotopy p₁' p₂') (hα' : HEq α' (gSubstTmEq α θ)) :
    HEq (gSubstTmEq (gSndEq α) θ) (gSndEq α') := by
  have hfst1 := gFst_subst θ p₁ p₁' hp₁'
  have hfst2 := gFst_subst θ p₂ p₂' hp₂'
  have hty2 : θ ⋙ (gSubSingle (gFst p₂) ⋙ B) =
      gSubSingle (gFst p₂') ⋙ (gLiftSub A θ ⋙ B) := by
    rw [← hfst2]; exact gSubSingle_liftSub_eq_t B θ (gFst p₂)
  have hend2 : HEq (gSubstTm (gSnd p₂) θ) (gSnd p₂') := gSnd_subst θ p₂ p₂' hp₂'
  have hend1 : HEq (gSubstTm (gMap B (gSubEqSingle (gFstEq α)) (gSnd p₁)) θ)
      (gMap (gLiftSub A θ ⋙ B) (gSubEqSingle (gFstEq α')) (gSnd p₁')) := by
    let β' : DepHomotopy (gMap A (𝟙 θ) (gFst p₁')) (gFst p₂') :=
      (gMap_refl A θ (gFst p₁')).symm ▸ gFstEq α'
    have hβ' : HEq β' (gFstEq α') := depHom_cast_src_heq (gMap_refl A θ _).symm _
    have hL := gMap_subst θ B (gSubEqSingle (gFstEq α)) (gSnd p₁)
    have hF1 : θ ⋙ gSubSingle (gFst p₁) = gExtSub θ (gFst p₁') := by
      rw [← hfst1]; exact gExtSub_comp (A := A) θ (𝟭 Δ) (gFst p₁)
    have hF2 : θ ⋙ gSubSingle (gFst p₂) = gExtSub θ (gFst p₂') := by
      rw [← hfst2]; exact gExtSub_comp (A := A) θ (𝟭 Δ) (gFst p₂)
    have hfe := gFstEq_subst θ α hp₁' hp₂' α' hα'
    let β0 : DepHomotopy (gMap A (𝟙 θ) (gSubstTm (gFst p₁) θ)) (gSubstTm (gFst p₂) θ) :=
      (gMap_refl A θ (gSubstTm (gFst p₁) θ)).symm ▸ gSubstTmEq (gFstEq α) θ
    have hβ0 : HEq β0 (gSubstTmEq (gFstEq α) θ) := depHom_cast_src_heq (gMap_refl A θ _).symm _
    have hη0 := hcomp_id_gSubEqSingle θ (gFstEq α) β0 hβ0
    have hη1 : HEq (gExtSubEq (𝟙 θ) β0) (gExtSubEq (𝟙 θ) β') := by
      have haux : ∀ {a₁ a₂ b₁ b₂ : DepSection Γ (θ ⋙ A)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          {γ₁ : DepHomotopy (gMap A (𝟙 θ) a₁) b₁} {γ₂ : DepHomotopy (gMap A (𝟙 θ) a₂) b₂}
          (hγ : HEq γ₁ γ₂), HEq (gExtSubEq (𝟙 θ) γ₁) (gExtSubEq (𝟙 θ) γ₂) := by
        intro a₁ a₂ b₁ b₂ ha hb γ₁ γ₂ hγ; subst ha; subst hb; cases hγ; rfl
      exact haux hfst1 hfst2 (hβ0.trans (hfe.trans hβ'.symm))
    let u₂ : DepSection Γ (gExtSub θ (gFst p₁') ⋙ B) :=
      (congrArg (· ⋙ B) hF1) ▸ gSubstTm (gSnd p₁) θ
    have hu₂ : HEq u₂ (gSubstTm (gSnd p₁) θ) := cast_heq_t (congrArg (· ⋙ B) hF1) _
    have hR := gMap_hcomp_gLiftSub B θ (gFstEq α') β' hβ' (gSnd p₁') u₂
      (hu₂.trans (gSnd_subst θ p₁ p₁' hp₁'))
    exact (heq_of_eq hL).trans
      ((gMap_congr_heq B hF1 hF2 (hη0.trans hη1) hu₂.symm).trans hR.symm)
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gSigma_subst θ A B) hp₁' x
  have h2x := depSection_obj_heq_t (gSigma_subst θ A B) hp₂' x
  have hαx := depHomotopy_app_heq_t (gSigma_subst θ A B) hp₁' hp₂' hα' x
  exact (gHom_fiber_heq (gFiber_liftSub A B θ x) h1x h2x hαx).symm

/-- `gSndEq` commutes with `gMapEq` on `Σ`-types in `𝒢`. -/
theorem gSndEq_mapEq_sigma {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {p₁ p₂ : DepSection Γ (θ₁ ⋙ gSigma A B)} (α : DepHomotopy p₁ p₂)
    {p₁' p₂' : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))}
    (hp₁' : HEq p₁' p₁) (hp₂' : HEq p₂' p₂) (α' : DepHomotopy p₁' p₂') (hα' : HEq α' α)
    {q₁ q₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B))}
    (hq₁ : HEq q₁ (gMap (gSigma A B) δ p₁)) (hq₂ : HEq q₂ (gMap (gSigma A B) δ p₂))
    (mα : DepHomotopy q₁ q₂) (hmα : HEq mα (gMapEq (gSigma A B) δ α))
    {s₁ : DepSection Γ (gExtSub θ₁ (gFst p₂') ⋙ B)}
    (hs₁ : HEq s₁ (gMap (gLiftSub A θ₁ ⋙ B) (gSubEqSingle (gFstEq α')) (gSnd p₁')))
    {s₂ : DepSection Γ (gExtSub θ₁ (gFst p₂') ⋙ B)} (hs₂ : HEq s₂ (gSnd p₂'))
    (γ : DepHomotopy s₁ s₂) (hγ : HEq γ (gSndEq α')) :
    HEq (gSndEq mα) (gMapEq B (gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))) γ) := by
  have hfst1 := gMap_sigma_fst δ p₁ p₁' hp₁' q₁ hq₁
  have hfst2 := gMap_sigma_fst δ p₂ p₂' hp₂' q₂ hq₂
  have hty1 := gExtSub_comp_gLiftSub_eq_t B θ₁ (gFst p₂')
  have hty2 : gSubSingle (gFst q₂) ⋙ (gLiftSub A θ₂ ⋙ B) =
      gExtSub θ₂ (gMap A δ (gFst p₂')) ⋙ B := by
    rw [hfst2]; exact gExtSub_comp_gLiftSub_eq_t B θ₂ (gMap A δ (gFst p₂'))
  have hend2 : HEq (gSnd q₂) (gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))) s₂) :=
    gMap_sigma_snd δ p₂ p₂' hp₂' q₂ hq₂ s₂ hs₂
  have hend1 : HEq (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle (gFstEq mα)) (gSnd q₁))
      (gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))) s₁) := by
    have hty1a := gExtSub_comp_gLiftSub_eq_t B θ₁ (gFst p₁')
    let w₁ : DepSection Γ (gExtSub θ₁ (gFst p₁') ⋙ B) := hty1a.symm ▸ gSnd p₁'
    have hw₁ : HEq w₁ (gSnd p₁') := cast_heq_t hty1a.symm _
    have hsnd1 := gMap_sigma_snd δ p₁ p₁' hp₁' q₁ hq₁ w₁ hw₁
    let β₂' : DepHomotopy (gMap A (𝟙 θ₂) (gFst q₁)) (gFst q₂) :=
      (gMap_refl A θ₂ (gFst q₁)).symm ▸ gFstEq mα
    have hβ₂' : HEq β₂' (gFstEq mα) := depHom_cast_src_heq (gMap_refl A θ₂ _).symm _
    let β₁' : DepHomotopy (gMap A (𝟙 θ₁) (gFst p₁')) (gFst p₂') :=
      (gMap_refl A θ₁ (gFst p₁')).symm ▸ gFstEq α'
    have hβ₁' : HEq β₁' (gFstEq α') := depHom_cast_src_heq (gMap_refl A θ₁ _).symm _
    have hu₁_ty : gExtSub θ₂ (gMap A δ (gFst p₁')) ⋙ B = gExtSub θ₂ (gFst q₁) ⋙ B :=
      congrArg (fun a ↦ gExtSub θ₂ a ⋙ B) hfst1.symm
    let u₁ : DepSection Γ (gExtSub θ₂ (gFst q₁) ⋙ B) :=
      hu₁_ty ▸ gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁')))) w₁
    have hu₁ : HEq u₁ (gSnd q₁) := (depSec_cast_heq hu₁_ty _).trans hsnd1.symm
    have hL0 := gMap_hcomp_gLiftSub B θ₂ (gFstEq mα) β₂' hβ₂' (gSnd q₁) u₁ hu₁
    have hfe := gFstEq_mapEq_sigma δ α hp₁' hp₂' α' hα' hq₁ hq₂ mα hmα
    let β₂'' : DepHomotopy (gMap A (𝟙 θ₂) (gMap A δ (gFst p₁'))) (gMap A δ (gFst p₂')) :=
      (gMap_refl A θ₂ _).symm ▸ gMapEq A δ (gFstEq α')
    have hβ₂'' : HEq β₂'' (gMapEq A δ (gFstEq α')) := depHom_cast_src_heq (gMap_refl A θ₂ _).symm _
    have hL1 : HEq (gMap B (gExtSubEq (𝟙 θ₂) β₂') u₁)
        (gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫ gExtSubEq (𝟙 θ₂) β₂'') w₁) := by
      have haux : ∀ {a₁ a₂ b₁ b₂ : DepSection Γ (θ₂ ⋙ A)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          {γ₁ : DepHomotopy (gMap A (𝟙 θ₂) a₁) b₁} {γ₂ : DepHomotopy (gMap A (𝟙 θ₂) a₂) b₂}
          (hγ : HEq γ₁ γ₂) {v₁ : DepSection Γ (gExtSub θ₂ a₁ ⋙ B)}
          {v₂ : DepSection Γ (gExtSub θ₂ a₂ ⋙ B)} (hv : HEq v₁ v₂),
          HEq (gMap B (gExtSubEq (𝟙 θ₂) γ₁) v₁) (gMap B (gExtSubEq (𝟙 θ₂) γ₂) v₂) := by
        intro a₁ a₂ b₁ b₂ ha hb γ₁ γ₂ hγ v₁ v₂ hv; subst ha; subst hb; cases hγ; cases hv; rfl
      exact (haux hfst1 hfst2 (hβ₂'.trans (hfe.trans hβ₂''.symm))
          (depSec_cast_heq hu₁_ty _)).trans
        (heq_of_eq (gMap_trans B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))))
          (gExtSubEq (𝟙 θ₂) β₂'') w₁).symm)
    have hs1_eq : s₁ = gMap B (gExtSubEq (𝟙 θ₁) β₁') w₁ :=
      eq_of_heq (hs₁.trans (gMap_hcomp_gLiftSub B θ₁ (gFstEq α') β₁' hβ₁' (gSnd p₁') w₁ hw₁))
    have hR : gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))) s₁ =
        gMap B (gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))) w₁ :=
      (congrArg (gMap B _) hs1_eq).trans (gMap_trans B _ _ w₁).symm
    have hη : gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫ gExtSubEq (𝟙 θ₂) β₂'' =
        gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ (gRefl (gMap A δ (gFst p₂'))) := by
      ext x
      have hbase : ((gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫
          gExtSubEq (𝟙 θ₂) β₂'').app x).base =
          ((gExtSubEq (𝟙 θ₁) β₁' ≫ gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))).app x).base :=
        (Category.comp_id (δ.app x)).trans (Category.id_comp (δ.app x)).symm
      refine GrothendieckHom.ext hbase ?_
      have hLf : HEq ((gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫
          gExtSubEq (𝟙 θ₂) β₂'').app x).fiber ((A.map (δ.app x)).map (α'.app x).base) := by
        change HEq (eqToHom _ ≫ (A.map (𝟙 (θ₂.obj x))).map (𝟙 _) ≫ β₂''.app x) _
        refine (eqToHom_left_heq_t _ _).trans ?_
        have hid : (A.map (𝟙 (θ₂.obj x))).map (𝟙 _) ≫ β₂''.app x = β₂''.app x :=
          (congrArg (· ≫ β₂''.app x) ((A.map (𝟙 (θ₂.obj x))).map_id _)).trans (Category.id_comp _)
        exact (heq_of_eq hid).trans
          (depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ₂ _)) HEq.rfl hβ₂'' x)
      have hRf : HEq ((gExtSubEq (𝟙 θ₁) β₁' ≫
          gExtSubEq δ (gRefl (gMap A δ (gFst p₂')))).app x).fiber
          ((A.map (δ.app x)).map (α'.app x).base) := by
        change HEq (eqToHom _ ≫ (A.map (δ.app x)).map (β₁'.app x) ≫ 𝟙 _) _
        refine (eqToHom_left_heq_t _ _).trans ?_
        rw [Category.comp_id]
        have hdom1 : (gMap A (𝟙 θ₁) (gFst p₁')).obj x = (p₁'.obj x).fst :=
          congrArg (fun s : DepSection Γ (θ₁ ⋙ A) ↦ s.obj x) (gMap_refl A θ₁ (gFst p₁'))
        exact gFunctor_map_heq_t (A.map (δ.app x)) hdom1 rfl
          (depHomotopy_app_heq_t rfl (heq_of_eq (gMap_refl A θ₁ _)) HEq.rfl hβ₁' x)
      exact hLf.trans hRf.symm
    exact (hL0.trans hL1).trans ((heq_of_eq (congrArg (fun η ↦ gMap B η w₁) hη)).trans
      (heq_of_eq hR.symm))
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have h1x := depSection_obj_heq_t (gSigma_subst θ₁ A B) hp₁' x
  have h2x := depSection_obj_heq_t (gSigma_subst θ₁ A B) hp₂' x
  have hq1x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₁ x
  have hq2x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₂ x
  have hαx := depHomotopy_app_heq_t (gSigma_subst θ₁ A B) hp₁' hp₂' hα' x
  have hmαx := depHomotopy_app_heq_t (gSigma_subst θ₂ A B) hq₁ hq₂ hmα x
  have hγx := depHomotopy_app_heq_t hty1.symm hs₁ hs₂ hγ x
  have hLf : HEq (mα.app x).fiber ((B.map (gHoriz (δ.app x) (p₂.obj x).fst)).map (α.app x).fiber) :=
    (gHom_fiber_heq (gFiber_liftSub A B θ₂ x) hq1x hq2x hmαx).trans (eqToHom_left_heq_t _ _)
  have hRf1 := gHom_fiber_heq (gFiber_liftSub A B θ₁ x) h1x h2x hαx
  have h2fst := gObj_fst_eq (gFiber_liftSub A B θ₁ x) h2x
  have hauxH : ∀ {a₁ a₂ : A.obj (θ₁.obj x)} (ha : a₁ = a₂)
      {u₁ v₁ : B.obj ⟨θ₁.obj x, a₁⟩} {u₂ v₂ : B.obj ⟨θ₁.obj x, a₂⟩}
      (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} (hm : HEq m₁ m₂),
      HEq ((B.map (gHoriz (δ.app x) a₁)).map m₁) ((B.map (gHoriz (δ.app x) a₂)).map m₂) := by
    intro a₁ a₂ ha u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm; subst ha; cases hu; cases hv; cases hm; rfl
  have hs1o : HEq (s₁.obj x) (((gFiber B (θ₁.obj x)).map (α.app x).base).obj (p₁.obj x).snd) := by
    have hstep0 := depSection_obj_heq_t hty1.symm hs₁ x
    have hauxP : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {z₁ w₁ : GrothendieckObj (A.obj (θ₁.obj x)) P₁}
        {z₂ w₂ : GrothendieckObj (A.obj (θ₁.obj x)) P₂}
        (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) {m₁ : z₁ ⟶ w₁} {m₂ : z₂ ⟶ w₂} (hm : HEq m₁ m₂),
        HEq ((P₁.map m₁.base).obj z₁.snd) ((P₂.map m₂.base).obj z₂.snd) := by
      intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
    exact hstep0.trans (hauxP (gFiber_liftSub A B θ₁ x) h1x h2x hαx)
  have hs2o : HEq (s₂.obj x) (p₂.obj x).snd :=
    (depSection_obj_heq_t hty1.symm hs₂ x).trans (gObj_snd_heq (gFiber_liftSub A B θ₁ x) h2x)
  exact hLf.trans (hauxH h2fst.symm hs1o.symm hs2o.symm (hγx.trans hRf1).symm)

/-- `gResp` commutes with `gSnd` in `𝒢`. -/
theorem gResp_snd {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (p : DepSection Δ (gSigma A B)) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (q₁ q₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hq₁ : HEq q₁ (gMap (gSigma A B) δ (gSubstTm p θ₁))) (hq₂ : HEq q₂ (gSubstTm p θ₂))
    (rp : DepHomotopy q₁ q₂) (hrp : HEq rp (gResp (gSigma A B) p δ)) :
    HEq (gResp (gSubSingle (gFst p) ⋙ B) (gSnd p) δ) (gSndEq rp) := by
  let p₁' : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B)) :=
    (gSigma_subst θ₁ A B).symm ▸ gSubstTm p θ₁
  have hp₁' : HEq p₁' (gSubstTm p θ₁) := cast_heq_t (gSigma_subst θ₁ A B).symm _
  have hfst2 : gSubstTm (gFst p) θ₂ = gFst q₂ := gFst_subst θ₂ p q₂ hq₂
  have hty2 : θ₂ ⋙ (gSubSingle (gFst p) ⋙ B) =
      gSubSingle (gFst q₂) ⋙ (gLiftSub A θ₂ ⋙ B) := by
    rw [← hfst2]; exact gSubSingle_liftSub_eq_t B θ₂ (gFst p)
  have hend2 : HEq (gSubstTm (gSnd p) θ₂) (gSnd q₂) := gSnd_subst θ₂ p q₂ hq₂
  have hend1 : HEq (gMap (gSubSingle (gFst p) ⋙ B) δ (gSubstTm (gSnd p) θ₁))
      (gMap (gLiftSub A θ₂ ⋙ B) (gSubEqSingle (gFstEq rp)) (gSnd q₁)) := by
    have hty1a := gExtSub_comp_gLiftSub_eq_t B θ₁ (gFst p₁')
    let w₁ : DepSection Γ (gExtSub θ₁ (gFst p₁') ⋙ B) := hty1a.symm ▸ gSnd p₁'
    have hw₁ : HEq w₁ (gSnd p₁') := cast_heq_t hty1a.symm _
    have hsnd1 := gMap_sigma_snd δ (gSubstTm p θ₁) p₁' hp₁' q₁ hq₁ w₁ hw₁
    let β₂' : DepHomotopy (gMap A (𝟙 θ₂) (gFst q₁)) (gFst q₂) :=
      (gMap_refl A θ₂ (gFst q₁)).symm ▸ gFstEq rp
    have hβ₂' : HEq β₂' (gFstEq rp) := depHom_cast_src_heq (gMap_refl A θ₂ _).symm _
    have hfst1' := gMap_sigma_fst δ (gSubstTm p θ₁) p₁' hp₁' q₁ hq₁
    have hu₁_ty : gExtSub θ₂ (gMap A δ (gFst p₁')) ⋙ B = gExtSub θ₂ (gFst q₁) ⋙ B :=
      congrArg (fun a ↦ gExtSub θ₂ a ⋙ B) hfst1'.symm
    let u₁ : DepSection Γ (gExtSub θ₂ (gFst q₁) ⋙ B) :=
      hu₁_ty ▸ gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁')))) w₁
    have hu₁ : HEq u₁ (gSnd q₁) := (depSec_cast_heq hu₁_ty _).trans hsnd1.symm
    have hR0 := gMap_hcomp_gLiftSub B θ₂ (gFstEq rp) β₂' hβ₂' (gSnd q₁) u₁ hu₁
    have hrf := gResp_fst p δ q₁ q₂ hq₁ hq₂ rp hrp
    have hfe1 := congrArg (gMap A δ) (gFst_subst θ₁ p p₁' hp₁')
    let β₂'' : DepHomotopy (gMap A (𝟙 θ₂) (gMap A δ (gFst p₁'))) (gSubstTm (gFst p) θ₂) :=
      (gMap_refl A θ₂ _).symm ▸ (hfe1 ▸ gResp A (gFst p) δ)
    have hβ₂'' : HEq β₂'' (gResp A (gFst p) δ) :=
      (depHom_cast_src_heq (gMap_refl A θ₂ _).symm _).trans (depHom_cast_src_heq hfe1 _)
    have hR1 : HEq (gMap B (gExtSubEq (𝟙 θ₂) β₂') u₁)
        (gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫ gExtSubEq (𝟙 θ₂) β₂'') w₁) := by
      have haux : ∀ {a₁ a₂ b₁ b₂ : DepSection Γ (θ₂ ⋙ A)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          {γ₁ : DepHomotopy (gMap A (𝟙 θ₂) a₁) b₁} {γ₂ : DepHomotopy (gMap A (𝟙 θ₂) a₂) b₂}
          (hγ : HEq γ₁ γ₂) {v₁ : DepSection Γ (gExtSub θ₂ a₁ ⋙ B)}
          {v₂ : DepSection Γ (gExtSub θ₂ a₂ ⋙ B)} (hv : HEq v₁ v₂),
          HEq (gMap B (gExtSubEq (𝟙 θ₂) γ₁) v₁) (gMap B (gExtSubEq (𝟙 θ₂) γ₂) v₂) := by
        intro a₁ a₂ b₁ b₂ ha hb γ₁ γ₂ hγ v₁ v₂ hv; subst ha; subst hb; cases hγ; cases hv; rfl
      exact (haux hfst1' hfst2.symm (hβ₂'.trans (hrf.symm.trans hβ₂''.symm))
          (depSec_cast_heq hu₁_ty _)).trans
        (heq_of_eq (gMap_trans B _ _ w₁).symm)
    have hL := gMap_substTy (gSubSingle (gFst p)) B δ (gSubstTm (gSnd p) θ₁)
    have hF1 : θ₁ ⋙ gSubSingle (gFst p) = gExtSub θ₁ (gFst p₁') := by
      rw [← gFst_subst θ₁ p p₁' hp₁']; exact gExtSub_comp (A := A) θ₁ (𝟭 Δ) (gFst p)
    have hF2 : θ₂ ⋙ gSubSingle (gFst p) = gExtSub θ₂ (gSubstTm (gFst p) θ₂) :=
      gExtSub_comp (A := A) θ₂ (𝟭 Δ) (gFst p)
    have hη : HEq (δ ◫ 𝟙 (gSubSingle (gFst p)))
        (gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫ gExtSubEq (𝟙 θ₂) β₂'') := by
      refine natTrans_heq_of_app hF1 hF2 _ _ (fun x ↦ ?_)
      have h1x : (p₁'.obj x).fst = (p.obj (θ₁.obj x)).fst :=
        congrArg (fun s : DepSection Γ (θ₁ ⋙ A) ↦ s.obj x) (gFst_subst θ₁ p p₁' hp₁').symm
      have hauxm : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
          {m₁ : (⟨θ₁.obj x, u₁⟩ : gExt Δ A) ⟶ ⟨θ₂.obj x, (p.obj (θ₂.obj x)).fst⟩}
          {m₂ : (⟨θ₁.obj x, u₂⟩ : gExt Δ A) ⟶ ⟨θ₂.obj x, (p.obj (θ₂.obj x)).fst⟩}
          (hb : m₁.base = m₂.base) (hf : HEq m₁.fiber m₂.fiber), HEq m₁ m₂ := by
        intro u₁ u₂ hu m₁ m₂ hb hf; subst hu; exact heq_of_eq (GrothendieckHom.ext hb hf)
      have happ := hcomp_id_right_app δ (gSubSingle (gFst p)) x
      refine hauxm h1x.symm
        ((congrArg GrothendieckHom.base happ).trans (Category.comp_id _).symm) ?_
      have hLf : HEq ((δ ◫ 𝟙 (gSubSingle (gFst p))).app x).fiber (p.map (δ.app x)).base := by
        rw [happ]; rfl
      have hRf : HEq ((gExtSubEq δ (gRefl (gMap A δ (gFst p₁'))) ≫
          gExtSubEq (𝟙 θ₂) β₂'').app x).fiber (p.map (δ.app x)).base := by
        change HEq (eqToHom _ ≫ (A.map (𝟙 (θ₂.obj x))).map (𝟙 _) ≫ β₂''.app x) _
        refine (eqToHom_left_heq_t _ _).trans ?_
        have hid : (A.map (𝟙 (θ₂.obj x))).map (𝟙 _) ≫ β₂''.app x = β₂''.app x :=
          (congrArg (· ≫ β₂''.app x) ((A.map (𝟙 (θ₂.obj x))).map_id _)).trans (Category.id_comp _)
        exact (heq_of_eq hid).trans (depHomotopy_app_heq_t rfl
          (heq_of_eq ((gMap_refl A θ₂ _).trans
            (congrArg (gMap A δ) (gFst_subst θ₁ p p₁' hp₁').symm)))
          HEq.rfl hβ₂'' x)
      exact hLf.trans hRf.symm
    exact (heq_of_eq hL).trans
      ((gMap_congr_heq B hF1 hF2 hη ((gSnd_subst θ₁ p p₁' hp₁').trans hw₁.symm)).trans
        (hR0.trans hR1).symm)
  refine depHomotopy_heq_of_app hty2 hend1 hend2 _ _ (fun x ↦ ?_)
  have hq1x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₁ x
  have hq2x := depSection_obj_heq_t (gSigma_subst θ₂ A B) hq₂ x
  have hrpx := depHomotopy_app_heq_t (gSigma_subst θ₂ A B) hq₁ hq₂ hrp x
  exact (eqToHom_left_heq_t _ _).trans
    (gHom_fiber_heq (gFiber_liftSub A B θ₂ x) hq1x hq2x hrpx).symm

/-- Substitution law for `gHomElim` in `𝒢`. -/
theorem gHomElim_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {M N : DepSection Δ A}
    (θ : Γ ⥤ Δ) (p : DepSection Δ (gIdTy A M N))
    (p' : DepSection Γ (gIdTy (θ ⋙ A) (gSubstTm M θ) (gSubstTm N θ)))
    (hp' : HEq p' (gSubstTm p θ)) :
    gSubstTmEq (gHomElim p) θ = gHomElim p' := by
  apply DepHomotopy.ext; funext x
  exact congrArg Discrete.as (eq_of_heq (depSection_obj_heq_t (gIdTy_subst θ A M N) hp' x)).symm

/-- Substitution law for `gUa` in `𝒢`. -/
theorem gUa_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) {a b : DepSection Δ (gConst Δ gUnivGrpd)}
    (f : DepSection Δ (gPi (gEl a) (gWk Δ (gEl a) ⋙ gEl b)))
    (g : DepSection Δ (gPi (gEl b) (gWk Δ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Δ) (v : (b.obj x).carrier),
      ((f.obj x).obj (Discrete.mk (ULift.up
        (((g.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v)
    (hgf : ∀ (x : Δ) (u : (a.obj x).carrier),
      ((g.obj x).obj (Discrete.mk (ULift.up
        (((f.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u)
    (f' : DepSection Γ (gPi (gEl (gSubstTm a θ))
      (gWk Γ (gEl (gSubstTm a θ)) ⋙ gEl (gSubstTm b θ))))
    (hf' : HEq f' (gSubstTm f θ))
    (g' : DepSection Γ (gPi (gEl (gSubstTm b θ))
      (gWk Γ (gEl (gSubstTm b θ)) ⋙ gEl (gSubstTm a θ))))
    (hfg' : ∀ (x : Γ) (v : ((gSubstTm b θ).obj x).carrier),
      ((f'.obj x).obj (Discrete.mk (ULift.up
        (((g'.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v)
    (hgf' : ∀ (x : Γ) (u : ((gSubstTm a θ).obj x).carrier),
      ((g'.obj x).obj (Discrete.mk (ULift.up
        (((f'.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u) :
    gSubstTmEq (gUa f g hfg hgf) θ = gUa f' g' hfg' hgf' := by
  apply DepHomotopy.ext; funext x
  refine ULift.ext (Equiv.ext fun u ↦ ?_)
  have hpi : gPi (gEl (gSubstTm a θ)) (gWk Γ (gEl (gSubstTm a θ)) ⋙ gEl (gSubstTm b θ)) =
      θ ⋙ gPi (gEl a) (gWk Δ (gEl a) ⋙ gEl b) := by
    have hA := gEl_subst θ a
    have hB : gWk Γ (gEl (gSubstTm a θ)) ⋙ gEl (gSubstTm b θ) =
        gLiftSub (gEl a) θ ⋙ (gWk Δ (gEl a) ⋙ gEl b) := by
      have h1 : gLiftSub (gEl a) θ ⋙ gWk Δ (gEl a) = gWk Γ (θ ⋙ gEl a) ⋙ θ :=
        CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq_t _)
      have h2 : gWk Γ (θ ⋙ gEl a) ⋙ (θ ⋙ gEl b) =
          gLiftSub (gEl a) θ ⋙ (gWk Δ (gEl a) ⋙ gEl b) := by
        change (gWk Γ (θ ⋙ gEl a) ⋙ θ) ⋙ gEl b = (gLiftSub (gEl a) θ ⋙ gWk Δ (gEl a)) ⋙ gEl b
        rw [h1]
      rw [← h2, ← gEl_subst θ b]
      have haux : ∀ {X₁ X₂ : Γ ⥤ Grpd.{1, 1}} (hX : X₁ = X₂),
          HEq (gWk Γ X₁ ⋙ gEl (gSubstTm b θ)) (gWk Γ X₂ ⋙ gEl (gSubstTm b θ)) := by
        intro X₁ X₂ hX; subst hX; rfl
      exact eq_of_heq (haux hA)
    have haux : ∀ {X₁ X₂ : Γ ⥤ Grpd.{1, 1}} (hX : X₁ = X₂)
        {Y₁ : gExt Γ X₁ ⥤ Grpd.{1, 1}} {Y₂ : gExt Γ X₂ ⥤ Grpd.{1, 1}} (hY : HEq Y₁ Y₂),
        gPi X₁ Y₁ = gPi X₂ Y₂ := by
      intro X₁ X₂ hX Y₁ Y₂ hY; subst hX; cases hY; rfl
    exact (haux hA (by rw [hB]; rfl)).trans (gPi_subst θ (gEl a) (gWk Δ (gEl a) ⋙ gEl b))
  have hfx := depSection_obj_heq_t hpi hf' x
  have hfib : gFiber (gWk Γ (gEl (gSubstTm a θ)) ⋙ gEl (gSubstTm b θ)) x =
      gFiber (gWk Δ (gEl a) ⋙ gEl b) (θ.obj x) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ k ↦ ?_)
    have hm : (gFiber (gWk Γ (gEl (gSubstTm a θ)) ⋙ gEl (gSubstTm b θ)) x).map k =
        (gFiber (gWk Δ (gEl a) ⋙ gEl b) (θ.obj x)).map k :=
      CategoryTheory.Functor.ext (fun v ↦ by
        change Discrete.mk (ULift.up ((b.map (θ.map (𝟙 x))).down v.as.down)) =
          Discrete.mk (ULift.up ((b.map (𝟙 (θ.obj x))).down v.as.down))
        rw [θ.map_id]) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
    exact hm.trans (eqToHom_rfl_conj_eq_t _)
  exact (congrArg (fun v : Discrete (ULift.{1, 0} (b.obj (θ.obj x)).carrier) ↦ v.as.down)
    (eq_of_heq (depSec_obj_at_heq hfib hfx (Discrete.mk (ULift.up u))))).symm

end

end Papers.arxiv_2308_09621
