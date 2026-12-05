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

public import Papers.arxiv_2308_09621.TwoDimGroupoidLaws

/-!
# Core Term-Equivalence Coherence Laws in the Pure Groupoid Model `𝒢`

Proves the pointwise `DepHomotopy` coherence laws for groupoid operations, whiskering
(`hcomp_id_right_app`), substitution, `gMapEq`, `gCoeUEq`, `gResp`, and `gQEq` in the pure
groupoid model `𝒢` (Section 4 of Dmitry Filippov, *Canonicity and Computability in Homotopy Type
Theory*, `arXiv:2308.09621`).
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

private lemma eqToHom_left_heq_e {C : Type*} [Category C] {a b c : C}
    (h : a = b) (m : b ⟶ c) : HEq (eqToHom h ≫ m) m := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_right_heq_e {C : Type*} [Category C] {a b c : C}
    (m : a ⟶ b) (h : b = c) : HEq (m ≫ eqToHom h) m := by
  subst h; simp only [eqToHom_refl, Category.comp_id, heq_eq_eq]

private lemma eqToHom_conj_heq_e {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) (m : b ⟶ c) : HEq (eqToHom h1 ≫ m ≫ eqToHom h2) m := by
  subst h1; subst h2; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma eqToHom_heq_id_e {C : Type*} [Category C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 b) := by
  subst h; simp only [eqToHom_refl, heq_eq_eq]

private lemma depSection_obj_heq_e {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N) (x : Γ) :
    HEq (M.obj x) (N.obj x) := by
  subst hAB; cases hMN; rfl

private lemma depSection_map_heq_eq_e {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (M : DepSection Γ A) {x y : Γ} {p q : x ⟶ y} (h : p = q) : HEq (M.map p) (M.map q) := by
  subst h; rfl

private lemma gDiscrete_hom_heq_e {X : Type*} {a₁ a₂ b₁ b₂ : Discrete X}
    (hb : b₁ = b₂) (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂) : HEq f g := by
  have ha1 : a₁ = b₁ := Discrete.ext (Discrete.eq_of_hom f)
  have ha2 : a₂ = b₂ := Discrete.ext (Discrete.eq_of_hom g)
  subst hb; subst ha1; subst ha2
  exact heq_of_eq (gDiscrete_hom_eq f g)

/-- Horizontal composition `(δ ◫ 𝟙 σ).app x = σ.map (δ.app x)`. -/
theorem hcomp_id_right_app {Γ Δ Ξ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (σ : Δ ⥤ Ξ) (x : Γ) : (δ ◫ 𝟙 σ).app x = σ.map (δ.app x) := by
  rw [NatTrans.hcomp_app]; exact Category.id_comp _

/-- Horizontal composition `(𝟙 σ ◫ δ).app x = δ.app (σ.obj x)`. -/
theorem hcomp_id_left_app {Γ' Γ Δ : Grpd.{1, 1}} (σ : Γ' ⥤ Γ) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (x : Γ') : (𝟙 σ ◫ δ).app x = δ.app (σ.obj x) := by
  rw [NatTrans.hcomp_app]
  change δ.app (σ.obj x) ≫ θ₂.map (𝟙 (σ.obj x)) = δ.app (σ.obj x)
  rw [θ₂.map_id, Category.comp_id]

/-- `gSubEqSingle (gRefl a) = 𝟙 (gSubSingle a)` in `𝒢`. -/
theorem gSubEqSingle_refl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (a : DepSection Γ A) :
    gSubEqSingle (gRefl a) = 𝟙 (gSubSingle a) := by
  ext x; exact GrothendieckHom.ext rfl (heq_of_eq (Category.comp_id _))

/-- Alternative component formula for `(gAppEq α β).app x` in `𝒢`. -/
theorem gAppEq_app_alt {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} {a₁ a₂ : DepSection Γ A}
    (α : DepHomotopy f₁ f₂) (β : DepHomotopy a₁ a₂) (x : Γ) :
    (gAppEq α β).app x = (f₁.obj x).map (β.app x) ≫ (α.app x).app (a₂.obj x) :=
  (gAppEq_app α β x).trans ((α.app x).naturality (β.app x))

/-- Whiskering `gSubEqSingle β` on the right by `gLiftSub A θ` equals `gExtSubEq (𝟙 θ) β'`. -/
theorem gSubEqSingle_hcomp_gLiftSub {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) {a₁ a₂ : DepSection Γ (θ ⋙ A)} (β : DepHomotopy a₁ a₂)
    (β' : DepHomotopy (gMap A (𝟙 θ) a₁) a₂) (hβ' : HEq β' β) :
    HEq (gSubEqSingle β ◫ 𝟙 (gLiftSub A θ)) (gExtSubEq (𝟙 θ) β') := by
  have h1 := gSubSingle_comp_gLiftSub θ a₁
  have h2 := gSubSingle_comp_gLiftSub θ a₂
  have haux : ∀ {F₁ F₂ G₁ G₂ : Γ ⥤ gExt Δ A} (hF : F₁ = F₂) (hG : G₁ = G₂)
      (η₁ : F₁ ⟶ G₁) (η₂ : F₂ ⟶ G₂) (hpt : ∀ x, HEq (η₁.app x) (η₂.app x)),
      HEq η₁ η₂ := by
    intro F₁ F₂ G₁ G₂ hF hG η₁ η₂ hpt; subst hF; subst hG
    exact heq_of_eq (NatTrans.ext (funext fun x ↦ eq_of_heq (hpt x)))
  refine haux h1 h2 _ _ (fun x ↦ ?_)
  have happ : (gSubEqSingle β ◫ 𝟙 (gLiftSub A θ)).app x =
      (gLiftSub A θ).map (gVert (A := θ ⋙ A) (β.app x)) :=
    hcomp_id_right_app (gSubEqSingle β) (gLiftSub A θ) x
  have hbase : ((gSubEqSingle β ◫ 𝟙 (gLiftSub A θ)).app x).base =
      ((gExtSubEq (𝟙 θ) β').app x).base :=
    (congrArg GrothendieckHom.base happ).trans (θ.map_id x)
  have hfib1 : HEq ((gSubEqSingle β ◫ 𝟙 (gLiftSub A θ)).app x).fiber (β.app x) := by
    have hf0 : HEq ((gSubEqSingle β ◫ 𝟙 (gLiftSub A θ)).app x).fiber
        (((gLiftSub A θ).map (gVert (A := θ ⋙ A) (β.app x))).fiber) := by
      rw [happ]; rfl
    exact hf0.trans (eqToHom_left_heq_e _ (β.app x))
  have hfib2 : HEq ((gExtSubEq (𝟙 θ) β').app x).fiber (β.app x) := by
    have hβx : HEq (β'.app x) (β.app x) := by
      have haux2 : ∀ {M₁ M₂ : DepSection Γ (θ ⋙ A)} (hM : M₁ = M₂)
          {γ₁ : DepHomotopy M₁ a₂} {γ₂ : DepHomotopy M₂ a₂} (hγ : HEq γ₁ γ₂),
          HEq (γ₁.app x) (γ₂.app x) := by
        intro M₁ M₂ hM γ₁ γ₂ hγ; subst hM; cases hγ; rfl
      exact haux2 (gMap_refl A θ a₁) hβ'
    exact hβx
  exact heq_of_eq (GrothendieckHom.ext hbase (hfib1.trans hfib2.symm))

/-- Transporting along `gSubEqSingle β` in `gLiftSub A θ ⋙ B` equals `gExtSubEq (𝟙 θ) β'`. -/
theorem gMap_hcomp_gLiftSub {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) {a₁ a₂ : DepSection Γ (θ ⋙ A)}
    (β : DepHomotopy a₁ a₂) (β' : DepHomotopy (gMap A (𝟙 θ) a₁) a₂) (hβ' : HEq β' β)
    (M : DepSection Γ (gSubSingle a₁ ⋙ (gLiftSub A θ ⋙ B)))
    (M' : DepSection Γ (gExtSub θ a₁ ⋙ B)) (hM' : HEq M' M) :
    HEq (gMap (gLiftSub A θ ⋙ B) (gSubEqSingle β) M) (gMap B (gExtSubEq (𝟙 θ) β') M') := by
  have h1 := gMap_substTy (gLiftSub A θ) B (gSubEqSingle β) M
  have hη := gSubEqSingle_hcomp_gLiftSub θ β β' hβ'
  have haux : ∀ {F₁ F₂ G₁ G₂ : Γ ⥤ gExt Δ A} (hF : F₁ = F₂) (hG : G₁ = G₂)
      {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂} (hη : HEq η₁ η₂)
      {u₁ : DepSection Γ (F₁ ⋙ B)} {u₂ : DepSection Γ (F₂ ⋙ B)} (hu : HEq u₁ u₂),
      HEq (gMap B η₁ u₁) (gMap B η₂ u₂) := by
    intro F₁ F₂ G₁ G₂ hF hG η₁ η₂ hη u₁ u₂ hu; subst hF; subst hG; cases hη; cases hu; rfl
  exact (heq_of_eq h1).trans
    (haux (gSubSingle_comp_gLiftSub θ a₁) (gSubSingle_comp_gLiftSub θ a₂) hη hM'.symm)

/-! ### Group 1: Groupoid Laws on `DepHomotopy` -/

/-- Left identity law `gTrans (gRefl M₁) α = α` in `𝒢`. -/
theorem gRefl_trans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : gTrans (gRefl M₁) α = α := by
  apply DepHomotopy.ext; funext x; exact Category.id_comp (α.app x)

/-- Right identity law `gTrans α (gRefl M₂) = α` in `𝒢`. -/
theorem gTrans_refl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : gTrans α (gRefl M₂) = α := by
  apply DepHomotopy.ext; funext x; exact Category.comp_id (α.app x)

/-- Associativity `gTrans (gTrans α₁ α₂) α₃ = gTrans α₁ (gTrans α₂ α₃)` in `𝒢`. -/
theorem gTrans_assoc {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ M₃ M₄ : DepSection Γ A}
    (α₁ : DepHomotopy M₁ M₂) (α₂ : DepHomotopy M₂ M₃) (α₃ : DepHomotopy M₃ M₄) :
    gTrans (gTrans α₁ α₂) α₃ = gTrans α₁ (gTrans α₂ α₃) := by
  apply DepHomotopy.ext; funext x; exact Category.assoc (α₁.app x) (α₂.app x) (α₃.app x)

/-- Left inverse `gTrans (gSymm α) α = gRefl M₂` in `𝒢`. -/
theorem gSymm_trans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : gTrans (gSymm α) α = gRefl M₂ := by
  apply DepHomotopy.ext; funext x; exact Groupoid.inv_comp (α.app x)

/-- Right inverse `gTrans α (gSymm α) = gRefl M₁` in `𝒢`. -/
theorem gTrans_symm {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : gTrans α (gSymm α) = gRefl M₁ := by
  apply DepHomotopy.ext; funext x; exact Groupoid.comp_inv (α.app x)

/-! ### Group 2: Substitution Laws on `DepHomotopy` -/

/-- `gSubstTmEq α (𝟭 Γ) = α` in `𝒢`. -/
theorem gSubstTmEq_id {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : gSubstTmEq α (𝟭 Γ) = α := rfl

/-- `gSubstTmEq (gSubstTmEq α θ₂) θ₁ = gSubstTmEq α (θ₁ ⋙ θ₂)` in `𝒢`. -/
theorem gSubstTmEq_comp {Γ Δ Ξ : Grpd.{1, 1}} {A : Ξ ⥤ Grpd.{1, 1}}
    {M₁ M₂ : DepSection Ξ A} (α : DepHomotopy M₁ M₂) (θ₁ : Γ ⥤ Δ) (θ₂ : Δ ⥤ Ξ) :
    gSubstTmEq (gSubstTmEq α θ₂) θ₁ = gSubstTmEq α (θ₁ ⋙ θ₂) := rfl

/-- `gSubstTmEq (gRefl M) θ = gRefl (gSubstTm M θ)` in `𝒢`. -/
theorem gSubstTmEq_refl {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (M : DepSection Δ A) (θ : Γ ⥤ Δ) :
    gSubstTmEq (gRefl M) θ = gRefl (gSubstTm M θ) := rfl

/-- `gSubstTmEq (gSymm α) θ = gSymm (gSubstTmEq α θ)` in `𝒢`. -/
theorem gSubstTmEq_symm {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {M₁ M₂ : DepSection Δ A} (α : DepHomotopy M₁ M₂) (θ : Γ ⥤ Δ) :
    gSubstTmEq (gSymm α) θ = gSymm (gSubstTmEq α θ) := rfl

/-- `gSubstTmEq (gTrans α₁ α₂) θ = gTrans (gSubstTmEq α₁ θ) (gSubstTmEq α₂ θ)` in `𝒢`. -/
theorem gSubstTmEq_trans {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {M₁ M₂ M₃ : DepSection Δ A} (α₁ : DepHomotopy M₁ M₂) (α₂ : DepHomotopy M₂ M₃) (θ : Γ ⥤ Δ) :
    gSubstTmEq (gTrans α₁ α₂) θ = gTrans (gSubstTmEq α₁ θ) (gSubstTmEq α₂ θ) := rfl

/-! ### Group 3: `gMapEq` and `gCoeUEq` Laws -/

/-- `gMapEq A (𝟙 θ) α ≍ α` in `𝒢`. -/
theorem gMapEq_refl_sub {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ)
    {M₁ M₂ : DepSection Γ (θ ⋙ A)} (α : DepHomotopy M₁ M₂) :
    HEq (gMapEq A (𝟙 θ) α) α := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_refl A θ M₁)) (heq_of_eq (gMap_refl A θ M₂))
    _ _ (fun x ↦ ?_)
  change HEq ((A.map (𝟙 (θ.obj x))).map (α.app x)) (α.app x)
  exact (heq_of_eq (grpd_map_id_map A (θ.obj x) (α.app x))).trans (eqToHom_conj_heq_e _ _ _)

/-- `gMapEq A δ (gRefl M) = gRefl (gMap A δ M)` in `𝒢`. -/
theorem gMapEq_refl_tm {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (M : DepSection Γ (θ₁ ⋙ A)) :
    gMapEq A δ (gRefl M) = gRefl (gMap A δ M) := by
  apply DepHomotopy.ext; funext x
  exact (A.map (δ.app x)).map_id (M.obj x)

/-- `gMapEq A δ (gTrans α₁ α₂) = gTrans (gMapEq A δ α₁) (gMapEq A δ α₂)` in `𝒢`. -/
theorem gMapEq_trans_tm {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) {M₁ M₂ M₃ : DepSection Γ (θ₁ ⋙ A)}
    (α₁ : DepHomotopy M₁ M₂) (α₂ : DepHomotopy M₂ M₃) :
    gMapEq A δ (gTrans α₁ α₂) = gTrans (gMapEq A δ α₁) (gMapEq A δ α₂) := by
  apply DepHomotopy.ext; funext x
  exact (A.map (δ.app x)).map_comp (α₁.app x) (α₂.app x)

/-- `gMapEq A (δ₁ ≫ δ₂) α ≍ gMapEq A δ₂ (gMapEq A δ₁ α)` in `𝒢`. -/
theorem gMapEq_trans_sub {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ θ₃ : Γ ⥤ Δ}
    (δ₁ : θ₁ ⟶ θ₂) (δ₂ : θ₂ ⟶ θ₃) {M₁ M₂ : DepSection Γ (θ₁ ⋙ A)} (α : DepHomotopy M₁ M₂) :
    HEq (gMapEq A (δ₁ ≫ δ₂) α) (gMapEq A δ₂ (gMapEq A δ₁ α)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_trans A δ₁ δ₂ M₁))
    (heq_of_eq (gMap_trans A δ₁ δ₂ M₂)) _ _ (fun x ↦ ?_)
  change HEq ((A.map (δ₁.app x ≫ δ₂.app x)).map (α.app x))
    ((A.map (δ₂.app x)).map ((A.map (δ₁.app x)).map (α.app x)))
  exact (heq_of_eq (grpd_map_comp_map A (δ₁.app x) (δ₂.app x) (α.app x))).trans
    (eqToHom_conj_heq_e _ _ _)

/-- `gMapEq (σ ⋙ A) δ α ≍ gMapEq A (δ ◫ 𝟙 σ) α` in `𝒢`. -/
theorem gMapEq_substTy {Γ Δ Ξ : Grpd.{1, 1}} (σ : Δ ⥤ Ξ) (A : Ξ ⥤ Grpd.{1, 1})
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {M₁ M₂ : DepSection Γ (θ₁ ⋙ σ ⋙ A)} (α : DepHomotopy M₁ M₂) :
    HEq (gMapEq (σ ⋙ A) δ α) (gMapEq A (δ ◫ 𝟙 σ) α) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_substTy σ A δ M₁))
    (heq_of_eq (gMap_substTy σ A δ M₂)) _ _ (fun x ↦ ?_)
  exact (heq_of_eq (grpd_map_eq_map A (hcomp_id_right_app δ σ x).symm (α.app x))).trans
    (eqToHom_conj_heq_e _ _ _)

/-- `gSubstTmEq (gMapEq A δ α) σ ≍ gMapEq A (𝟙 σ ◫ δ) (gSubstTmEq α σ)` in `𝒢`. -/
theorem gMapEq_subst {Γ' Γ Δ : Grpd.{1, 1}} (σ : Γ' ⥤ Γ) (A : Δ ⥤ Grpd.{1, 1})
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {M₁ M₂ : DepSection Γ (θ₁ ⋙ A)} (α : DepHomotopy M₁ M₂) :
    HEq (gSubstTmEq (gMapEq A δ α) σ) (gMapEq A (𝟙 σ ◫ δ) (gSubstTmEq α σ)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_subst σ A δ M₁))
    (heq_of_eq (gMap_subst σ A δ M₂)) _ _ (fun x ↦ ?_)
  exact (heq_of_eq (grpd_map_eq_map A (hcomp_id_left_app σ δ x).symm (α.app (σ.obj x)))).trans
    (eqToHom_conj_heq_e _ _ _)

/-- `coeUEq` via `gMapEq` on `El q` equals `gCoeUEq` in `𝒢`. -/
theorem gMapEq_gEl_q_eq_gCoeUEq {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (α : DepHomotopy a b) {M₁ M₂ : DepSection Γ (gEl a)} (β : DepHomotopy M₁ M₂)
    {M₁' M₂' : DepSection Γ (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp Γ) a ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd)))}
    (hM₁' : HEq M₁' M₁) (hM₂' : HEq M₂' M₂)
    (α' : DepHomotopy (gMap (gConst gEmpty gUnivGrpd) (gEmpEq Γ) a) b) (hα' : HEq α' α)
    (β' : DepHomotopy M₁' M₂') :
    HEq (gMapEq (gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) (gExtSubEq (gEmpEq Γ) α') β')
      (gCoeUEq α β) := by
  have h1 := gMap_gEl_q_eq_gCoeU α M₁ M₁' hM₁' α' hα'
  have h2 := gMap_gEl_q_eq_gCoeU α M₂ M₂' hM₂' α' hα'
  refine depHomotopy_heq_of_app (gExtSub_gEl_q b) h1 h2 _ _ (fun x ↦ ?_)
  exact gDiscrete_hom_heq_e (eq_of_heq (depSection_obj_heq_e (gExtSub_gEl_q b) h2 x)) _ _

/-- `gMapEq` on `El c` equals `gCoeUEq (gResp c δ)` in `𝒢`. -/
theorem gMapEq_el {Γ Δ : Grpd.{1, 1}} (c : DepSection Δ (gConst Δ gUnivGrpd))
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) {M₁ M₂ : DepSection Γ (θ₁ ⋙ gEl c)} (α : DepHomotopy M₁ M₂)
    {M₁' M₂' : DepSection Γ (gEl (gSubstTm c θ₁))} (hM₁ : HEq M₁' M₁) (hM₂ : HEq M₂' M₂)
    (α' : DepHomotopy M₁' M₂')
    (r : DepHomotopy (gSubstTm c θ₁) (gSubstTm c θ₂))
    (hr : HEq r (gResp (gConst Δ gUnivGrpd) c δ)) :
    HEq (gMapEq (gEl c) δ α) (gCoeUEq r α') := by
  have h1 := gMap_el c δ M₁ M₁' hM₁ r hr
  have h2 := gMap_el c δ M₂ M₂' hM₂ r hr
  refine depHomotopy_heq_of_app (gEl_subst θ₂ c).symm h1 h2 _ _ (fun x ↦ ?_)
  exact gDiscrete_hom_heq_e (eq_of_heq (depSection_obj_heq_e (gEl_subst θ₂ c).symm h2 x)) _ _

/-- `gCoeUEq` along `gUa` computes to `gAppEq (gRefl f) β` in `𝒢`. -/
theorem gCoeUEq_gUa {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (f : DepSection Γ (gPi (gEl a) (gWk Γ (gEl a) ⋙ gEl b)))
    (g : DepSection Γ (gPi (gEl b) (gWk Γ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Γ) (v : (b.obj x).carrier),
      ((f.obj x).obj (Discrete.mk (ULift.up
        (((g.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v)
    (hgf : ∀ (x : Γ) (u : (a.obj x).carrier),
      ((g.obj x).obj (Discrete.mk (ULift.up
        (((f.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u)
    {M₁ M₂ : DepSection Γ (gEl a)} (β : DepHomotopy M₁ M₂) :
    HEq (gCoeUEq (gUa f g hfg hgf) β) (gAppEq (gRefl f) β) := by
  have hty2 : gEl b = gSubSingle M₂ ⋙ (gWk Γ (gEl a) ⋙ gEl b) :=
    (congrArg (· ⋙ gEl b) (gExtSub_wk (A := gEl a) (𝟭 Γ) M₂)).symm
  have hty1 : gEl b = gSubSingle M₁ ⋙ (gWk Γ (gEl a) ⋙ gEl b) :=
    (congrArg (· ⋙ gEl b) (gExtSub_wk (A := gEl a) (𝟭 Γ) M₁)).symm
  have h2 : HEq (gCoeU (gUa f g hfg hgf) M₂) (gApp f M₂) := heq_of_eq (gCoeU_gUa f g hfg hgf M₂)
  have h1 : HEq (gCoeU (gUa f g hfg hgf) M₁)
      (gMap (gWk Γ (gEl a) ⋙ gEl b) (gSubEqSingle β) (gApp f M₁)) := by
    have hm : HEq (gCoeU (gUa f g hfg hgf) M₁) (gApp f M₁) := heq_of_eq (gCoeU_gUa f g hfg hgf M₁)
    refine depSection_heq_of_obj hty2 _ _ (fun x ↦ ?_) (fun {x y} _ ↦ ?_)
    · have h1x := depSection_obj_heq_e hty1 hm x
      have hmapx : (gMap (gWk Γ (gEl a) ⋙ gEl b) (gSubEqSingle β) (gApp f M₁)).obj x =
          (gApp f M₁).obj x := by
        change ((gEl b).map (𝟙 x)).obj ((gApp f M₁).obj x) = (gApp f M₁).obj x
        rw [(gEl b).map_id, Grpd.id_eq_id]; rfl
      exact h1x.trans (heq_of_eq hmapx.symm)
    · have h1y := depSection_obj_heq_e hty1 hm y
      have hmapy : (gMap (gWk Γ (gEl a) ⋙ gEl b) (gSubEqSingle β) (gApp f M₁)).obj y =
          (gApp f M₁).obj y := by
        change ((gEl b).map (𝟙 y)).obj ((gApp f M₁).obj y) = (gApp f M₁).obj y
        rw [(gEl b).map_id, Grpd.id_eq_id]; rfl
      exact gDiscrete_hom_heq_e ((eq_of_heq h1y).trans hmapy.symm) _ _
  refine depHomotopy_heq_of_app hty2 h1 h2 _ _ (fun x ↦ ?_)
  exact gDiscrete_hom_heq_e (eq_of_heq (depSection_obj_heq_e hty2 h2 x)) _ _

/-- `gCoeUEq` along `gSymm (gUa ...)` computes to `gAppEq (gRefl g) β` in `𝒢`. -/
theorem gCoeUEq_symm_gUa {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (f : DepSection Γ (gPi (gEl a) (gWk Γ (gEl a) ⋙ gEl b)))
    (g : DepSection Γ (gPi (gEl b) (gWk Γ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Γ) (v : (b.obj x).carrier),
      ((f.obj x).obj (Discrete.mk (ULift.up
        (((g.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v)
    (hgf : ∀ (x : Γ) (u : (a.obj x).carrier),
      ((g.obj x).obj (Discrete.mk (ULift.up
        (((f.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u)
    {N₁ N₂ : DepSection Γ (gEl b)} (β : DepHomotopy N₁ N₂) :
    HEq (gCoeUEq (gSymm (gUa f g hfg hgf)) β) (gAppEq (gRefl g) β) := by
  have hty2 : gEl a = gSubSingle N₂ ⋙ (gWk Γ (gEl b) ⋙ gEl a) :=
    (congrArg (· ⋙ gEl a) (gExtSub_wk (A := gEl b) (𝟭 Γ) N₂)).symm
  have hty1 : gEl a = gSubSingle N₁ ⋙ (gWk Γ (gEl b) ⋙ gEl a) :=
    (congrArg (· ⋙ gEl a) (gExtSub_wk (A := gEl b) (𝟭 Γ) N₁)).symm
  have h2 : HEq (gCoeU (gSymm (gUa f g hfg hgf)) N₂) (gApp g N₂) :=
    heq_of_eq (gCoeU_symm_gUa f g hfg hgf N₂)
  have h1 : HEq (gCoeU (gSymm (gUa f g hfg hgf)) N₁)
      (gMap (gWk Γ (gEl b) ⋙ gEl a) (gSubEqSingle β) (gApp g N₁)) := by
    have hm : HEq (gCoeU (gSymm (gUa f g hfg hgf)) N₁) (gApp g N₁) :=
      heq_of_eq (gCoeU_symm_gUa f g hfg hgf N₁)
    refine depSection_heq_of_obj hty2 _ _ (fun x ↦ ?_) (fun {x y} _ ↦ ?_)
    · have h1x := depSection_obj_heq_e hty1 hm x
      have hmapx : (gMap (gWk Γ (gEl b) ⋙ gEl a) (gSubEqSingle β) (gApp g N₁)).obj x =
          (gApp g N₁).obj x := by
        change ((gEl a).map (𝟙 x)).obj ((gApp g N₁).obj x) = (gApp g N₁).obj x
        rw [(gEl a).map_id, Grpd.id_eq_id]; rfl
      exact h1x.trans (heq_of_eq hmapx.symm)
    · have h1y := depSection_obj_heq_e hty1 hm y
      have hmapy : (gMap (gWk Γ (gEl b) ⋙ gEl a) (gSubEqSingle β) (gApp g N₁)).obj y =
          (gApp g N₁).obj y := by
        change ((gEl a).map (𝟙 y)).obj ((gApp g N₁).obj y) = (gApp g N₁).obj y
        rw [(gEl a).map_id, Grpd.id_eq_id]; rfl
      exact gDiscrete_hom_heq_e ((eq_of_heq h1y).trans hmapy.symm) _ _
  refine depHomotopy_heq_of_app hty2 h1 h2 _ _ (fun x ↦ ?_)
  exact gDiscrete_hom_heq_e (eq_of_heq (depSection_obj_heq_e hty2 h2 x)) _ _

/-! ### Group 4: `gResp` and `gQEq` Laws -/

/-- `gResp A M (𝟙 θ) ≍ gRefl (gSubstTm M θ)` in `𝒢`. -/
theorem gResp_refl {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (M : DepSection Δ A) (θ : Γ ⥤ Δ) :
    HEq (gResp A M (𝟙 θ)) (gRefl (gSubstTm M θ)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_refl A θ (gSubstTm M θ))) HEq.rfl _ _
    (fun x ↦ ?_)
  change HEq (M.map (𝟙 (θ.obj x))) (𝟙 (M.obj (θ.obj x)))
  rw [M.map_id]
  exact eqToHom_heq_id_e _

/-- `gResp A M (δ₁ ≫ δ₂) ≍ gTrans (gMapEq A δ₂ (gResp A M δ₁)) (gResp A M δ₂)` in `𝒢`. -/
theorem gResp_trans {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (M : DepSection Δ A)
    {θ₁ θ₂ θ₃ : Γ ⥤ Δ} (δ₁ : θ₁ ⟶ θ₂) (δ₂ : θ₂ ⟶ θ₃) :
    HEq (gResp A M (δ₁ ≫ δ₂)) (gTrans (gMapEq A δ₂ (gResp A M δ₁)) (gResp A M δ₂)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_trans A δ₁ δ₂ (gSubstTm M θ₁))) HEq.rfl _ _
    (fun x ↦ ?_)
  change HEq (M.map (δ₁.app x ≫ δ₂.app x))
    ((A.map (δ₂.app x)).map (M.map (δ₁.app x)) ≫ M.map (δ₂.app x))
  rw [M.map_comp]
  exact eqToHom_left_heq_e _ _

/-- `gResp (σ ⋙ A) (gSubstTm M σ) δ ≍ gResp A M (δ ◫ 𝟙 σ)` in `𝒢`. -/
theorem gResp_subst {Γ Δ Ξ : Grpd.{1, 1}} (σ : Δ ⥤ Ξ) (A : Ξ ⥤ Grpd.{1, 1})
    (M : DepSection Ξ A) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    HEq (gResp (σ ⋙ A) (gSubstTm M σ) δ) (gResp A M (δ ◫ 𝟙 σ)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_substTy σ A δ (gSubstTm M (θ₁ ⋙ σ)))) HEq.rfl
    _ _ (fun x ↦ depSection_map_heq_eq_e M (hcomp_id_right_app δ σ x).symm)

/-- `gSubstTmEq (gResp A M δ) σ ≍ gResp A M (𝟙 σ ◫ δ)` in `𝒢`. -/
theorem gResp_subst_left {Γ' Γ Δ : Grpd.{1, 1}} (σ : Γ' ⥤ Γ) (A : Δ ⥤ Grpd.{1, 1})
    (M : DepSection Δ A) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    HEq (gSubstTmEq (gResp A M δ) σ) (gResp A M (𝟙 σ ◫ δ)) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_subst σ A δ (gSubstTm M θ₁))) HEq.rfl _ _
    (fun x ↦ depSection_map_heq_eq_e M (hcomp_id_left_app σ δ x).symm)

/-- `gResp (gWk Δ A ⋙ A) (gQ Δ A) δ ≍ gQEq δ` in `𝒢`. -/
theorem gResp_q {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ gExt Δ A} (δ : θ₁ ⟶ θ₂) :
    HEq (gResp (gWk Δ A ⋙ A) (gQ Δ A) δ) (gQEq δ) := by
  refine depHomotopy_heq_of_app rfl (heq_of_eq (gMap_substTy (gWk Δ A) A δ (gSubstTm (gQ Δ A) θ₁)))
    HEq.rfl _ _ (fun x ↦ ?_)
  exact (eqToHom_left_heq_e _ (δ.app x).fiber).symm

/-- Naturality of `gResp`: `gMapEq A δ (gSubstTmEq α θ₁) ≫ gResp A M₂ δ = gResp A M₁ δ ≫ α[θ₂]`. -/
theorem gResp_nat {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {M₁ M₂ : DepSection Δ A}
    (α : DepHomotopy M₁ M₂) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    gTrans (gMapEq A δ (gSubstTmEq α θ₁)) (gResp A M₂ δ) =
      gTrans (gResp A M₁ δ) (gSubstTmEq α θ₂) := by
  apply DepHomotopy.ext; funext x
  exact α.naturality (δ.app x)

/-- `gResp` commutes with `gMap` in `𝒢`. -/
theorem gResp_map {Γ' Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {σ₁ σ₂ : Γ' ⥤ Γ} (γ : σ₁ ⟶ σ₂) (M : DepSection Γ (θ₁ ⋙ A)) :
    HEq (gResp (θ₂ ⋙ A) (gMap A δ M) γ)
      (gMapEq A (𝟙 σ₂ ◫ δ) (gResp (θ₁ ⋙ A) M γ)) := by
  have h1 : gMap (θ₂ ⋙ A) γ (gSubstTm (gMap A δ M) σ₁) =
      gMap A (𝟙 σ₂ ◫ δ) (gMap (θ₁ ⋙ A) γ (gSubstTm M σ₁)) := by
    refine (congrArg (gMap (θ₂ ⋙ A) γ) (gMap_subst σ₁ A δ M)).trans ?_
    refine (gMap_substTy θ₂ A γ _).trans ?_
    refine (gMap_trans A (𝟙 σ₁ ◫ δ) (γ ◫ 𝟙 θ₂) (gSubstTm M σ₁)).symm.trans ?_
    have hnat : (𝟙 σ₁ ◫ δ) ≫ (γ ◫ 𝟙 θ₂) = (γ ◫ 𝟙 θ₁) ≫ (𝟙 σ₂ ◫ δ) := by
      ext x
      simp only [NatTrans.comp_app, hcomp_id_left_app, hcomp_id_right_app]
      exact (δ.naturality (γ.app x)).symm
    exact (congrArg (fun η ↦ gMap A η (gSubstTm M σ₁)) hnat).trans
      ((gMap_trans A (γ ◫ 𝟙 θ₁) (𝟙 σ₂ ◫ δ) (gSubstTm M σ₁)).trans
        (congrArg (gMap A (𝟙 σ₂ ◫ δ)) (gMap_substTy θ₁ A γ (gSubstTm M σ₁)).symm))
  have h2 : gSubstTm (gMap A δ M) σ₂ = gMap A (𝟙 σ₂ ◫ δ) (gSubstTm M σ₂) :=
    gMap_subst σ₂ A δ M
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) (heq_of_eq h2) _ _ (fun x ↦ ?_)
  exact (eqToHom_left_heq_e _ _).trans
    ((heq_of_eq (grpd_map_eq_map A (hcomp_id_left_app σ₂ δ x).symm (M.map (γ.app x)))).trans
      (eqToHom_conj_heq_e _ _ _))

/-- `gResp` on any constant term `gConstTm Δ X c` equals `gRefl` in `𝒢`. -/
theorem gResp_constTm {Γ Δ : Grpd.{1, 1}} (X : Grpd.{1, 1}) (c : X)
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    HEq (gResp (gConst Δ X) (gConstTm Δ X c) δ) (gRefl (gConstTm Γ X c)) := by
  have h1 : gMap (gConst Δ X) δ (gSubstTm (gConstTm Δ X c) θ₁) = gConstTm Γ X c :=
    (gMap_const X δ (gSubstTm (gConstTm Δ X c) θ₁)).trans (gSubstTm_constTm X c θ₁)
  refine depHomotopy_heq_of_app rfl (heq_of_eq h1) (heq_of_eq (gSubstTm_constTm X c θ₂)) _ _
    (fun _ ↦ HEq.rfl)

/-- `gResp` on `gBoolInd` reduces to `gResp` on the `true` branch when `b[θ₁] = b[θ₂] = true`. -/
theorem gResp_boolInd_true {Γ Δ : Grpd.{1, 1}} (C : gExt Δ (gConst Δ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Δ (gSubSingle (gTrue Δ) ⋙ C))
    (f : DepSection Δ (gSubSingle (gFalse Δ) ⋙ C))
    (b : DepSection Δ (gConst Δ gBool)) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (hb₁ : gSubstTm b θ₁ = gTrue Γ) (hb₂ : gSubstTm b θ₂ = gTrue Γ) :
    HEq (gResp (gSubSingle b ⋙ C) (gBoolInd C t f b) δ)
      (gResp (gSubSingle (gTrue Δ) ⋙ C) t δ) := by
  have hb1x : ∀ x, b.obj (θ₁.obj x) = ⟨⟨true⟩⟩ := fun x ↦
    congrArg (fun s : DepSection Γ (gConst Γ gBool) ↦ s.obj x) hb₁
  have hb2x : ∀ x, b.obj (θ₂.obj x) = ⟨⟨true⟩⟩ := fun x ↦
    congrArg (fun s : DepSection Γ (gConst Γ gBool) ↦ s.obj x) hb₂
  have hty1 : θ₁ ⋙ (gSubSingle b ⋙ C) = θ₁ ⋙ (gSubSingle (gTrue Δ) ⋙ C) := by
    have hs : θ₁ ⋙ gSubSingle b = θ₁ ⋙ gSubSingle (gTrue Δ) := by
      refine (gExtSub_comp (A := gConst Δ gBool) θ₁ (𝟭 Δ) b).trans ?_
      rw [hb₁]; exact (gExtSub_comp (A := gConst Δ gBool) θ₁ (𝟭 Δ) (gTrue Δ)).symm
    exact congrArg (· ⋙ C) hs
  have hty2 : θ₂ ⋙ (gSubSingle b ⋙ C) = θ₂ ⋙ (gSubSingle (gTrue Δ) ⋙ C) := by
    have hs : θ₂ ⋙ gSubSingle b = θ₂ ⋙ gSubSingle (gTrue Δ) := by
      refine (gExtSub_comp (A := gConst Δ gBool) θ₂ (𝟭 Δ) b).trans ?_
      rw [hb₂]; exact (gExtSub_comp (A := gConst Δ gBool) θ₂ (𝟭 Δ) (gTrue Δ)).symm
    exact congrArg (· ⋙ C) hs
  have ht2 : HEq (gSubstTm (gBoolInd C t f b) θ₂) (gSubstTm t θ₂) :=
    depSection_heq_of_obj hty2 _ _ (fun x ↦ gBoolInd_obj_true_heq C t f b (θ₂.obj x) (hb2x x))
      (fun {x y} p ↦ gBoolInd_map_true_heq C t f b (θ₂.map p) (hb2x x))
  have hmap : HEq (gMap (gSubSingle b ⋙ C) δ (gSubstTm (gBoolInd C t f b) θ₁))
      (gMap (gSubSingle (gTrue Δ) ⋙ C) δ (gSubstTm t θ₁)) := by
    have hdx : ∀ x, HEq ((gSubSingle b).map (δ.app x)) ((gSubSingle (gTrue Δ)).map (δ.app x)) := by
      intro x
      have haux : ∀ {u v : gBool} (hu : u = ⟨⟨true⟩⟩) (hv : v = ⟨⟨true⟩⟩)
          (m : (⟨θ₁.obj x, u⟩ : gExt Δ (gConst Δ gBool)) ⟶ ⟨θ₂.obj x, v⟩)
          (n : (⟨θ₁.obj x, ⟨⟨true⟩⟩⟩ : gExt Δ (gConst Δ gBool)) ⟶ ⟨θ₂.obj x, ⟨⟨true⟩⟩⟩)
          (hb : m.base = n.base), HEq m n := by
        intro u v hu hv m n hb; subst hu; subst hv
        exact heq_of_eq (GrothendieckHom.ext hb (gDiscrete_hom_heq_e rfl _ _))
      exact haux (hb1x x) (hb2x x) _ _ rfl
    have hdomx : ∀ x, HEq ((gMap (gSubSingle b ⋙ C) δ (gSubstTm (gBoolInd C t f b) θ₁)).obj x)
        ((gMap (gSubSingle (gTrue Δ) ⋙ C) δ (gSubstTm t θ₁)).obj x) := fun x ↦ by
      have haux : ∀ {z₁ z₂ w₁ w₂ : gExt Δ (gConst Δ gBool)} (hz : z₁ = z₂) (hw : w₁ = w₂)
          {g₁ : z₁ ⟶ w₁} {g₂ : z₂ ⟶ w₂} (hg : HEq g₁ g₂)
          {u₁ : C.obj z₁} {u₂ : C.obj z₂} (hu : HEq u₁ u₂),
          HEq ((C.map g₁).obj u₁) ((C.map g₂).obj u₂) := by
        intro z₁ z₂ w₁ w₂ hz hw g₁ g₂ hg u₁ u₂ hu; subst hz; subst hw; cases hg; cases hu; rfl
      exact haux (congrArg (GrothendieckObj.mk (θ₁.obj x)) (hb1x x))
        (congrArg (GrothendieckObj.mk (θ₂.obj x)) (hb2x x)) (hdx x)
        (gBoolInd_obj_true_heq C t f b (θ₁.obj x) (hb1x x))
    refine depSection_heq_of_obj hty2 _ _ hdomx (fun {x y} p ↦ ?_)
    have haux : ∀ {z₁ z₂ w₁ w₂ : gExt Δ (gConst Δ gBool)} (hz : z₁ = z₂) (hw : w₁ = w₂)
        {g₁ : z₁ ⟶ w₁} {g₂ : z₂ ⟶ w₂} (hg : HEq g₁ g₂)
        {u₁ v₁ : C.obj z₁} {u₂ v₂ : C.obj z₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
        {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} (hm : HEq m₁ m₂),
        HEq ((C.map g₁).map m₁) ((C.map g₂).map m₂) := by
      intro z₁ z₂ w₁ w₂ hz hw g₁ g₂ hg u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm
      subst hz; subst hw; cases hg; cases hu; cases hv; cases hm; rfl
    refine (eqToHom_left_heq_e _ _).trans
      ((haux (congrArg (GrothendieckObj.mk (θ₁.obj y)) (hb1x y))
        (congrArg (GrothendieckObj.mk (θ₂.obj y)) (hb2x y)) (hdx y) ?_
        (gBoolInd_obj_true_heq C t f b (θ₁.obj y) (hb1x y))
        (gBoolInd_map_true_heq C t f b (θ₁.map p) (hb1x x))).trans (eqToHom_left_heq_e _ _).symm)
    have hauxF : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
        {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
        HEq ((F₁.map p).obj u₁) ((F₂.map p).obj u₂) := by
      intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
    exact hauxF hty1 (gBoolInd_obj_true_heq C t f b (θ₁.obj x) (hb1x x))
  exact depHomotopy_heq_of_app hty2 hmap ht2 _ _
    (fun x ↦ gBoolInd_map_true_heq C t f b (δ.app x) (hb1x x))

/-- `gResp` on `gBoolInd` reduces to `gResp` on the `false` branch when `b[θ₁] = b[θ₂] = false`. -/
theorem gResp_boolInd_false {Γ Δ : Grpd.{1, 1}} (C : gExt Δ (gConst Δ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Δ (gSubSingle (gTrue Δ) ⋙ C))
    (f : DepSection Δ (gSubSingle (gFalse Δ) ⋙ C))
    (b : DepSection Δ (gConst Δ gBool)) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (hb₁ : gSubstTm b θ₁ = gFalse Γ) (hb₂ : gSubstTm b θ₂ = gFalse Γ) :
    HEq (gResp (gSubSingle b ⋙ C) (gBoolInd C t f b) δ)
      (gResp (gSubSingle (gFalse Δ) ⋙ C) f δ) := by
  have hb1x : ∀ x, b.obj (θ₁.obj x) = ⟨⟨false⟩⟩ := fun x ↦
    congrArg (fun s : DepSection Γ (gConst Γ gBool) ↦ s.obj x) hb₁
  have hb2x : ∀ x, b.obj (θ₂.obj x) = ⟨⟨false⟩⟩ := fun x ↦
    congrArg (fun s : DepSection Γ (gConst Γ gBool) ↦ s.obj x) hb₂
  have hty1 : θ₁ ⋙ (gSubSingle b ⋙ C) = θ₁ ⋙ (gSubSingle (gFalse Δ) ⋙ C) := by
    have hs : θ₁ ⋙ gSubSingle b = θ₁ ⋙ gSubSingle (gFalse Δ) := by
      refine (gExtSub_comp (A := gConst Δ gBool) θ₁ (𝟭 Δ) b).trans ?_
      rw [hb₁]; exact (gExtSub_comp (A := gConst Δ gBool) θ₁ (𝟭 Δ) (gFalse Δ)).symm
    exact congrArg (· ⋙ C) hs
  have hty2 : θ₂ ⋙ (gSubSingle b ⋙ C) = θ₂ ⋙ (gSubSingle (gFalse Δ) ⋙ C) := by
    have hs : θ₂ ⋙ gSubSingle b = θ₂ ⋙ gSubSingle (gFalse Δ) := by
      refine (gExtSub_comp (A := gConst Δ gBool) θ₂ (𝟭 Δ) b).trans ?_
      rw [hb₂]; exact (gExtSub_comp (A := gConst Δ gBool) θ₂ (𝟭 Δ) (gFalse Δ)).symm
    exact congrArg (· ⋙ C) hs
  have ht2 : HEq (gSubstTm (gBoolInd C t f b) θ₂) (gSubstTm f θ₂) :=
    depSection_heq_of_obj hty2 _ _ (fun x ↦ gBoolInd_obj_false_heq C t f b (θ₂.obj x) (hb2x x))
      (fun {x y} p ↦ gBoolInd_map_false_heq C t f b (θ₂.map p) (hb2x x))
  have hmap : HEq (gMap (gSubSingle b ⋙ C) δ (gSubstTm (gBoolInd C t f b) θ₁))
      (gMap (gSubSingle (gFalse Δ) ⋙ C) δ (gSubstTm f θ₁)) := by
    have hdx : ∀ x, HEq ((gSubSingle b).map (δ.app x)) ((gSubSingle (gFalse Δ)).map (δ.app x)) := by
      intro x
      have haux : ∀ {u v : gBool} (hu : u = ⟨⟨false⟩⟩) (hv : v = ⟨⟨false⟩⟩)
          (m : (⟨θ₁.obj x, u⟩ : gExt Δ (gConst Δ gBool)) ⟶ ⟨θ₂.obj x, v⟩)
          (n : (⟨θ₁.obj x, ⟨⟨false⟩⟩⟩ : gExt Δ (gConst Δ gBool)) ⟶ ⟨θ₂.obj x, ⟨⟨false⟩⟩⟩)
          (hb : m.base = n.base), HEq m n := by
        intro u v hu hv m n hb; subst hu; subst hv
        exact heq_of_eq (GrothendieckHom.ext hb (gDiscrete_hom_heq_e rfl _ _))
      exact haux (hb1x x) (hb2x x) _ _ rfl
    have hdomx : ∀ x, HEq ((gMap (gSubSingle b ⋙ C) δ (gSubstTm (gBoolInd C t f b) θ₁)).obj x)
        ((gMap (gSubSingle (gFalse Δ) ⋙ C) δ (gSubstTm f θ₁)).obj x) := fun x ↦ by
      have haux : ∀ {z₁ z₂ w₁ w₂ : gExt Δ (gConst Δ gBool)} (hz : z₁ = z₂) (hw : w₁ = w₂)
          {g₁ : z₁ ⟶ w₁} {g₂ : z₂ ⟶ w₂} (hg : HEq g₁ g₂)
          {u₁ : C.obj z₁} {u₂ : C.obj z₂} (hu : HEq u₁ u₂),
          HEq ((C.map g₁).obj u₁) ((C.map g₂).obj u₂) := by
        intro z₁ z₂ w₁ w₂ hz hw g₁ g₂ hg u₁ u₂ hu; subst hz; subst hw; cases hg; cases hu; rfl
      exact haux (congrArg (GrothendieckObj.mk (θ₁.obj x)) (hb1x x))
        (congrArg (GrothendieckObj.mk (θ₂.obj x)) (hb2x x)) (hdx x)
        (gBoolInd_obj_false_heq C t f b (θ₁.obj x) (hb1x x))
    refine depSection_heq_of_obj hty2 _ _ hdomx (fun {x y} p ↦ ?_)
    have haux : ∀ {z₁ z₂ w₁ w₂ : gExt Δ (gConst Δ gBool)} (hz : z₁ = z₂) (hw : w₁ = w₂)
        {g₁ : z₁ ⟶ w₁} {g₂ : z₂ ⟶ w₂} (hg : HEq g₁ g₂)
        {u₁ v₁ : C.obj z₁} {u₂ v₂ : C.obj z₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
        {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ⟶ v₂} (hm : HEq m₁ m₂),
        HEq ((C.map g₁).map m₁) ((C.map g₂).map m₂) := by
      intro z₁ z₂ w₁ w₂ hz hw g₁ g₂ hg u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm
      subst hz; subst hw; cases hg; cases hu; cases hv; cases hm; rfl
    refine (eqToHom_left_heq_e _ _).trans
      ((haux (congrArg (GrothendieckObj.mk (θ₁.obj y)) (hb1x y))
        (congrArg (GrothendieckObj.mk (θ₂.obj y)) (hb2x y)) (hdx y) ?_
        (gBoolInd_obj_false_heq C t f b (θ₁.obj y) (hb1x y))
        (gBoolInd_map_false_heq C t f b (θ₁.map p) (hb1x x))).trans (eqToHom_left_heq_e _ _).symm)
    have hauxF : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
        {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
        HEq ((F₁.map p).obj u₁) ((F₂.map p).obj u₂) := by
      intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
    exact hauxF hty1 (gBoolInd_obj_false_heq C t f b (θ₁.obj x) (hb1x x))
  exact depHomotopy_heq_of_app hty2 hmap ht2 _ _
    (fun x ↦ gBoolInd_map_false_heq C t f b (δ.app x) (hb1x x))

/-- `gResp` on `gHomIntro α` equals `gRefl` in `𝒢` (since `gIdTy` is discrete). -/
theorem gResp_homIntro {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {M N : DepSection Δ A}
    (α : DepHomotopy M N) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    HEq (gResp (gIdTy A M N) (gHomIntro α) δ) (gRefl (gSubstTm (gHomIntro α) θ₂)) := by
  have h1 : gMap (gIdTy A M N) δ (gSubstTm (gHomIntro α) θ₁) = gSubstTm (gHomIntro α) θ₂ := by
    refine depSection_ext_eqToHom (fun x ↦ ?_) (fun {x y} _ ↦ gDiscrete_hom_eq _ _)
    change Discrete.mk (Groupoid.inv (M.map (δ.app x)) ≫
        (A.map (δ.app x)).map (α.app (θ₁.obj x)) ≫ N.map (δ.app x)) =
      Discrete.mk (α.app (θ₂.obj x))
    exact congrArg Discrete.mk
      ((congrArg (Groupoid.inv (M.map (δ.app x)) ≫ ·) (α.naturality (δ.app x))).trans
        ((Category.assoc (Groupoid.inv (M.map (δ.app x))) (M.map (δ.app x)) _).symm.trans
          ((congrArg (· ≫ α.app (θ₂.obj x)) (Groupoid.inv_comp (M.map (δ.app x)))).trans
            (Category.id_comp (α.app (θ₂.obj x))))))
  exact depHomotopy_heq_of_app rfl (heq_of_eq h1) HEq.rfl _ _
    (fun _ ↦ gDiscrete_hom_heq_e rfl _ _)

/-- `gQEq (gExtSubEq δ α) ≍ α` in `𝒢`. -/
theorem gQEq_gExtSubEq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) {M₁ : DepSection Γ (θ₁ ⋙ A)} {M₂ : DepSection Γ (θ₂ ⋙ A)}
    (α : DepHomotopy (gMap A δ M₁) M₂) :
    HEq (gQEq (gExtSubEq δ α)) α := by
  have h1 : gMap A (gExtSubEq δ α ◫ 𝟙 (gWk Δ A))
      (gSubstTm (gQ Δ A) (gExtSub θ₁ M₁)) = gMap A δ M₁ :=
    congrArg (fun η ↦ gMap A η M₁) (gExtSubEq_wk δ α)
  exact depHomotopy_heq_of_app (congrArg (· ⋙ A) (gExtSub_wk θ₂ M₂)) (heq_of_eq h1) HEq.rfl _ _
    (fun x ↦ eqToHom_left_heq_e _ (α.app x))

/-- `gSubstTmEq (gQEq δ) σ ≍ gQEq (𝟙 σ ◫ δ)` in `𝒢`. -/
theorem gQEq_subst {Γ' Γ Δ : Grpd.{1, 1}} (σ : Γ' ⥤ Γ) (A : Δ ⥤ Grpd.{1, 1})
    {θ₁ θ₂ : Γ ⥤ gExt Δ A} (δ : θ₁ ⟶ θ₂) :
    HEq (gSubstTmEq (gQEq δ) σ) (gQEq (𝟙 σ ◫ δ)) := by
  have h1 : HEq (gSubstTmEq (gQEq δ) σ) (gSubstTmEq (gResp (gWk Δ A ⋙ A) (gQ Δ A) δ) σ) := by
    have haux : ∀ {M₁ M₂ : DepSection Γ (θ₂ ⋙ gWk Δ A ⋙ A)} (hM : M₁ = M₂)
        {γ₁ : DepHomotopy M₁ (gSubstTm (gQ Δ A) θ₂)} {γ₂ : DepHomotopy M₂ (gSubstTm (gQ Δ A) θ₂)}
        (hγ : HEq γ₁ γ₂), HEq (gSubstTmEq γ₁ σ) (gSubstTmEq γ₂ σ) := by
      intro M₁ M₂ hM γ₁ γ₂ hγ; subst hM; cases hγ; rfl
    exact haux (gMap_substTy (gWk Δ A) A δ (gSubstTm (gQ Δ A) θ₁)).symm (gResp_q A δ).symm
  exact h1.trans ((gResp_subst_left σ (gWk Δ A ⋙ A) (gQ Δ A) δ).trans (gResp_q A (𝟙 σ ◫ δ)))

end

end Papers.arxiv_2308_09621
