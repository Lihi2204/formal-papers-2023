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

public import Papers.arxiv_2308_09621.TwoDimGroupoidOps

/-!
# Univalence, Substitution, Transport, and Equivalence Laws in `𝒢`

Completes the semantic algebra of the pure groupoid model `𝒢` (`main.tex:1057-1067`) of
`arXiv:2308.09621`:
* computational univalence operations (`gCoeU`, `gCoeUEq`, `gUa`, `gSymm`, `gCoeU_gUa`,
  `gCoeU_symm_gUa`) and non-degeneracy witnesses (`gTrue_ne_gFalse`, `gNoHom_true_false`,
  `gBoolCode_ne_gUnitCode`, `gNoHom_boolCode_unitCode`);
* substitution, transport (`gMap`), and equivalence (`DepHomotopy`) laws verifying all
  definitional equality rules of 2DTT in `𝒢`.

## Main definitions

* `Papers.«arxiv-2308.09621».gCoeU`, `gCoeUEq`, `gUa`, `gSymm`: universe coercion, univalence,
  and equivalence inversion in `𝒢`.

## Main results

* `gCoeU_gUa`, `gCoeU_symm_gUa`: computational univalence in `𝒢`.
* `gTrue_ne_gFalse`, `gNoHom_true_false`, `gBoolCode_ne_gUnitCode`, `gNoHom_boolCode_unitCode`:
  semantic non-degeneracy powering consistency of 2DTT.
* Substitution, transport, horizontal-composition interchange (`gSubEq_hcomp_interchange`), and
  `DepHomotopy` coherence laws for all 2DTT constructors.
-/

public section

namespace Papers.arxiv_2308_09621

open CategoryTheory

/-! ### Computational Univalence, Inverse, and Non-Degeneracy in `𝒢` -/

private lemma depSection_map_heq_eq' {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (b : DepSection Γ A) {x y : Γ} {p q : x ⟶ y} (h : p = q) :
    HEq (b.map p) (b.map q) := by
  subst h; rfl

private lemma eqToHom_left_heq' {C : Type*} [Category C] {a₁ a₂ b : C}
    (h : a₁ = a₂) (f : a₂ ⟶ b) : HEq (eqToHom h ≫ f) f := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_right_heq' {C : Type*} [Category C] {a b₁ b₂ : C}
    (h : b₁ = b₂) (f : a ⟶ b₁) : HEq (f ≫ eqToHom h) f := by
  subst h; simp only [eqToHom_refl, Category.comp_id, heq_eq_eq]

private lemma eqToHom_conj_heq'' {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (h₁ : a₁ = a₂) (h₂ : b₂ = b₁) (f : a₂ ⟶ b₂) :
    HEq (eqToHom h₁ ≫ f ≫ eqToHom h₂) f := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma depSection_obj_heq_of_heq {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N) (x : Γ) :
    HEq (M.obj x) (N.obj x) := by
  subst hAB; cases hMN; rfl

private lemma depSection_map_heq_of_heq {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N)
    {x y : Γ} (p : x ⟶ y) : HEq (M.map p) (N.map p) := by
  subst hAB; cases hMN; rfl

private lemma depHomotopy_app_heq_of_heq {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M₁ M₂ : DepSection Γ A} {N₁ N₂ : DepSection Γ B}
    (h1 : HEq M₁ N₁) (h2 : HEq M₂ N₂) {α : DepHomotopy M₁ M₂} {β : DepHomotopy N₁ N₂}
    (hαβ : HEq α β) (x : Γ) : HEq (α.app x) (β.app x) := by
  subst hAB; cases h1; cases h2; cases hαβ; rfl

private lemma eqToHom_rfl_conj_eq' {C : Type*} [Category C] {a b : C} (m : a ⟶ b) :
    m = eqToHom rfl ≫ m ≫ eqToHom rfl := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma gDiscrete_hom_heq_of_cod {X : Type*} {a₁ a₂ b₁ b₂ : Discrete X}
    (hb : b₁ = b₂) (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂) : HEq f g := by
  have ha1 : a₁ = b₁ := Discrete.ext (Discrete.eq_of_hom f)
  have ha2 : a₂ = b₂ := Discrete.ext (Discrete.eq_of_hom g)
  subst hb; subst ha1; subst ha2
  exact heq_of_eq (gDiscrete_hom_eq f g)

/-- Semantic coercion `coeU α M` along a universe equivalence `α : a ≃_U b` in `𝒢`. -/
@[expose]
def gCoeU {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (α : DepHomotopy a b) (M : DepSection Γ (gEl a)) : DepSection Γ (gEl b) where
  obj x := Discrete.mk (ULift.up ((α.app x).down (M.obj x).as.down))
  map {x y} p := eqToHom (congrArg (fun v ↦ Discrete.mk (ULift.up v)) (by
    have hM : (a.map p).down (M.obj x).as.down = (M.obj y).as.down :=
      congrArg ULift.down (Discrete.eq_of_hom (M.map p))
    have hα : ((α.app x).down.trans (b.map p).down) (M.obj x).as.down =
        ((a.map p).down.trans (α.app y).down) (M.obj x).as.down :=
      congrArg (fun e : ULift.{1, 0} ((a.obj x).carrier ≃ (b.obj y).carrier) ↦
        e.down (M.obj x).as.down) (α.naturality p)
    simpa only [Equiv.trans_apply, hM] using hα))
  map_id _ := gDiscrete_hom_eq _ _
  map_comp _ _ := gDiscrete_hom_eq _ _

/-- Semantic coercion on term equivalences `coeUEq α β` in `𝒢`. -/
@[expose]
def gCoeUEq {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (α : DepHomotopy a b) {M₁ M₂ : DepSection Γ (gEl a)} (β : DepHomotopy M₁ M₂) :
    DepHomotopy (gCoeU α M₁) (gCoeU α M₂) where
  app x := eqToHom (congrArg
    (fun v : ULift.{1, 0} (a.obj x).carrier ↦ Discrete.mk (ULift.up ((α.app x).down v.down)))
    (Discrete.eq_of_hom (β.app x)))
  naturality _ := gDiscrete_hom_eq _ _

/-- Equivalence `ua a b f g fg gf : a ≃_U b` in `𝒢` built from a quasi-inverse pair `(f, g)`. -/
@[expose]
def gUa {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (f : DepSection Γ (gPi (gEl a) (gWk Γ (gEl a) ⋙ gEl b)))
    (g : DepSection Γ (gPi (gEl b) (gWk Γ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Γ) (v : (b.obj x).carrier),
      ((f.obj x).obj ((g.obj x).obj ⟨⟨v⟩⟩)).as.down = v)
    (hgf : ∀ (x : Γ) (u : (a.obj x).carrier),
      ((g.obj x).obj ((f.obj x).obj ⟨⟨u⟩⟩)).as.down = u) :
    DepHomotopy a b where
  app x := ULift.up
    { toFun := fun u ↦ ((f.obj x).obj ⟨⟨u⟩⟩).as.down
      invFun := fun v ↦ ((g.obj x).obj ⟨⟨v⟩⟩).as.down
      left_inv := hgf x
      right_inv := hfg x }
  naturality {x y} p := by
    apply ULift.ext; apply Equiv.ext; intro u
    change (b.map p).down ((f.obj x).obj ⟨⟨u⟩⟩).as.down =
      ((f.obj y).obj ⟨⟨(a.map p).down u⟩⟩).as.down
    have hnat : (b.map p).down
        ((f.obj x).obj ⟨⟨(a.map (Groupoid.inv p)).down ((a.map p).down u)⟩⟩).as.down =
        ((f.obj y).obj ⟨⟨(a.map p).down u⟩⟩).as.down :=
      congrArg ULift.down (Discrete.eq_of_hom ((f.map p).app ⟨⟨(a.map p).down u⟩⟩))
    have hinv : (a.map (Groupoid.inv p)).down ((a.map p).down u) = u := by
      have h1 : a.map p ≫ a.map (Groupoid.inv p) = 𝟙 (a.obj x) := by
        have hc := a.map_comp p (Groupoid.inv p)
        have hi := a.map_id x
        have hcomp : a.map (p ≫ Groupoid.inv p) = a.map (𝟙 x) :=
          eq_of_heq (depSection_map_heq_eq' a (Groupoid.comp_inv p))
        have h1' : a.map (p ≫ Groupoid.inv p) = a.map p ≫ a.map (Groupoid.inv p) := by
          simpa only [eqToHom_refl, Category.id_comp, gConst_map,
            Grpd.id_eq_id, Functor.id_map] using hc
        have h2' : a.map (𝟙 x) = 𝟙 (a.obj x) := hi.trans (eqToHom_refl (a.obj x) rfl)
        exact h1'.symm.trans (hcomp.trans h2')
      exact congrArg (fun e : ULift.{1, 0} ((a.obj x).carrier ≃ (a.obj x).carrier) ↦ e.down u) h1
    rwa [hinv] at hnat

/-- Computational univalence in `𝒢`: `gCoeU (gUa f g ...) M = gApp f M`. -/
theorem gCoeU_gUa {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (f : DepSection Γ (gPi (gEl a) (gWk Γ (gEl a) ⋙ gEl b)))
    (g : DepSection Γ (gPi (gEl b) (gWk Γ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Γ) (v : (b.obj x).carrier),
      ((f.obj x).obj ((g.obj x).obj ⟨⟨v⟩⟩)).as.down = v)
    (hgf : ∀ (x : Γ) (u : (a.obj x).carrier),
      ((g.obj x).obj ((f.obj x).obj ⟨⟨u⟩⟩)).as.down = u)
    (M : DepSection Γ (gEl a)) :
    gCoeU (gUa f g hfg hgf) M = gApp f M :=
  depSection_ext_eqToHom (fun _ ↦ by rfl) (fun _ ↦ gDiscrete_hom_eq _ _)

/-- Inverse of a term equivalence `α : M₁ ⟶ M₂` in `𝒢`. -/
@[expose]
def gSymm {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) : DepHomotopy M₂ M₁ where
  app x := Groupoid.inv (α.app x)
  naturality {x y} p := by
    have hnat := α.naturality p
    have h1 := congrArg
      (fun k ↦ (A.map p).map (Groupoid.inv (α.app x)) ≫ k ≫ Groupoid.inv (α.app y)) hnat
    have hinv : (A.map p).map (Groupoid.inv (α.app x)) ≫ (A.map p).map (α.app x) = 𝟙 _ := by
      rw [← (A.map p).map_comp, Groupoid.inv_comp, (A.map p).map_id]
    have hL : (A.map p).map (Groupoid.inv (α.app x)) ≫ ((A.map p).map (α.app x) ≫ M₂.map p) ≫
        Groupoid.inv (α.app y) = M₂.map p ≫ Groupoid.inv (α.app y) := by
      rw [← Category.assoc, ← Category.assoc, hinv, Category.id_comp]
    have hR : (A.map p).map (Groupoid.inv (α.app x)) ≫ (M₁.map p ≫ α.app y) ≫
        Groupoid.inv (α.app y) = (A.map p).map (Groupoid.inv (α.app x)) ≫ M₁.map p := by
      rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
    exact hR.symm.trans (h1.symm.trans hL)

/-- Inverse computational univalence in `𝒢`: `gCoeU (gSymm (gUa f g ...)) N = gApp g N`. -/
theorem gCoeU_symm_gUa {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (f : DepSection Γ (gPi (gEl a) (gWk Γ (gEl a) ⋙ gEl b)))
    (g : DepSection Γ (gPi (gEl b) (gWk Γ (gEl b) ⋙ gEl a)))
    (hfg : ∀ (x : Γ) (v : (b.obj x).carrier),
      ((f.obj x).obj ((g.obj x).obj ⟨⟨v⟩⟩)).as.down = v)
    (hgf : ∀ (x : Γ) (u : (a.obj x).carrier),
      ((g.obj x).obj ((f.obj x).obj ⟨⟨u⟩⟩)).as.down = u)
    (N : DepSection Γ (gEl b)) :
    gCoeU (gSymm (gUa f g hfg hgf)) N = gApp g N :=
  depSection_ext_eqToHom (fun _ ↦ by rfl) (fun _ ↦ gDiscrete_hom_eq _ _)

/-- In `𝒢`, `true ≠ false` as closed sections of `gBool`. -/
theorem gTrue_ne_gFalse : gTrue gEmpty ≠ gFalse gEmpty := by
  intro h
  have h0 := congrArg (fun s : DepSection gEmpty (gConst gEmpty gBool) ↦
    (s.obj ⟨PUnit.unit⟩).as.down) h
  cases h0

/-- In `𝒢`, there is no term equivalence `true ≃_Bool false`. -/
theorem gNoHom_true_false : IsEmpty (DepHomotopy (gTrue gEmpty) (gFalse gEmpty)) := by
  refine ⟨fun α ↦ ?_⟩
  have h0 := congrArg ULift.down (Discrete.eq_of_hom (α.app ⟨PUnit.unit⟩))
  cases h0

/-- In `𝒢`, there is no term equivalence `boolCode ≃_U unitCode`. -/
theorem gNoHom_boolCode_unitCode :
    IsEmpty (DepHomotopy (gBoolCode gEmpty) (gUnitCode gEmpty)) := by
  refine ⟨fun α ↦ ?_⟩
  let e : Bool ≃ PUnit.{1} := (α.app ⟨PUnit.unit⟩).down
  have h : true = false := e.injective (Subsingleton.elim _ _)
  cases h

/-- In `𝒢`, `boolCode ≠ unitCode` as closed codes in `U`. -/
theorem gBoolCode_ne_gUnitCode : gBoolCode gEmpty ≠ gUnitCode gEmpty := by
  intro h
  exact gNoHom_boolCode_unitCode.false (eqToHom h)

/-! ### Substitution and Substitution-Equivalence Laws in `𝒢` -/

/-- `gExtSub θ M ⋙ gWk Δ A = θ` in `𝒢`. -/
theorem gExtSub_wk {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (M : DepSection Γ (θ ⋙ A)) : gExtSub θ M ⋙ gWk Δ A = θ :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq' _)

/-- `gExtSub (θ ⋙ gWk Δ A) (gSubstTm (gQ Δ A) θ) = θ` in `𝒢`. -/
theorem gExtSub_eta {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} (θ : Γ ⥤ gExt Δ A) :
    gExtSub (θ ⋙ gWk Δ A) (gSubstTm (gQ Δ A) θ) = θ :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq' _)

/-- `σ ⋙ gExtSub θ M = gExtSub (σ ⋙ θ) (gSubstTm M σ)` in `𝒢`. -/
theorem gExtSub_comp {Γ' Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (σ : Γ' ⥤ Γ) (θ : Γ ⥤ Δ) (M : DepSection Γ (θ ⋙ A)) :
    σ ⋙ gExtSub θ M = gExtSub (σ ⋙ θ) (gSubstTm M σ) :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq' _)

/-- `gSubSingle a ⋙ gLiftSub A θ = gExtSub θ a` in `𝒢`. -/
theorem gSubSingle_comp_gLiftSub {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (a : DepSection Γ (θ ⋙ A)) :
    gSubSingle a ⋙ gLiftSub A θ = gExtSub θ a :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq' _)

private lemma gSubSingle_liftSub_comp_eq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (B : gExt Δ A ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) (a : DepSection Δ A) :
    θ ⋙ (gSubSingle a ⋙ B) = gSubSingle (gSubstTm a θ) ⋙ (gLiftSub A θ ⋙ B) :=
  congrArg (· ⋙ B) ((gExtSub_comp θ (𝟭 Δ) a).trans (gSubSingle_comp_gLiftSub θ (gSubstTm a θ)).symm)

/-- `gSubstTm (gQ Δ A) (gExtSub θ M) ≍ M` in `𝒢`. -/
theorem gQ_gExtSub {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (M : DepSection Γ (θ ⋙ A)) :
    HEq (gSubstTm (gQ Δ A) (gExtSub θ M)) M :=
  depSection_heq_of_obj rfl _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- `gSubstTm M (𝟭 Γ) = M` in `𝒢`. -/
theorem gSubstTm_id {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (M : DepSection Γ A) :
    gSubstTm M (𝟭 Γ) = M := rfl

/-- `gSubstTm (gSubstTm M θ₂) θ₁ = gSubstTm M (θ₁ ⋙ θ₂)` in `𝒢`. -/
theorem gSubstTm_comp {Γ Δ Ξ : Grpd.{1, 1}} {A : Ξ ⥤ Grpd.{1, 1}}
    (θ₁ : Γ ⥤ Δ) (θ₂ : Δ ⥤ Ξ) (M : DepSection Ξ A) :
    gSubstTm (gSubstTm M θ₂) θ₁ = gSubstTm M (θ₁ ⋙ θ₂) := rfl

/-- `gSubstTm (gConstTm Δ B b) θ = gConstTm Γ B b` in `𝒢`. -/
theorem gSubstTm_constTm {Γ Δ : Grpd.{1, 1}} (B : Grpd.{1, 1}) (b : B) (θ : Γ ⥤ Δ) :
    gSubstTm (gConstTm Δ B b) θ = gConstTm Γ B b := rfl

/-- `gMap A δ (gMap A (gSubEqSymm δ) M) = M` in `𝒢`. -/
theorem gMap_symm_cancel {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (M : DepSection Γ (θ₂ ⋙ A)) :
    gMap A δ (gMap A (gSubEqSymm δ) M) = M := by
  rw [← gMap_trans A (gSubEqSymm δ) δ M, gSubEqSymm_trans δ, gMap_refl]

/-- `gMap A (gSubEqSymm δ) (gMap A δ M) = M` in `𝒢`. -/
theorem gMap_cancel_symm {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (M : DepSection Γ (θ₁ ⋙ A)) :
    gMap A (gSubEqSymm δ) (gMap A δ M) = M := by
  rw [← gMap_trans A δ (gSubEqSymm δ) M, gSubEq_trans_symm δ, gMap_refl]

/-- Horizontal composition preserves identity natural transformations. -/
theorem gSubEq_hcomp_refl {Γ Δ Ξ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) (σ : Δ ⥤ Ξ) :
    (𝟙 θ ◫ 𝟙 σ : θ ⋙ σ ⟶ θ ⋙ σ) = 𝟙 (θ ⋙ σ) := by
  ext x; rw [NatTrans.hcomp_app]; simp only [NatTrans.id_app, Category.id_comp]
  exact σ.map_id (θ.obj x)

/-- Interchange law for horizontal and vertical composition of substitution equivalences. -/
theorem gSubEq_hcomp_interchange {Γ Δ Ξ : Grpd.{1, 1}} {θ₁ θ₂ θ₃ : Γ ⥤ Δ} {σ₁ σ₂ σ₃ : Δ ⥤ Ξ}
    (δ₁ : θ₁ ⟶ θ₂) (δ₁' : θ₂ ⟶ θ₃) (δ₂ : σ₁ ⟶ σ₂) (δ₂' : σ₂ ⟶ σ₃) :
    (δ₁ ≫ δ₁') ◫ (δ₂ ≫ δ₂') = (δ₁ ◫ δ₂) ≫ (δ₁' ◫ δ₂') :=
  NatTrans.exchange δ₁ δ₁' δ₂ δ₂'

/-- Left unit law for horizontal composition of substitution equivalences. -/
theorem gSubEq_hcomp_id_left {Γ Δ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    (𝟙 (𝟭 Γ) ◫ δ : 𝟭 Γ ⋙ θ₁ ⟶ 𝟭 Γ ⋙ θ₂) = δ := by
  ext x; rw [NatTrans.hcomp_app]
  change δ.app x ≫ θ₂.map (𝟙 x) = δ.app x
  rw [θ₂.map_id, Category.comp_id]

/-- Right unit law for horizontal composition of substitution equivalences. -/
theorem gSubEq_hcomp_id_right {Γ Δ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    (δ ◫ 𝟙 (𝟭 Δ) : θ₁ ⋙ 𝟭 Δ ⟶ θ₂ ⋙ 𝟭 Δ) = δ := by
  ext x; rw [NatTrans.hcomp_app]; exact Category.id_comp _

/-- Associativity of horizontal composition of substitution equivalences. -/
theorem gSubEq_hcomp_assoc {Γ Δ Ξ Θ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} {σ₁ σ₂ : Δ ⥤ Ξ}
    {τ₁ τ₂ : Ξ ⥤ Θ} (δ₁ : θ₁ ⟶ θ₂) (δ₂ : σ₁ ⟶ σ₂) (δ₃ : τ₁ ⟶ τ₂) :
    ((δ₁ ◫ δ₂) ◫ δ₃ : (θ₁ ⋙ σ₁) ⋙ τ₁ ⟶ (θ₂ ⋙ σ₂) ⋙ τ₂) = δ₁ ◫ (δ₂ ◫ δ₃) := by
  ext x
  simp only [NatTrans.hcomp_app, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Category.assoc]

/-- First projection of `gExtSubEq δ α` recovers `δ`. -/
theorem gExtSubEq_wk {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) {M₁ : DepSection Γ (θ₁ ⋙ A)} {M₂ : DepSection Γ (θ₂ ⋙ A)}
    (α : DepHomotopy (gMap A δ M₁) M₂) :
    (gExtSubEq δ α ◫ 𝟙 (gWk Δ A) : gExtSub θ₁ M₁ ⋙ gWk Δ A ⟶ gExtSub θ₂ M₂ ⋙ gWk Δ A) = δ := by
  ext x; rw [NatTrans.hcomp_app]; exact Category.id_comp _

/-- `η`-law for `gExtSubEq`: `gExtSubEq (δ ◫ 𝟙 gWk) (gQEq δ) = δ`. -/
theorem gExtSubEq_eta {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ gExt Δ A}
    (δ : θ₁ ⟶ θ₂) :
    gExtSubEq (δ ◫ 𝟙 (gWk Δ A)) (gQEq δ) = δ := by
  ext x
  have hbase : (δ ◫ 𝟙 (gWk Δ A)).app x = (δ.app x).base := by
    rw [NatTrans.hcomp_app]; exact Category.id_comp _
  refine GrothendieckHom.ext hbase ?_
  change HEq (eqToHom _ ≫ (δ.app x).fiber) (δ.app x).fiber
  exact eqToHom_left_heq' _ (δ.app x).fiber

/-- Reflexivity law for `gExtSubEq`. -/
theorem gExtSubEq_refl {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} (θ : Γ ⥤ Δ)
    (M : DepSection Γ (θ ⋙ A)) (α : DepHomotopy (gMap A (𝟙 θ) M) M)
    (hα : HEq α (gRefl M)) :
    gExtSubEq (𝟙 θ) α = 𝟙 (gExtSub θ M) := by
  ext x
  refine GrothendieckHom.ext rfl ?_
  have happ : HEq (α.app x) (𝟙 (M.obj x)) :=
    depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_refl A θ M)) HEq.rfl hα x
  have haux : ∀ {u v : A.obj (θ.obj x)} (hu : u = v), HEq (𝟙 v) (eqToHom hu) := fun hu ↦ by
    subst hu; rfl
  exact happ.trans (haux (grpd_map_id_obj A (θ.obj x) (M.obj x)))

/-- Transitivity law for `gExtSubEq`. -/
theorem gExtSubEq_trans {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ θ₃ : Γ ⥤ Δ}
    (δ₁ : θ₁ ⟶ θ₂) (δ₂ : θ₂ ⟶ θ₃)
    {M₁ : DepSection Γ (θ₁ ⋙ A)} {M₂ : DepSection Γ (θ₂ ⋙ A)} {M₃ : DepSection Γ (θ₃ ⋙ A)}
    (α₁ : DepHomotopy (gMap A δ₁ M₁) M₂) (α₂ : DepHomotopy (gMap A δ₂ M₂) M₃)
    (γ : DepHomotopy (gMap A (δ₁ ≫ δ₂) M₁) M₃)
    (hγ : HEq γ (gTrans (gMapEq A δ₂ α₁) α₂)) :
    gExtSubEq δ₁ α₁ ≫ gExtSubEq δ₂ α₂ = gExtSubEq (δ₁ ≫ δ₂) γ := by
  ext x
  refine GrothendieckHom.ext rfl ?_
  have happ : HEq (γ.app x) ((A.map (δ₂.app x)).map (α₁.app x) ≫ α₂.app x) :=
    depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_trans A δ₁ δ₂ M₁)) HEq.rfl hγ x
  exact (eqToHom_left_heq' _ _).trans happ.symm

/-- Left whiskering of `gExtSubEq` by a substitution `σ`. -/
theorem gExtSubEq_comp_left {Γ' Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    (σ : Γ' ⥤ Γ) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {M₁ : DepSection Γ (θ₁ ⋙ A)} {M₂ : DepSection Γ (θ₂ ⋙ A)}
    (α : DepHomotopy (gMap A δ M₁) M₂)
    (β : DepHomotopy (gMap A (𝟙 σ ◫ δ) (gSubstTm M₁ σ)) (gSubstTm M₂ σ))
    (hβ : HEq β (gSubstTmEq α σ)) :
    (𝟙 σ ◫ gExtSubEq δ α : σ ⋙ gExtSub θ₁ M₁ ⟶ σ ⋙ gExtSub θ₂ M₂) =
      gExtSubEq (𝟙 σ ◫ δ) β := by
  ext x
  have hbase : (𝟙 σ ◫ gExtSubEq δ α).app x = (gExtSubEq δ α).app (σ.obj x) := by
    rw [NatTrans.hcomp_app]
    change (gExtSubEq δ α).app (σ.obj x) ≫ (gExtSub θ₂ M₂).map (𝟙 (σ.obj x)) = _
    rw [(gExtSub θ₂ M₂).map_id, Category.comp_id]
  have hbase2 : (𝟙 σ ◫ δ).app x = δ.app (σ.obj x) := by
    rw [NatTrans.hcomp_app]
    change δ.app (σ.obj x) ≫ θ₂.map (𝟙 (σ.obj x)) = _
    rw [θ₂.map_id, Category.comp_id]
  refine GrothendieckHom.ext ((congrArg GrothendieckHom.base hbase).trans hbase2.symm) ?_
  have happ : HEq (β.app x) (α.app (σ.obj x)) :=
    depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_subst σ A δ M₁).symm) HEq.rfl hβ x
  exact (GrothendieckHom.ext_iff.mp hbase).2.trans happ.symm

/-- Right whiskering of a substitution equivalence `δ` by `gExtSub θ M`. -/
theorem gExtSub_compEq_right {Γ' Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}}
    {σ₁ σ₂ : Γ' ⥤ Γ} (δ : σ₁ ⟶ σ₂) (θ : Γ ⥤ Δ) (M : DepSection Γ (θ ⋙ A))
    (β : DepHomotopy (gMap A (δ ◫ 𝟙 θ) (gSubstTm M σ₁)) (gSubstTm M σ₂))
    (hβ : HEq β (gResp (θ ⋙ A) M δ)) :
    (δ ◫ 𝟙 (gExtSub θ M) : σ₁ ⋙ gExtSub θ M ⟶ σ₂ ⋙ gExtSub θ M) =
      gExtSubEq (δ ◫ 𝟙 θ) β := by
  ext x
  have hL : (δ ◫ 𝟙 (gExtSub θ M)).app x = (gExtSub θ M).map (δ.app x) := by
    rw [NatTrans.hcomp_app]; exact Category.id_comp _
  have hbase2 : (δ ◫ 𝟙 θ).app x = θ.map (δ.app x) := by
    rw [NatTrans.hcomp_app]; exact Category.id_comp _
  refine GrothendieckHom.ext ((congrArg GrothendieckHom.base hL).trans hbase2.symm) ?_
  have happ : HEq (β.app x) (M.map (δ.app x)) :=
    depHomotopy_app_heq_of_heq rfl
      (heq_of_eq (gMap_substTy θ A δ (gSubstTm M σ₁)).symm) HEq.rfl hβ x
  exact (GrothendieckHom.ext_iff.mp hL).2.trans happ.symm

/-! ### Term Constructor Substitution Laws in `𝒢` -/

/-- Substitution law for `gBoolInd` in `𝒢`. -/
theorem gBoolInd_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ)
    (C : gExt Δ (gConst Δ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Δ (gSubSingle (gTrue Δ) ⋙ C))
    (f : DepSection Δ (gSubSingle (gFalse Δ) ⋙ C))
    (b : DepSection Δ (gConst Δ gBool))
    (t' : DepSection Γ (gSubSingle (gTrue Γ) ⋙ (gLiftSub (gConst Δ gBool) θ ⋙ C)))
    (ht' : HEq t' (gSubstTm t θ))
    (f' : DepSection Γ (gSubSingle (gFalse Γ) ⋙ (gLiftSub (gConst Δ gBool) θ ⋙ C)))
    (hf' : HEq f' (gSubstTm f θ)) :
    HEq (gSubstTm (gBoolInd C t f b) θ)
      (gBoolInd (gLiftSub (gConst Δ gBool) θ ⋙ C) t' f' (gSubstTm b θ)) := by
  have hty := gSubSingle_liftSub_comp_eq C θ b
  have ht_ty := (gSubSingle_liftSub_comp_eq C θ (gTrue Δ)).symm
  have hf_ty := (gSubSingle_liftSub_comp_eq C θ (gFalse Δ)).symm
  refine depSection_heq_of_obj hty _ _ (fun x ↦ ?_) (fun {x y} p ↦ ?_)
  · rcases hbx : b.obj (θ.obj x) with ⟨⟨bx⟩⟩
    cases bx
    · exact (gBoolInd_obj_false_heq C t f b (θ.obj x) hbx).trans
        ((depSection_obj_heq_of_heq hf_ty hf' x).symm.trans
          (gBoolInd_obj_false_heq (gLiftSub (gConst Δ gBool) θ ⋙ C) t' f' (gSubstTm b θ)
            x hbx).symm)
    · exact (gBoolInd_obj_true_heq C t f b (θ.obj x) hbx).trans
        ((depSection_obj_heq_of_heq ht_ty ht' x).symm.trans
          (gBoolInd_obj_true_heq (gLiftSub (gConst Δ gBool) θ ⋙ C) t' f' (gSubstTm b θ)
            x hbx).symm)
  · rcases hbx : b.obj (θ.obj x) with ⟨⟨bx⟩⟩
    cases bx
    · exact (gBoolInd_map_false_heq C t f b (θ.map p) hbx).trans
        ((depSection_map_heq_of_heq hf_ty hf' p).symm.trans
          (gBoolInd_map_false_heq (gLiftSub (gConst Δ gBool) θ ⋙ C) t' f' (gSubstTm b θ)
            p hbx).symm)
    · exact (gBoolInd_map_true_heq C t f b (θ.map p) hbx).trans
        ((depSection_map_heq_of_heq ht_ty ht' p).symm.trans
          (gBoolInd_map_true_heq (gLiftSub (gConst Δ gBool) θ ⋙ C) t' f' (gSubstTm b θ)
            p hbx).symm)

/-- Substitution law for `gLam` in `𝒢`. -/
theorem gLam_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (b : DepSection (gExt Δ A) B) :
    HEq (gSubstTm (gLam b) θ) (gLam (gSubstTm b (gLiftSub A θ))) := by
  refine depSection_heq_of_obj (gPi_subst θ A B).symm _ _ (fun x ↦ ?_) (fun {x y} p ↦ ?_)
  · refine depSection_heq_of_obj (gFiber_liftSub A B θ x).symm _ _ (fun _ ↦ HEq.rfl)
      (fun {a₁ a₂} β ↦ ?_)
    have hv : (gLiftSub A θ).map (gVert (A := θ ⋙ A) β) = gVert (A := A) β := by
      refine GrothendieckHom.ext (θ.map_id x) ?_
      change HEq (eqToHom (grpd_map_id_obj (θ ⋙ A) x a₁) ≫ β)
        (eqToHom (grpd_map_id_obj A (θ.obj x) a₁) ≫ β)
      exact (eqToHom_left_heq' _ β).trans (eqToHom_left_heq' _ β).symm
    exact (depSection_map_heq_eq' b hv).symm
  · refine depHomotopy_heq_of_app (gFiber_liftSub A B θ y).symm ?_ ?_ _ _ (fun a ↦ ?_)
    · refine depSection_heq_of_obj (gFiber_liftSub A B θ y).symm _ _
        (fun u ↦ ?_) (fun {a₁ a₂} β ↦ ?_)
      · change HEq ((B.map (gLiftBase (θ.map p) u)).obj _)
          ((B.map ((gLiftSub A θ).map (gLiftBase p u))).obj _)
        rw [gLiftSub_map_gLiftBase A θ p u]
        have hobj : ∀ {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂) (g : z₂ ⟶ ⟨θ.obj y, u⟩)
            {v₁ : B.obj z₁} {v₂ : B.obj z₂} (hv : HEq v₁ v₂),
            (B.map (eqToHom hz ≫ g)).obj v₁ = (B.map g).obj v₂ := by
          intro z₁ z₂ hz g v₁ v₂ hv; subst hz; cases hv
          exact congrArg (fun k ↦ (B.map k).obj v₁)
            ((congrArg (· ≫ g) (eqToHom_refl _ rfl)).trans (Category.id_comp g))
        exact heq_of_eq (hobj (congrArg (GrothendieckObj.mk (θ.obj x))
          (congrArg (fun r ↦ (A.map r).obj u) (grpd_functor_map_inv θ p))) _
          (by
            have h1 : (A.map (θ.map (Groupoid.inv p))).obj u =
                (A.map (Groupoid.inv (θ.map p))).obj u :=
              congrArg (fun r ↦ (A.map r).obj u) (grpd_functor_map_inv θ p)
            have h2 : ∀ {w₁ w₂ : A.obj (θ.obj x)} (hw : w₁ = w₂),
                HEq (b.obj ⟨θ.obj x, w₁⟩) (b.obj ⟨θ.obj x, w₂⟩) := fun hw ↦ by subst hw; rfl
            exact h2 h1)).symm
      · refine (eqToHom_left_heq' _ _).trans ?_
        refine HEq.trans ?_ (eqToHom_left_heq' _ _).symm
        have hlift := gLiftSub_map_gLiftBase A θ p a₂
        have hv : (gLiftSub A θ).map (gVert (A := θ ⋙ A) ((A.map (θ.map (Groupoid.inv p))).map β)) =
            gVert (A := A) ((A.map (θ.map (Groupoid.inv p))).map β) := by
          refine GrothendieckHom.ext (θ.map_id x) ?_
          exact (eqToHom_left_heq' _ _).trans (eqToHom_left_heq' _ _).symm
        have hinv := grpd_functor_map_inv θ p
        have hstep : ∀ {r : θ.obj y ⟶ θ.obj x} (hr : r = Groupoid.inv (θ.map p))
            (g : (⟨θ.obj x, (A.map r).obj a₂⟩ : gExt Δ A) ⟶ ⟨θ.obj y, a₂⟩)
            (hg : HEq g (gLiftBase (θ.map p) a₂)),
            HEq ((B.map (gLiftBase (θ.map p) a₂)).map
                (b.map (gVert (A := A) ((A.map (Groupoid.inv (θ.map p))).map β))))
              ((B.map g).map (b.map (gVert (A := A) ((A.map r).map β)))) := by
          intro r hr g hg; subst hr; cases hg; rfl
        have hhv : HEq ((B.map ((gLiftSub A θ).map (gLiftBase p a₂))).map
              (b.map (gVert (A := A) ((A.map (θ.map (Groupoid.inv p))).map β))))
            ((B.map ((gLiftSub A θ).map (gLiftBase p a₂))).map
              (b.map ((gLiftSub A θ).map
                (gVert (A := θ ⋙ A) ((A.map (θ.map (Groupoid.inv p))).map β))))) := by
          have haux : ∀ {f₁ f₂ : (⟨θ.obj x, (A.map (θ.map (Groupoid.inv p))).obj a₁⟩ : gExt Δ A) ⟶
                ⟨θ.obj x, (A.map (θ.map (Groupoid.inv p))).obj a₂⟩} (hf : f₁ = f₂),
              HEq ((B.map ((gLiftSub A θ).map (gLiftBase p a₂))).map (b.map f₁))
                ((B.map ((gLiftSub A θ).map (gLiftBase p a₂))).map (b.map f₂)) := by
            intro f₁ f₂ hf; subst hf; rfl
          exact haux hv.symm
        exact (hstep hinv _ ((heq_of_eq hlift).trans (eqToHom_left_heq' _ _))).trans hhv
    · refine depSection_heq_of_obj (gFiber_liftSub A B θ y).symm _ _ (fun _ ↦ HEq.rfl)
        (fun {a₁ a₂} β ↦ ?_)
      have hv : (gLiftSub A θ).map (gVert (A := θ ⋙ A) β) = gVert (A := A) β := by
        refine GrothendieckHom.ext (θ.map_id y) ?_
        exact (eqToHom_left_heq' _ β).trans (eqToHom_left_heq' _ β).symm
      exact (depSection_map_heq_eq' b hv).symm
    · have hlift := gLiftSub_map_gLiftBase A θ p a
      have haux : ∀ {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂) (g : z₂ ⟶ ⟨θ.obj y, a⟩)
          (f : z₁ ⟶ ⟨θ.obj y, a⟩) (hf : f = eqToHom hz ≫ g),
          HEq (b.map g) (b.map f) := by
        intro z₁ z₂ hz g f hf; subst hf; subst hz
        exact depSection_map_heq_eq' b
          ((congrArg (· ≫ g) (eqToHom_refl _ rfl)).trans (Category.id_comp g)).symm
      exact haux _ (gLiftBase (θ.map p) a) ((gLiftSub A θ).map (gLiftBase p a)) hlift

/-- Substitution law for `gWkApp` in `𝒢`: uncurrying commutes with substitution. -/
theorem gWkApp_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (f : DepSection Δ (gPi A B))
    (f' : DepSection Γ (gPi (θ ⋙ A) (gLiftSub A θ ⋙ B))) (hf' : HEq f' (gSubstTm f θ)) :
    gWkApp f' = gSubstTm (gWkApp f) (gLiftSub A θ) := by
  have h1 : gLam (gSubstTm (gWkApp f) (gLiftSub A θ)) = f' := by
    have hlam : HEq (gSubstTm (gLam (gWkApp f)) θ) (gLam (gSubstTm (gWkApp f) (gLiftSub A θ))) :=
      gLam_subst θ (gWkApp f)
    rw [gLam_gWkApp f] at hlam
    exact eq_of_heq (hlam.symm.trans hf'.symm)
  exact (congrArg gWkApp h1.symm).trans (gWkApp_gLam _)

/-- Substitution law for `gApp` in `𝒢`. -/
theorem gApp_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (f : DepSection Δ (gPi A B)) (a : DepSection Δ A)
    (f' : DepSection Γ (gPi (θ ⋙ A) (gLiftSub A θ ⋙ B))) (hf' : HEq f' (gSubstTm f θ)) :
    HEq (gSubstTm (gApp f a) θ) (gApp f' (gSubstTm a θ)) := by
  have hw : gWkApp f' = gSubstTm (gWkApp f) (gLiftSub A θ) := gWkApp_subst θ f f' hf'
  have h1 : gApp f' (gSubstTm a θ) =
      gSubstTm (gSubstTm (gWkApp f) (gLiftSub A θ)) (gSubSingle (gSubstTm a θ)) :=
    congrArg (fun s ↦ gSubstTm s (gSubSingle (gSubstTm a θ))) hw
  refine (depSection_heq_of_obj (gSubSingle_liftSub_comp_eq B θ a) _ _ (fun _ ↦ HEq.rfl)
    (fun {x y} p ↦ ?_)).trans (heq_of_eq h1.symm)
  have hm : (gSubSingle a).map (θ.map p) = (gLiftSub A θ).map ((gSubSingle (gSubstTm a θ)).map p) :=
    GrothendieckHom.ext rfl HEq.rfl
  exact depSection_map_heq_eq' (gWkApp f) hm

/-- The syntactic weakened application `app (f[wk]) q` equals `gWkApp f` in `𝒢`. -/
theorem gWkApp_eq_synWkApp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B))
    (f' : DepSection (gExt Γ A) (gPi (gWk Γ A ⋙ A) (gLiftSub A (gWk Γ A) ⋙ B)))
    (hf' : HEq f' (gSubstTm f (gWk Γ A))) :
    HEq (gApp f' (gQ Γ A)) (gWkApp f) := by
  have hsub : gSubSingle (gQ Γ A) ⋙ gLiftSub A (gWk Γ A) = 𝟭 (gExt Γ A) :=
    (gSubSingle_comp_gLiftSub (gWk Γ A) (gQ Γ A)).trans (gExtSub_eta (𝟭 (gExt Γ A)))
  have hty : gSubSingle (gQ Γ A) ⋙ (gLiftSub A (gWk Γ A) ⋙ B) = B :=
    congrArg (· ⋙ B) hsub
  have hw : gWkApp f' = gSubstTm (gWkApp f) (gLiftSub A (gWk Γ A)) :=
    gWkApp_subst (gWk Γ A) f f' hf'
  have h1 : gApp f' (gQ Γ A) =
      gSubstTm (gSubstTm (gWkApp f) (gLiftSub A (gWk Γ A))) (gSubSingle (gQ Γ A)) :=
    congrArg (fun s ↦ gSubstTm s (gSubSingle (gQ Γ A))) hw
  refine (heq_of_eq h1).trans
    (depSection_heq_of_obj hty _ _ (fun _ ↦ HEq.rfl) (fun {z₁ z₂} h ↦ ?_))
  have hm : (gLiftSub A (gWk Γ A)).map ((gSubSingle (gQ Γ A)).map h) = h :=
    GrothendieckHom.ext rfl HEq.rfl
  exact depSection_map_heq_eq' (gWkApp f) hm

/-- Substitution law for `gPair` in `𝒢`. -/
theorem gPair_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (a : DepSection Δ A) (b : DepSection Δ (gSubSingle a ⋙ B))
    (b' : DepSection Γ (gSubSingle (gSubstTm a θ) ⋙ (gLiftSub A θ ⋙ B)))
    (hb' : HEq b' (gSubstTm b θ)) :
    HEq (gSubstTm (gPair a b) θ) (gPair (gSubstTm a θ) b') := by
  have hty := (gSubSingle_liftSub_comp_eq B θ a).symm
  refine depSection_heq_of_obj (gSigma_subst θ A B).symm _ _
    (fun x ↦ by
      have hbo : HEq (b.obj (θ.obj x)) (b'.obj x) := (depSection_obj_heq_of_heq hty hb' x).symm
      change HEq (⟨a.obj (θ.obj x), b.obj (θ.obj x)⟩ : GrothendieckObj (A.obj (θ.obj x))
          (gFiber B (θ.obj x)))
        (⟨a.obj (θ.obj x), b'.obj x⟩ : GrothendieckObj (A.obj (θ.obj x))
          (gFiber (gLiftSub A θ ⋙ B) x))
      have hmk : ∀ {P₁ P₂ : A.obj (θ.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {u₁ : P₁.obj (a.obj (θ.obj x))} {u₂ : P₂.obj (a.obj (θ.obj x))} (hu : HEq u₁ u₂),
          HEq (GrothendieckObj.mk (a.obj (θ.obj x)) u₁)
            (GrothendieckObj.mk (a.obj (θ.obj x)) u₂) := by
        intro P₁ P₂ hP u₁ u₂ hu; subst hP; cases hu; rfl
      exact hmk (gFiber_liftSub A B θ x).symm hbo)
    (fun {x y} p ↦ by
      have hbm : HEq (b.map (θ.map p)) (b'.map p) := (depSection_map_heq_of_heq hty hb' p).symm
      have hmk : ∀ {P₁ P₂ : A.obj (θ.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ w₁ : GrothendieckObj (A.obj (θ.obj y)) P₁}
          {z₂ w₂ : GrothendieckObj (A.obj (θ.obj y)) P₂}
          (hz : HEq z₁ z₂) (hw : HEq w₁ w₂)
          (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂)
          (hbase : HEq m₁.base m₂.base) (hfib : HEq m₁.fiber m₂.fiber),
          HEq m₁ m₂ := by
        intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hbase hfib
        subst hP; cases hz; cases hw
        exact heq_of_eq (GrothendieckHom.ext (eq_of_heq hbase) hfib)
      have hmk0 : ∀ {P₁ P₂ : A.obj (θ.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          (v : A.obj (θ.obj y)) {u₁ : P₁.obj v} {u₂ : P₂.obj v} (hu : HEq u₁ u₂),
          HEq (GrothendieckObj.mk v u₁) (GrothendieckObj.mk v u₂) := by
        intro P₁ P₂ hP v u₁ u₂ hu; subst hP; cases hu; rfl
      refine hmk (gFiber_liftSub A B θ y).symm ?_ ?_ _ _ HEq.rfl ?_
      · have hbo : HEq (b.obj (θ.obj x)) (b'.obj x) := (depSection_obj_heq_of_heq hty hb' x).symm
        have hho : (gLiftSub A θ).map (gHoriz (A := θ ⋙ A) p (a.obj (θ.obj x))) =
            gHoriz (A := A) (θ.map p) (a.obj (θ.obj x)) :=
          GrothendieckHom.ext rfl HEq.rfl
        let b'x : B.obj ⟨θ.obj x, a.obj (θ.obj x)⟩ := b'.obj x
        have hobj : HEq
            ((B.map (gHoriz (A := A) (θ.map p) (a.obj (θ.obj x)))).obj (b.obj (θ.obj x)))
            ((B.map ((gLiftSub A θ).map (gHoriz (A := θ ⋙ A) p (a.obj (θ.obj x))))).obj b'x) := by
          have hstep : ∀ {g₁ g₂ : (⟨θ.obj x, a.obj (θ.obj x)⟩ : gExt Δ A) ⟶
                ⟨θ.obj y, (A.map (θ.map p)).obj (a.obj (θ.obj x))⟩} (hg : g₁ = g₂)
              {u₁ u₂ : B.obj ⟨θ.obj x, a.obj (θ.obj x)⟩} (hu : u₁ = u₂),
              (B.map g₁).obj u₁ = (B.map g₂).obj u₂ := by
            intro g₁ g₂ hg u₁ u₂ hu; subst hg; subst hu; rfl
          exact heq_of_eq (hstep hho.symm (eq_of_heq hbo))
        exact hmk0 (gFiber_liftSub A B θ y).symm ((A.map (θ.map p)).obj (a.obj (θ.obj x))) hobj
      · have hbo : HEq (b.obj (θ.obj y)) (b'.obj y) := (depSection_obj_heq_of_heq hty hb' y).symm
        exact hmk0 (gFiber_liftSub A B θ y).symm (a.obj (θ.obj y)) hbo
      · exact (eqToHom_left_heq' _ _).trans (hbm.trans (eqToHom_left_heq' _ _).symm))

/-- Substitution law for `gFst` in `𝒢`. -/
theorem gFst_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (p : DepSection Δ (gSigma A B))
    (p' : DepSection Γ (gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B)))
    (hp' : HEq p' (gSubstTm p θ)) :
    gSubstTm (gFst p) θ = gFst p' := by
  have hty := (gSubSingle_liftSub_comp_eq B θ (gFst p)).symm
  let s' : DepSection Γ (gSubSingle (gSubstTm (gFst p) θ) ⋙ (gLiftSub A θ ⋙ B)) :=
    hty ▸ gSubstTm (gSnd p) θ
  have hs' : HEq s' (gSubstTm (gSnd p) θ) := by dsimp only [s']; cases hty; rfl
  have hpair := gPair_subst θ (gFst p) (gSnd p) s' hs'
  rw [gPair_gFst_gSnd p] at hpair
  have hp_eq : p' = gPair (gSubstTm (gFst p) θ) s' := eq_of_heq (hp'.trans hpair)
  rw [hp_eq, gFst_gPair]

/-- Substitution law for `gSnd` in `𝒢`. -/
theorem gSnd_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    (θ : Γ ⥤ Δ) (p : DepSection Δ (gSigma A B))
    (p' : DepSection Γ (gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B)))
    (hp' : HEq p' (gSubstTm p θ)) :
    HEq (gSubstTm (gSnd p) θ) (gSnd p') := by
  have hty := (gSubSingle_liftSub_comp_eq B θ (gFst p)).symm
  let s' : DepSection Γ (gSubSingle (gSubstTm (gFst p) θ) ⋙ (gLiftSub A θ ⋙ B)) :=
    hty ▸ gSubstTm (gSnd p) θ
  have hs' : HEq s' (gSubstTm (gSnd p) θ) := by
    dsimp only [s']; cases hty; rfl
  have hpair := gPair_subst θ (gFst p) (gSnd p) s' hs'
  rw [gPair_gFst_gSnd p] at hpair
  have hp_eq : p' = gPair (gSubstTm (gFst p) θ) s' := eq_of_heq (hp'.trans hpair)
  subst hp_eq
  rw [gSnd_gPair]
  exact hs'.symm

/-- Substitution law for `gHomIntro` in `𝒢`. -/
theorem gHomIntro_subst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {M N : DepSection Δ A}
    (θ : Γ ⥤ Δ) (α : DepHomotopy M N) :
    HEq (gSubstTm (gHomIntro α) θ) (gHomIntro (gSubstTmEq α θ)) :=
  depSection_heq_of_obj (gIdTy_subst θ A M N).symm _ _ (fun _ ↦ HEq.rfl)
    (fun _ ↦ gDiscrete_hom_heq rfl rfl _ _)

/-! ### `gMap` Action on Compound Type Constructors (`Π`, `Σ`, `Id`, `El`) -/

/-- `gMap` on `Π`-types satisfies the contravariant/covariant application equation in `𝒢`. -/
theorem gMap_pi_app {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (f : DepSection Γ (θ₁ ⋙ gPi A B))
    (a : DepSection Γ (θ₂ ⋙ A))
    (f₁ : DepSection Γ (gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))) (hf₁ : HEq f₁ f)
    (f₂ : DepSection Γ (gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B))) (hf₂ : HEq f₂ (gMap (gPi A B) δ f))
    (r : DepHomotopy (gMap A δ (gMap A (gSubEqSymm δ) a)) a) (hr : HEq r (gRefl a)) :
    HEq (gApp f₂ a)
      (gMap B (gExtSubEq δ r)
        (gSubstTm (gApp f₁ (gMap A (gSubEqSymm δ) a)) (𝟭 Γ) |> fun s ↦
          (by
            change gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B =
              (gSubSingle (gMap A (gSubEqSymm δ) a) ⋙ gLiftSub A θ₁) ⋙ B
            rw [gSubSingle_comp_gLiftSub] :
              gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B =
                gSubSingle (gMap A (gSubEqSymm δ) a) ⋙ (gLiftSub A θ₁ ⋙ B)) ▸ s)) := by
  have hty1 : gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B =
      gSubSingle (gMap A (gSubEqSymm δ) a) ⋙ (gLiftSub A θ₁ ⋙ B) := by
    change gExtSub θ₁ (gMap A (gSubEqSymm δ) a) ⋙ B =
      (gSubSingle (gMap A (gSubEqSymm δ) a) ⋙ gLiftSub A θ₁) ⋙ B
    rw [gSubSingle_comp_gLiftSub]
  have hty2 : gSubSingle a ⋙ (gLiftSub A θ₂ ⋙ B) = gExtSub θ₂ a ⋙ B := by
    change (gSubSingle a ⋙ gLiftSub A θ₂) ⋙ B = gExtSub θ₂ a ⋙ B
    rw [gSubSingle_comp_gLiftSub]
  have hf1_obj : ∀ x, HEq (f₁.obj x) (f.obj x) :=
    depSection_obj_heq_of_heq (gPi_subst θ₁ A B) hf₁
  have hf2_obj : ∀ x, HEq (f₂.obj x) (((gPi A B).map (δ.app x)).obj (f.obj x)) :=
    depSection_obj_heq_of_heq (gPi_subst θ₂ A B) hf₂
  have hrep : ∀ x, (gExtSubEq δ r).app x = gLiftBase (δ.app x) (a.obj x) := fun x ↦ by
    refine GrothendieckHom.ext rfl ?_
    have happ : HEq (r.app x) (𝟙 (a.obj x)) :=
      depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_symm_cancel A δ a)) HEq.rfl hr x
    have haux : ∀ {u v : A.obj (θ₂.obj x)} (hu : u = v), HEq (𝟙 v) (eqToHom hu) := fun hu ↦ by
      subst hu; rfl
    exact happ.trans (haux (grpd_map_inv_comp_obj' A (δ.app x) (a.obj x)))
  refine depSection_heq_of_obj hty2 _ _ (fun x ↦ ?_) (fun {x y} p ↦ ?_)
  · have hf1x : ∀ u, HEq ((f₁.obj x).obj u) ((f.obj x).obj u) := fun u ↦ by
      have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {s₁ : DepSection (A.obj (θ₁.obj x)) P₁} {s₂ : DepSection (A.obj (θ₁.obj x)) P₂}
          (hs : HEq s₁ s₂), HEq (s₁.obj u) (s₂.obj u) := fun hP _ _ hs ↦ by
        subst hP; cases hs; rfl
      exact haux (gFiber_liftSub A B θ₁ x) (hf1_obj x)
    have hf2x : HEq ((f₂.obj x).obj (a.obj x))
        ((B.map (gLiftBase (δ.app x) (a.obj x))).obj
          ((f.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj (a.obj x)))) := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {s₁ : DepSection (A.obj (θ₂.obj x)) P₁} {s₂ : DepSection (A.obj (θ₂.obj x)) P₂}
          (hs : HEq s₁ s₂), HEq (s₁.obj (a.obj x)) (s₂.obj (a.obj x)) := fun hP _ _ hs ↦ by
        subst hP; cases hs; rfl
      exact haux (gFiber_liftSub A B θ₂ x) (hf2_obj x)
    have hcast : HEq ((hty1 ▸ gSubstTm (gApp f₁ (gMap A (gSubEqSymm δ) a)) (𝟭 Γ)).obj x)
        ((gApp f₁ (gMap A (gSubEqSymm δ) a)).obj x) := by
      cases hty1; rfl
    refine hf2x.trans ?_
    change HEq ((B.map (gLiftBase (δ.app x) (a.obj x))).obj _)
      ((B.map ((gExtSubEq δ r).app x)).obj _)
    rw [hrep x]
    have harg := (hf1x ((A.map (Groupoid.inv (δ.app x))).obj (a.obj x))).symm.trans hcast.symm
    exact heq_of_eq (congrArg (B.map (gLiftBase (δ.app x) (a.obj x))).obj (eq_of_heq harg))
  · have hcast_map : ∀ {s : DepSection Γ (gSubSingle (gMap A (gSubEqSymm δ) a) ⋙
          (gLiftSub A θ₁ ⋙ B))},
        HEq ((hty1 ▸ s).map p) (s.map p) := fun {s} ↦ by
      cases hty1; rfl
    have hf1_map := depSection_map_heq_of_heq (gPi_subst θ₁ A B) hf₁ p
    have hf2_map := depSection_map_heq_of_heq (gPi_subst θ₂ A B) hf₂ p
    let h := (gSubSingle a).map p
    let a' := gMap A (gSubEqSymm δ) a
    let h' := (gSubSingle a').map p
    let k₂ := gHomFibMor (A := A) ((gExtSub θ₂ a).map p)
    let k₁ := gHomFibMor (A := A) ((gExtSub θ₁ a').map p)
    have hnat_inv : (δ.app x) ≫ θ₂.map p = θ₁.map p ≫ (δ.app y) := (δ.naturality p).symm
    have hinv_nat : Groupoid.inv (θ₂.map p) ≫ Groupoid.inv (δ.app x) =
        Groupoid.inv (δ.app y) ≫ Groupoid.inv (θ₁.map p) := by
      rw [← grpd_inv_comp_eq, ← grpd_inv_comp_eq, hnat_inv]
    have hdom_a : (A.map (Groupoid.inv (δ.app x))).obj
          ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)) =
        (A.map (Groupoid.inv (θ₁.map p))).obj ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)) := by
      rw [← grpd_map_comp_obj, ← grpd_map_comp_obj, hinv_nat]
    have hdom_z : (⟨θ₁.obj x, (A.map (Groupoid.inv (δ.app x))).obj
          ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y))⟩ : gExt Δ A) =
        ⟨θ₁.obj x, (A.map (Groupoid.inv (θ₁.map p))).obj
          ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y))⟩ :=
      congrArg (GrothendieckObj.mk (θ₁.obj x)) hdom_a
    have hk₂ : HEq (gHomFibMor (A := θ₂ ⋙ A) h) k₂ := by
      change HEq (eqToHom _ ≫ (A.map (θ₂.map (Groupoid.inv p))).map (a.map p))
        (eqToHom _ ≫ (A.map (Groupoid.inv (θ₂.map p))).map (a.map p))
      exact (eqToHom_left_heq' _ _).trans
        ((heq_of_eq (grpd_map_eq_map A (grpd_functor_map_inv θ₂ p) (a.map p))).trans
          ((eqToHom_conj_heq'' _ _ _).trans (eqToHom_left_heq' _ _).symm))
    have hk₁ : HEq (gHomFibMor (A := θ₁ ⋙ A) h') k₁ := by
      change HEq (eqToHom _ ≫ (A.map (θ₁.map (Groupoid.inv p))).map (a'.map p))
        (eqToHom _ ≫ (A.map (Groupoid.inv (θ₁.map p))).map (a'.map p))
      exact (eqToHom_left_heq' _ _).trans
        ((heq_of_eq (grpd_map_eq_map A (grpd_functor_map_inv θ₁ p) (a'.map p))).trans
          ((eqToHom_conj_heq'' _ _ _).trans (eqToHom_left_heq' _ _).symm))
    have hfib_eq : HEq ((A.map (Groupoid.inv (δ.app x))).map k₂) k₁ := by
      have hmap_eqToHom : ∀ {G₁ G₂ : Grpd.{1, 1}} (F : G₁ ⥤ G₂) {u v w : G₁}
          (e : u = v) (m : v ⟶ w), HEq (F.map (eqToHom e ≫ m)) (F.map m) := by
        intro G₁ G₂ F u v w e m; subst e
        exact heq_of_eq (congrArg F.map
          ((congrArg (· ≫ m) (eqToHom_refl u rfl)).trans (Category.id_comp m)))
      have h1 : HEq ((A.map (Groupoid.inv (δ.app x))).map k₂)
          ((A.map (Groupoid.inv (θ₂.map p) ≫ Groupoid.inv (δ.app x))).map (a.map p)) :=
        (hmap_eqToHom (A.map (Groupoid.inv (δ.app x))) _ _).trans
          ((heq_of_eq (grpd_map_comp_map A
            (Groupoid.inv (θ₂.map p)) (Groupoid.inv (δ.app x)) (a.map p))).trans
            (eqToHom_conj_heq'' _ _ _)).symm
      have h2 : HEq k₁
          ((A.map (Groupoid.inv (δ.app y) ≫ Groupoid.inv (θ₁.map p))).map (a.map p)) :=
        (eqToHom_left_heq' _ _).trans
          ((hmap_eqToHom (A.map (Groupoid.inv (θ₁.map p))) _ _).trans
            ((heq_of_eq (grpd_map_comp_map A
              (Groupoid.inv (δ.app y)) (Groupoid.inv (θ₁.map p)) (a.map p))).trans
              (eqToHom_conj_heq'' _ _ _)).symm)
      exact h1.trans
        (((heq_of_eq (grpd_map_eq_map A hinv_nat (a.map p))).trans
          (eqToHom_conj_heq'' _ _ _)).trans h2.symm)
    have hlift_sq : HEq
        (gLiftBase (A := A) (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)) ≫
          gLiftBase (A := A) (θ₂.map p) (a.obj y))
        (gLiftBase (A := A) (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)) ≫
          gLiftBase (A := A) (δ.app y) (a.obj y)) := by
      have hL := gLiftBase_comp (A := A) (δ.app x) (θ₂.map p) (a.obj y)
      have hR := gLiftBase_comp (A := A) (θ₁.map p) (δ.app y) (a.obj y)
      have hmid : HEq (gLiftBase (A := A) (δ.app x ≫ θ₂.map p) (a.obj y))
          (gLiftBase (A := A) (θ₁.map p ≫ δ.app y) (a.obj y)) := by
        have haux : ∀ {r₁ r₂ : θ₁.obj x ⟶ θ₂.obj y} (hr : r₁ = r₂),
            HEq (gLiftBase (A := A) r₁ (a.obj y)) (gLiftBase (A := A) r₂ (a.obj y)) := by
          intro r₁ r₂ hr; subst hr; rfl
        exact haux hnat_inv
      exact (eqToHom_left_heq' _ _).symm.trans
        ((heq_of_eq hL.symm).trans (hmid.trans ((heq_of_eq hR).trans (eqToHom_left_heq' _ _))))
    have hcong_lift : ∀ {w : gExt Δ A} {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂)
        {g₁ : z₁ ⟶ w} {g₂ : z₂ ⟶ w} (hg : HEq g₁ g₂)
        {u₁ v₁ : B.obj z₁} {u₂ v₂ : B.obj z₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
        (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂)
        {c₁ c₂ : B.obj w} (hc : c₁ = c₂)
        (n₁ : (B.map g₁).obj v₁ ⟶ c₁) (n₂ : (B.map g₂).obj v₂ ⟶ c₂) (hn : HEq n₁ n₂),
        HEq ((B.map g₁).map m₁ ≫ n₁) ((B.map g₂).map m₂ ≫ n₂) := by
      intro w z₁ z₂ hz g₁ g₂ hg u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm c₁ c₂ hc n₁ n₂ hn
      subst hz; cases hg; subst hc; cases hu; cases hv; cases hm; cases hn; rfl
    have hmid_obj : (B.map (gLiftBase (θ₂.map p) (a.obj y))).obj
          ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)))).obj
            ((f.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj
              ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y))))) =
        (B.map (gLiftBase (δ.app y) (a.obj y))).obj
          ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).obj
            ((f.obj x).obj ((A.map (Groupoid.inv (θ₁.map p))).obj
              ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y))))) := by
      have hauxB : ∀ {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂)
          {g₁ : z₁ ⟶ ⟨θ₂.obj y, a.obj y⟩} {g₂ : z₂ ⟶ ⟨θ₂.obj y, a.obj y⟩} (hg : HEq g₁ g₂)
          {u₁ : B.obj z₁} {u₂ : B.obj z₂} (hu : HEq u₁ u₂),
          (B.map g₁).obj u₁ = (B.map g₂).obj u₂ := by
        intro z₁ z₂ hz g₁ g₂ hg u₁ u₂ hu; subst hz; cases hg; cases hu; rfl
      have hu : HEq ((f.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj
            ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y))))
          ((f.obj x).obj ((A.map (Groupoid.inv (θ₁.map p))).obj
            ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))) := by
        have haux : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂),
            HEq ((f.obj x).obj u₁) ((f.obj x).obj u₂) := by intro u₁ u₂ hu; subst hu; rfl
        exact haux hdom_a
      exact (grpd_map_comp_obj B _ _ _).symm.trans
        ((hauxB hdom_z hlift_sq hu).trans (grpd_map_comp_obj B _ _ _))
    have hL1 : HEq ((gWkApp f₂).map h)
        ((B.map (gLiftBase (θ₂.map p) (a.obj y))).map
            ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)))).map
              ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))) ≫
          eqToHom hmid_obj ≫
          (B.map (gLiftBase (δ.app y) (a.obj y))).map
            ((f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))) := by
      have hf2m_fib : HEq ((f₂.obj x).map (gHomFibMor (A := θ₂ ⋙ A) h))
          ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)))).map
            ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))) := by
        have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {s₁ : DepSection (A.obj (θ₂.obj x)) P₁} {s₂ : DepSection (A.obj (θ₂.obj x)) P₂}
            (hs : HEq s₁ s₂),
            HEq (s₁.map (gHomFibMor (A := θ₂ ⋙ A) h)) (s₂.map (gHomFibMor (A := θ₂ ⋙ A) h)) := by
          intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
        have hstep1 := (haux (gFiber_liftSub A B θ₂ x) (hf2_obj x)).trans (eqToHom_left_heq' _ _)
        have hi := grpd_functor_map_inv θ₂ p
        have hstep2 : ∀ {r₁ r₂ : θ₂.obj y ⟶ θ₂.obj x} (hr : r₁ = r₂)
            (m₁ : a.obj x ⟶ (A.map r₁).obj (a.obj y)) (m₂ : a.obj x ⟶ (A.map r₂).obj (a.obj y))
            (hm : HEq m₁ m₂),
            HEq ((B.map (gLiftBase (δ.app x) ((A.map r₁).obj (a.obj y)))).map
                ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map m₁)))
              ((B.map (gLiftBase (δ.app x) ((A.map r₂).obj (a.obj y)))).map
                ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map m₂))) := by
          intro r₁ r₂ hr m₁ m₂ hm; subst hr; cases hm; rfl
        exact hstep1.trans (hstep2 hi _ _ hk₂)
      have hf2m_p : HEq ((f₂.map p).app (a.obj y))
          (eqToHom hmid_obj ≫ (B.map (gLiftBase (δ.app y) (a.obj y))).map
            ((f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))) := by
        have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {s₁ t₁ : DepSection (A.obj (θ₂.obj y)) P₁}
            {s₂ t₂ : DepSection (A.obj (θ₂.obj y)) P₂}
            (hs : HEq s₁ s₂) (ht : HEq t₁ t₂) (α₁ : s₁ ⟶ t₁) (α₂ : s₂ ⟶ t₂) (hα : HEq α₁ α₂),
            HEq (α₁.app (a.obj y)) (α₂.app (a.obj y)) := by
          intro P₁ P₂ hP s₁ t₁ s₂ t₂ hs ht α₁ α₂ hα; subst hP; cases hs; cases ht; cases hα; rfl
        have hobj_l : HEq (((gPi (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)).map p).obj (f₂.obj x))
            (((gPi A B).map (θ₂.map p)).obj ((gMap (gPi A B) δ f).obj x)) := by
          have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
              {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
              HEq ((F₁.map p).obj u₁) ((F₂.map p).obj u₂) := by
            intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
          exact haux2 (gPi_subst θ₂ A B) (hf2_obj x)
        have hcomp_app : HEq (((gMap (gPi A B) δ f).map p).app (a.obj y))
            ((B.map (gLiftBase (δ.app y) (a.obj y))).map
              ((f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))) := by
          change HEq ((eqToHom _ ≫ ((gPi A B).map (δ.app y)).map (f.map p)).app (a.obj y)) _
          have haux3 : ∀ {s t u : DepSection (A.obj (θ₂.obj y)) (gFiber B (θ₂.obj y))}
              (e : s = t) (k : t ⟶ u), HEq ((eqToHom e ≫ k : s ⟶ u).app (a.obj y))
              (k.app (a.obj y)) := by
            intro s t u e k; subst e
            have hid : eqToHom (rfl : s = s) ≫ k = k :=
              (congrArg (· ≫ k) (eqToHom_refl s rfl)).trans (Category.id_comp k)
            exact heq_of_eq (congrArg (fun γ : s ⟶ u ↦ γ.app (a.obj y)) hid)
          exact haux3 _ _
        exact ((haux (gFiber_liftSub A B θ₂ y) hobj_l (hf2_obj y) _ _ hf2_map).trans
          hcomp_app).trans
          (eqToHom_left_heq' hmid_obj _).symm
      refine (eqToHom_left_heq' _ _).trans ?_
      have hi := grpd_functor_map_inv θ₂ p
      refine hcong_lift (congrArg (GrothendieckObj.mk (θ₂.obj x))
          (congrArg (fun r ↦ (A.map r).obj (a.obj y)) hi))
        ((heq_of_eq (gLiftSub_map_gLiftBase A θ₂ p (a.obj y))).trans (eqToHom_left_heq' _ _))
        ?_ ?_ _ _ hf2m_fib (by
          have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₂.obj y)) P₁} {s₂ : DepSection (A.obj (θ₂.obj y)) P₂}
              (hs : HEq s₁ s₂), HEq (s₁.obj (a.obj y)) (s₂.obj (a.obj y)) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact eq_of_heq (haux (gFiber_liftSub A B θ₂ y) (hf2_obj y))) _ _ hf2m_p
      · have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {s₁ : DepSection (A.obj (θ₂.obj x)) P₁} {s₂ : DepSection (A.obj (θ₂.obj x)) P₂}
            (hs : HEq s₁ s₂),
            HEq ((P₁.map (gHomFibMor (A := θ₂ ⋙ A) h)).obj (s₁.obj (a.obj x)))
              ((P₂.map (gHomFibMor (A := θ₂ ⋙ A) h)).obj (s₂.obj (a.obj x))) := by
          intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
        have hstep1 := (haux (gFiber_liftSub A B θ₂ x) (hf2_obj x)).trans
          (heq_of_eq (congrArg (fun F : B.obj _ ⥤ B.obj _ ↦ F.obj ((f.obj x).obj (a'.obj x)))
            (gPi_lift_comm B (δ.app x) (gHomFibMor (A := θ₂ ⋙ A) h))))
        have hstep2 : ∀ {r₁ r₂ : θ₂.obj y ⟶ θ₂.obj x} (hr : r₁ = r₂)
            (m₁ : a.obj x ⟶ (A.map r₁).obj (a.obj y)) (m₂ : a.obj x ⟶ (A.map r₂).obj (a.obj y))
            (hm : HEq m₁ m₂),
            HEq ((B.map (gLiftBase (δ.app x) ((A.map r₁).obj (a.obj y)))).obj
                (((gFiber B (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map m₁)).obj
                  ((f.obj x).obj (a'.obj x))))
              ((B.map (gLiftBase (δ.app x) ((A.map r₂).obj (a.obj y)))).obj
                (((gFiber B (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map m₂)).obj
                  ((f.obj x).obj (a'.obj x)))) := by
          intro r₁ r₂ hr m₁ m₂ hm; subst hr; cases hm; rfl
        exact hstep1.trans (hstep2 hi _ _ hk₂)
      · have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {s₁ : DepSection (A.obj (θ₂.obj x)) P₁} {s₂ : DepSection (A.obj (θ₂.obj x)) P₂}
            (hs : HEq s₁ s₂),
            HEq (s₁.obj ((A.map (θ₂.map (Groupoid.inv p))).obj (a.obj y)))
              (s₂.obj ((A.map (θ₂.map (Groupoid.inv p))).obj (a.obj y))) := by
          intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
        have hstep1 := haux (gFiber_liftSub A B θ₂ x) (hf2_obj x)
        have hstep2 : ∀ {r₁ r₂ : θ₂.obj y ⟶ θ₂.obj x} (hr : r₁ = r₂),
            HEq ((B.map (gLiftBase (δ.app x) ((A.map r₁).obj (a.obj y)))).obj
                ((f.obj x).obj ((A.map (Groupoid.inv (δ.app x))).obj ((A.map r₁).obj (a.obj y)))))
              ((B.map (gLiftBase (δ.app x) ((A.map r₂).obj (a.obj y)))).obj
                ((f.obj x).obj
                  ((A.map (Groupoid.inv (δ.app x))).obj ((A.map r₂).obj (a.obj y))))) := by
          intro r₁ r₂ hr; subst hr; rfl
        exact hstep1.trans (hstep2 hi)
    have hR1 : HEq ((gMap B (gExtSubEq δ r) (hty1 ▸ gSubstTm (gApp f₁ a') (𝟭 Γ))).map p)
        ((B.map (gLiftBase (δ.app y) (a.obj y))).map
          ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).map
              ((f.obj x).map k₁) ≫
            (f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))) := by
      refine (eqToHom_left_heq' _ _).trans ?_
      have hi1 := grpd_functor_map_inv θ₁ p
      have hwk1 : HEq ((gWkApp f₁).map h')
          ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).map
              ((f.obj x).map k₁) ≫
            (f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y))) := by
        refine (eqToHom_left_heq' _ _).trans ?_
        have hf1m_fib : HEq ((f₁.obj x).map (gHomFibMor (A := θ₁ ⋙ A) h'))
            ((f.obj x).map (gHomFibMor (A := θ₁ ⋙ A) h')) := by
          have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj x)) P₁} {s₂ : DepSection (A.obj (θ₁.obj x)) P₂}
              (hs : HEq s₁ s₂),
              HEq (s₁.map (gHomFibMor (A := θ₁ ⋙ A) h'))
                (s₂.map (gHomFibMor (A := θ₁ ⋙ A) h')) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact haux (gFiber_liftSub A B θ₁ x) (hf1_obj x)
        have hf1m_p : HEq ((f₁.map p).app (a'.obj y)) ((f.map p).app (a'.obj y)) := by
          have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ t₁ : DepSection (A.obj (θ₁.obj y)) P₁}
              {s₂ t₂ : DepSection (A.obj (θ₁.obj y)) P₂}
              (hs : HEq s₁ s₂) (ht : HEq t₁ t₂) (α₁ : s₁ ⟶ t₁) (α₂ : s₂ ⟶ t₂) (hα : HEq α₁ α₂),
              HEq (α₁.app (a'.obj y)) (α₂.app (a'.obj y)) := by
            intro P₁ P₂ hP s₁ t₁ s₂ t₂ hs ht α₁ α₂ hα; subst hP; cases hs; cases ht; cases hα; rfl
          have hobj_l : HEq (((gPi (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B)).map p).obj (f₁.obj x))
              (((gPi A B).map (θ₁.map p)).obj (f.obj x)) := by
            have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
                {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
                HEq ((F₁.map p).obj u₁) ((F₂.map p).obj u₂) := by
              intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
            exact haux2 (gPi_subst θ₁ A B) (hf1_obj x)
          exact haux (gFiber_liftSub A B θ₁ y) hobj_l (hf1_obj y) _ _ hf1_map
        have hstep_fib : ∀ {r₁ r₂ : θ₁.obj y ⟶ θ₁.obj x} (hr : r₁ = r₂)
            (m₁ : a'.obj x ⟶ (A.map r₁).obj (a'.obj y)) (m₂ : a'.obj x ⟶ (A.map r₂).obj (a'.obj y))
            (hm : HEq m₁ m₂),
            HEq ((f.obj x).map m₁) ((f.obj x).map m₂) := by
          intro r₁ r₂ hr m₁ m₂ hm; subst hr; cases hm; rfl
        have hstep_dom : ∀ {r₁ r₂ : θ₁.obj y ⟶ θ₁.obj x} (hr : r₁ = r₂)
            (m₁ : a'.obj x ⟶ (A.map r₁).obj (a'.obj y)) (m₂ : a'.obj x ⟶ (A.map r₂).obj (a'.obj y))
            (hm : HEq m₁ m₂),
            HEq (((gFiber B (θ₁.obj x)).map m₁).obj ((f.obj x).obj (a'.obj x)))
              (((gFiber B (θ₁.obj x)).map m₂).obj ((f.obj x).obj (a'.obj x))) := by
          intro r₁ r₂ hr m₁ m₂ hm; subst hr; cases hm; rfl
        have hstep_cod : ∀ {r₁ r₂ : θ₁.obj y ⟶ θ₁.obj x} (hr : r₁ = r₂),
            HEq ((f.obj x).obj ((A.map r₁).obj (a'.obj y)))
              ((f.obj x).obj ((A.map r₂).obj (a'.obj y))) := by intro r₁ r₂ hr; subst hr; rfl
        refine hcong_lift (congrArg (GrothendieckObj.mk (θ₁.obj x))
            (congrArg (fun r ↦ (A.map r).obj (a'.obj y)) hi1))
          ((heq_of_eq (gLiftSub_map_gLiftBase A θ₁ p (a'.obj y))).trans (eqToHom_left_heq' _ _))
          ?_ ?_ _ _ (hf1m_fib.trans (hstep_fib hi1 _ _ hk₁)) ?_ _ _ hf1m_p
        · have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj x)) P₁} {s₂ : DepSection (A.obj (θ₁.obj x)) P₂}
              (hs : HEq s₁ s₂),
              HEq ((P₁.map (gHomFibMor (A := θ₁ ⋙ A) h')).obj (s₁.obj (a'.obj x)))
                ((P₂.map (gHomFibMor (A := θ₁ ⋙ A) h')).obj (s₂.obj (a'.obj x))) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact (haux (gFiber_liftSub A B θ₁ x) (hf1_obj x)).trans (hstep_dom hi1 _ _ hk₁)
        · have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj x)) P₁} {s₂ : DepSection (A.obj (θ₁.obj x)) P₂}
              (hs : HEq s₁ s₂),
              HEq (s₁.obj ((A.map (θ₁.map (Groupoid.inv p))).obj (a'.obj y)))
                (s₂.obj ((A.map (θ₁.map (Groupoid.inv p))).obj (a'.obj y))) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact (haux (gFiber_liftSub A B θ₁ x) (hf1_obj x)).trans (hstep_cod hi1)
        · have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj y)) P₁} {s₂ : DepSection (A.obj (θ₁.obj y)) P₂}
              (hs : HEq s₁ s₂),
              HEq (s₁.obj (a'.obj y)) (s₂.obj (a'.obj y)) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact eq_of_heq (haux (gFiber_liftSub A B θ₁ y) (hf1_obj y))
      have htot := (@hcast_map (gSubstTm (gApp f₁ a') (𝟭 Γ))).trans hwk1
      have hcongB : ∀ {z₁ : gExt Δ A} {g₁ g₂ : z₁ ⟶ ⟨θ₂.obj y, a.obj y⟩} (hg : g₁ = g₂)
          {u₁ u₂ v₁ v₂ : B.obj z₁} (hu : u₁ = u₂) (hv : v₁ = v₂)
          (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂),
          HEq ((B.map g₁).map m₁) ((B.map g₂).map m₂) := by
        intro z₁ g₁ g₂ hg u₁ u₂ v₁ v₂ hu hv m₁ m₂ hm
        subst hg; subst hu; subst hv; cases hm; rfl
      refine hcongB (hrep y) ?_ ?_ _ _ htot
      · exact eq_of_heq (by
          have hcast0 : HEq (((hty1 ▸ gSubstTm (gApp f₁ a') (𝟭 Γ))).obj x)
              ((gApp f₁ a').obj x) := by
            cases hty1; rfl
          have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj x)) P₁} {s₂ : DepSection (A.obj (θ₁.obj x)) P₂}
              (hs : HEq s₁ s₂), HEq (s₁.obj (a'.obj x)) (s₂.obj (a'.obj x)) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          have harg := hcast0.trans (haux (gFiber_liftSub A B θ₁ x) (hf1_obj x))
          have hB1 : B.map ((gExtSub θ₁ a').map p) =
              (gFiber B (θ₁.obj x)).map k₁ ⋙ B.map (gLiftBase (θ₁.map p) (a'.obj y)) :=
            (gMap_hom_eq_vert_lift B ((gExtSub θ₁ a').map p)).symm
          have hauxB : ∀ {F₁ F₂ : B.obj ⟨θ₁.obj x, a'.obj x⟩ ⥤ B.obj ⟨θ₁.obj y, a'.obj y⟩}
              (hF : F₁ = F₂) {w₁ w₂ : B.obj ⟨θ₁.obj x, a'.obj x⟩} (hw : HEq w₁ w₂),
              HEq (F₁.obj w₁) (F₂.obj w₂) := by
            intro F₁ F₂ hF w₁ w₂ hw; subst hF; cases hw; rfl
          exact hauxB hB1 harg)
      · exact eq_of_heq (by
          have hcast0 : HEq (((hty1 ▸ gSubstTm (gApp f₁ a') (𝟭 Γ))).obj y)
              ((gApp f₁ a').obj y) := by
            cases hty1; rfl
          have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {s₁ : DepSection (A.obj (θ₁.obj y)) P₁} {s₂ : DepSection (A.obj (θ₁.obj y)) P₂}
              (hs : HEq s₁ s₂), HEq (s₁.obj (a'.obj y)) (s₂.obj (a'.obj y)) := by
            intro P₁ P₂ hP s₁ s₂ hs; subst hP; cases hs; rfl
          exact hcast0.trans (haux (gFiber_liftSub A B θ₁ y) (hf1_obj y)))
    refine hL1.trans (HEq.trans ?_ hR1.symm)
    have hcomp_R := (B.map (gLiftBase (δ.app y) (a.obj y))).map_comp
      ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).map
        ((f.obj x).map k₁))
      ((f.map p).app ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))
    refine HEq.trans ?_ (heq_of_eq hcomp_R.symm)
    have hfm : HEq ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))
        ((f.obj x).map k₁) := by
      have haux : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
          (m₁ : a'.obj x ⟶ u₁) (m₂ : a'.obj x ⟶ u₂) (hm : HEq m₁ m₂),
          HEq ((f.obj x).map m₁) ((f.obj x).map m₂) := by
        intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
      exact haux hdom_a _ _ hfib_eq
    have hfirst : HEq
        ((B.map (gLiftBase (θ₂.map p) (a.obj y))).map
          ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)))).map
            ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))))
        ((B.map (gLiftBase (δ.app y) (a.obj y))).map
          ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).map
            ((f.obj x).map k₁))) := by
      have hL_B : HEq
          ((B.map (gLiftBase (θ₂.map p) (a.obj y))).map
            ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)))).map
              ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))))
          ((B.map (gLiftBase (δ.app x) ((A.map (Groupoid.inv (θ₂.map p))).obj (a.obj y)) ≫
              gLiftBase (θ₂.map p) (a.obj y))).map
            ((f.obj x).map ((A.map (Groupoid.inv (δ.app x))).map k₂))) :=
        (heq_of_eq (gFunctor_eq_map (B.map_comp _ _).symm _)).trans (eqToHom_conj_heq'' _ _ _)
      have hR_B : HEq
          ((B.map (gLiftBase (δ.app y) (a.obj y))).map
            ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)))).map
              ((f.obj x).map k₁)))
          ((B.map (gLiftBase (θ₁.map p) ((A.map (Groupoid.inv (δ.app y))).obj (a.obj y)) ≫
              gLiftBase (δ.app y) (a.obj y))).map
            ((f.obj x).map k₁)) :=
        (heq_of_eq (gFunctor_eq_map (B.map_comp _ _).symm _)).trans (eqToHom_conj_heq'' _ _ _)
      have hmid_B : ∀ {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂)
          {g₁ : z₁ ⟶ ⟨θ₂.obj y, a.obj y⟩} {g₂ : z₂ ⟶ ⟨θ₂.obj y, a.obj y⟩} (hg : HEq g₁ g₂)
          {u₁ v₁ : B.obj z₁} {u₂ v₂ : B.obj z₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
          (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂),
          HEq ((B.map g₁).map m₁) ((B.map g₂).map m₂) := by
        intro z₁ z₂ hz g₁ g₂ hg u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm
        subst hz; cases hg; cases hu; cases hv; cases hm; rfl
      exact hL_B.trans ((hmid_B hdom_z hlift_sq (by
        have haux : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
            (m₁ : a'.obj x ⟶ u₁) (m₂ : a'.obj x ⟶ u₂) (hm : HEq m₁ m₂),
            HEq (((gFiber B (θ₁.obj x)).map m₁).obj ((f.obj x).obj (a'.obj x)))
              (((gFiber B (θ₁.obj x)).map m₂).obj ((f.obj x).obj (a'.obj x))) := by
          intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
        exact haux hdom_a _ _ hfib_eq) (by
        have haux : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂),
            HEq ((f.obj x).obj u₁) ((f.obj x).obj u₂) := by intro u₁ u₂ hu; subst hu; rfl
        exact haux hdom_a) _ _ hfm).trans hR_B.symm)
    have hcong_comp : ∀ {u₁ u₂ v₁ v₂ w : B.obj ⟨θ₂.obj y, a.obj y⟩}
        (hu : u₁ = u₂) (hv : v₁ = v₂)
        (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂) (n : v₂ ⟶ w),
        HEq (m₁ ≫ eqToHom hv ≫ n) (m₂ ≫ n) := by
      intro u₁ u₂ v₁ v₂ w hu hv m₁ m₂ hm n; subst hu; subst hv; cases hm
      simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
    exact hcong_comp (by
      have hauxB : ∀ {z₁ z₂ : gExt Δ A} (hz : z₁ = z₂)
          {g₁ : z₁ ⟶ ⟨θ₂.obj y, a.obj y⟩} {g₂ : z₂ ⟶ ⟨θ₂.obj y, a.obj y⟩} (hg : HEq g₁ g₂)
          {u₁ : B.obj z₁} {u₂ : B.obj z₂} (hu : HEq u₁ u₂),
          (B.map g₁).obj u₁ = (B.map g₂).obj u₂ := by
        intro z₁ z₂ hz g₁ g₂ hg u₁ u₂ hu; subst hz; cases hg; cases hu; rfl
      have hu : HEq (((gFiber B (θ₁.obj x)).map ((A.map (Groupoid.inv (δ.app x))).map k₂)).obj
            ((f.obj x).obj (a'.obj x)))
          (((gFiber B (θ₁.obj x)).map k₁).obj ((f.obj x).obj (a'.obj x))) := by
        have haux : ∀ {u₁ u₂ : A.obj (θ₁.obj x)} (hu : u₁ = u₂)
            (m₁ : a'.obj x ⟶ u₁) (m₂ : a'.obj x ⟶ u₂) (hm : HEq m₁ m₂),
            HEq (((gFiber B (θ₁.obj x)).map m₁).obj ((f.obj x).obj (a'.obj x)))
              (((gFiber B (θ₁.obj x)).map m₂).obj ((f.obj x).obj (a'.obj x))) := by
          intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
        exact haux hdom_a _ _ hfib_eq
      exact (grpd_map_comp_obj B _ _ _).symm.trans
        ((hauxB hdom_z hlift_sq hu).trans (grpd_map_comp_obj B _ _ _))) hmid_obj _ _ hfirst _

/-- `gMap` on `Σ`-types commutes with `gFst` in `𝒢`. -/
theorem gMap_sigma_fst {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (p : DepSection Γ (θ₁ ⋙ gSigma A B))
    (p₁ : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))) (hp₁ : HEq p₁ p)
    (p₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hp₂ : HEq p₂ (gMap (gSigma A B) δ p)) :
    gFst p₂ = gMap A δ (gFst p₁) := by
  have hp1_obj := depSection_obj_heq_of_heq (gSigma_subst θ₁ A B) hp₁
  have hp2_obj := depSection_obj_heq_of_heq (gSigma_subst θ₂ A B) hp₂
  have hp1_map : ∀ {x y : Γ} (f : x ⟶ y), HEq (p₁.map f) (p.map f) :=
    fun f ↦ depSection_map_heq_of_heq (gSigma_subst θ₁ A B) hp₁ f
  have hp2_map : ∀ {x y : Γ} (f : x ⟶ y), HEq (p₂.map f) ((gMap (gSigma A B) δ p).map f) :=
    fun f ↦ depSection_map_heq_of_heq (gSigma_subst θ₂ A B) hp₂ f
  have hfst_obj : ∀ x, (p₂.obj x).fst = (A.map (δ.app x)).obj (p₁.obj x).fst := fun x ↦ by
    have h1 : (p₁.obj x).fst = (p.obj x).fst := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
          z₁.fst = z₂.fst := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
      exact haux (gFiber_liftSub A B θ₁ x) (hp1_obj x)
    have h2 : (p₂.obj x).fst = (A.map (δ.app x)).obj (p.obj x).fst := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
          z₁.fst = z₂.fst := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
      exact haux (gFiber_liftSub A B θ₂ x) (hp2_obj x)
    rw [h2, h1]
  refine depSection_ext_eqToHom hfst_obj (fun {x y} f ↦ ?_)
  have h1 : HEq (p₁.map f).base (p.map f).base := by
    have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {z₁ w₁ : GrothendieckObj _ P₁} {z₂ w₂ : GrothendieckObj _ P₂}
        (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂) (hm : HEq m₁ m₂),
        HEq m₁.base m₂.base := by
      intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
    exact haux (gFiber_liftSub A B θ₁ y) (by
      have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
          {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
          HEq ((F₁.map f).obj u₁) ((F₂.map f).obj u₂) := by
        intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
      exact haux2 (gSigma_subst θ₁ A B) (hp1_obj x)) (hp1_obj y) _ _ (hp1_map f)
  have h2 : HEq (p₂.map f).base ((gMap (gSigma A B) δ p).map f).base := by
    have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {z₁ w₁ : GrothendieckObj _ P₁} {z₂ w₂ : GrothendieckObj _ P₂}
        (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂) (hm : HEq m₁ m₂),
        HEq m₁.base m₂.base := by
      intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
    exact haux (gFiber_liftSub A B θ₂ y) (by
      have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
          {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
          HEq ((F₁.map f).obj u₁) ((F₂.map f).obj u₂) := fun hF _ _ hu ↦ by subst hF; cases hu; rfl
      exact haux2 (gSigma_subst θ₂ A B) (hp2_obj x)) (hp2_obj y) _ _ (hp2_map f)
  have hbase : HEq ((gMap (gSigma A B) δ p).map f).base ((A.map (δ.app y)).map (p.map f).base) := by
    change HEq (eqToHom _ ≫ ((gSigma A B).map (δ.app y)).map (p.map f)).base _
    have haux : ∀ {z₁ z₂ z₃ : GrothendieckObj (A.obj (θ₂.obj y)) (gFiber B (θ₂.obj y))}
        (e : z₁ = z₂) (m : z₂ ⟶ z₃), HEq (eqToHom e ≫ m : z₁ ⟶ z₃).base m.base := fun e m ↦ by
      subst e; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
    exact haux _ _
  have hmap : HEq ((A.map (δ.app y)).map (p.map f).base)
      ((A.map (δ.app y)).map (p₁.map f).base) := by
    have haux : ∀ {u₁ u₂ v₁ v₂ : A.obj (θ₁.obj y)} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂),
        HEq ((A.map (δ.app y)).map m₁) ((A.map (δ.app y)).map m₂) := fun hu hv _ _ hm ↦ by
      subst hu; subst hv; cases hm; rfl
    exact haux (by
      have h1o : (p₁.obj x).fst = (p.obj x).fst := by
        have haux0 : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
            z₁.fst = z₂.fst := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
        exact haux0 (gFiber_liftSub A B θ₁ x) (hp1_obj x)
      exact congrArg (A.map (θ₁.map f)).obj h1o.symm)
      (by
        have h1o : (p₁.obj y).fst = (p.obj y).fst := by
          have haux0 : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
              {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
              z₁.fst = z₂.fst := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
          exact haux0 (gFiber_liftSub A B θ₁ y) (hp1_obj y)
        exact h1o.symm) _ _ h1.symm
  exact eq_of_heq (h2.trans (hbase.trans (hmap.trans
    ((eqToHom_left_heq' _ _).symm.trans (eqToHom_conj_heq'' _ _ _).symm))))

/-- `gMap` on `Σ`-types commutes with `gSnd` in `𝒢`. -/
theorem gMap_sigma_snd {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {B : gExt Δ A ⥤ Grpd.{1, 1}}
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (p : DepSection Γ (θ₁ ⋙ gSigma A B))
    (p₁ : DepSection Γ (gSigma (θ₁ ⋙ A) (gLiftSub A θ₁ ⋙ B))) (hp₁ : HEq p₁ p)
    (p₂ : DepSection Γ (gSigma (θ₂ ⋙ A) (gLiftSub A θ₂ ⋙ B)))
    (hp₂ : HEq p₂ (gMap (gSigma A B) δ p))
    (s₁ : DepSection Γ (gExtSub θ₁ (gFst p₁) ⋙ B)) (hs₁ : HEq s₁ (gSnd p₁)) :
    HEq (gSnd p₂) (gMap B (gExtSubEq δ (gRefl (gMap A δ (gFst p₁)))) s₁) := by
  have hfst := gMap_sigma_fst δ p p₁ hp₁ p₂ hp₂
  have hty1 : gExtSub θ₁ (gFst p₁) ⋙ B = gSubSingle (gFst p₁) ⋙ (gLiftSub A θ₁ ⋙ B) := by
    change gExtSub θ₁ (gFst p₁) ⋙ B = (gSubSingle (gFst p₁) ⋙ gLiftSub A θ₁) ⋙ B
    rw [gSubSingle_comp_gLiftSub]
  have hty2 : gSubSingle (gFst p₂) ⋙ (gLiftSub A θ₂ ⋙ B) =
      gExtSub θ₂ (gMap A δ (gFst p₁)) ⋙ B := by
    rw [hfst]
    change (gSubSingle (gMap A δ (gFst p₁)) ⋙ gLiftSub A θ₂) ⋙ B =
      gExtSub θ₂ (gMap A δ (gFst p₁)) ⋙ B
    rw [gSubSingle_comp_gLiftSub]
  have hp1_obj := depSection_obj_heq_of_heq (gSigma_subst θ₁ A B) hp₁
  have hp2_obj := depSection_obj_heq_of_heq (gSigma_subst θ₂ A B) hp₂
  have hp1_map : ∀ {x y : Γ} (f : x ⟶ y), HEq (p₁.map f) (p.map f) :=
    fun f ↦ depSection_map_heq_of_heq (gSigma_subst θ₁ A B) hp₁ f
  have hp2_map : ∀ {x y : Γ} (f : x ⟶ y), HEq (p₂.map f) ((gMap (gSigma A B) δ p).map f) :=
    fun f ↦ depSection_map_heq_of_heq (gSigma_subst θ₂ A B) hp₂ f
  have h1fst : ∀ x, (p₁.obj x).fst = (p.obj x).fst := fun x ↦ by
    have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
        z₁.fst = z₂.fst := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
    exact haux (gFiber_liftSub A B θ₁ x) (hp1_obj x)
  have h1snd : ∀ x, HEq (p₁.obj x).snd (p.obj x).snd := fun x ↦ by
    have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
        HEq z₁.snd z₂.snd := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
    exact haux (gFiber_liftSub A B θ₁ x) (hp1_obj x)
  refine depSection_heq_of_obj hty2 _ _ (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · have h2snd : HEq (p₂.obj x).snd
        ((B.map (gHoriz (δ.app x) (p.obj x).fst)).obj (p.obj x).snd) := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj x) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ : GrothendieckObj _ P₁} {z₂ : GrothendieckObj _ P₂} (hz : HEq z₁ z₂),
          HEq z₁.snd z₂.snd := fun hP _ _ hz ↦ by subst hP; cases hz; rfl
      exact haux (gFiber_liftSub A B θ₂ x) (hp2_obj x)
    have hs1x : HEq (s₁.obj x) (p.obj x).snd :=
      (depSection_obj_heq_of_heq hty1 hs₁ x).trans (h1snd x)
    have hstep : ∀ {a₁ a₂ : A.obj (θ₁.obj x)} (ha : a₁ = a₂)
        {u₁ : B.obj ⟨θ₁.obj x, a₁⟩} {u₂ : B.obj ⟨θ₁.obj x, a₂⟩} (hu : HEq u₁ u₂),
        HEq ((B.map (gHoriz (δ.app x) a₁)).obj u₁) ((B.map (gHoriz (δ.app x) a₂)).obj u₂) :=
      fun ha _ _ hu ↦ by subst ha; cases hu; rfl
    exact h2snd.trans (hstep (h1fst x).symm hs1x.symm)
  · have h2fib : HEq (p₂.map f).fiber ((gMap (gSigma A B) δ p).map f).fiber := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₂.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ w₁ : GrothendieckObj _ P₁} {z₂ w₂ : GrothendieckObj _ P₂}
          (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂) (hm : HEq m₁ m₂),
          HEq m₁.fiber m₂.fiber := by
        intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
      exact haux (gFiber_liftSub A B θ₂ y) (by
        have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
            {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
            HEq ((F₁.map f).obj u₁) ((F₂.map f).obj u₂) := by
          intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
        exact haux2 (gSigma_subst θ₂ A B) (hp2_obj x)) (hp2_obj y) _ _ (hp2_map f)
    have h1fib : HEq (p₁.map f).fiber (p.map f).fiber := by
      have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
          {z₁ w₁ : GrothendieckObj _ P₁} {z₂ w₂ : GrothendieckObj _ P₂}
          (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂) (hm : HEq m₁ m₂),
          HEq m₁.fiber m₂.fiber := by
        intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
      exact haux (gFiber_liftSub A B θ₁ y) (by
        have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
            {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
            HEq ((F₁.map f).obj u₁) ((F₂.map f).obj u₂) := by
          intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
        exact haux2 (gSigma_subst θ₁ A B) (hp1_obj x)) (hp1_obj y) _ _ (hp1_map f)
    have hmid : HEq ((gMap (gSigma A B) δ p).map f).fiber
        ((B.map (gHoriz (δ.app y) (p.obj y).fst)).map (p.map f).fiber) := by
      change HEq (eqToHom _ ≫ ((gSigma A B).map (δ.app y)).map (p.map f)).fiber _
      have haux : ∀ {z₁ z₂ z₃ : GrothendieckObj (A.obj (θ₂.obj y)) (gFiber B (θ₂.obj y))}
          (e : z₁ = z₂) (m : z₂ ⟶ z₃), HEq (eqToHom e ≫ m : z₁ ⟶ z₃).fiber m.fiber := by
        intro z₁ z₂ z₃ e m; subst e
        exact (GrothendieckHom.ext_iff.mp
          ((congrArg (· ≫ m) (eqToHom_refl _ rfl)).trans (Category.id_comp m))).2
      exact (haux _ _).trans (eqToHom_left_heq' _ _)
    have hs1f : HEq (s₁.map f) (p.map f).fiber :=
      (depSection_map_heq_of_heq hty1 hs₁ f).trans ((eqToHom_left_heq' _ _).trans h1fib)
    have hstep : ∀ {a₁ a₂ : A.obj (θ₁.obj y)} (ha : a₁ = a₂)
        {u₁ v₁ : B.obj ⟨θ₁.obj y, a₁⟩} {u₂ v₂ : B.obj ⟨θ₁.obj y, a₂⟩}
        (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂),
        HEq ((B.map (gHoriz (δ.app y) a₁)).map m₁) ((B.map (gHoriz (δ.app y) a₂)).map m₂) := by
      intro a₁ a₂ ha u₁ v₁ u₂ v₂ hu hv m₁ m₂ hm; subst ha; cases hu; cases hv; cases hm; rfl
    refine (eqToHom_left_heq' _ _).trans
      (h2fib.trans (hmid.trans ((hstep (h1fst y).symm ?_ ?_ _ _ hs1f.symm).trans
        (eqToHom_left_heq' _ _).symm)))
    · have hs1x : HEq (s₁.obj x) (p.obj x).snd :=
        (depSection_obj_heq_of_heq hty1 hs₁ x).trans (h1snd x)
      have hB1 : B.map ((gExtSub θ₁ (gFst p₁)).map f) =
          B.map (gHoriz (θ₁.map f) (p₁.obj x).fst) ⋙ (gFiber B (θ₁.obj y)).map (p₁.map f).base :=
        (gMap_hom_eq_horiz_vert B ((gExtSub θ₁ (gFst p₁)).map f)).symm
      have h1base : HEq (p₁.map f).base (p.map f).base := by
        have haux : ∀ {P₁ P₂ : A.obj (θ₁.obj y) ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
            {z₁ w₁ : GrothendieckObj _ P₁} {z₂ w₂ : GrothendieckObj _ P₂}
            (hz : HEq z₁ z₂) (hw : HEq w₁ w₂) (m₁ : z₁ ⟶ w₁) (m₂ : z₂ ⟶ w₂) (hm : HEq m₁ m₂),
            HEq m₁.base m₂.base := by
          intro P₁ P₂ hP z₁ w₁ z₂ w₂ hz hw m₁ m₂ hm; subst hP; cases hz; cases hw; cases hm; rfl
        exact haux (gFiber_liftSub A B θ₁ y) (by
          have haux2 : ∀ {F₁ F₂ : Γ ⥤ Grpd.{1, 1}} (hF : F₁ = F₂)
              {u₁ : F₁.obj x} {u₂ : F₂.obj x} (hu : HEq u₁ u₂),
              HEq ((F₁.map f).obj u₁) ((F₂.map f).obj u₂) := by
            intro F₁ F₂ hF u₁ u₂ hu; subst hF; cases hu; rfl
          exact haux2 (gSigma_subst θ₁ A B) (hp1_obj x)) (hp1_obj y) _ _ (hp1_map f)
      have hStep2 : ∀ {a₁ a₂ : A.obj (θ₁.obj x)} (ha : a₁ = a₂)
          {b₁ b₂ : A.obj (θ₁.obj y)} (hb : b₁ = b₂)
          (k₁ : (A.map (θ₁.map f)).obj a₁ ⟶ b₁) (k₂ : (A.map (θ₁.map f)).obj a₂ ⟶ b₂)
          (hk : HEq k₁ k₂) {u₁ : B.obj ⟨θ₁.obj x, a₁⟩} {u₂ : B.obj ⟨θ₁.obj x, a₂⟩}
          (hu : HEq u₁ u₂),
          HEq (((gFiber B (θ₁.obj y)).map k₁).obj ((B.map (gHoriz (θ₁.map f) a₁)).obj u₁))
            (((gFiber B (θ₁.obj y)).map k₂).obj ((B.map (gHoriz (θ₁.map f) a₂)).obj u₂)) := by
        intro a₁ a₂ ha b₁ b₂ hb k₁ k₂ hk u₁ u₂ hu; subst ha; subst hb; cases hk; cases hu; rfl
      have hauxB : ∀ {F₁ F₂ : B.obj ⟨θ₁.obj x, (p₁.obj x).fst⟩ ⥤ B.obj ⟨θ₁.obj y, (p₁.obj y).fst⟩}
          (hF : F₁ = F₂) (w : B.obj ⟨θ₁.obj x, (p₁.obj x).fst⟩), F₁.obj w = F₂.obj w :=
        fun hF _ ↦ by subst hF; rfl
      exact (hStep2 (h1fst x).symm (h1fst y).symm _ _ h1base.symm hs1x.symm).trans
        (heq_of_eq (hauxB hB1.symm (s₁.obj x)))
    · exact ((depSection_obj_heq_of_heq hty1 hs₁ y).trans (h1snd y)).symm

/-- `gMap` on `Id`-types acts by conjugation in `𝒢`. -/
theorem gMap_idTy {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (M N : DepSection Δ A)
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (p : DepSection Γ (θ₁ ⋙ gIdTy A M N))
    (p₁ : DepSection Γ (gIdTy (θ₁ ⋙ A) (gSubstTm M θ₁) (gSubstTm N θ₁))) (hp₁ : HEq p₁ p) :
    HEq (gMap (gIdTy A M N) δ p)
      (gHomIntro (gTrans (gSymm (gResp A M δ))
        (gTrans (gMapEq A δ (gHomElim p₁)) (gResp A N δ)))) := by
  have hobj : ∀ x, (gMap (gIdTy A M N) δ p).obj x =
      (gHomIntro (gTrans (gSymm (gResp A M δ))
        (gTrans (gMapEq A δ (gHomElim p₁)) (gResp A N δ)))).obj x := fun x ↦ by
    have hp1x : HEq (p₁.obj x) (p.obj x) := depSection_obj_heq_of_heq (gIdTy_subst θ₁ A M N) hp₁ x
    have hpx : (p₁.obj x).as = (p.obj x).as := congrArg Discrete.as (eq_of_heq hp1x)
    change Discrete.mk (Groupoid.inv (M.map (δ.app x)) ≫
        (A.map (δ.app x)).map (p.obj x).as ≫ N.map (δ.app x)) =
      Discrete.mk (Groupoid.inv (M.map (δ.app x)) ≫
        (A.map (δ.app x)).map (p₁.obj x).as ≫ N.map (δ.app x))
    rw [hpx]
    rfl
  exact depSection_heq_of_obj (gIdTy_subst θ₂ A M N).symm _ _ (fun x ↦ heq_of_eq (hobj x))
    (fun {x y} _ ↦ gDiscrete_hom_heq_of_cod (hobj y) _ _)

/-- Decoding `gQ` of `U` along `gExtSub (gEmp Γ) a` equals `gEl a` in `𝒢`. -/
theorem gExtSub_gEl_q {Γ : Grpd.{1, 1}} (a : DepSection Γ (gConst Γ gUnivGrpd)) :
    gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp Γ) a ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd)) = gEl a :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_eq' _)

/-- `coeU` via `gMap` on `El q` equals `gCoeU` in `𝒢`. -/
theorem gMap_gEl_q_eq_gCoeU {Γ : Grpd.{1, 1}} {a b : DepSection Γ (gConst Γ gUnivGrpd)}
    (α : DepHomotopy a b) (M : DepSection Γ (gEl a))
    (M' : DepSection Γ (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp Γ) a ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))))
    (hM' : HEq M' M)
    (α' : DepHomotopy (gMap (gConst gEmpty gUnivGrpd) (gEmpEq Γ) a) b) (hα' : HEq α' α) :
    HEq (gMap (gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) (gExtSubEq (gEmpEq Γ) α') M')
      (gCoeU α M) := by
  have hobj : ∀ x, (gMap (gEl (gQ gEmpty (gConst gEmpty gUnivGrpd)))
      (gExtSubEq (gEmpEq Γ) α') M').obj x = (gCoeU α M).obj x := fun x ↦ by
    have hMx : M'.obj x = M.obj x := eq_of_heq (depSection_obj_heq_of_heq (gExtSub_gEl_q a) hM' x)
    have hαx : α'.app x = α.app x := eq_of_heq
      (depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_const gUnivGrpd (gEmpEq Γ) a)) HEq.rfl hα' x)
    change Discrete.mk (ULift.up ((α'.app x).down (M'.obj x).as.down)) =
      Discrete.mk (ULift.up ((α.app x).down (M.obj x).as.down))
    rw [hMx, hαx]
    rfl
  exact depSection_heq_of_obj (gExtSub_gEl_q b) _ _ (fun x ↦ heq_of_eq (hobj x))
    (fun {x y} _ ↦ gDiscrete_hom_heq_of_cod (hobj y) _ _)

/-- `gMap` on `El c` equals `gCoeU (gResp c δ)` in `𝒢`. -/
theorem gMap_el {Γ Δ : Grpd.{1, 1}} (c : DepSection Δ (gConst Δ gUnivGrpd))
    {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) (M : DepSection Γ (θ₁ ⋙ gEl c))
    (M₁ : DepSection Γ (gEl (gSubstTm c θ₁))) (hM₁ : HEq M₁ M)
    (r : DepHomotopy (gSubstTm c θ₁) (gSubstTm c θ₂))
    (hr : HEq r (gResp (gConst Δ gUnivGrpd) c δ)) :
    HEq (gMap (gEl c) δ M) (gCoeU r M₁) := by
  have hobj : ∀ x, (gMap (gEl c) δ M).obj x = (gCoeU r M₁).obj x := fun x ↦ by
    have hMx : M₁.obj x = M.obj x := eq_of_heq (depSection_obj_heq_of_heq (gEl_subst θ₁ c) hM₁ x)
    have hrx : r.app x = c.map (δ.app x) := eq_of_heq
      (depHomotopy_app_heq_of_heq rfl (heq_of_eq (gMap_const gUnivGrpd δ (gSubstTm c θ₁)).symm)
        HEq.rfl hr x)
    change Discrete.mk (ULift.up ((c.map (δ.app x)).down (M.obj x).as.down)) =
      Discrete.mk (ULift.up ((r.app x).down (M₁.obj x).as.down))
    rw [hMx, hrx]
    rfl
  exact depSection_heq_of_obj (gEl_subst θ₂ c).symm _ _ (fun x ↦ heq_of_eq (hobj x))
    (fun {x y} _ ↦ gDiscrete_hom_heq_of_cod (hobj y) _ _)

end Papers.arxiv_2308_09621
