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

public import Papers.arxiv_2308_09621.TwoDimGroupoidTypes

/-!
# `Π`, `Σ`, and `Id` Operations in the Pure Groupoid Model `𝒢`

Constructs the semantic term and equivalence operations for `Π`, `Σ`, and `Id` (`gLam`, `gWkApp`,
`gApp`, `gWkAppEq`, `gFunext`, `gAppEq`, `gPair`, `gFst`, `gSnd`, `gPairEq`, `gFstEq`, `gSndEq`,
`gHomIntro`, `gHomElim`) in `Grpd.{1, 1}`, together with their `β`/`η` laws for the pure groupoid
model `𝒢` (`main.tex:1057-1067`) of `arXiv:2308.09621`.

## Main definitions

* `Papers.«arxiv-2308.09621».gSubEqSingle`: single-term substitution equivalence `⟨id, α⟩`.
* `Papers.«arxiv-2308.09621».gLam`, `gWkApp`, `gApp`, `gWkAppEq`, `gFunext`, `gAppEq`:
  `Π`-type term and equivalence operations via the currying adjunction.
* `Papers.«arxiv-2308.09621».gPair`, `gFst`, `gSnd`, `gPairEq`, `gFstEq`, `gSndEq`: `Σ`-type
  term and equivalence operations.
* `Papers.«arxiv-2308.09621».gHomIntro`, `gHomElim`: `Id`-type term and equivalence operations.

## Main results

* `β`/`η` laws (`gWkApp_gLam`, `gApp_gLam`, `gLam_gWkApp`, `gWkAppEq_gFunext`, `gFunext_gWkAppEq`,
  `gFst_gPair`, `gSnd_gPair`, `gPair_gFst_gSnd`, `gFstEq_gPairEq`, `gSndEq_gPairEq`,
  `gHomElim_gHomIntro`, `gHomIntro_gHomElim`) and inverse transport (`gMap_comp_inv_obj`).
-/

public section

namespace Papers.arxiv_2308_09621

open CategoryTheory

/-! ### General `HEq` Extensionality and Grothendieck Factorization -/

private lemma eqToHom_conj_heq' {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (h₁ : a₁ = a₂) (h₂ : b₂ = b₁) (f : a₂ ⟶ b₂) :
    HEq (eqToHom h₁ ≫ f ≫ eqToHom h₂) f := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma eqToHom_left_heq {C : Type*} [Category C] {a₁ a₂ b : C}
    (h : a₁ = a₂) (f : a₂ ⟶ b) : HEq (eqToHom h ≫ f) f := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_pair_eq {C : Type*} [Category C] {a b c d : C}
    (h₁ : a = b) (h₂ : b = c) (m : c ⟶ d) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ m = eqToHom (h₁.trans h₂) ≫ m := by
  subst h₁; subst h₂; simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_rfl_conj' {C : Type*} [Category C] {a b : C}
    (ha : a = a) (hb : b = b) (m : a ⟶ b) :
    m = eqToHom ha ≫ m ≫ eqToHom hb := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_fmap_comp_align {C : Type*} [Category C]
    {a b c d e f g : C} (h1 : a = b) (h2 : b = c) (h3 : c = d)
    (m : d ⟶ e) (h4 : e = f) (h5 : f = e) (n : e ⟶ g) (h13 : a = d) :
    eqToHom h1 ≫ (eqToHom h2 ≫ eqToHom h3 ≫ m ≫ eqToHom h4) ≫ eqToHom h5 ≫ n =
      eqToHom h13 ≫ m ≫ n := by
  subst h1; subst h2; subst h3; subst h4
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_fmap_comp_align' {C : Type*} [Category C]
    {a b c d e f g : C} (h1 : a = b) (h2 : b = c) (h3 : c = d)
    (m : d ⟶ e) (h4 : e = f) (k : f ⟶ g) (h13 : a = d) :
    eqToHom h1 ≫ (eqToHom h2 ≫ eqToHom h3 ≫ m ≫ eqToHom h4) ≫ k =
      eqToHom h13 ≫ m ≫ eqToHom h4 ≫ k := by
  subst h1; subst h2; subst h3; subst h4
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma depHomotopy_eqToHom_app' {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {s t : DepSection A P} (h : s = t) (a : A) :
    (eqToHom h : s ⟶ t).app a = eqToHom (congrArg (fun u ↦ u.obj a) h) := by
  subst h; rfl

private lemma depSection_map_heq_eq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (b : DepSection Γ A) {x y : Γ} {p q : x ⟶ y} (h : p = q) :
    HEq (b.map p) (b.map q) := by
  subst h; rfl

/-- Composition with inverse on `A.map`: `(A.map p⁻¹).obj ((A.map p).obj u) = u`. -/
theorem gMap_comp_inv_obj {Γ : Grpd.{1, 1}} (A : Γ ⥤ Grpd.{1, 1}) {x y : Γ} (p : x ⟶ y)
    (u : A.obj x) : (A.map (Groupoid.inv p)).obj ((A.map p).obj u) = u := by
  rw [← grpd_map_comp_obj A p (Groupoid.inv p) u, Groupoid.comp_inv, grpd_map_id_obj]

private lemma gMap_comp_inv_map {Γ : Grpd.{1, 1}} (A : Γ ⥤ Grpd.{1, 1}) {x y : Γ} (p : x ⟶ y)
    {u v : A.obj x} (f : u ⟶ v) :
    (A.map (Groupoid.inv p)).map ((A.map p).map f) =
      eqToHom (gMap_comp_inv_obj A p u) ≫ f ≫ eqToHom (gMap_comp_inv_obj A p v).symm := by
  have h1 := (grpd_map_comp_map A p (Groupoid.inv p) f).symm
  have h2 : (A.map (p ≫ Groupoid.inv p)).map f =
      eqToHom (by rw [Groupoid.comp_inv, grpd_map_id_obj]) ≫ f ≫
      eqToHom (by rw [Groupoid.comp_inv, grpd_map_id_obj]) := by
    have hinv : p ≫ Groupoid.inv p = 𝟙 x := Groupoid.comp_inv p
    have h3 : ∀ {r : x ⟶ x} (hr : r = 𝟙 x) (e₁ : (A.map r).obj u = u) (e₂ : v = (A.map r).obj v),
        (A.map r).map f = eqToHom e₁ ≫ f ≫ eqToHom e₂ := by
      intro r hr e₁ e₂; subst hr; exact grpd_map_id_map A x f
    exact h3 hinv _ _
  have h4 : eqToHom (grpd_map_comp_obj A p (Groupoid.inv p) u).symm ≫
      (A.map (p ≫ Groupoid.inv p)).map f ≫
      eqToHom (grpd_map_comp_obj A p (Groupoid.inv p) v) =
      (A.map (Groupoid.inv p)).map ((A.map p).map f) := by
    rw [← h1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [← h4, h2]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Heterogeneous extensionality for `DepSection` across equal type families. -/
theorem depSection_heq_of_obj {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}} (hAB : A = B)
    (M : DepSection Γ A) (N : DepSection Γ B)
    (hobj : ∀ x, HEq (M.obj x) (N.obj x))
    (hmap : ∀ {x y} (p : x ⟶ y), HEq (M.map p) (N.map p)) : HEq M N := by
  subst hAB
  refine heq_of_eq (depSection_ext_eqToHom (fun x ↦ eq_of_heq (hobj x)) (fun {x y} p ↦ ?_))
  exact eq_of_heq ((hmap p).trans (eqToHom_conj_heq' _ _ (N.map p)).symm)

/-- Heterogeneous extensionality for `DepHomotopy` across equal type families and endpoints. -/
theorem depHomotopy_heq_of_app {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}} (hAB : A = B)
    {M₁ M₂ : DepSection Γ A} {N₁ N₂ : DepSection Γ B}
    (h1 : HEq M₁ N₁) (h2 : HEq M₂ N₂)
    (α : DepHomotopy M₁ M₂) (β : DepHomotopy N₁ N₂)
    (happ : ∀ x, HEq (α.app x) (β.app x)) : HEq α β := by
  subst hAB; cases h1; cases h2
  exact heq_of_eq (DepHomotopy.ext (funext fun x ↦ eq_of_heq (happ x)))

/-- Single-term substitution equivalence `⟨id, α⟩ : gSubSingle a₁ ⟶ gSubSingle a₂` in `𝒢`. -/
@[expose]
def gSubEqSingle {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {a₁ a₂ : DepSection Γ A}
    (α : DepHomotopy a₁ a₂) : gSubSingle a₁ ⟶ gSubSingle a₂ where
  app x := gVert (A := A) (α.app x)
  naturality {x y} p := by
    refine GrothendieckHom.ext ((Category.comp_id p).trans (Category.id_comp p).symm) ?_
    change HEq
      (eqToHom (grpd_map_comp_obj A p (𝟙 y) (a₁.obj x)) ≫
        (A.map (𝟙 y)).map (a₁.map p) ≫ eqToHom (grpd_map_id_obj A y (a₁.obj y)) ≫ α.app y)
      (eqToHom (grpd_map_comp_obj A (𝟙 x) p (a₁.obj x)) ≫
        (A.map p).map (eqToHom (grpd_map_id_obj A x (a₁.obj x)) ≫ α.app x) ≫ a₂.map p)
    have hL : eqToHom (grpd_map_comp_obj A p (𝟙 y) (a₁.obj x)) ≫
        (A.map (𝟙 y)).map (a₁.map p) ≫ eqToHom (grpd_map_id_obj A y (a₁.obj y)) ≫ α.app y =
        eqToHom (by rw [Category.comp_id]) ≫ a₁.map p ≫ α.app y := by
      rw [grpd_map_id_map A y (a₁.map p)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hR : eqToHom (grpd_map_comp_obj A (𝟙 x) p (a₁.obj x)) ≫
        (A.map p).map (eqToHom (grpd_map_id_obj A x (a₁.obj x)) ≫ α.app x) ≫ a₂.map p =
        eqToHom (by rw [Category.id_comp]) ≫ (A.map p).map (α.app x) ≫ a₂.map p := by
      rw [(A.map p).map_comp, gFunctor_map_eqToHom]
      simp only [Category.assoc, eqToHom_trans_assoc]
    rw [hL, hR, α.naturality p]
    have hdom : (A.map (p ≫ 𝟙 y)).obj (a₁.obj x) = (A.map (𝟙 x ≫ p)).obj (a₁.obj x) := by
      rw [Category.comp_id, Category.id_comp]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id])

private lemma gVert_id {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x : Γ} (a : A.obj x) :
    gVert (A := A) (𝟙 a) = 𝟙 (⟨x, a⟩ : gExt Γ A) :=
  GrothendieckHom.ext rfl (heq_of_eq (Category.comp_id _))

private lemma gVert_comp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x : Γ} {a₁ a₂ a₃ : A.obj x}
    (α : a₁ ⟶ a₂) (β : a₂ ⟶ a₃) :
    gVert (A := A) (α ≫ β) = gVert (A := A) α ≫ gVert (A := A) β := by
  refine GrothendieckHom.ext (Category.id_comp (𝟙 x)).symm ?_
  change HEq (eqToHom (grpd_map_id_obj A x a₁) ≫ α ≫ β)
    (eqToHom (grpd_map_comp_obj A (𝟙 x) (𝟙 x) a₁) ≫
      (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x a₁) ≫ α) ≫
      eqToHom (grpd_map_id_obj A x a₂) ≫ β)
  have hmap : (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x a₁) ≫ α) =
      eqToHom (congrArg (A.map (𝟙 x)).obj (grpd_map_id_obj A x a₁)) ≫
        (eqToHom (grpd_map_id_obj A x a₁) ≫ α ≫ eqToHom (grpd_map_id_obj A x a₂).symm) :=
    ((A.map (𝟙 x)).map_comp _ _).trans
      ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ _)).trans
        (congrArg (eqToHom _ ≫ ·) (grpd_map_id_map A x α)))
  have hR : eqToHom (grpd_map_comp_obj A (𝟙 x) (𝟙 x) a₁) ≫
      (A.map (𝟙 x)).map (eqToHom (grpd_map_id_obj A x a₁) ≫ α) ≫
      eqToHom (grpd_map_id_obj A x a₂) ≫ β =
      eqToHom (by rw [Category.id_comp, grpd_map_id_obj]) ≫ α ≫ β := by
    rw [hmap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hR]
  have hdom : (A.map (𝟙 x)).obj a₁ = (A.map (𝟙 x ≫ 𝟙 x)).obj a₁ := by rw [Category.id_comp]
  exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id])

/-- Horizontal-then-vertical factorization of any morphism `h : z₁ ⟶ z₂` in `gExt Γ A`. -/
theorem gHoriz_comp_gVert_hom {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {z₁ z₂ : gExt Γ A} (h : z₁ ⟶ z₂) :
    gHoriz (A := A) h.base z₁.snd ≫ gVert (A := A) h.fiber = h := by
  refine GrothendieckHom.ext (Category.comp_id h.base) ?_
  change HEq
    (eqToHom (grpd_map_comp_obj A h.base (𝟙 z₂.fst) z₁.snd) ≫
      (A.map (𝟙 z₂.fst)).map (𝟙 _) ≫ eqToHom (grpd_map_id_obj A z₂.fst _) ≫ h.fiber)
    h.fiber
  rw [(A.map (𝟙 z₂.fst)).map_id, Category.id_comp]
  have h1 : ∀ {u v : A.obj z₂.fst} (h1 : u = v) (h2 : v = (A.map h.base).obj z₁.snd),
      HEq (eqToHom h1 ≫ eqToHom h2 ≫ h.fiber) h.fiber := by
    intro u v h1 h2; subst h1; subst h2
    simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
  exact h1 (grpd_map_comp_obj A h.base (𝟙 z₂.fst) z₁.snd) (grpd_map_id_obj A z₂.fst _)

/-- Fiber morphism `z₁.snd ⟶ (A.map h.base⁻¹).obj z₂.snd` extracted from `h : z₁ ⟶ z₂`. -/
abbrev gHomFibMor {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {z₁ z₂ : gExt Γ A} (h : z₁ ⟶ z₂) :
    z₁.snd ⟶ (A.map (Groupoid.inv h.base)).obj z₂.snd :=
  eqToHom (gMap_comp_inv_obj A h.base z₁.snd).symm ≫ (A.map (Groupoid.inv h.base)).map h.fiber

/-- Vertical-then-base-lift factorization of any morphism `h : z₁ ⟶ z₂` in `gExt Γ A`. -/
theorem gVert_comp_gLiftBase_hom {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {z₁ z₂ : gExt Γ A} (h : z₁ ⟶ z₂) :
    gVert (A := A) (gHomFibMor h) ≫ gLiftBase (A := A) h.base z₂.snd = h := by
  refine GrothendieckHom.ext (Category.id_comp h.base) ?_
  change HEq
    (eqToHom (grpd_map_comp_obj A (𝟙 z₁.fst) h.base z₁.snd) ≫
      (A.map h.base).map (eqToHom (grpd_map_id_obj A z₁.fst z₁.snd) ≫
        eqToHom (gMap_comp_inv_obj A h.base z₁.snd).symm ≫
        (A.map (Groupoid.inv h.base)).map h.fiber) ≫
      eqToHom (grpd_map_inv_comp_obj' A h.base z₂.snd))
    h.fiber
  have hL : eqToHom (grpd_map_comp_obj A (𝟙 z₁.fst) h.base z₁.snd) ≫
      (A.map h.base).map (eqToHom (grpd_map_id_obj A z₁.fst z₁.snd) ≫
        eqToHom (gMap_comp_inv_obj A h.base z₁.snd).symm ≫
        (A.map (Groupoid.inv h.base)).map h.fiber) ≫
      eqToHom (grpd_map_inv_comp_obj' A h.base z₂.snd) =
      eqToHom (by rw [Category.id_comp]) ≫ h.fiber := by
    rw [(A.map h.base).map_comp, (A.map h.base).map_comp, gFunctor_map_eqToHom,
      gFunctor_map_eqToHom, grpd_map_inv_comp_map' A h.base h.fiber]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hL]
  exact eqToHom_left_heq _ h.fiber

/-- Functorial factorization of `B.map h` via vertical fiber and base lift in `𝒢`. -/
theorem gMap_hom_eq_vert_lift {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (B : gExt Γ A ⥤ Grpd.{1, 1}) {z₁ z₂ : gExt Γ A} (h : z₁ ⟶ z₂) :
    (gFiber B z₁.fst).map (gHomFibMor h) ⋙ B.map (gLiftBase h.base z₂.snd) = B.map h :=
  (B.map_comp (gVert (gHomFibMor h)) (gLiftBase h.base z₂.snd)).symm.trans
    (congrArg B.map (gVert_comp_gLiftBase_hom h))

/-- Functorial factorization of `B.map h` via horizontal lift and vertical fiber in `𝒢`. -/
theorem gMap_hom_eq_horiz_vert {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    (B : gExt Γ A ⥤ Grpd.{1, 1}) {z₁ z₂ : gExt Γ A} (h : z₁ ⟶ z₂) :
    B.map (gHoriz h.base z₁.snd) ⋙ (gFiber B z₂.fst).map h.fiber = B.map h :=
  (B.map_comp (gHoriz h.base z₁.snd) (gVert h.fiber)).symm.trans
    (congrArg B.map (gHoriz_comp_gVert_hom h))

private lemma grothendieckHom_eqToHom_base' {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {u v : gExt A P} (h : u = v) :
    (eqToHom h : u ⟶ v).base = eqToHom (congrArg GrothendieckObj.fst h) := by
  subst h; rfl

private lemma gHomFibMor_comp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {z₁ z₂ z₃ : gExt Γ A} (h₁ : z₁ ⟶ z₂) (h₂ : z₂ ⟶ z₃) :
    gHomFibMor (h₁ ≫ h₂) =
      gHomFibMor h₁ ≫ (A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂) ≫
        eqToHom (Eq.symm (by
          change (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).obj z₃.snd =
            (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)
          rw [grpd_inv_comp_eq, grpd_map_comp_obj])) := by
  have he1 : (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).obj
        ((A.map (h₁.base ≫ h₂.base)).obj z₁.snd) =
      (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj
        ((A.map (h₁.base ≫ h₂.base)).obj z₁.snd)) := by
    rw [grpd_inv_comp_eq, grpd_map_comp_obj]
  have he2 : (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).obj z₃.snd =
      (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd) := by
    rw [grpd_inv_comp_eq, grpd_map_comp_obj]
  have h1 : (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).map (h₁ ≫ h₂).fiber =
      eqToHom he1 ≫
      (A.map (Groupoid.inv h₁.base)).map ((A.map (Groupoid.inv h₂.base)).map (h₁ ≫ h₂).fiber) ≫
      eqToHom he2.symm := by
    have hinv := grpd_inv_comp_eq h₁.base h₂.base
    have h3 : ∀ {r : z₃.fst ⟶ z₁.fst} (hr : r = Groupoid.inv h₂.base ≫ Groupoid.inv h₁.base)
        (e₁ : (A.map r).obj ((A.map (h₁.base ≫ h₂.base)).obj z₁.snd) =
          (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj
            ((A.map (h₁.base ≫ h₂.base)).obj z₁.snd)))
        (e₂ : (A.map r).obj z₃.snd =
          (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)),
        (A.map r).map (h₁ ≫ h₂).fiber = eqToHom e₁ ≫
          (A.map (Groupoid.inv h₁.base)).map
            ((A.map (Groupoid.inv h₂.base)).map (h₁ ≫ h₂).fiber) ≫
          eqToHom e₂.symm := by
      intro r hr e₁ e₂; subst hr
      exact grpd_map_comp_map A (Groupoid.inv h₂.base) (Groupoid.inv h₁.base) _
    exact h3 hinv he1 he2
  change eqToHom _ ≫ (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).map (h₁ ≫ h₂).fiber = _
  rw [h1]
  change eqToHom _ ≫ eqToHom he1 ≫
    (A.map (Groupoid.inv h₁.base)).map ((A.map (Groupoid.inv h₂.base)).map
      (eqToHom (grpd_map_comp_obj A h₁.base h₂.base z₁.snd) ≫
        (A.map h₂.base).map h₁.fiber ≫ h₂.fiber)) ≫ eqToHom he2.symm = _
  rw [(A.map (Groupoid.inv h₂.base)).map_comp, (A.map (Groupoid.inv h₂.base)).map_comp,
    gFunctor_map_eqToHom, gMap_comp_inv_map A h₂.base h₁.fiber]
  simp only [gHomFibMor, Functor.map_comp, gFunctor_map_eqToHom, Category.assoc,
    eqToHom_trans_assoc]
  exact eqToHom_pair_eq _ _ _

/-! ### `Π`-Type Operations via the Currying Adjunction (`gLam`, `gWkApp`, `gApp`) -/

/-- Pointwise section of `gLam b` at `x : Γ`. -/
@[expose]
def gLamObj {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) (x : Γ) : DepSection (A.obj x) (gFiber B x) where
  obj a := b.obj ⟨x, a⟩
  map α := b.map (gVert α)
  map_id a := by
    have h1 := depSection_map_heq_eq b (gVert_id (A := A) a)
    have h2 : HEq (b.map (𝟙 (⟨x, a⟩ : gExt Γ A)))
        (eqToHom (grpd_map_id_obj B ⟨x, a⟩ (b.obj ⟨x, a⟩))) :=
      heq_of_eq (b.map_id (⟨x, a⟩ : gExt Γ A))
    have h3 : HEq (eqToHom (grpd_map_id_obj B ⟨x, a⟩ (b.obj ⟨x, a⟩)))
        (eqToHom (grpd_map_id_obj (gFiber B x) a (b.obj ⟨x, a⟩))) := by
      have hdom : (B.map (𝟙 (⟨x, a⟩ : gExt Γ A))).obj (b.obj ⟨x, a⟩) =
          ((gFiber B x).map (𝟙 a)).obj (b.obj ⟨x, a⟩) := by
        change (B.map (𝟙 (⟨x, a⟩ : gExt Γ A))).obj (b.obj ⟨x, a⟩) =
          (B.map (gVert (A := A) (𝟙 a))).obj (b.obj ⟨x, a⟩)
        rw [gVert_id (A := A) a]
      have haux : ∀ {u₁ u₂ v : B.obj ⟨x, a⟩} (hu : u₁ = u₂) (e₁ : u₁ = v) (e₂ : u₂ = v),
          HEq (eqToHom e₁) (eqToHom e₂) := fun hu _ _ ↦ by subst hu; rfl
      exact haux hdom _ _
    exact eq_of_heq (h1.trans (h2.trans h3))
  map_comp {a₁ a₂ a₃} α β := by
    have h1 := depSection_map_heq_eq b (gVert_comp (A := A) α β)
    have h2 := b.map_comp (gVert (A := A) α) (gVert (A := A) β)
    exact eq_of_heq (h1.trans ((heq_of_eq h2).trans
      ((eqToHom_left_heq _ _).trans (eqToHom_left_heq _ _).symm)))

/-- Morphism action of `gLam b` on `p : x ⟶ y` in `𝒢`. -/
@[expose]
def gLamMap {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) {x y : Γ} (p : x ⟶ y) :
    ((gPi A B).map p).obj (gLamObj b x) ⟶ gLamObj b y where
  app a := b.map (gLiftBase p a)
  naturality {a₁ a₂} β := by
    change ((gFiber B y).map β).map (b.map (gLiftBase p a₁)) ≫ b.map (gVert β) =
      (eqToHom _ ≫ (B.map (gLiftBase p a₂)).map (b.map (gVert ((A.map (Groupoid.inv p)).map β)))) ≫
      b.map (gLiftBase p a₂)
    have hL : ((gFiber B y).map β).map (b.map (gLiftBase p a₁)) ≫ b.map (gVert β) =
        eqToHom (grpd_map_comp_obj B (gLiftBase p a₁) (gVert (A := A) β) _).symm ≫
          b.map (gLiftBase p a₁ ≫ gVert β) := by
      have hc := b.map_comp (gLiftBase p a₁) (gVert (A := A) β)
      exact eq_of_heq ((eqToHom_left_heq _ _).symm.trans
        ((heq_of_eq hc.symm).trans (eqToHom_left_heq _ _).symm))
    have hR : (B.map (gLiftBase p a₂)).map (b.map (gVert ((A.map (Groupoid.inv p)).map β))) ≫
          b.map (gLiftBase p a₂) =
        eqToHom (grpd_map_comp_obj B
          (gVert (A := A) ((A.map (Groupoid.inv p)).map β)) (gLiftBase p a₂) _).symm ≫
          b.map (gVert ((A.map (Groupoid.inv p)).map β) ≫ gLiftBase p a₂) := by
      have hc := b.map_comp (gVert (A := A) ((A.map (Groupoid.inv p)).map β)) (gLiftBase p a₂)
      exact eq_of_heq ((eqToHom_left_heq _ _).symm.trans
        ((heq_of_eq hc.symm).trans (eqToHom_left_heq _ _).symm))
    have hnat := depSection_map_heq_eq b (gLiftBase_naturality (A := A) p β)
    exact eq_of_heq ((heq_of_eq hL).trans
      ((eqToHom_left_heq _ _).trans
        (hnat.trans ((eqToHom_left_heq _ _).symm.trans
          ((heq_of_eq hR.symm).trans
            ((eqToHom_left_heq _ _).symm.trans (heq_of_eq (Category.assoc _ _ _).symm)))))))

/-- Lambda abstraction `λ(x : A). b` in `𝒢`. -/
@[expose]
def gLam {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) : DepSection Γ (gPi A B) where
  obj x := gLamObj b x
  map p := gLamMap b p
  map_id x := by
    apply DepHomotopy.ext; funext a
    have hha : (A.map (Groupoid.inv (𝟙 x))).obj a = a := by rw [grpd_inv_id, grpd_map_id_obj]
    have hbm : ∀ {z₁ z₂ : gExt Γ A} (h : z₁ = z₂) (f : z₁ ⟶ z₂) (hf : f = eqToHom h),
        ∃ e, b.map f = eqToHom e := by
      intro z₁ z₂ h f hf; subst hf; subst h
      exact ⟨_, (eq_of_heq (depSection_map_heq_eq b (eqToHom_refl z₁ rfl))).trans (b.map_id z₁)⟩
    have ⟨e, he⟩ := hbm (congrArg (GrothendieckObj.mk x) hha) (gLiftBase (𝟙 x) a)
      (gLiftBase_id x a)
    exact he.trans (depHomotopy_eqToHom_app' (grpd_map_id_obj (gPi A B) x (gLamObj b x)) a).symm
  map_comp {x y z} p q := by
    apply DepHomotopy.ext; funext a
    have ha : (A.map (Groupoid.inv (p ≫ q))).obj a =
        (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a) := by
      rw [grpd_inv_comp_eq, grpd_map_comp_obj]
    have hbm : ∀ {w₁ w₂ w₃ w₄ : gExt Γ A} (h : w₁ = w₂) (r : w₂ ⟶ w₃) (s : w₃ ⟶ w₄)
        (f : w₁ ⟶ w₄) (hf : f = eqToHom h ≫ r ≫ s),
        HEq (b.map f) ((B.map s).map (b.map r) ≫ b.map s) := by
      intro w₁ w₂ w₃ w₄ h r s f hf; subst hf; subst h
      rw [eqToHom_refl, Category.id_comp, b.map_comp]
      exact eqToHom_left_heq _ _
    have hL := hbm (congrArg (GrothendieckObj.mk x) ha)
      (gLiftBase p ((A.map (Groupoid.inv q)).obj a)) (gLiftBase q a) (gLiftBase (p ≫ q) a)
      (gLiftBase_comp p q a)
    have hR : ∀ {s t : DepSection (A.obj z) (gFiber B z)} (h : s = t)
        {u : DepSection (A.obj z) (gFiber B z)} (k : t ⟶ u),
        HEq ((eqToHom h ≫ k : s ⟶ u).app a) (k.app a) := by
      intro s t h u k; subst h
      have hid : eqToHom (rfl : s = s) ≫ k = k :=
        (congrArg (· ≫ k) (eqToHom_refl s rfl)).trans (Category.id_comp k)
      exact heq_of_eq (congrArg (fun γ : s ⟶ u ↦ γ.app a) hid)
    exact eq_of_heq (hL.trans (hR (grpd_map_comp_obj (gPi A B) p q (gLamObj b x))
      (((gPi A B).map q).map (gLamMap b p) ≫ gLamMap b q)).symm)

/-- Uncurrying / weakened application `app (f[p]) q : DepSection (gExt Γ A) B` in `𝒢`. -/
@[expose]
def gWkApp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) : DepSection (gExt Γ A) B where
  obj z := (f.obj z.fst).obj z.snd
  map {z₁ z₂} h :=
    eqToHom (congrArg (fun F : B.obj z₁ ⥤ B.obj z₂ ↦ F.obj ((f.obj z₁.fst).obj z₁.snd))
      (gMap_hom_eq_vert_lift B h).symm) ≫
    (B.map (gLiftBase h.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h)) ≫
    (f.map h.base).app z₂.snd
  map_id z := by
    have hz : z.snd = (A.map (Groupoid.inv (𝟙 z.fst))).obj z.snd := by
      rw [grpd_inv_id, grpd_map_id_obj]
    have hk : gHomFibMor (𝟙 z) = eqToHom hz := by
      change eqToHom _ ≫ (A.map (Groupoid.inv (𝟙 z.fst))).map
        (eqToHom (grpd_map_id_obj A z.fst z.snd)) = _
      have h1 : ∀ {r : z.fst ⟶ z.fst} (hr : r = 𝟙 z.fst) (u v : A.obj z.fst) (huv : u = v)
          (h1 : z.snd = (A.map r).obj u),
          eqToHom h1 ≫ (A.map r).map (eqToHom huv) =
            eqToHom (by subst hr; subst huv; exact h1) := by
        intro r hr u v huv h1; subst hr; subst huv
        rw [gFunctor_map_eqToHom]
        simp only [eqToHom_trans]
      exact h1 (grpd_inv_id z.fst) _ _ _ _
    have hsm : ∃ e, (f.obj z.fst).map (gHomFibMor (𝟙 z)) = eqToHom e := by
      have h1 : ∀ {u : A.obj z.fst} (hu : z.snd = u) (k : z.snd ⟶ u) (hk : k = eqToHom hu),
          ∃ e, (f.obj z.fst).map k = eqToHom e := by
        intro u hu k hk; subst hk; subst hu
        exact ⟨_, (eq_of_heq (depSection_map_heq_eq (f.obj z.fst) (eqToHom_refl _ rfl))).trans
          ((f.obj z.fst).map_id _)⟩
      exact h1 hz (gHomFibMor (𝟙 z)) hk
    have ⟨e₁, he₁⟩ := hsm
    have hf1 : (f.map (𝟙 z.fst)).app z.snd =
        eqToHom (congrArg (fun u : DepSection (A.obj z.fst) (gFiber B z.fst) ↦ u.obj z.snd)
          (grpd_map_id_obj (gPi A B) z.fst (f.obj z.fst))) :=
      (congrArg (fun α : ((gPi A B).map (𝟙 z.fst)).obj (f.obj z.fst) ⟶ f.obj z.fst ↦
        α.app z.snd) (f.map_id z.fst)).trans (depHomotopy_eqToHom_app' _ z.snd)
    have hL : (B.map (gLiftBase (𝟙 z.fst) z.snd)).map ((f.obj z.fst).map (gHomFibMor (𝟙 z))) =
        eqToHom _ :=
      (congrArg (B.map (gLiftBase (𝟙 z.fst) z.snd)).map he₁).trans (gFunctor_map_eqToHom _ e₁)
    change eqToHom _ ≫ (B.map (gLiftBase (𝟙 z.fst) z.snd)).map
      ((f.obj z.fst).map (gHomFibMor (𝟙 z))) ≫ (f.map (𝟙 z.fst)).app z.snd = _
    have hthree : ∀ {a b c d : B.obj z} (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d),
        eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 = eqToHom h4 := fun h1 h2 h3 _ ↦ by
      subst h1; subst h2; subst h3; simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (eqToHom _ ≫ ·) (congrArg₂ (· ≫ ·) hL hf1)).trans (hthree _ _ _ _)
  map_comp {z₁ z₂ z₃} h₁ h₂ := by
    have hha : (A.map (Groupoid.inv (h₁.base ≫ h₂.base))).obj z₃.snd =
        (A.map (Groupoid.inv h₁.base)).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd) := by
      rw [grpd_inv_comp_eq, grpd_map_comp_obj]
    have hf_comp : (f.map (h₁.base ≫ h₂.base)).app z₃.snd =
        eqToHom (congrArg (fun u : DepSection (A.obj z₃.fst) (gFiber B z₃.fst) ↦ u.obj z₃.snd)
          (grpd_map_comp_obj (gPi A B) h₁.base h₂.base (f.obj z₁.fst))) ≫
        (B.map (gLiftBase h₂.base z₃.snd)).map
          ((f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)) ≫
        (f.map h₂.base).app z₃.snd := by
      have h1 := congrArg (fun α : ((gPi A B).map (h₁.base ≫ h₂.base)).obj (f.obj z₁.fst) ⟶
          f.obj z₃.fst ↦ α.app z₃.snd) (f.map_comp h₁.base h₂.base)
      refine h1.trans ?_
      have h2 : ∀ {s t u : DepSection (A.obj z₃.fst) (gFiber B z₃.fst)} (h : s = t) (k : t ⟶ u),
          (eqToHom h ≫ k : s ⟶ u).app z₃.snd =
          eqToHom (congrArg (fun w ↦ w.obj z₃.snd) h) ≫ k.app z₃.snd := fun h k ↦ by
        subst h; simp only [eqToHom_refl, Category.id_comp]
      exact h2 (grpd_map_comp_obj (gPi A B) h₁.base h₂.base (f.obj z₁.fst)) _
    have hfx_comp : HEq ((f.obj z₁.fst).map (gHomFibMor (h₁ ≫ h₂)))
        (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
          ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
        (f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))) := by
      have h1 : ∀ {u v : A.obj z₁.fst} (huv : u = v)
          (k₁ : z₁.snd ⟶ (A.map (Groupoid.inv h₁.base)).obj z₂.snd)
          (k₂ : (A.map (Groupoid.inv h₁.base)).obj z₂.snd ⟶ v)
          (k : z₁.snd ⟶ u) (hk : k = k₁ ≫ k₂ ≫ eqToHom huv.symm),
          HEq ((f.obj z₁.fst).map k)
            (((gFiber B z₁.fst).map k₂).map ((f.obj z₁.fst).map k₁) ≫ (f.obj z₁.fst).map k₂) := by
        intro u v huv k₁ k₂ k hk; subst huv; subst hk
        rw [eqToHom_refl, Category.comp_id, (f.obj z₁.fst).map_comp]
        exact eqToHom_left_heq _ _
      exact h1 hha (gHomFibMor h₁) ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))
        (gHomFibMor (h₁ ≫ h₂)) (gHomFibMor_comp h₁ h₂)
    have hL1 : HEq
        ((B.map (gLiftBase (h₁.base ≫ h₂.base) z₃.snd)).map
          ((f.obj z₁.fst).map (gHomFibMor (h₁ ≫ h₂))))
        ((B.map (gLiftBase h₂.base z₃.snd)).map
          ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
              ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))))) := by
      have hgen : ∀ {w₁ w₂ w₃ w₄ : gExt Γ A} (h : w₁ = w₂) (r : w₂ ⟶ w₃) (s : w₃ ⟶ w₄)
          (g : w₁ ⟶ w₄) (hg : g = eqToHom h ≫ r ≫ s)
          {u₁ u₂ : B.obj w₁} {v₁ v₂ : B.obj w₂} (m₁ : u₁ ⟶ u₂) (m₂ : v₁ ⟶ v₂)
          (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂) (hm : HEq m₁ m₂),
          HEq ((B.map g).map m₁) ((B.map s).map ((B.map r).map m₂)) := by
        intro w₁ w₂ w₃ w₄ h r s g hg u₁ u₂ v₁ v₂ m₁ m₂ hu₁ hu₂ hm
        subst hg; subst h; cases hu₁; cases hu₂; cases hm
        rw [eqToHom_refl, Category.id_comp]
        have hcomp : B.map (r ≫ s) = B.map r ⋙ B.map s := by rw [B.map_comp, Grpd.comp_eq_comp]
        rw [gFunctor_eq_map hcomp]
        exact eqToHom_conj_heq' _ _ ((B.map s).map ((B.map r).map m₁))
      refine hgen (congrArg (GrothendieckObj.mk z₁.fst) hha)
        (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))
        (gLiftBase h₂.base z₃.snd) (gLiftBase (h₁.base ≫ h₂.base) z₃.snd)
        (gLiftBase_comp h₁.base h₂.base z₃.snd) _ _ ?_ ?_ hfx_comp
      · have h2 : ∀ {u v : A.obj z₁.fst} (huv : u = v)
            (k₁ : z₁.snd ⟶ (A.map (Groupoid.inv h₁.base)).obj z₂.snd)
            (k₂ : (A.map (Groupoid.inv h₁.base)).obj z₂.snd ⟶ v)
            (k : z₁.snd ⟶ u) (hk : k = k₁ ≫ k₂ ≫ eqToHom huv.symm),
            HEq (((gFiber B z₁.fst).map k).obj ((f.obj z₁.fst).obj z₁.snd))
              (((gFiber B z₁.fst).map k₂).obj
                (((gFiber B z₁.fst).map k₁).obj ((f.obj z₁.fst).obj z₁.snd))) := by
          intro u v huv k₁ k₂ k hk; subst huv; subst hk
          rw [eqToHom_refl, Category.comp_id, grpd_map_comp_obj]
        exact h2 hha (gHomFibMor h₁) ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))
          (gHomFibMor (h₁ ≫ h₂)) (gHomFibMor_comp h₁ h₂)
      · have h3 : ∀ {u v : A.obj z₁.fst} (huv : u = v),
            HEq ((f.obj z₁.fst).obj u) ((f.obj z₁.fst).obj v) := fun huv ↦ by subst huv; rfl
        exact h3 hha
    have hL2 : HEq
        (eqToHom (congrArg (fun F : B.obj z₁ ⥤ B.obj z₃ ↦ F.obj ((f.obj z₁.fst).obj z₁.snd))
          (gMap_hom_eq_vert_lift B (h₁ ≫ h₂)).symm) ≫
        (B.map (gLiftBase (h₁.base ≫ h₂.base) z₃.snd)).map
          ((f.obj z₁.fst).map (gHomFibMor (h₁ ≫ h₂))) ≫
        (f.map (h₁.base ≫ h₂.base)).app z₃.snd)
        ((B.map (gLiftBase h₂.base z₃.snd)).map
          ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
              ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
          (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))) ≫
          (f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)) ≫
        (f.map h₂.base).app z₃.snd) := by
      have hmid_eq : (B.map (gLiftBase (h₁.base ≫ h₂.base) z₃.snd)).obj
            ((f.obj z₁.fst).obj ((A.map (Groupoid.inv (h₁.base ≫ h₂.base))).obj z₃.snd)) =
          (B.map (gLiftBase h₂.base z₃.snd)).obj
            ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).obj
              ((f.obj z₁.fst).obj ((A.map (Groupoid.inv h₁.base)).obj
                ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)))) :=
        congrArg (fun u : DepSection (A.obj z₃.fst) (gFiber B z₃.fst) ↦ u.obj z₃.snd)
          (grpd_map_comp_obj (gPi A B) h₁.base h₂.base (f.obj z₁.fst))
      have hRcomp : (B.map (gLiftBase h₂.base z₃.snd)).map
            ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
              (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
                ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
              (f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂)))) ≫
          (B.map (gLiftBase h₂.base z₃.snd)).map
            ((f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)) ≫
          (f.map h₂.base).app z₃.snd =
          (B.map (gLiftBase h₂.base z₃.snd)).map
            ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
              (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
                ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
            (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
              ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))) ≫
            (f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)) ≫
          (f.map h₂.base).app z₃.snd := by
        have hmc1 :=
          (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map_comp
          (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
            ((f.obj z₁.fst).map (gHomFibMor h₁)))
          ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂)))
        have hmc2 := (B.map (gLiftBase h₂.base z₃.snd)).map_comp
          ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
              ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
          (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))))
          ((f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))
        exact (congrArg (fun k ↦ (B.map (gLiftBase h₂.base z₃.snd)).map k ≫ _) hmc1).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (f.map h₂.base).app z₃.snd) hmc2.symm).trans
              (congrArg (fun k ↦ (B.map (gLiftBase h₂.base z₃.snd)).map k ≫ _)
                (Category.assoc _ _ _))))
      have hcombine : ∀ {x₁ x₂ y₁ y₂ w : B.obj z₃} (hy : y₁ = y₂)
          (u₁ : x₁ ⟶ y₁) (u₂ : x₂ ⟶ y₂) (v : y₂ ⟶ w) (hx : x₁ = x₂) (hu : HEq u₁ u₂),
          HEq (u₁ ≫ eqToHom hy ≫ v) (u₂ ≫ v) := by
        intro x₁ x₂ y₁ y₂ w hy u₁ u₂ v hx hu
        subst hy; subst hx; cases hu
        simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
      refine (eqToHom_left_heq _ _).trans ?_
      refine HEq.trans ?_ (heq_of_eq hRcomp)
      rw [hf_comp]
      refine hcombine hmid_eq _ _ _ ?_ hL1
      exact congrArg (fun F : B.obj z₁ ⥤ B.obj z₃ ↦ F.obj ((f.obj z₁.fst).obj z₁.snd))
        ((gMap_hom_eq_vert_lift B (h₁ ≫ h₂)).trans
          ((B.map_comp h₁ h₂).trans
            ((congrArg (· ⋙ _) (gMap_hom_eq_vert_lift B h₁).symm).trans
              ((congrArg (_ ⋙ ·) (gMap_hom_eq_vert_lift B h₂).symm).trans
                ((Functor.assoc _ _ _).trans
                  ((congrArg (fun F ↦ (gFiber B z₁.fst).map (gHomFibMor h₁) ⋙ F)
                    ((Functor.assoc _ _ _).symm.trans
                      (congrArg (· ⋙ _) (gPi_lift_comm B h₁.base (gHomFibMor h₂))))).trans
                    ((Functor.assoc _ _ _).symm.trans
                      (congrArg (· ⋙ _) (Functor.assoc _ _ _).symm))))))))
    have hnat := (f.map h₁.base).naturality (gHomFibMor h₂)
    have hswap := gFunctor_eq_map (gPi_lift_comm B h₁.base (gHomFibMor h₂))
      ((f.obj z₁.fst).map (gHomFibMor h₁))
    have hmid_nat : HEq
        ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
              ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
          (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))) ≫
          (f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))
        (((gFiber B z₂.fst).map (gHomFibMor h₂)).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) ≫
          (f.obj z₂.fst).map (gHomFibMor h₂)) := by
      have h1 : ((gFiber B z₂.fst).map (gHomFibMor h₂)).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) ≫
          (f.obj z₂.fst).map (gHomFibMor h₂) =
          ((gFiber B z₂.fst).map (gHomFibMor h₂)).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
          (eqToHom (congrArg
              (fun F : B.obj ⟨z₁.fst, (A.map (Groupoid.inv h₁.base)).obj z₂.snd⟩ ⥤
                B.obj ⟨z₂.fst, (A.map (Groupoid.inv h₂.base)).obj z₃.snd⟩ ↦
                F.obj ((f.obj z₁.fst).obj ((A.map (Groupoid.inv h₁.base)).obj z₂.snd)))
              (gPi_lift_comm B h₁.base (gHomFibMor h₂))) ≫
            (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂)))) ≫
          (f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd) :=
        (congrArg (· ≫ (f.obj z₂.fst).map (gHomFibMor h₂))
          (((gFiber B z₂.fst).map (gHomFibMor h₂)).map_comp _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat))
      have halign : ∀ {u₁ u₂ v₁ v₂ w₁ w₂ :
            B.obj ⟨z₂.fst, (A.map (Groupoid.inv h₂.base)).obj z₃.snd⟩}
          (e1 : u₁ = u₂) (m₁ : u₂ ⟶ v₁) (e2 : v₁ = v₂) (e3 : v₂ = v₁)
          (m₂ : v₁ ⟶ w₁) (m₃ : w₁ ⟶ w₂),
          HEq (m₁ ≫ m₂ ≫ m₃) ((eqToHom e1 ≫ m₁ ≫ eqToHom e2) ≫ (eqToHom e3 ≫ m₂) ≫ m₃) := by
        intro u₁ u₂ v₁ v₂ w₁ w₂ e1 m₁ e2 e3 m₂ m₃; subst e1; subst e2
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]
      exact (halign _ _ _ _ _ _).trans
        (heq_of_eq ((congrArg (· ≫ _) hswap.symm).trans h1.symm))
    have hstep3 : HEq
        ((B.map (gLiftBase h₂.base z₃.snd)).map
          ((B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            (((gFiber B z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))).map
              ((f.obj z₁.fst).map (gHomFibMor h₁))) ≫
          (B.map (gLiftBase h₁.base ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))).map
            ((f.obj z₁.fst).map ((A.map (Groupoid.inv h₁.base)).map (gHomFibMor h₂))) ≫
          (f.map h₁.base).app ((A.map (Groupoid.inv h₂.base)).obj z₃.snd)) ≫
        (f.map h₂.base).app z₃.snd)
        ((B.map h₂).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) ≫
          eqToHom (congrArg (fun F : B.obj z₂ ⥤ B.obj z₃ ↦ F.obj ((f.obj z₂.fst).obj z₂.snd))
            (gMap_hom_eq_vert_lift B h₂).symm) ≫
          (B.map (gLiftBase h₂.base z₃.snd)).map ((f.obj z₂.fst).map (gHomFibMor h₂)) ≫
          (f.map h₂.base).app z₃.snd) := by
      have hcong : ∀ {u₁ u₂ : B.obj ⟨z₂.fst, (A.map (Groupoid.inv h₂.base)).obj z₃.snd⟩}
          (hu : u₁ = u₂)
          (m₁ : u₁ ⟶ (f.obj z₂.fst).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))
          (m₂ : u₂ ⟶ (f.obj z₂.fst).obj ((A.map (Groupoid.inv h₂.base)).obj z₃.snd))
          (hm : HEq m₁ m₂),
          HEq ((B.map (gLiftBase h₂.base z₃.snd)).map m₁ ≫ (f.map h₂.base).app z₃.snd)
            ((B.map (gLiftBase h₂.base z₃.snd)).map m₂ ≫ (f.map h₂.base).app z₃.snd) := by
        intro u₁ u₂ hu m₁ m₂ hm; subst hu; cases hm; rfl
      refine HEq.trans (hcong ?_ _ _ hmid_nat) ?_
      · exact congrArg (fun F : B.obj z₁ ⥤
            B.obj ⟨z₂.fst, (A.map (Groupoid.inv h₂.base)).obj z₃.snd⟩ ↦
            F.obj ((f.obj z₁.fst).obj z₁.snd))
          (congrArg ((gFiber B z₁.fst).map (gHomFibMor h₁) ⋙ ·)
            (gPi_lift_comm B h₁.base (gHomFibMor h₂)).symm)
      · have hmap := (B.map (gLiftBase h₂.base z₃.snd)).map_comp
          (((gFiber B z₂.fst).map (gHomFibMor h₂)).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
              (f.map h₁.base).app z₂.snd))
          ((f.obj z₂.fst).map (gHomFibMor h₂))
        have hcomp := gFunctor_eq_map (gMap_hom_eq_vert_lift B h₂)
          ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd)
        have h1 : (B.map (gLiftBase h₂.base z₃.snd)).map
              (((gFiber B z₂.fst).map (gHomFibMor h₂)).map
                ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
                  (f.map h₁.base).app z₂.snd) ≫
                (f.obj z₂.fst).map (gHomFibMor h₂)) ≫ (f.map h₂.base).app z₃.snd =
            (eqToHom _ ≫ (B.map h₂).map
              ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
                (f.map h₁.base).app z₂.snd) ≫ eqToHom _) ≫
            (B.map (gLiftBase h₂.base z₃.snd)).map ((f.obj z₂.fst).map (gHomFibMor h₂)) ≫
            (f.map h₂.base).app z₃.snd :=
          (congrArg (· ≫ (f.map h₂.base).app z₃.snd) hmap).trans
            ((Category.assoc _ _ _).trans (congrArg (· ≫ _) hcomp))
        refine (heq_of_eq h1).trans ?_
        have h2 : ∀ {a b c d e : B.obj z₃} (e1 : a = b) (m : b ⟶ c) (e2 : c = d) (n : d ⟶ e),
            HEq ((eqToHom e1 ≫ m ≫ eqToHom e2) ≫ n) (m ≫ eqToHom e2 ≫ n) := by
          intro a b c d e e1 m e2 n; subst e1; subst e2
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]
        exact h2 _ _ _ _
    have hR : HEq
        ((B.map h₂).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) ≫
          eqToHom (congrArg (fun F : B.obj z₂ ⥤ B.obj z₃ ↦ F.obj ((f.obj z₂.fst).obj z₂.snd))
            (gMap_hom_eq_vert_lift B h₂).symm) ≫
          (B.map (gLiftBase h₂.base z₃.snd)).map ((f.obj z₂.fst).map (gHomFibMor h₂)) ≫
          (f.map h₂.base).app z₃.snd)
        (eqToHom (grpd_map_comp_obj B h₁ h₂ ((f.obj z₁.fst).obj z₁.snd)) ≫
          (B.map h₂).map
            (eqToHom (congrArg (fun F : B.obj z₁ ⥤ B.obj z₂ ↦ F.obj ((f.obj z₁.fst).obj z₁.snd))
              (gMap_hom_eq_vert_lift B h₁).symm) ≫
            (B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) ≫
          eqToHom (congrArg (fun F : B.obj z₂ ⥤ B.obj z₃ ↦ F.obj ((f.obj z₂.fst).obj z₂.snd))
            (gMap_hom_eq_vert_lift B h₂).symm) ≫
          (B.map (gLiftBase h₂.base z₃.snd)).map ((f.obj z₂.fst).map (gHomFibMor h₂)) ≫
          (f.map h₂.base).app z₃.snd) := by
      have hmap_eq : (B.map h₂).map
            (eqToHom (congrArg (fun F : B.obj z₁ ⥤ B.obj z₂ ↦ F.obj ((f.obj z₁.fst).obj z₁.snd))
              (gMap_hom_eq_vert_lift B h₁).symm) ≫
            (B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) =
          eqToHom _ ≫ (B.map h₂).map
            ((B.map (gLiftBase h₁.base z₂.snd)).map ((f.obj z₁.fst).map (gHomFibMor h₁)) ≫
            (f.map h₁.base).app z₂.snd) :=
        ((B.map h₂).map_comp _ _).trans (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      have halign : ∀ {u₁ u₂ u₃ v w : B.obj z₃}
          (e₁ : u₁ = u₂) (e₂ : u₂ = u₃) (m : u₃ ⟶ v) (n : v ⟶ w),
          HEq (m ≫ n) (eqToHom e₁ ≫ (eqToHom e₂ ≫ m) ≫ n) := by
        intro u₁ u₂ u₃ v w e₁ e₂ m n; subst e₁; subst e₂
        simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
      rw [hmap_eq]
      exact halign _ _ _ _
    exact eq_of_heq (hL2.trans (hstep3.trans hR))

/-- Evaluation of `(gWkApp f).map` on vertical morphisms `gVert β`. -/
theorem gWkApp_map_vert {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) {x : Γ} {a₁ a₂ : A.obj x} (β : a₁ ⟶ a₂) :
    (gWkApp f).map (gVert (A := A) β) = (f.obj x).map β := by
  have ha₁ : (A.map (Groupoid.inv (𝟙 x))).obj a₁ = a₁ := by rw [grpd_inv_id, grpd_map_id_obj]
  have ha₂ : (A.map (Groupoid.inv (𝟙 x))).obj a₂ = a₂ := by rw [grpd_inv_id, grpd_map_id_obj]
  have hk : gHomFibMor (gVert (A := A) β) = β ≫ eqToHom ha₂.symm := by
    change eqToHom _ ≫ (A.map (Groupoid.inv (𝟙 x))).map (eqToHom _ ≫ β) = _
    have hmap : (A.map (Groupoid.inv (𝟙 x))).map β =
        eqToHom ha₁ ≫ β ≫ eqToHom ha₂.symm := by
      have hid := grpd_inv_id x
      have h1 : ∀ {r : x ⟶ x} (hr : r = 𝟙 x) (e₁ : (A.map r).obj a₁ = a₁)
          (e₂ : (A.map r).obj a₂ = a₂),
          (A.map r).map β = eqToHom e₁ ≫ β ≫ eqToHom e₂.symm := fun hr _ _ ↦ by
        subst hr; exact grpd_map_id_map A x β
      exact h1 hid ha₁ ha₂
    have h1 := ((A.map (Groupoid.inv (𝟙 x))).map_comp (eqToHom (grpd_map_id_obj A x a₁)) β).trans
      ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ (grpd_map_id_obj A x a₁))).trans
        (congrArg (eqToHom _ ≫ ·) hmap))
    exact (congrArg (eqToHom _ ≫ ·) h1).trans (by
      have halign : ∀ {u₁ u₂ u₃ u₄ u₅ : A.obj x} (e1 : u₁ = u₂) (e2 : u₂ = u₃) (e3 : u₃ = u₁)
          (m : u₁ ⟶ u₄) (e4 : u₄ = u₅),
          eqToHom e1 ≫ eqToHom e2 ≫ eqToHom e3 ≫ m ≫ eqToHom e4 = m ≫ eqToHom e4 := by
        intro u₁ u₂ u₃ u₄ u₅ e1 e2 e3 m e4; subst e1; subst e2
        simp only [eqToHom_refl, Category.id_comp]
      exact halign _ _ _ β ha₂.symm)
  have hfm : HEq ((f.obj x).map (gHomFibMor (gVert (A := A) β))) ((f.obj x).map β) := by
    have h1 : ∀ {u : A.obj x} (hu : u = a₂) (k : a₁ ⟶ u) (hk : k = β ≫ eqToHom hu.symm),
        HEq ((f.obj x).map k) ((f.obj x).map β) := fun hu k hk ↦ by
      subst hu; subst hk
      exact depSection_map_heq_eq (f.obj x)
        ((congrArg (β ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id β))
    exact h1 ha₂ _ hk
  have hB : HEq ((B.map (gLiftBase (𝟙 x) a₂)).map ((f.obj x).map (gHomFibMor (gVert (A := A) β))))
      ((f.obj x).map β) := by
    have h1 : ∀ {z₁ z₂ : gExt Γ A} (hz : z₁ = z₂) (g : z₁ ⟶ z₂) (hg : g = eqToHom hz)
        {u₁ u₂ : B.obj z₁} {v₁ v₂ : B.obj z₂} (m₁ : u₁ ⟶ u₂) (m₂ : v₁ ⟶ v₂)
        (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂) (hm : HEq m₁ m₂),
        HEq ((B.map g).map m₁) m₂ := by
      intro z₁ z₂ hz g hg u₁ u₂ v₁ v₂ m₁ m₂ hu₁ hu₂ hm
      subst hg; subst hz; cases hu₁; cases hu₂; cases hm
      rw [eqToHom_refl]
      have hid : B.map (𝟙 z₁) = 𝟭 (B.obj z₁) := by rw [B.map_id, Grpd.id_eq_id]
      rw [gFunctor_eq_map hid]
      exact eqToHom_conj_heq' _ _ m₁
    refine h1 (congrArg (GrothendieckObj.mk x) ha₂) (gLiftBase (𝟙 x) a₂) (gLiftBase_id x a₂)
      _ _ ?_ ?_ hfm
    · have h2 : ∀ {u : A.obj x} (hu : u = a₂) (k : a₁ ⟶ u) (hk : k = β ≫ eqToHom hu.symm),
          HEq (((gFiber B x).map k).obj ((f.obj x).obj a₁))
            (((gFiber B x).map β).obj ((f.obj x).obj a₁)) := fun hu k hk ↦ by
        subst hu; subst hk; rw [eqToHom_refl, Category.comp_id]
      exact h2 ha₂ _ hk
    · have h3 : ∀ {u : A.obj x} (hu : u = a₂), HEq ((f.obj x).obj u) ((f.obj x).obj a₂) :=
        fun hu ↦ by subst hu; rfl
      exact h3 ha₂
  have hf1 : (f.map (𝟙 x)).app a₂ =
      eqToHom (congrArg (fun u : DepSection (A.obj x) (gFiber B x) ↦ u.obj a₂)
        (grpd_map_id_obj (gPi A B) x (f.obj x))) :=
    (congrArg (fun α : ((gPi A B).map (𝟙 x)).obj (f.obj x) ⟶ f.obj x ↦ α.app a₂)
      (f.map_id x)).trans (depHomotopy_eqToHom_app' _ a₂)
  change eqToHom _ ≫ (B.map (gLiftBase (𝟙 x) a₂)).map
    ((f.obj x).map (gHomFibMor (gVert (A := A) β))) ≫ (f.map (𝟙 x)).app a₂ = _
  rw [hf1]
  have hfin : ∀ {u₁ u₂ v₁ v₂ : B.obj ⟨x, a₂⟩} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (m₁ : u₁ ⟶ v₁) (m₂ : u₂ ⟶ v₂) (hm : HEq m₁ m₂) (hdom : u₂ = u₁),
      eqToHom hdom ≫ m₁ ≫ eqToHom hv = m₂ := by
    intro u₁ u₂ v₁ v₂ hu hv m₁ m₂ hm hdom; subst hu; subst hv; cases hm
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hfin (congrArg (fun F : B.obj ⟨x, a₁⟩ ⥤ B.obj ⟨x, a₂⟩ ↦ F.obj ((f.obj x).obj a₁))
      (gMap_hom_eq_vert_lift B (gVert (A := A) β))) _ _ _ hB _

/-- Evaluation of `(gWkApp f).map` on base lifts `gLiftBase p a`. -/
theorem gWkApp_map_liftBase {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) {x y : Γ} (p : x ⟶ y) (a : A.obj y) :
    (gWkApp f).map (gLiftBase (A := A) p a) = (f.map p).app a := by
  have hk : gHomFibMor (gLiftBase (A := A) p a) = 𝟙 ((A.map (Groupoid.inv p)).obj a) := by
    change eqToHom _ ≫ (A.map (Groupoid.inv p)).map (eqToHom (grpd_map_inv_comp_obj' A p a)) = _
    exact (congrArg (eqToHom _ ≫ ·) (gFunctor_map_eqToHom _ (grpd_map_inv_comp_obj' A p a))).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))
  have hfm : HEq ((f.obj x).map (gHomFibMor (gLiftBase (A := A) p a)))
      (eqToHom (grpd_map_id_obj (gFiber B x) _ ((f.obj x).obj _))) :=
    (depSection_map_heq_eq (f.obj x) hk).trans (heq_of_eq ((f.obj x).map_id _))
  change eqToHom _ ≫ (B.map (gLiftBase p a)).map
    ((f.obj x).map (gHomFibMor (gLiftBase (A := A) p a))) ≫ (f.map p).app a = _
  have hB : ∃ e, (B.map (gLiftBase p a)).map
      ((f.obj x).map (gHomFibMor (gLiftBase (A := A) p a))) = eqToHom e := by
    have h1 : ∀ {u₁ u₂ v : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a⟩} (hu : u₁ = u₂)
        (m : u₁ ⟶ v) (e : u₂ = v) (hm : HEq m (eqToHom e)),
        ∃ e', (B.map (gLiftBase p a)).map m = eqToHom e' := by
      intro u₁ u₂ v hu m e hm; subst hu; subst e; cases hm
      exact ⟨rfl, (congrArg (B.map (gLiftBase p a)).map (eqToHom_refl _ rfl)).trans
        (((B.map (gLiftBase p a)).map_id _).trans (eqToHom_refl _ rfl).symm)⟩
    exact h1 (congrArg (fun k ↦ ((gFiber B x).map k).obj ((f.obj x).obj _)) hk) _ _ hfm
  have ⟨_, he⟩ := hB
  have halign : ∀ {u v w : B.obj ⟨y, a⟩} (e1 : u = v) (e2 : v = u) (m : u ⟶ w),
      eqToHom e1 ≫ eqToHom e2 ≫ m = m := fun e1 _ _ ↦ by
    subst e1; simp only [eqToHom_refl, Category.id_comp]
  exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ (f.map p).app a) he).trans (halign _ _ _)

/-- `Π`-β law at the uncurried level: `gWkApp (gLam b) = b` in `𝒢`. -/
theorem gWkApp_gLam {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) : gWkApp (gLam b) = b := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {z₁ z₂} h ↦ ?_)
  have h1 : (gWkApp (gLam b)).map h =
      eqToHom _ ≫ (B.map (gLiftBase h.base z₂.snd)).map (b.map (gVert (gHomFibMor h))) ≫
      b.map (gLiftBase h.base z₂.snd) := rfl
  rw [h1]
  have hcomp := b.map_comp (gVert (A := A) (gHomFibMor h)) (gLiftBase (A := A) h.base z₂.snd)
  have hbm := depSection_map_heq_eq b (gVert_comp_gLiftBase_hom h)
  exact eq_of_heq ((eqToHom_left_heq _ _).trans
    ((eqToHom_left_heq _ _).symm.trans
      ((heq_of_eq hcomp.symm).trans (hbm.trans (eqToHom_conj_heq' _ _ (b.map h)).symm))))

/-- `Π`-η law: `gLam (gWkApp f) = f` in `𝒢`. -/
theorem gLam_gWkApp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) : gLam (gWkApp f) = f := by
  have hobj : ∀ x, (gLam (gWkApp f)).obj x = f.obj x := fun x ↦ by
    refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {a₁ a₂} β ↦ ?_)
    exact (gWkApp_map_vert f β).trans (eq_of_heq (eqToHom_conj_heq' rfl rfl ((f.obj x).map β)).symm)
  refine depSection_ext_eqToHom hobj (fun {x y} p ↦ ?_)
  apply DepHomotopy.ext; funext a
  have hL : ((gLam (gWkApp f)).map p).app a = (f.map p).app a := gWkApp_map_liftBase f p a
  rw [hL]
  have hconj : ∀ {s₁ t₁ s₂ t₂ : DepSection (A.obj y) (gFiber B y)}
      (e₁ : s₁ = t₁) (e₂ : s₂ = t₂) (α : t₁ ⟶ t₂),
      (eqToHom e₁ ≫ α ≫ eqToHom e₂.symm : s₁ ⟶ s₂).app a =
      eqToHom (congrArg (fun u ↦ u.obj a) e₁) ≫ α.app a ≫
        eqToHom (congrArg (fun u ↦ u.obj a) e₂).symm := fun e₁ e₂ α ↦ by
    subst e₁; subst e₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (hconj (congrArg ((gPi A B).map p).obj (hobj x)) (hobj y) (f.map p)).symm
  exact eqToHom_rfl_conj' _ _ ((f.map p).app a)

/-- Function application `app f a = (gWkApp f)[⟨id, a⟩]` in `𝒢`. -/
abbrev gApp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (f : DepSection Γ (gPi A B)) (a : DepSection Γ A) :
    DepSection Γ (gSubSingle a ⋙ B) :=
  gSubstTm (gWkApp f) (gSubSingle a)

/-- `Π`-β law: `gApp (gLam b) a = gSubstTm b (gSubSingle a)` in `𝒢`. -/
theorem gApp_gLam {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (b : DepSection (gExt Γ A) B) (a : DepSection Γ A) :
    gApp (gLam b) a = gSubstTm b (gSubSingle a) :=
  congrArg (fun u ↦ gSubstTm u (gSubSingle a)) (gWkApp_gLam b)

/-- Uncurrying on term equivalences: `DepHomotopy f₁ f₂ → DepHomotopy (gWkApp f₁) (gWkApp f₂)`. -/
@[expose]
def gWkAppEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} (α : DepHomotopy f₁ f₂) :
    DepHomotopy (gWkApp f₁) (gWkApp f₂) where
  app z := (α.app z.fst).app z.snd
  naturality {z₁ z₂} h := by
    -- Reduce `B.map h` to `(gFiber B z₁.fst).map (gHomFibMor h) ⋙ B.map (gLiftBase h.base z₂.snd)`
    have hnat_f := (α.app z₁.fst).naturality (gHomFibMor h)
    have hnat_p := congrArg (fun γ : ((gPi A B).map h.base).obj (f₁.obj z₁.fst) ⟶ f₂.obj z₂.fst ↦
      γ.app z₂.snd) (α.naturality h.base)
    have hcomp := gFunctor_eq_map (gMap_hom_eq_vert_lift B h).symm ((α.app z₁.fst).app z₁.snd)
    have hstep1 : (B.map h).map ((α.app z₁.fst).app z₁.snd) ≫ (gWkApp f₂).map h =
        eqToHom (congrArg (fun F : B.obj z₁ ⥤ B.obj z₂ ↦ F.obj ((f₁.obj z₁.fst).obj z₁.snd))
          (gMap_hom_eq_vert_lift B h).symm) ≫
        (B.map (gLiftBase h.base z₂.snd)).map
          (((gFiber B z₁.fst).map (gHomFibMor h)).map ((α.app z₁.fst).app z₁.snd) ≫
            (f₂.obj z₁.fst).map (gHomFibMor h)) ≫
        (f₂.map h.base).app z₂.snd := by
      have halign : ∀ {u₁ u₂ v₁ v₂ w₁ w₂ : B.obj z₂} (e1 : u₁ = u₂) (m₁ : u₂ ⟶ v₁)
          (e2 : v₁ = v₂) (e3 : v₂ = v₁) (m₂ : v₁ ⟶ w₁) (m₃ : w₁ ⟶ w₂),
          (eqToHom e1 ≫ m₁ ≫ eqToHom e2) ≫ (eqToHom e3 ≫ m₂ ≫ m₃) =
          eqToHom e1 ≫ (m₁ ≫ m₂) ≫ m₃ := by
        intro u₁ u₂ v₁ v₂ w₁ w₂ e1 m₁ e2 e3 m₂ m₃; subst e1; subst e2
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
      exact (congrArg (· ≫ (gWkApp f₂).map h) hcomp).trans
        ((halign _ _ _ _ _ _).trans
          (congrArg (fun k ↦ eqToHom _ ≫ k ≫ (f₂.map h.base).app z₂.snd)
            ((B.map (gLiftBase h.base z₂.snd)).map_comp _ _).symm))
    have hstep2 : (B.map (gLiftBase h.base z₂.snd)).map
          (((gFiber B z₁.fst).map (gHomFibMor h)).map ((α.app z₁.fst).app z₁.snd) ≫
            (f₂.obj z₁.fst).map (gHomFibMor h)) ≫
        (f₂.map h.base).app z₂.snd =
        (B.map (gLiftBase h.base z₂.snd)).map ((f₁.obj z₁.fst).map (gHomFibMor h)) ≫
          ((f₁.map h.base).app z₂.snd ≫ (α.app z₂.fst).app z₂.snd) :=
      (congrArg (fun k ↦ (B.map (gLiftBase h.base z₂.snd)).map k ≫ (f₂.map h.base).app z₂.snd)
        hnat_f).trans
        ((congrArg (· ≫ (f₂.map h.base).app z₂.snd)
          ((B.map (gLiftBase h.base z₂.snd)).map_comp _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat_p)))
    exact hstep1.trans ((congrArg (eqToHom _ ≫ ·) hstep2).trans
      ((congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm))

/-- Function extensionality `funext α` in `𝒢`, inverse to `gWkAppEq`. -/
@[expose]
def gFunext {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} (α : DepHomotopy (gWkApp f₁) (gWkApp f₂)) :
    DepHomotopy f₁ f₂ where
  app x :=
    { app := fun a ↦ α.app ⟨x, a⟩
      naturality := fun {a₁ a₂} β ↦ by
        have h := α.naturality (gVert (A := A) β)
        rwa [gWkApp_map_vert f₁ β, gWkApp_map_vert f₂ β] at h }
  naturality {x y} p := by
    apply DepHomotopy.ext; funext a
    have h := α.naturality (gLiftBase (A := A) p a)
    rwa [gWkApp_map_liftBase f₁ p a, gWkApp_map_liftBase f₂ p a] at h

/-- `gWkAppEq (gFunext α) = α` in `𝒢`. -/
theorem gWkAppEq_gFunext {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} (α : DepHomotopy (gWkApp f₁) (gWkApp f₂)) :
    gWkAppEq (gFunext α) = α := by
  apply DepHomotopy.ext; funext z; rfl

/-- `gFunext (gWkAppEq α) = α` in `𝒢`. -/
theorem gFunext_gWkAppEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} (α : DepHomotopy f₁ f₂) :
    gFunext (gWkAppEq α) = α := by
  apply DepHomotopy.ext; funext x; apply DepHomotopy.ext; funext a; rfl

/-- Reflexivity of term equivalences `refl M : DepHomotopy M M` in `𝒢`. -/
@[expose]
def gRefl {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (M : DepSection Γ A) : DepHomotopy M M where
  app x := 𝟙 (M.obj x)
  naturality p := by rw [(A.map p).map_id, Category.id_comp, Category.comp_id]

/-- Transitivity of term equivalences `trans α β : DepHomotopy M₁ M₃` in `𝒢`. -/
@[expose]
def gTrans {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M₁ M₂ M₃ : DepSection Γ A}
    (α : DepHomotopy M₁ M₂) (β : DepHomotopy M₂ M₃) : DepHomotopy M₁ M₃ where
  app x := α.app x ≫ β.app x
  naturality p := by
    rw [(A.map p).map_comp, Category.assoc, β.naturality p, ← Category.assoc, α.naturality p,
      Category.assoc]

/-- Application equivalence `appEq α β` in `𝒢`. -/
abbrev gAppEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} {a₁ a₂ : DepSection Γ A}
    (α : DepHomotopy f₁ f₂) (β : DepHomotopy a₁ a₂) :
    DepHomotopy (gMap B (gSubEqSingle β) (gApp f₁ a₁)) (gApp f₂ a₂) :=
  gTrans (gMapEq B (gSubEqSingle β) (gSubstTmEq (gWkAppEq α) (gSubSingle a₁)))
    (gResp B (gWkApp f₂) (gSubEqSingle β))

/-- Component formula for `(gAppEq α β).app x` in `𝒢`. -/
theorem gAppEq_app {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {f₁ f₂ : DepSection Γ (gPi A B)} {a₁ a₂ : DepSection Γ A}
    (α : DepHomotopy f₁ f₂) (β : DepHomotopy a₁ a₂) (x : Γ) :
    (gAppEq α β).app x =
      ((gFiber B x).map (β.app x)).map ((α.app x).app (a₁.obj x)) ≫
        (f₂.obj x).map (β.app x) :=
  congrArg (_ ≫ ·) (gWkApp_map_vert f₂ (β.app x))

/-! ### `Σ`-Type Operations (`gPair`, `gFst`, `gSnd`, `gPairEq`, `gFstEq`, `gSndEq`) -/

/-- Morphism action of `gPair a b` on `p : x ⟶ y` in `𝒢`. -/
@[expose]
def gPairMap {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (a : DepSection Γ A) (b : DepSection Γ (gSubSingle a ⋙ B)) {x y : Γ} (p : x ⟶ y) :
    ((gSigma A B).map p).obj (⟨a.obj x, b.obj x⟩ : GrothendieckObj (A.obj x) (gFiber B x)) ⟶
      (⟨a.obj y, b.obj y⟩ : GrothendieckObj (A.obj y) (gFiber B y)) :=
  GrothendieckHom.mk (a.map p)
    (eqToHom (congrArg (fun F : B.obj ⟨x, a.obj x⟩ ⥤ B.obj ⟨y, a.obj y⟩ ↦ F.obj (b.obj x))
      (gMap_hom_eq_horiz_vert B ((gSubSingle a).map p))) ≫ b.map p)

/-- Dependent pair `(a, b) : Σ(x : A). B` in `𝒢`. -/
@[expose]
def gPair {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (a : DepSection Γ A) (b : DepSection Γ (gSubSingle a ⋙ B)) :
    DepSection Γ (gSigma A B) where
  obj x := ⟨a.obj x, b.obj x⟩
  map p := gPairMap a b p
  map_id x := by
    refine GrothendieckHom.ext
      ((a.map_id x).trans
        (grothendieckHom_eqToHom_base' (grpd_map_id_obj (gSigma A B) x ⟨a.obj x, b.obj x⟩)).symm)
      ?_
    have hR : ∀ {z₁ z₂ : GrothendieckObj (A.obj x) (gFiber B x)} (h : z₁ = z₂)
        {u : B.obj ⟨x, z₂.fst⟩} (e : u = z₂.snd),
        HEq (eqToHom e) (eqToHom h : z₁ ⟶ z₂).fiber := by
      intro z₁ z₂ h u e; subst h; subst e
      have hdom : ((gFiber B x).map (𝟙 z₁.fst)).obj z₁.snd = z₁.snd := grpd_map_id_obj _ _ _
      exact (conj_eqToHom_iff_heq _ _ hdom.symm rfl).mp (by
        simp only [eqToHom_refl, Category.comp_id]
        exact (eqToHom_trans hdom.symm (grpd_map_id_obj (gFiber B x) z₁.fst z₁.snd)).symm)
    have hb := b.map_id x
    change HEq (eqToHom _ ≫ b.map (𝟙 x)) _
    rw [hb]
    exact HEq.trans (heq_of_eq (eqToHom_trans _ _))
      (hR (grpd_map_id_obj (gSigma A B) x ⟨a.obj x, b.obj x⟩) _)
  map_comp {x y z} p q := by
    have hbase : a.map (p ≫ q) =
        (eqToHom (grpd_map_comp_obj (gSigma A B) p q ⟨a.obj x, b.obj x⟩) ≫
          ((gSigma A B).map q).map (gPairMap a b p) ≫ gPairMap a b q).base := by
      have h1 : ∀ {w₁ w₂ w₃ : GrothendieckObj (A.obj z) (gFiber B z)} (h : w₁ = w₂)
          (k : w₂ ⟶ w₃), (eqToHom h ≫ k : w₁ ⟶ w₃).base =
          eqToHom (congrArg GrothendieckObj.fst h) ≫ k.base := fun h k ↦ by
        subst h; simp only [eqToHom_refl, Category.id_comp]
      exact (a.map_comp p q).trans
        (h1 (grpd_map_comp_obj (gSigma A B) p q ⟨a.obj x, b.obj x⟩)
          (((gSigma A B).map q).map (gPairMap a b p) ≫ gPairMap a b q)).symm
    refine GrothendieckHom.ext hbase ?_
    have hL : eqToHom (congrArg (fun F : B.obj ⟨x, a.obj x⟩ ⥤ B.obj ⟨z, a.obj z⟩ ↦ F.obj (b.obj x))
          (gMap_hom_eq_horiz_vert B ((gSubSingle a).map (p ≫ q)))) ≫ b.map (p ≫ q) =
        eqToHom _ ≫ (B.map ((gSubSingle a).map q)).map (b.map p) ≫ b.map q :=
      (congrArg (eqToHom _ ≫ ·) (b.map_comp p q)).trans (eqToHom_pair_eq _ _ _)
    have hp_eq := congrArg (fun F : B.obj ⟨x, a.obj x⟩ ⥤ B.obj ⟨y, a.obj y⟩ ↦ F.obj (b.obj x))
      (gMap_hom_eq_horiz_vert B ((gSubSingle a).map p))
    have hsc := congrArg
      (fun F : B.obj ⟨y, (A.map p).obj (a.obj x)⟩ ⥤ B.obj ⟨z, (A.map q).obj (a.obj y)⟩ ↦
        F.obj ((B.map (gHoriz p (a.obj x))).obj (b.obj x)))
      (gSigma_lift_comm B q (a.map p))
    have hR1 : HEq
        (((gFiber B z).map (a.map q)).map
          (eqToHom hsc ≫ (B.map (gHoriz q (a.obj y))).map (eqToHom hp_eq ≫ b.map p)) ≫
        eqToHom (congrArg (fun F : B.obj ⟨y, a.obj y⟩ ⥤ B.obj ⟨z, a.obj z⟩ ↦ F.obj (b.obj y))
          (gMap_hom_eq_horiz_vert B ((gSubSingle a).map q))) ≫ b.map q)
        ((B.map ((gSubSingle a).map q)).map (b.map p) ≫ b.map q) := by
      have hG : (B.map (gHoriz q (a.obj y))).map (eqToHom hp_eq ≫ b.map p) =
          eqToHom _ ≫ (B.map (gHoriz q (a.obj y))).map (b.map p) :=
        ((B.map (gHoriz q (a.obj y))).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      have hF1 : ((gFiber B z).map (a.map q)).map
            (eqToHom hsc ≫ (B.map (gHoriz q (a.obj y))).map (eqToHom hp_eq ≫ b.map p)) =
          eqToHom _ ≫ eqToHom _ ≫
            (B.map (gHoriz q (a.obj y)) ⋙ (gFiber B z).map (a.map q)).map (b.map p) :=
        (congrArg ((gFiber B z).map (a.map q)).map (congrArg (eqToHom _ ≫ ·) hG)).trans
          ((((gFiber B z).map (a.map q)).map_comp _ _).trans
            ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ _)).trans
              (congrArg (eqToHom _ ≫ ·)
                ((((gFiber B z).map (a.map q)).map_comp _ _).trans
                  (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))))))
      have hcomp := gFunctor_eq_map (gMap_hom_eq_horiz_vert B ((gSubSingle a).map q)) (b.map p)
      have halign : ∀ {u₁ u₂ u₃ u₄ v₁ v₂ w : B.obj ⟨z, a.obj z⟩}
          (e1 : u₁ = u₂) (e2 : u₂ = u₃) (e3 : u₃ = u₄) (m : u₄ ⟶ v₁)
          (e4 : v₁ = v₂) (e5 : v₂ = v₁) (n : v₁ ⟶ w),
          HEq ((eqToHom e1 ≫ eqToHom e2 ≫ eqToHom e3 ≫ m ≫ eqToHom e4) ≫ eqToHom e5 ≫ n)
            (m ≫ n) := by
        intro u₁ u₂ u₃ u₄ v₁ v₂ w e1 e2 e3 m e4 e5 n; subst e1; subst e2; subst e3; subst e4
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]
      exact (heq_of_eq (congrArg (· ≫ eqToHom _ ≫ b.map q)
        (hF1.trans (congrArg (fun k ↦ eqToHom _ ≫ eqToHom _ ≫ k) hcomp)))).trans
        (halign _ _ _ _ _ _ _)
    have hR2 : ∀ {w₁ w₂ w₃ : GrothendieckObj (A.obj z) (gFiber B z)} (h : w₁ = w₂)
        (k : w₂ ⟶ w₃), HEq (eqToHom h ≫ k : w₁ ⟶ w₃).fiber k.fiber := fun h k ↦ by
      subst h
      exact (GrothendieckHom.ext_iff.mp
        ((congrArg (· ≫ k) (eqToHom_refl _ rfl)).trans (Category.id_comp k))).2
    exact (heq_of_eq hL).trans
      ((eqToHom_left_heq _ _).trans
        (hR1.symm.trans
          ((eqToHom_left_heq _ _).symm.trans
            (hR2 (grpd_map_comp_obj (gSigma A B) p q ⟨a.obj x, b.obj x⟩)
              (((gSigma A B).map q).map (gPairMap a b p) ≫ gPairMap a b q)).symm)))

/-- First projection `fst p : A` in `𝒢`. -/
@[expose]
def gFst {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (p : DepSection Γ (gSigma A B)) : DepSection Γ A where
  obj x := (p.obj x).fst
  map f := (p.map f).base
  map_id x := by
    have h := congrArg GrothendieckHom.base (p.map_id x)
    refine h.trans ?_
    have h1 : ∀ {z₁ z₂ : GrothendieckObj (A.obj x) (gFiber B x)} (e : z₁ = z₂),
        (eqToHom e : z₁ ⟶ z₂).base = eqToHom (congrArg GrothendieckObj.fst e) := fun e ↦ by
      subst e; rfl
    exact h1 _
  map_comp {x y z} f g := by
    have h := congrArg GrothendieckHom.base (p.map_comp f g)
    refine h.trans ?_
    have h1 : ∀ {z₁ z₂ z₃ : GrothendieckObj (A.obj z) (gFiber B z)} (e : z₁ = z₂) (k : z₂ ⟶ z₃),
        (eqToHom e ≫ k : z₁ ⟶ z₃).base =
        eqToHom (congrArg GrothendieckObj.fst e) ≫ k.base := fun e k ↦ by
      subst e; simp only [eqToHom_refl, Category.id_comp]
    exact h1 _ _

/-- Second projection `snd p : B[⟨id, fst p⟩]` in `𝒢`. -/
@[expose]
def gSnd {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (p : DepSection Γ (gSigma A B)) : DepSection Γ (gSubSingle (gFst p) ⋙ B) where
  obj x := (p.obj x).snd
  map {x y} f :=
    eqToHom (congrArg (fun F : B.obj ⟨x, (p.obj x).fst⟩ ⥤ B.obj ⟨y, (p.obj y).fst⟩ ↦
        F.obj (p.obj x).snd)
      (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p)).map f)).symm) ≫
    (p.map f).fiber
  map_id x := by
    have h1 : ∀ {z₁ z₂ : GrothendieckObj (A.obj x) (gFiber B x)} (e : z₁ = z₂)
        (k : z₁ ⟶ z₂) (hk : k = eqToHom e) {u : B.obj ⟨x, z₂.fst⟩}
        (hdom : u = ((gFiber B x).map k.base).obj z₁.snd),
        eqToHom hdom ≫ k.fiber = eqToHom (by
          subst hk; subst e; exact hdom.trans (grpd_map_id_obj (gFiber B x) z₁.fst z₁.snd)) := by
      intro z₁ z₂ e k hk u hdom; subst hk; subst e
      simp only [eqToHom_refl]
      change eqToHom hdom ≫ eqToHom (grpd_map_id_obj (gFiber B x) z₁.fst z₁.snd) = _
      exact eqToHom_trans _ _
    exact h1 (grpd_map_id_obj (gSigma A B) x (p.obj x)) (p.map (𝟙 x)) (p.map_id x) _
  map_comp {x y z} f g := by
    have hpc : HEq (p.map (f ≫ g)).fiber
        (eqToHom (grpd_map_comp_obj (gFiber B z) ((A.map g).map (p.map f).base) (p.map g).base
            ((B.map (gHoriz g ((A.map f).obj (p.obj x).fst))).obj
              ((B.map (gHoriz f (p.obj x).fst)).obj (p.obj x).snd))) ≫
          ((gFiber B z).map (p.map g).base).map
            (eqToHom (congrArg (fun F : B.obj ⟨y, (A.map f).obj (p.obj x).fst⟩ ⥤
                B.obj ⟨z, (A.map g).obj (p.obj y).fst⟩ ↦
                F.obj ((B.map (gHoriz f (p.obj x).fst)).obj (p.obj x).snd))
                (gSigma_lift_comm B g (p.map f).base)) ≫
              (B.map (gHoriz g (p.obj y).fst)).map (p.map f).fiber) ≫
          (p.map g).fiber) := by
      have h1 := p.map_comp f g
      have h2 : ∀ {w₁ w₂ w₃ : GrothendieckObj (A.obj z) (gFiber B z)} (e : w₁ = w₂)
          (k : w₂ ⟶ w₃), HEq (eqToHom e ≫ k : w₁ ⟶ w₃).fiber k.fiber := fun e k ↦ by
        subst e; rw [eqToHom_refl, Category.id_comp]
      exact (GrothendieckHom.ext_iff.mp h1).2.trans
        (h2 (grpd_map_comp_obj (gSigma A B) f g (p.obj x)) _)
    have hR1 : HEq
        (((gFiber B z).map (p.map g).base).map
          (eqToHom (congrArg (fun F : B.obj ⟨y, (A.map f).obj (p.obj x).fst⟩ ⥤
              B.obj ⟨z, (A.map g).obj (p.obj y).fst⟩ ↦
              F.obj ((B.map (gHoriz f (p.obj x).fst)).obj (p.obj x).snd))
              (gSigma_lift_comm B g (p.map f).base)) ≫
            (B.map (gHoriz g (p.obj y).fst)).map (p.map f).fiber) ≫
        (p.map g).fiber)
        ((B.map ((gSubSingle (gFst p)).map g)).map
          (eqToHom (congrArg (fun F : B.obj ⟨x, (p.obj x).fst⟩ ⥤ B.obj ⟨y, (p.obj y).fst⟩ ↦
              F.obj (p.obj x).snd)
            (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p)).map f)).symm) ≫ (p.map f).fiber) ≫
        eqToHom (congrArg (fun F : B.obj ⟨y, (p.obj y).fst⟩ ⥤ B.obj ⟨z, (p.obj z).fst⟩ ↦
            F.obj (p.obj y).snd)
          (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p)).map g)).symm) ≫
        (p.map g).fiber) := by
      have hcomp := gFunctor_eq_map (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p)).map g))
        (p.map f).fiber
      have hF : ((gFiber B z).map (p.map g).base).map
            (eqToHom (congrArg (fun F : B.obj ⟨y, (A.map f).obj (p.obj x).fst⟩ ⥤
                B.obj ⟨z, (A.map g).obj (p.obj y).fst⟩ ↦
                F.obj ((B.map (gHoriz f (p.obj x).fst)).obj (p.obj x).snd))
                (gSigma_lift_comm B g (p.map f).base)) ≫
              (B.map (gHoriz g (p.obj y).fst)).map (p.map f).fiber) =
          eqToHom _ ≫
            (B.map (gHoriz g (p.obj y).fst) ⋙ (gFiber B z).map (p.map g).base).map
              (p.map f).fiber :=
        (((gFiber B z).map (p.map g).base).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      have hH : (B.map ((gSubSingle (gFst p)).map g)).map
            (eqToHom (congrArg (fun F : B.obj ⟨x, (p.obj x).fst⟩ ⥤ B.obj ⟨y, (p.obj y).fst⟩ ↦
                F.obj (p.obj x).snd)
              (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p)).map f)).symm) ≫ (p.map f).fiber) =
          eqToHom _ ≫ (B.map ((gSubSingle (gFst p)).map g)).map (p.map f).fiber :=
        ((B.map ((gSubSingle (gFst p)).map g)).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      have halign : ∀ {u₁ u₂ u₃ u₄ v₁ v₂ w : B.obj ⟨z, (p.obj z).fst⟩}
          (e1 : u₁ = u₂) (e2 : u₂ = u₃) (e4 : u₄ = u₃)
          (m : u₃ ⟶ v₁) (e5 : v₁ = v₂) (k : v₂ ⟶ w),
          HEq ((eqToHom e1 ≫ eqToHom e2 ≫ m ≫ eqToHom e5) ≫ k)
            ((eqToHom e4 ≫ m) ≫ eqToHom e5 ≫ k) := by
        intro u₁ u₂ u₃ u₄ v₁ v₂ w e1 e2 e4 m e5 k
        subst e1; subst e2; subst e4; subst e5
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]
      exact (heq_of_eq (congrArg (· ≫ (p.map g).fiber)
        (hF.trans (congrArg (eqToHom _ ≫ ·) hcomp)))).trans
        ((halign _ _ _ _ _ _).trans
          (heq_of_eq (congrArg (fun r ↦ r ≫ eqToHom _ ≫ (p.map g).fiber) hH.symm)))
    exact eq_of_heq ((eqToHom_left_heq _ _).trans
      (hpc.trans ((eqToHom_left_heq _ _).trans
        (hR1.trans (eqToHom_left_heq _ _).symm))))

/-- `Σ`-β₁ law: `gFst (gPair a b) = a` in `𝒢`. -/
theorem gFst_gPair {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (a : DepSection Γ A) (b : DepSection Γ (gSubSingle a ⋙ B)) :
    gFst (gPair a b) = a := rfl

/-- `Σ`-β₂ law: `gSnd (gPair a b) = b` in `𝒢`. -/
theorem gSnd_gPair {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (a : DepSection Γ A) (b : DepSection Γ (gSubSingle a ⋙ B)) :
    gSnd (gPair a b) = b := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {x y} p ↦ ?_)
  change eqToHom _ ≫ eqToHom _ ≫ b.map p = eqToHom rfl ≫ b.map p ≫ eqToHom rfl
  have h1 : ∀ {u v w : B.obj ⟨y, a.obj y⟩} (e1 : u = v) (e2 : v = u) (m : u ⟶ w),
      eqToHom e1 ≫ eqToHom e2 ≫ m = eqToHom rfl ≫ m ≫ eqToHom rfl := fun e1 _ _ ↦ by
    subst e1; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h1 _ _ (b.map p)

/-- `Σ`-η law: `gPair (gFst p) (gSnd p) = p` in `𝒢`. -/
theorem gPair_gFst_gSnd {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    (p : DepSection Γ (gSigma A B)) :
    gPair (gFst p) (gSnd p) = p := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {x y} f ↦ ?_)
  refine GrothendieckHom.ext (by
    change (p.map f).base = (eqToHom rfl ≫ p.map f ≫ eqToHom rfl).base
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]) ?_
  change HEq (eqToHom _ ≫ eqToHom _ ≫ (p.map f).fiber) (eqToHom rfl ≫ p.map f ≫ eqToHom rfl).fiber
  have h1 : ∀ {u v w : B.obj ⟨y, (p.obj y).fst⟩} (e1 : u = v) (e2 : v = u) (m : u ⟶ w),
      eqToHom e1 ≫ eqToHom e2 ≫ m = m := fun e1 _ _ ↦ by
    subst e1; simp only [eqToHom_refl, Category.id_comp]
  exact (heq_of_eq (h1 _ _ (p.map f).fiber)).trans
    (GrothendieckHom.ext_iff.mp
      ((congrArg (· ≫ p.map f ≫ eqToHom rfl) (eqToHom_refl _ rfl)).trans
        ((Category.id_comp _).trans
          ((congrArg (p.map f ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _))))).2.symm

/-- Pair equivalence `pairEq α β : gPair a₁ b₁ ⟶ gPair a₂ b₂` in `𝒢`. -/
@[expose]
def gPairEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {a₁ a₂ : DepSection Γ A} {b₁ : DepSection Γ (gSubSingle a₁ ⋙ B)}
    {b₂ : DepSection Γ (gSubSingle a₂ ⋙ B)}
    (α : DepHomotopy a₁ a₂) (β : DepHomotopy (gMap B (gSubEqSingle α) b₁) b₂) :
    DepHomotopy (gPair a₁ b₁) (gPair a₂ b₂) where
  app x := GrothendieckHom.mk (α.app x) (β.app x)
  naturality {x y} p := by
    refine GrothendieckHom.ext (α.naturality p) ?_
    have hβ := β.naturality p
    have hsc := congrArg (fun F : B.obj ⟨x, a₁.obj x⟩ ⥤ B.obj ⟨y, (A.map p).obj (a₂.obj x)⟩ ↦
        F.obj (b₁.obj x)) (gSigma_lift_comm B p (α.app x))
    have heL : ((gFiber B y).map ((A.map p).map (α.app x) ≫ a₂.map p)).obj
          ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x)) =
        (B.map ((gSubSingle a₂).map p)).obj ((gMap B (gSubEqSingle α) b₁).obj x) :=
      (grpd_map_comp_obj (gFiber B y) ((A.map p).map (α.app x)) (a₂.map p) _).trans
        ((congrArg ((gFiber B y).map (a₂.map p)).obj hsc).trans
          (congrArg (fun F : B.obj ⟨x, a₂.obj x⟩ ⥤ B.obj ⟨y, a₂.obj y⟩ ↦
            F.obj ((gMap B (gSubEqSingle α) b₁).obj x))
            (gMap_hom_eq_horiz_vert B ((gSubSingle a₂).map p))))
    have hL : eqToHom (grpd_map_comp_obj (gFiber B y) ((A.map p).map (α.app x)) (a₂.map p)
            ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x))) ≫
          ((gFiber B y).map (a₂.map p)).map
            (eqToHom hsc ≫ (B.map (gHoriz p (a₂.obj x))).map (β.app x)) ≫
          eqToHom (congrArg (fun F : B.obj ⟨x, a₂.obj x⟩ ⥤ B.obj ⟨y, a₂.obj y⟩ ↦ F.obj (b₂.obj x))
            (gMap_hom_eq_horiz_vert B ((gSubSingle a₂).map p))) ≫ b₂.map p =
        eqToHom heL ≫ (B.map ((gSubSingle a₂).map p)).map (β.app x) ≫ b₂.map p := by
      have hcomp := gFunctor_eq_map (gMap_hom_eq_horiz_vert B ((gSubSingle a₂).map p)) (β.app x)
      have hF : ((gFiber B y).map (a₂.map p)).map
            (eqToHom hsc ≫ (B.map (gHoriz p (a₂.obj x))).map (β.app x)) =
          eqToHom _ ≫ (B.map (gHoriz p (a₂.obj x)) ⋙ (gFiber B y).map (a₂.map p)).map (β.app x) :=
        (((gFiber B y).map (a₂.map p)).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _ ≫ b₂.map p)
        (hF.trans (congrArg (eqToHom _ ≫ ·) hcomp))).trans
        (eqToHom_fmap_comp_align _ _ _ _ _ _ _ heL)
    have heR : ((gFiber B y).map (a₁.map p ≫ α.app y)).obj
          ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x)) =
        ((gFiber B y).map (α.app y)).obj (((gSubSingle a₁ ⋙ B).map p).obj (b₁.obj x)) :=
      (grpd_map_comp_obj (gFiber B y) (a₁.map p) (α.app y) _).trans
        (congrArg ((gFiber B y).map (α.app y)).obj
          (congrArg (fun F : B.obj ⟨x, a₁.obj x⟩ ⥤ B.obj ⟨y, a₁.obj y⟩ ↦ F.obj (b₁.obj x))
            (gMap_hom_eq_horiz_vert B ((gSubSingle a₁).map p))))
    have hR : eqToHom (grpd_map_comp_obj (gFiber B y) (a₁.map p) (α.app y)
            ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x))) ≫
          ((gFiber B y).map (α.app y)).map
            (eqToHom (congrArg (fun F : B.obj ⟨x, a₁.obj x⟩ ⥤ B.obj ⟨y, a₁.obj y⟩ ↦
              F.obj (b₁.obj x)) (gMap_hom_eq_horiz_vert B ((gSubSingle a₁).map p))) ≫ b₁.map p) ≫
          β.app y =
        eqToHom heR ≫ ((gFiber B y).map (α.app y)).map (b₁.map p) ≫ β.app y := by
      have hF : ((gFiber B y).map (α.app y)).map
            (eqToHom (congrArg (fun F : B.obj ⟨x, a₁.obj x⟩ ⥤ B.obj ⟨y, a₁.obj y⟩ ↦
              F.obj (b₁.obj x)) (gMap_hom_eq_horiz_vert B ((gSubSingle a₁).map p))) ≫ b₁.map p) =
          eqToHom _ ≫ ((gFiber B y).map (α.app y)).map (b₁.map p) :=
        (((gFiber B y).map (α.app y)).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ β.app y) hF).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans (eqToHom_pair_eq _ _ _))
    change HEq (eqToHom _ ≫ ((gFiber B y).map (a₂.map p)).map _ ≫ eqToHom _ ≫ b₂.map p)
      (eqToHom _ ≫ ((gFiber B y).map (α.app y)).map _ ≫ β.app y)
    have hβ' : (B.map ((gSubSingle a₂).map p)).map (β.app x) ≫ b₂.map p =
        eqToHom _ ≫ ((gFiber B y).map (α.app y)).map (b₁.map p) ≫ β.app y :=
      hβ.trans (Category.assoc _ _ _)
    have hL' := hL.trans ((congrArg (eqToHom heL ≫ ·) hβ').trans (eqToHom_pair_eq _ _ _))
    have hdom : ((gFiber B y).map ((A.map p).map (α.app x) ≫ a₂.map p)).obj
          ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x)) =
        ((gFiber B y).map (a₁.map p ≫ α.app y)).obj
          ((B.map (gHoriz p (a₁.obj x))).obj (b₁.obj x)) :=
      congrArg (fun r ↦ ((gFiber B y).map r).obj _) (α.naturality p)
    have halign : ∀ {u₁ u₂ v w : B.obj ⟨y, a₂.obj y⟩} (hu : u₁ = u₂)
        (e₁ : u₁ = v) (e₂ : u₂ = v) (m : v ⟶ w),
        HEq (eqToHom e₁ ≫ m) (eqToHom e₂ ≫ m) := fun hu _ _ _ ↦ by subst hu; rfl
    exact (heq_of_eq hL').trans ((halign hdom _ _ _).trans (heq_of_eq hR).symm)

/-- First projection on term equivalences: `fstEq α : gFst p₁ ⟶ gFst p₂` in `𝒢`. -/
@[expose]
def gFstEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {p₁ p₂ : DepSection Γ (gSigma A B)} (α : DepHomotopy p₁ p₂) :
    DepHomotopy (gFst p₁) (gFst p₂) where
  app x := (α.app x).base
  naturality f := congrArg GrothendieckHom.base (α.naturality f)

/-- Second projection on term equivalences: `sndEq α` in `𝒢`. -/
@[expose]
def gSndEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {p₁ p₂ : DepSection Γ (gSigma A B)} (α : DepHomotopy p₁ p₂) :
    DepHomotopy (gMap B (gSubEqSingle (gFstEq α)) (gSnd p₁)) (gSnd p₂) where
  app x := (α.app x).fiber
  naturality {x y} f := by
    have hfib : HEq
        (((gSigma A B).map f).map (α.app x) ≫ p₂.map f).fiber
        (p₁.map f ≫ α.app y).fiber :=
      (GrothendieckHom.ext_iff.mp (α.naturality f)).2
    have heL : ((gFiber B y).map (((gSigma A B).map f).map (α.app x) ≫ p₂.map f).base).obj
          (((gSigma A B).map f).obj (p₁.obj x)).snd =
        (B.map ((gSubSingle (gFst p₂)).map f)).obj
          (((gFiber B x).map (α.app x).base).obj (p₁.obj x).snd) :=
      (grpd_map_comp_obj (gFiber B y) ((A.map f).map (α.app x).base) (p₂.map f).base _).trans
        ((congrArg ((gFiber B y).map (p₂.map f).base).obj
          (congrArg (fun F : B.obj ⟨x, (p₁.obj x).fst⟩ ⥤ B.obj ⟨y, (A.map f).obj (p₂.obj x).fst⟩ ↦
            F.obj (p₁.obj x).snd) (gSigma_lift_comm B f (α.app x).base))).trans
          (congrArg (fun F : B.obj ⟨x, (p₂.obj x).fst⟩ ⥤ B.obj ⟨y, (p₂.obj y).fst⟩ ↦
            F.obj (((gFiber B x).map (α.app x).base).obj (p₁.obj x).snd))
            (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p₂)).map f))))
    have hL : (((gSigma A B).map f).map (α.app x) ≫ p₂.map f).fiber =
        eqToHom heL ≫ (B.map ((gSubSingle (gFst p₂)).map f)).map (α.app x).fiber ≫
        (gSnd p₂).map f := by
      have hcomp := gFunctor_eq_map (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p₂)).map f))
        (α.app x).fiber
      have hsc := congrArg (fun F : B.obj ⟨x, (p₁.obj x).fst⟩ ⥤
          B.obj ⟨y, (A.map f).obj (p₂.obj x).fst⟩ ↦ F.obj (p₁.obj x).snd)
        (gSigma_lift_comm B f (α.app x).base)
      have hF : ((gFiber B y).map (p₂.map f).base).map
            (eqToHom hsc ≫ (B.map (gHoriz f (p₂.obj x).fst)).map (α.app x).fiber) =
          eqToHom _ ≫
            (B.map (gHoriz f (p₂.obj x).fst) ⋙ (gFiber B y).map (p₂.map f).base).map
              (α.app x).fiber :=
        (((gFiber B y).map (p₂.map f).base).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ (p₂.map f).fiber)
        (hF.trans (congrArg (eqToHom _ ≫ ·) hcomp))).trans
        (eqToHom_fmap_comp_align' _ _ _ _ _ _ heL)
    have hR : HEq (p₁.map f ≫ α.app y).fiber
        ((gMap B (gSubEqSingle (gFstEq α)) (gSnd p₁)).map f ≫ (α.app y).fiber) := by
      have hF : ((gFiber B y).map (α.app y).base).map
            (eqToHom (congrArg (fun F : B.obj ⟨x, (p₁.obj x).fst⟩ ⥤ B.obj ⟨y, (p₁.obj y).fst⟩ ↦
              F.obj (p₁.obj x).snd)
              (gMap_hom_eq_horiz_vert B ((gSubSingle (gFst p₁)).map f)).symm) ≫
              (p₁.map f).fiber) =
          eqToHom _ ≫ ((gFiber B y).map (α.app y).base).map (p₁.map f).fiber :=
        (((gFiber B y).map (α.app y).base).map_comp _ _).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ _))
      have halign : ∀ {u₁ u₂ u₃ u₄ v w : B.obj ⟨y, (p₂.obj y).fst⟩}
          (e1 : u₁ = u₂) (e3 : u₃ = u₄) (e4 : u₄ = u₂) (m : u₂ ⟶ v) (n : v ⟶ w),
          HEq (eqToHom e1 ≫ m ≫ n) ((eqToHom e3 ≫ eqToHom e4 ≫ m) ≫ n) := by
        intro u₁ u₂ u₃ u₄ v w e1 e3 e4 m n; subst e1; subst e3; subst e4
        simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]
      exact (halign _ _ _ _ _).trans
        (heq_of_eq (congrArg (fun k ↦ (eqToHom _ ≫ k) ≫ (α.app y).fiber) hF.symm))
    exact eq_of_heq ((eqToHom_left_heq _ _).symm.trans
      ((heq_of_eq hL).symm.trans (hfib.trans hR)))

/-- `fstEq (pairEq α β) = α` in `𝒢`. -/
theorem gFstEq_gPairEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {a₁ a₂ : DepSection Γ A} {b₁ : DepSection Γ (gSubSingle a₁ ⋙ B)}
    {b₂ : DepSection Γ (gSubSingle a₂ ⋙ B)}
    (α : DepHomotopy a₁ a₂) (β : DepHomotopy (gMap B (gSubEqSingle α) b₁) b₂) :
    gFstEq (gPairEq α β) = α := rfl

/-- `sndEq (pairEq α β) = β` in `𝒢`. -/
theorem gSndEq_gPairEq {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {B : gExt Γ A ⥤ Grpd.{1, 1}}
    {a₁ a₂ : DepSection Γ A} {b₁ : DepSection Γ (gSubSingle a₁ ⋙ B)}
    {b₂ : DepSection Γ (gSubSingle a₂ ⋙ B)}
    (α : DepHomotopy a₁ a₂) (β : DepHomotopy (gMap B (gSubEqSingle α) b₁) b₂) :
    HEq (gSndEq (gPairEq α β)) β :=
  depHomotopy_heq_of_app rfl (by rw [gSnd_gPair]; rfl) (heq_of_eq (gSnd_gPair a₂ b₂)) _ _
    (fun _ ↦ HEq.rfl)

/-! ### `Id`-Type Operations (`gHomIntro`, `gHomElim`) in `𝒢` -/

/-- Hom introduction `homIntro α : Id_A(M, N)` in `𝒢`. -/
@[expose]
def gHomIntro {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M N : DepSection Γ A}
    (α : DepHomotopy M N) : DepSection Γ (gIdTy A M N) where
  obj x := Discrete.mk (α.app x)
  map {x y} p := eqToHom (congrArg Discrete.mk (by
    change Groupoid.inv (M.map p) ≫ (A.map p).map (α.app x) ≫ N.map p = α.app y
    rw [α.naturality p, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]))
  map_id _ := gDiscrete_hom_eq _ _
  map_comp _ _ := gDiscrete_hom_eq _ _

/-- Hom elimination `homElim p : M ≃_A N` in `𝒢`. -/
@[expose]
def gHomElim {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M N : DepSection Γ A}
    (p : DepSection Γ (gIdTy A M N)) : DepHomotopy M N where
  app x := (p.obj x).as
  naturality {x y} f := by
    have h : Groupoid.inv (M.map f) ≫ (A.map f).map (p.obj x).as ≫ N.map f = (p.obj y).as :=
      Discrete.eq_of_hom (p.map f)
    have h' := congrArg (M.map f ≫ ·) h
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp] at h'
    exact h'

/-- `Id`-β law: `gHomElim (gHomIntro α) = α` in `𝒢`. -/
theorem gHomElim_gHomIntro {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M N : DepSection Γ A}
    (α : DepHomotopy M N) : gHomElim (gHomIntro α) = α := rfl

/-- `Id`-η law: `gHomIntro (gHomElim p) = p` in `𝒢`. -/
theorem gHomIntro_gHomElim {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M N : DepSection Γ A}
    (p : DepSection Γ (gIdTy A M N)) : gHomIntro (gHomElim p) = p :=
  depSection_ext_eqToHom (fun _ ↦ by rfl) (fun _ ↦ gDiscrete_hom_eq _ _)

end Papers.arxiv_2308_09621
