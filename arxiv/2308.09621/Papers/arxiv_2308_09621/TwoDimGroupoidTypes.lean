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

public import Papers.arxiv_2308_09621.TwoDimGroupoidModel

/-!
# Dependent Types (`Π`, `Σ`, `Id`) and Substitution Laws in the Pure Groupoid Model `𝒢`

Constructs the dependent function (`gPi`), dependent pair (`gSigma`), and hom/identity (`gIdTy`)
type formers in `Grpd.{1, 1}`, together with their strict substitution laws (`gPi_subst`,
`gSigma_subst`, `gIdTy_subst`, `gEl_subst`) for the pure groupoid model `𝒢` (`main.tex:1057-1067`)
of `arXiv:2308.09621`.

## Main definitions

* `Papers.«arxiv-2308.09621».gLiftSub`, `gVert`, `gHoriz`, `gFiber`, `gLiftBase`: lifted
  substitutions, fiber functors, and base/vertical/horizontal lifts in `gExt Γ A`.
* `Papers.«arxiv-2308.09621».gPi`, `gSigma`, `gIdTy`: semantic dependent type formers in
  `Grpd.{1, 1}`.

## Main results

* `Papers.«arxiv-2308.09621».gFiber_liftSub`, `gPi_subst`, `gSigma_subst`, `gIdTy_subst`,
  `gEl_subst`: strict substitution laws for `Π`, `Σ`, `Id`, and `El` in `𝒢`.
-/

public section

namespace Papers.arxiv_2308_09621

open CategoryTheory

/-! ### Private `eqToHom` Alignment Helpers -/

private lemma eqToHom_two_eq {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (f : c ⟶ d) :
    eqToHom h1 ≫ eqToHom h2 ≫ f = eqToHom (h1.trans h2) ≫ f := by
  subst h1; subst h2
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_three_eq {C : Type*} [Category C] {a b c d e : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (f : d ⟶ e) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 ≫ f = eqToHom (h1.trans (h2.trans h3)) ≫ f := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_conj_heq {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (h₁ : a₁ = a₂) (h₂ : b₂ = b₁) (f : a₂ ⟶ b₂) :
    HEq (eqToHom h₁ ≫ f ≫ eqToHom h₂) f := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma eqToHom_three_id {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 = eqToHom h4 := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_rfl_conj {C : Type*} [Category C] {a b : C} (f : a ⟶ b) :
    f = eqToHom rfl ≫ f ≫ eqToHom rfl := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_sandwich_comp {C : Type*} [Category C] {a b c d e f g h : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (m : d ⟶ e) (h4 : e = f) (h5 : f = g) (n : g ⟶ h) :
    eqToHom h1 ≫ (eqToHom h2 ≫ (eqToHom h3 ≫ m ≫ eqToHom h4)) ≫ eqToHom h5 ≫ n =
    eqToHom (h1.trans (h2.trans h3)) ≫ m ≫ eqToHom (h4.trans h5) ≫ n := by
  subst h1; subst h2; subst h3; subst h4; subst h5
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_heq_two {C : Type*} [Category C] {a₁ a₂ b c : C}
    (ha : a₁ = a₂) (h1 : a₁ = b) (h2 : b = c) (h3 : a₂ = c) :
    HEq (eqToHom h1 ≫ eqToHom h2) (eqToHom h3) := by
  subst ha; subst h1; subst h2
  simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_heq_comp {C : Type*} [Category C] {a₁ a₂ b c d : C}
    (ha : a₁ = a₂) (h1 : a₁ = b) (h2 : a₂ = b) (f : b ⟶ c) (g : c ⟶ d) :
    HEq (eqToHom h1 ≫ f ≫ g) (eqToHom h2 ≫ f ≫ g) := by
  subst ha; rfl

private lemma gObj_map_eqToHom_eq {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y : C} {f : x ⟶ y} (h : x = y) (hf : f = eqToHom h) (u : F.obj x) (v : F.obj y)
    (huv : HEq u v) : (F.map f).obj u = v := by
  subst hf; subst h; cases huv
  simp only [eqToHom_refl, F.map_id, Grpd.id_eq_id, Functor.id_obj]

private lemma gObj_map_eqToHom_heq {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y : C} {f : x ⟶ y} (h : x = y) (hf : f = eqToHom h) (u : F.obj x) :
    HEq ((F.map f).obj u) u := by
  subst hf; subst h
  simp only [eqToHom_refl, F.map_id, Grpd.id_eq_id, Functor.id_obj, heq_eq_eq]

private lemma gMap_map_eqToHom_eq {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y : C} {f : x ⟶ y} (h : x = y) (hf : f = eqToHom h)
    {u₁ u₂ : F.obj x} {v₁ v₂ : F.obj y} (k₁ : u₁ ⟶ u₂) (k₂ : v₁ ⟶ v₂)
    (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂) (hk : HEq k₁ k₂)
    (h₁ : (F.map f).obj u₁ = v₁) (h₂ : v₂ = (F.map f).obj u₂) :
    (F.map f).map k₁ = eqToHom h₁ ≫ k₂ ≫ eqToHom h₂ := by
  subst hf; subst h; cases hu₁; cases hu₂; cases hk
  have hid : F.map (eqToHom rfl) = 𝟭 (F.obj x) := by
    rw [eqToHom_refl, F.map_id, Grpd.id_eq_id]
  rw [gFunctor_eq_map hid]
  rfl

private lemma gMap_map_eqToHom_left_heq {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y : C} {f : x ⟶ y} (h : x = y) (hf : f = eqToHom h)
    {u₁ u₂ : F.obj x} (k : u₁ ⟶ u₂) {b₁ : F.obj y} (hdom : b₁ = (F.map f).obj u₁) :
    HEq (eqToHom hdom ≫ (F.map f).map k) k := by
  subst hf; subst h; subst hdom
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  have hid : F.map (𝟙 x) = 𝟭 (F.obj x) := by rw [F.map_id, Grpd.id_eq_id]
  rw [gFunctor_eq_map hid]
  exact eqToHom_conj_heq _ _ k

private lemma gObj_map_comp_eqToHom {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y z w : C} {f : x ⟶ w} {p : x ⟶ y} {q : y ⟶ z} (h : z = w) (hf : f = p ≫ q ≫ eqToHom h)
    (u : F.obj x) :
    HEq ((F.map f).obj u) ((F.map q).obj ((F.map p).obj u)) := by
  subst hf; subst h
  simp only [eqToHom_refl, Category.comp_id, F.map_comp, Grpd.comp_eq_comp, Functor.comp_obj,
    heq_eq_eq]

private lemma gMap_map_comp_eqToHom_left_heq {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {x y z w : C} {f : x ⟶ w} {p : x ⟶ y} {q : y ⟶ z} (h : z = w) (hf : f = p ≫ q ≫ eqToHom h)
    {u₁ u₂ : F.obj x} (k : u₁ ⟶ u₂)
    {b₁ : F.obj w} (hdom₁ : b₁ = (F.map f).obj u₁)
    {c₁ : F.obj z} (hdom₂ : c₁ = (F.map q).obj ((F.map p).obj u₁)) :
    HEq (eqToHom hdom₁ ≫ (F.map f).map k)
      (eqToHom hdom₂ ≫ (F.map q).map ((F.map p).map k)) := by
  subst hf; subst h; subst hdom₁; subst hdom₂
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
    Category.id_comp]
  have hcomp : F.map (p ≫ q) = F.map p ⋙ F.map q := by rw [F.map_comp, Grpd.comp_eq_comp]
  rw [gFunctor_eq_map hcomp]
  exact eqToHom_conj_heq _ _ ((F.map q).map ((F.map p).map k))

private lemma gObj_map_eqToHom_comp {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {w x y z : C} {f : w ⟶ z} {p : x ⟶ y} {q : y ⟶ z} (h : w = x)
    (hf : f = eqToHom h ≫ p ≫ q) (u : F.obj w) (v : F.obj x) (huv : HEq u v) :
    (F.map f).obj u = (F.map q).obj ((F.map p).obj v) := by
  subst hf; subst h; cases huv
  simp only [eqToHom_refl, Category.id_comp, F.map_comp, Grpd.comp_eq_comp, Functor.comp_obj]

private lemma gMap_map_eqToHom_comp {C : Grpd.{1, 1}} {F : C ⥤ Grpd.{1, 1}}
    {w x y z : C} {f : w ⟶ z} {p : x ⟶ y} {q : y ⟶ z} (h : w = x)
    (hf : f = eqToHom h ≫ p ≫ q)
    {u₁ u₂ : F.obj w} {v₁ v₂ : F.obj x} (k₁ : u₁ ⟶ u₂) (k₂ : v₁ ⟶ v₂)
    (hu₁ : HEq u₁ v₁) (hu₂ : HEq u₂ v₂) (hk : HEq k₁ k₂)
    (h₁ : (F.map f).obj u₁ = (F.map q).obj ((F.map p).obj v₁))
    (h₂ : (F.map q).obj ((F.map p).obj v₂) = (F.map f).obj u₂) :
    (F.map f).map k₁ = eqToHom h₁ ≫ (F.map q).map ((F.map p).map k₂) ≫ eqToHom h₂ := by
  subst hf; subst h; cases hu₁; cases hu₂; cases hk
  have hcomp : F.map (eqToHom rfl ≫ p ≫ q) = F.map p ⋙ F.map q := by
    rw [eqToHom_refl, Category.id_comp, F.map_comp, Grpd.comp_eq_comp]
  rw [gFunctor_eq_map hcomp]
  rfl

private lemma eqToHom_pi_comp_align {C : Type*} [Category C] {a b c d e f : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (m : d ⟶ e) (h4 : e = f) :
    eqToHom h1 ≫ (eqToHom h2 ≫ (eqToHom h3 ≫ m)) ≫ eqToHom h4 =
    eqToHom (h1.trans (h2.trans h3)) ≫ m ≫ eqToHom h4 := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, Category.id_comp]

private lemma depSection_obj_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}} (s : DepSection A P)
    {x y : A} (h : x = y) : HEq (s.obj x) (s.obj y) := by
  subst h; rfl

private lemma depSection_map_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}} (s : DepSection A P)
    {x₁ y₁ x₂ y₂ : A} (hx : x₁ = x₂) (hy : y₁ = y₂) {p₁ : x₁ ⟶ y₁} {p₂ : x₂ ⟶ y₂}
    (hp : p₁ = eqToHom hx ≫ p₂ ≫ eqToHom hy.symm) :
    HEq (s.map p₁) (s.map p₂) := by
  subst hx; subst hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hp
  subst hp; rfl

private lemma depHomotopy_app_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {s₁ s₂ : DepSection A P} (α : s₁ ⟶ s₂) {x y : A} (h : x = y) :
    HEq (α.app x) (α.app y) := by
  subst h; rfl

private lemma grothendieckHom_conj_base {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {z₁ w₁ z₂ w₂ : gExt A P} (h₁ : z₁ = w₁) (h₂ : z₂ = w₂) (f : w₁ ⟶ w₂) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm : z₁ ⟶ z₂).base =
    eqToHom (congrArg GrothendieckObj.fst h₁) ≫ f.base ≫
      eqToHom (congrArg GrothendieckObj.fst h₂).symm := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma depHomotopy_conj_app {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {s₁ t₁ s₂ t₂ : DepSection A P} (h₁ : s₁ = t₁) (h₂ : s₂ = t₂) (α : t₁ ⟶ t₂) (a : A) :
    (eqToHom h₁ ≫ α ≫ eqToHom h₂.symm : s₁ ⟶ s₂).app a =
    eqToHom (congrArg (fun u ↦ u.obj a) h₁) ≫ α.app a ≫
      eqToHom (congrArg (fun u ↦ u.obj a) h₂).symm := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Uniqueness of right inverse in a groupoid in `Grpd.{1, 1}`. -/
theorem grpd_inv_eq_of_comp_eq_id {C : Grpd.{1, 1}} {x y : C} {f : x ⟶ y} {g : y ⟶ x}
    (h : f ≫ g = 𝟙 x) : Groupoid.inv f = g := by
  have h1 := congrArg (Groupoid.inv f ≫ ·) h
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp, Category.comp_id] at h1
  exact h1.symm

/-- Inverse of the identity morphism in `Grpd.{1, 1}`. -/
theorem grpd_inv_id {C : Grpd.{1, 1}} (x : C) : Groupoid.inv (𝟙 x) = 𝟙 x :=
  grpd_inv_eq_of_comp_eq_id (Category.id_comp (𝟙 x))

/-- Inverse of a composition in `Grpd.{1, 1}`. -/
theorem grpd_inv_comp_eq {C : Grpd.{1, 1}} {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
    Groupoid.inv (p ≫ q) = Groupoid.inv q ≫ Groupoid.inv p := by
  apply grpd_inv_eq_of_comp_eq_id
  calc (p ≫ q) ≫ (Groupoid.inv q ≫ Groupoid.inv p)
      = p ≫ (q ≫ Groupoid.inv q) ≫ Groupoid.inv p := by simp only [Category.assoc]
    _ = 𝟙 x := by rw [Groupoid.comp_inv, Category.id_comp, Groupoid.comp_inv]

/-- Inverse of `eqToHom h` in `Grpd.{1, 1}`. -/
theorem grpd_eqToHom_inv {C : Grpd.{1, 1}} {x y : C} (h : x = y) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h
  exact grpd_inv_eq_of_comp_eq_id (by simp only [eqToHom_refl, Category.id_comp])

/-- Functors between groupoids preserve inverses. -/
theorem grpd_functor_map_inv {C D : Grpd.{1, 1}} (F : C ⥤ D) {x y : C} (p : x ⟶ y) :
    F.map (Groupoid.inv p) = Groupoid.inv (F.map p) :=
  (grpd_inv_eq_of_comp_eq_id
    ((F.map_comp p (Groupoid.inv p)).symm.trans
      ((congrArg F.map (Groupoid.comp_inv p)).trans (F.map_id x)))).symm

private lemma depSection_map_eq_aux {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}} (M : DepSection A P)
    {x y : A} {p q : x ⟶ y} (h : p = q) :
    M.map p = eqToHom (congrArg (fun r ↦ (P.map r).obj (M.obj x)) h) ≫ M.map q := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]

private lemma depHomotopy_eqToHom_app {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {s t : DepSection A P} (h : s = t) (a : A) :
    (eqToHom h : s ⟶ t).app a = eqToHom (congrArg (fun u ↦ u.obj a) h) := by
  subst h; rfl

private lemma grothendieckHom_eqToHom_base {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {u v : gExt A P} (h : u = v) :
    (eqToHom h : u ⟶ v).base = eqToHom (congrArg GrothendieckObj.fst h) := by
  subst h; rfl

private lemma grothendieckHom_conj_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {z₁ w₁ z₂ w₂ : gExt A P} (h₁ : z₁ = w₁) (h₂ : z₂ = w₂) (f : w₁ ⟶ w₂) :
    HEq ((eqToHom h₁ ≫ f ≫ eqToHom h₂.symm : z₁ ⟶ z₂)).fiber f.fiber := by
  subst h₁; subst h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ### Lifted Substitution and Fiber Functor in `𝒢` -/

/-- Lifted substitution `θ⁺ : (Γ, A[θ]) ⥤ (Δ, A)` in `𝒢`. -/
abbrev gLiftSub {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) :
    gExt Γ (θ ⋙ A) ⥤ gExt Δ A :=
  gExtSub (gWk Γ (θ ⋙ A) ⋙ θ) (gQ Γ (θ ⋙ A))

/-- Vertical morphism in `gExt Γ A` lying over `𝟙 x`. -/
@[expose]
def gVert {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x : Γ} {a₁ a₂ : A.obj x} (α : a₁ ⟶ a₂) :
    ((⟨x, a₁⟩ : gExt Γ A) ⟶ (⟨x, a₂⟩ : gExt Γ A)) :=
  GrothendieckHom.mk (𝟙 x) (eqToHom (grpd_map_id_obj A x a₁) ≫ α)

/-- Horizontal lift morphism in `gExt Γ A` lying over `p : x ⟶ y`. -/
@[expose]
def gHoriz {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x y : Γ} (p : x ⟶ y) (a : A.obj x) :
    ((⟨x, a⟩ : gExt Γ A) ⟶ (⟨y, (A.map p).obj a⟩ : gExt Γ A)) :=
  GrothendieckHom.mk p (𝟙 ((A.map p).obj a))

/-- Fiber functor `B_x : A.obj x ⥤ Grpd.{1, 1}` of a dependent type `B : gExt Γ A ⥤ Grpd.{1, 1}`. -/
@[expose]
def gFiber {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (B : gExt Γ A ⥤ Grpd.{1, 1}) (x : Γ) :
    A.obj x ⥤ Grpd.{1, 1} where
  obj a := B.obj ⟨x, a⟩
  map {a₁ a₂} α := B.map (gVert α)
  map_id a := by
    have hid : gVert (A := A) (𝟙 a) = 𝟙 (⟨x, a⟩ : gExt Γ A) :=
      GrothendieckHom.ext rfl (heq_of_eq (Category.comp_id _))
    exact (congrArg B.map hid).trans (B.map_id _)
  map_comp {a₁ a₂ a₃} α β := by
    have hc : gVert (A := A) (α ≫ β) = gVert (A := A) α ≫ gVert (A := A) β := by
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
    exact (congrArg B.map hc).trans (B.map_comp _ _)

/-- `gFiber (gLiftSub A θ ⋙ B) x = gFiber B (θ.obj x)` in `𝒢`. -/
theorem gFiber_liftSub {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (B : gExt Δ A ⥤ Grpd.{1, 1})
    (θ : Γ ⥤ Δ) (x : Γ) : gFiber (gLiftSub A θ ⋙ B) x = gFiber B (θ.obj x) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun a₁ a₂ α ↦ ?_)
  have hm : (gLiftSub A θ).map (gVert (A := θ ⋙ A) α) = gVert (A := A) (x := θ.obj x) α := by
    refine GrothendieckHom.ext (θ.map_id x) ?_
    change HEq (eqToHom (grpd_map_id_obj (θ ⋙ A) x a₁) ≫ α)
      (eqToHom (grpd_map_id_obj A (θ.obj x) a₁) ≫ α)
    have hdom : ((θ ⋙ A).map (𝟙 x)).obj a₁ = (A.map (𝟙 (θ.obj x))).obj a₁ := by
      change (A.map (θ.map (𝟙 x))).obj a₁ = _; rw [θ.map_id x]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id])
  exact (congrArg B.map hm).trans (eqToHom_rfl_conj _)

/-- Canonical lift `⟨x, A.map p⁻¹ a⟩ ⟶ ⟨y, a⟩` in `gExt Γ A` along `p : x ⟶ y`. -/
@[expose]
def gLiftBase {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x y : Γ} (p : x ⟶ y) (a : A.obj y) :
    ((⟨x, (A.map (Groupoid.inv p)).obj a⟩ : gExt Γ A) ⟶ (⟨y, a⟩ : gExt Γ A)) :=
  GrothendieckHom.mk p (eqToHom (grpd_map_inv_comp_obj' A p a))

/-- Naturality of `gLiftBase` with respect to vertical morphisms in `gExt Γ A`. -/
theorem gLiftBase_naturality {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x y : Γ}
    (p : x ⟶ y) {a₁ a₂ : A.obj y} (β : a₁ ⟶ a₂) :
    gLiftBase p a₁ ≫ gVert (A := A) β =
      gVert (A := A) ((A.map (Groupoid.inv p)).map β) ≫ gLiftBase p a₂ := by
  refine GrothendieckHom.ext ((Category.comp_id p).trans (Category.id_comp p).symm) ?_
  change HEq
    (eqToHom (grpd_map_comp_obj A p (𝟙 y) _) ≫
      (A.map (𝟙 y)).map (eqToHom (grpd_map_inv_comp_obj' A p a₁)) ≫
      eqToHom (grpd_map_id_obj A y a₁) ≫ β)
    (eqToHom (grpd_map_comp_obj A (𝟙 x) p _) ≫
      (A.map p).map (eqToHom (grpd_map_id_obj A x _) ≫ (A.map (Groupoid.inv p)).map β) ≫
      eqToHom (grpd_map_inv_comp_obj' A p a₂))
  have hL : eqToHom (grpd_map_comp_obj A p (𝟙 y) _) ≫
      (A.map (𝟙 y)).map (eqToHom (grpd_map_inv_comp_obj' A p a₁)) ≫
      eqToHom (grpd_map_id_obj A y a₁) ≫ β =
      eqToHom (by rw [Category.comp_id, grpd_map_inv_comp_obj']) ≫ β := by
    rw [gFunctor_map_eqToHom]
    exact eqToHom_three_eq _ _ _ β
  have hR : eqToHom (grpd_map_comp_obj A (𝟙 x) p _) ≫
      (A.map p).map (eqToHom (grpd_map_id_obj A x _) ≫ (A.map (Groupoid.inv p)).map β) ≫
      eqToHom (grpd_map_inv_comp_obj' A p a₂) =
      eqToHom (by rw [Category.id_comp, grpd_map_inv_comp_obj']) ≫ β := by
    rw [(A.map p).map_comp, gFunctor_map_eqToHom, grpd_map_inv_comp_map' A p β]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hL, hR]
  have hdom : (A.map (p ≫ 𝟙 y)).obj ((A.map (Groupoid.inv p)).obj a₁) =
      (A.map (𝟙 x ≫ p)).obj ((A.map (Groupoid.inv p)).obj a₁) := by
    rw [Category.comp_id, Category.id_comp]
  exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id])

/-! ### Dependent Function Type `gPi` in `𝒢` -/

/-- Commutativity of base lift `gLiftBase` with vertical fiber transport in `𝒢`. -/
theorem gPi_lift_comm {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (B : gExt Γ A ⥤ Grpd.{1, 1})
    {x y : Γ} (p : x ⟶ y) {a₁ a₂ : A.obj y} (β : a₁ ⟶ a₂) :
    B.map (gLiftBase p a₁) ⋙ (gFiber B y).map β =
      (gFiber B x).map ((A.map (Groupoid.inv p)).map β) ⋙ B.map (gLiftBase p a₂) :=
  (B.map_comp (gLiftBase p a₁) (gVert (A := A) β)).symm.trans
    ((congrArg B.map (gLiftBase_naturality p β)).trans
      (B.map_comp (gVert (A := A) ((A.map (Groupoid.inv p)).map β)) (gLiftBase p a₂)))

/-- Transport of a section `s : DepSection (A.obj x) (gFiber B x)` along `p : x ⟶ y`. -/
@[expose]
def gPiMapObj {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (B : gExt Γ A ⥤ Grpd.{1, 1})
    {x y : Γ} (p : x ⟶ y) (s : DepSection (A.obj x) (gFiber B x)) :
    DepSection (A.obj y) (gFiber B y) where
  obj a := (B.map (gLiftBase p a)).obj (s.obj ((A.map (Groupoid.inv p)).obj a))
  map {a₁ a₂} β :=
    eqToHom (congrArg (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₁⟩ ⥤ B.obj ⟨y, a₂⟩ ↦
      F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₁))) (gPi_lift_comm B p β)) ≫
    (B.map (gLiftBase p a₂)).map (s.map ((A.map (Groupoid.inv p)).map β))
  map_id a := by
    have hm := (A.map (Groupoid.inv p)).map_id a
    have hsm : s.map ((A.map (Groupoid.inv p)).map (𝟙 a)) =
        eqToHom (congrArg (fun r ↦ ((gFiber B x).map r).obj (s.obj _)) hm) ≫
        eqToHom (grpd_map_id_obj (gFiber B x) _ (s.obj _)) :=
      (depSection_map_eq_aux s hm).trans (congrArg (eqToHom _ ≫ ·) (s.map_id _))
    have h1 : (B.map (gLiftBase p a)).map (s.map ((A.map (Groupoid.inv p)).map (𝟙 a))) =
        eqToHom _ ≫ eqToHom _ :=
      (congrArg (B.map (gLiftBase p a)).map hsm).trans
        (((B.map (gLiftBase p a)).map_comp _ _).trans
          ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ _)).trans
            (congrArg (eqToHom _ ≫ ·) (gFunctor_map_eqToHom _ _))))
    exact (congrArg (eqToHom _ ≫ ·) h1).trans (eqToHom_three_id _ _ _ _)
  map_comp {a₁ a₂ a₃} β γ := by
    have hm := (A.map (Groupoid.inv p)).map_comp β γ
    have hsm : s.map ((A.map (Groupoid.inv p)).map (β ≫ γ)) =
        eqToHom (congrArg (fun r ↦ ((gFiber B x).map r).obj (s.obj _)) hm) ≫
        eqToHom (grpd_map_comp_obj (gFiber B x) _ _ (s.obj _)) ≫
        ((gFiber B x).map ((A.map (Groupoid.inv p)).map γ)).map
          (s.map ((A.map (Groupoid.inv p)).map β)) ≫
        s.map ((A.map (Groupoid.inv p)).map γ) :=
      (depSection_map_eq_aux s hm).trans (congrArg (eqToHom _ ≫ ·) (s.map_comp _ _))
    have hswap := gFunctor_eq_map (gPi_lift_comm B p γ) (s.map ((A.map (Groupoid.inv p)).map β))
    have hL := (congrArg (B.map (gLiftBase p a₃)).map hsm).trans
      (((B.map (gLiftBase p a₃)).map_comp _ _).trans
        ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ _)).trans
          (congrArg (eqToHom _ ≫ ·)
            (((B.map (gLiftBase p a₃)).map_comp _ _).trans
              ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ _)).trans
                (congrArg (eqToHom _ ≫ ·) ((B.map (gLiftBase p a₃)).map_comp _ _)))))))
    have hβ := congrArg
      (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₁⟩ ⥤ B.obj ⟨y, a₂⟩ ↦
        F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₁))) (gPi_lift_comm B p β)
    have hR := (((gFiber B y).map γ).map_comp (eqToHom hβ)
        ((B.map (gLiftBase p a₂)).map (s.map ((A.map (Groupoid.inv p)).map β)))).trans
      ((congrArg (· ≫ _) (gFunctor_map_eqToHom ((gFiber B y).map γ) hβ)).trans
        (congrArg (eqToHom _ ≫ ·) hswap))
    have hβγ := congrArg
      (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₁⟩ ⥤ B.obj ⟨y, a₃⟩ ↦
        F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₁))) (gPi_lift_comm B p (β ≫ γ))
    have hstep1 := (congrArg (eqToHom hβγ ≫ ·) hL).trans (eqToHom_three_eq _ _ _ _)
    have hstep2 := eqToHom_sandwich_comp
      (grpd_map_comp_obj (gFiber B y) β γ _)
      (congrArg ((gFiber B y).map γ).obj (congrArg
        (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₁⟩ ⥤ B.obj ⟨y, a₂⟩ ↦
          F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₁))) (gPi_lift_comm B p β)))
      (congrArg (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₂⟩ ⥤ B.obj ⟨y, a₃⟩ ↦
        F.obj (((gFiber B x).map ((A.map (Groupoid.inv p)).map β)).obj
          (s.obj ((A.map (Groupoid.inv p)).obj a₁)))) (gPi_lift_comm B p γ))
      ((B.map (gLiftBase p a₃)).map
        (((gFiber B x).map ((A.map (Groupoid.inv p)).map γ)).map
          (s.map ((A.map (Groupoid.inv p)).map β))))
      (congrArg (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₂⟩ ⥤ B.obj ⟨y, a₃⟩ ↦
        F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₂))) (gPi_lift_comm B p γ)).symm
      (congrArg (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj a₂⟩ ⥤ B.obj ⟨y, a₃⟩ ↦
        F.obj (s.obj ((A.map (Groupoid.inv p)).obj a₂))) (gPi_lift_comm B p γ))
      ((B.map (gLiftBase p a₃)).map (s.map ((A.map (Groupoid.inv p)).map γ)))
    have hstep2' : eqToHom _ ≫
          (B.map (gLiftBase p a₃)).map
            (((gFiber B x).map ((A.map (Groupoid.inv p)).map γ)).map
              (s.map ((A.map (Groupoid.inv p)).map β))) ≫
          (B.map (gLiftBase p a₃)).map (s.map ((A.map (Groupoid.inv p)).map γ)) =
        eqToHom _ ≫ ((gFiber B y).map γ).map (eqToHom _ ≫
          (B.map (gLiftBase p a₂)).map (s.map ((A.map (Groupoid.inv p)).map β))) ≫
          eqToHom _ ≫ (B.map (gLiftBase p a₃)).map (s.map ((A.map (Groupoid.inv p)).map γ)) :=
      ((congrArg (fun k ↦ eqToHom _ ≫ _ ≫ k) (Category.id_comp _).symm).trans
        hstep2.symm).trans (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _ ≫ _) hR.symm)
    exact hstep1.trans hstep2'

/-- Identity law for `gLiftBase` in `gExt Γ A`. -/
theorem gLiftBase_id {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (x : Γ) (a : A.obj x) :
    gLiftBase (𝟙 x) a = eqToHom (by
      rw [grpd_inv_id, grpd_map_id_obj]) := by
  have ha : (A.map (Groupoid.inv (𝟙 x))).obj a = a := by rw [grpd_inv_id, grpd_map_id_obj]
  refine GrothendieckHom.ext ?_ ?_
  · exact ((grothendieckHom_eqToHom_base _).trans (eqToHom_refl x rfl)).symm
  · have h1 : ∀ {u : A.obj x} (hu : u = a) (h' : (A.map (𝟙 x)).obj u = a),
        HEq (eqToHom h') ((eqToHom (congrArg (GrothendieckObj.mk x) hu :
          (⟨x, u⟩ : gExt Γ A) = ⟨x, a⟩)).fiber) := by
      intro u hu h'; subst hu; rfl
    exact h1 ha (grpd_map_inv_comp_obj' A (𝟙 x) a)

/-- Composition law for `gLiftBase` in `gExt Γ A`. -/
theorem gLiftBase_comp {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x y z : Γ}
    (p : x ⟶ y) (q : y ⟶ z) (a : A.obj z) :
    gLiftBase (p ≫ q) a =
      eqToHom (by
        rw [grpd_inv_comp_eq, grpd_map_comp_obj]) ≫
      gLiftBase p ((A.map (Groupoid.inv q)).obj a) ≫ gLiftBase q a := by
  have ha : (A.map (Groupoid.inv (p ≫ q))).obj a =
      (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a) := by
    rw [grpd_inv_comp_eq, grpd_map_comp_obj]
  refine GrothendieckHom.ext ?_ ?_
  · have hb : (eqToHom (congrArg (GrothendieckObj.mk x) ha :
        (⟨x, (A.map (Groupoid.inv (p ≫ q))).obj a⟩ : gExt Γ A) =
        ⟨x, (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a)⟩)).base = 𝟙 x :=
      (grothendieckHom_eqToHom_base _).trans (eqToHom_refl x rfl)
    exact (Category.id_comp (p ≫ q)).symm.trans (congrArg (· ≫ (p ≫ q)) hb.symm)
  · have h1 : ∀ {u : A.obj x}
        (hu : u = (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a))
        (h' : (A.map (p ≫ q)).obj u = a),
        HEq (eqToHom h')
          ((eqToHom (congrArg (GrothendieckObj.mk x) hu :
              (⟨x, u⟩ : gExt Γ A) = ⟨x, _⟩) ≫
            gLiftBase p ((A.map (Groupoid.inv q)).obj a) ≫ gLiftBase q a).fiber) := by
      intro u hu h'
      subst hu
      rw [eqToHom_refl, Category.id_comp]
      refine heq_of_eq ?_
      change eqToHom h' = eqToHom (grpd_map_comp_obj A p q _) ≫
        (A.map q).map (eqToHom (grpd_map_inv_comp_obj' A p _)) ≫
        eqToHom (grpd_map_inv_comp_obj' A q a)
      rw [gFunctor_map_eqToHom]
      exact (eqToHom_three_id _ _ _ h').symm
    exact h1 ha (grpd_map_inv_comp_obj' A (p ≫ q) a)

/-- Dependent function type `Π(x : A). B` in `𝒢`. -/
@[expose]
def gPi {Γ : Grpd.{1, 1}} (A : Γ ⥤ Grpd.{1, 1}) (B : gExt Γ A ⥤ Grpd.{1, 1}) :
    Γ ⥤ Grpd.{1, 1} where
  obj x := piGrpd (A.obj x) (gFiber B x)
  map {x y} p :=
    { obj := gPiMapObj B p
      map := fun {s₁ s₂} α ↦
        { app := fun a ↦ (B.map (gLiftBase p a)).map (α.app ((A.map (Groupoid.inv p)).obj a))
          naturality := fun {a₁ a₂} β ↦ by
            have hswap := gFunctor_eq_map (gPi_lift_comm B p β)
              (α.app ((A.map (Groupoid.inv p)).obj a₁))
            have hnat : (B.map (gLiftBase p a₂)).map
                  (((gFiber B x).map ((A.map (Groupoid.inv p)).map β)).map
                    (α.app ((A.map (Groupoid.inv p)).obj a₁))) ≫
                (B.map (gLiftBase p a₂)).map (s₂.map ((A.map (Groupoid.inv p)).map β)) =
                (B.map (gLiftBase p a₂)).map (s₁.map ((A.map (Groupoid.inv p)).map β)) ≫
                (B.map (gLiftBase p a₂)).map (α.app ((A.map (Groupoid.inv p)).obj a₂)) :=
              ((B.map (gLiftBase p a₂)).map_comp _ _).symm.trans
                ((congrArg (B.map (gLiftBase p a₂)).map
                  (α.naturality ((A.map (Groupoid.inv p)).map β))).trans
                  ((B.map (gLiftBase p a₂)).map_comp _ _))
            exact (congrArg (· ≫ _) hswap).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (eqToHom _ ≫ ·)
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·)
                      ((Category.assoc _ _ _).symm.trans
                        ((congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
                          (Category.id_comp _)))).trans hnat))).trans
                  (Category.assoc _ _ _).symm)) }
      map_id := fun s ↦ by
        apply DepHomotopy.ext; funext a; exact (B.map (gLiftBase p a)).map_id _
      map_comp := fun α β ↦ by
        apply DepHomotopy.ext; funext a; exact (B.map (gLiftBase p a)).map_comp _ _ }
  map_id x := by
    have ha : ∀ a : A.obj x, (A.map (Groupoid.inv (𝟙 x))).obj a = a := fun a ↦ by
      rw [grpd_inv_id, grpd_map_id_obj]
    have hobj : ∀ s : DepSection (A.obj x) (gFiber B x), gPiMapObj B (𝟙 x) s = s := by
      intro s
      have hlift_obj : ∀ a : A.obj x, (gPiMapObj B (𝟙 x) s).obj a = s.obj a := fun a ↦
        gObj_map_eqToHom_eq (F := B) (congrArg (GrothendieckObj.mk x) (ha a)) (gLiftBase_id x a)
          (s.obj _) (s.obj a) (depSection_obj_heq s (ha a))
      refine depSection_ext_eqToHom hlift_obj (fun {a₁ a₂} β ↦ ?_)
      have hmapβ : (A.map (Groupoid.inv (𝟙 x))).map β =
          eqToHom (ha a₁) ≫ β ≫ eqToHom (ha a₂).symm := by
        have hid : Groupoid.inv (𝟙 x) = 𝟙 x := grpd_inv_id x
        have h1 : ∀ {r : x ⟶ x} (hr : r = 𝟙 x) (h1 : (A.map r).obj a₁ = a₁)
            (h2 : (A.map r).obj a₂ = a₂),
            (A.map r).map β = eqToHom h1 ≫ β ≫ eqToHom h2.symm := by
          intro r hr h1 h2; subst hr; exact grpd_map_id_map A x β
        exact h1 hid (ha a₁) (ha a₂)
      have hstep := gMap_map_eqToHom_eq (F := B) (congrArg (GrothendieckObj.mk x) (ha a₂))
        (gLiftBase_id x a₂)
        (s.map ((A.map (Groupoid.inv (𝟙 x))).map β)) (s.map β)
        (by
          have h0 : HEq (((gFiber B x).map ((A.map (Groupoid.inv (𝟙 x))).map β)).obj
                (s.obj ((A.map (Groupoid.inv (𝟙 x))).obj a₁)))
              (((gFiber B x).map β).obj (s.obj a₁)) := by
            have := depSection_map_heq s (ha a₁) (ha a₂) hmapβ
            exact HEq.trans (by
              have h1 : ∀ {u v : A.obj x} (hu : u = a₁) (hv : v = a₂)
                  {r : u ⟶ v} (hr : r = eqToHom hu ≫ β ≫ eqToHom hv.symm),
                  HEq (((gFiber B x).map r).obj (s.obj u))
                    (((gFiber B x).map β).obj (s.obj a₁)) := by
                intro u v hu hv r hr; subst hu; subst hv
                rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hr
                subst hr; rfl
              exact h1 (ha a₁) (ha a₂) hmapβ) HEq.rfl
          exact h0)
        (depSection_obj_heq s (ha a₂))
        (depSection_map_heq s (ha a₁) (ha a₂) hmapβ)
        (by
          have h0 : (B.map (gLiftBase (𝟙 x) a₂)).obj
                (((gFiber B x).map ((A.map (Groupoid.inv (𝟙 x))).map β)).obj
                  (s.obj ((A.map (Groupoid.inv (𝟙 x))).obj a₁))) =
              ((gFiber B x).map β).obj (s.obj a₁) :=
            gObj_map_eqToHom_eq (F := B) (congrArg (GrothendieckObj.mk x) (ha a₂))
              (gLiftBase_id x a₂) _ _
              (by
                have h1 : ∀ {u v : A.obj x} (hu : u = a₁) (hv : v = a₂)
                    {r : u ⟶ v} (hr : r = eqToHom hu ≫ β ≫ eqToHom hv.symm),
                    HEq (((gFiber B x).map r).obj (s.obj u))
                      (((gFiber B x).map β).obj (s.obj a₁)) := by
                  intro u v hu hv r hr; subst hu; subst hv
                  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hr
                  subst hr; rfl
                exact h1 (ha a₁) (ha a₂) hmapβ)
          exact h0)
        (hlift_obj a₂).symm
      exact (congrArg (eqToHom _ ≫ ·) hstep).trans (eqToHom_two_eq _ _ _)
    refine CategoryTheory.Functor.ext hobj (fun s₁ s₂ α ↦ ?_)
    apply DepHomotopy.ext; funext a
    refine Eq.trans ?_ (depHomotopy_conj_app (hobj s₁) (hobj s₂) α a).symm
    exact gMap_map_eqToHom_eq (F := B) (congrArg (GrothendieckObj.mk x) (ha a))
      (gLiftBase_id x a) (α.app _) (α.app a)
      (depSection_obj_heq s₁ (ha a)) (depSection_obj_heq s₂ (ha a))
      (depHomotopy_app_heq α (ha a)) _ _
  map_comp {x y z} p q := by
    have ha : ∀ a : A.obj z, (A.map (Groupoid.inv (p ≫ q))).obj a =
        (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a) := fun a ↦ by
      rw [grpd_inv_comp_eq, grpd_map_comp_obj]
    have hmapA : ∀ {a₁ a₂ : A.obj z} (β : a₁ ⟶ a₂),
        (A.map (Groupoid.inv (p ≫ q))).map β =
        eqToHom (ha a₁) ≫ (A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β) ≫
          eqToHom (ha a₂).symm := fun {a₁ a₂} β ↦ by
      have hinv : Groupoid.inv (p ≫ q) = Groupoid.inv q ≫ Groupoid.inv p := grpd_inv_comp_eq p q
      have h1 : ∀ {r : z ⟶ x} (hr : r = Groupoid.inv q ≫ Groupoid.inv p)
          (h1 : (A.map r).obj a₁ = (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁))
          (h2 : (A.map r).obj a₂ = (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₂)),
          (A.map r).map β = eqToHom h1 ≫
            (A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β) ≫ eqToHom h2.symm := by
        intro r hr h1 h2; subst hr; exact grpd_map_comp_map A (Groupoid.inv q) (Groupoid.inv p) β
      exact h1 hinv (ha a₁) (ha a₂)
    have hobj : ∀ s : DepSection (A.obj x) (gFiber B x),
        gPiMapObj B (p ≫ q) s = gPiMapObj B q (gPiMapObj B p s) := by
      intro s
      have hlift_obj : ∀ a : A.obj z,
          (gPiMapObj B (p ≫ q) s).obj a = (gPiMapObj B q (gPiMapObj B p s)).obj a := fun a ↦
        gObj_map_eqToHom_comp (F := B) (congrArg (GrothendieckObj.mk x) (ha a))
          (gLiftBase_comp p q a) (s.obj _) (s.obj _) (depSection_obj_heq s (ha a))
      refine depSection_ext_eqToHom hlift_obj (fun {a₁ a₂} β ↦ ?_)
      have hdom_heq : HEq (((gFiber B x).map ((A.map (Groupoid.inv (p ≫ q))).map β)).obj
            (s.obj ((A.map (Groupoid.inv (p ≫ q))).obj a₁)))
          (((gFiber B x).map ((A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β))).obj
            (s.obj ((A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁)))) := by
        have h1 : ∀ {u v : A.obj x}
            (hu : u = (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁))
            (hv : v = (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₂))
            {r : u ⟶ v} (hr : r = eqToHom hu ≫
              (A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β) ≫ eqToHom hv.symm),
            HEq (((gFiber B x).map r).obj (s.obj u))
              (((gFiber B x).map ((A.map (Groupoid.inv p)).map
                ((A.map (Groupoid.inv q)).map β))).obj
                (s.obj ((A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁)))) := by
          intro u v hu hv r hr; subst hu; subst hv
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hr
          subst hr; rfl
        exact h1 (ha a₁) (ha a₂) (hmapA β)
      have hstep := gMap_map_eqToHom_comp (F := B) (congrArg (GrothendieckObj.mk x) (ha a₂))
        (gLiftBase_comp p q a₂)
        (s.map ((A.map (Groupoid.inv (p ≫ q))).map β))
        (s.map ((A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β)))
        hdom_heq (depSection_obj_heq s (ha a₂))
        (depSection_map_heq s (ha a₁) (ha a₂) (hmapA β))
        (gObj_map_eqToHom_comp (F := B) (congrArg (GrothendieckObj.mk x) (ha a₂))
          (gLiftBase_comp p q a₂) _ _ hdom_heq)
        (hlift_obj a₂).symm
      have hpβ := congrArg
        (fun F : B.obj ⟨x, (A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁)⟩ ⥤
            B.obj ⟨y, (A.map (Groupoid.inv q)).obj a₂⟩ ↦
          F.obj (s.obj ((A.map (Groupoid.inv p)).obj ((A.map (Groupoid.inv q)).obj a₁))))
        (gPi_lift_comm B p ((A.map (Groupoid.inv q)).map β))
      have hR := ((B.map (gLiftBase q a₂)).map_comp (eqToHom hpβ)
          ((B.map (gLiftBase p ((A.map (Groupoid.inv q)).obj a₂))).map
            (s.map ((A.map (Groupoid.inv p)).map ((A.map (Groupoid.inv q)).map β))))).trans
        (congrArg (· ≫ _) (gFunctor_map_eqToHom (B.map (gLiftBase q a₂)) hpβ))
      exact (congrArg (eqToHom _ ≫ ·) hstep).trans
        ((eqToHom_two_eq _ _ _).trans
          ((eqToHom_pi_comp_align _ _ _ _ _).symm.trans
            (congrArg (fun k ↦ eqToHom _ ≫ (eqToHom _ ≫ k) ≫ eqToHom _) hR.symm)))
    refine CategoryTheory.Functor.ext hobj (fun s₁ s₂ α ↦ ?_)
    apply DepHomotopy.ext; funext a
    refine Eq.trans ?_ (depHomotopy_conj_app (hobj s₁) (hobj s₂) _ a).symm
    exact gMap_map_eqToHom_comp (F := B) (congrArg (GrothendieckObj.mk x) (ha a))
      (gLiftBase_comp p q a) (α.app _) (α.app _)
      (depSection_obj_heq s₁ (ha a)) (depSection_obj_heq s₂ (ha a))
      (depHomotopy_app_heq α (ha a)) _ _

/-! ### Dependent Pair Type `gSigma` and Identity Type `gIdTy` in `𝒢` -/

private lemma gSigma_comm {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {x y : Γ}
    (p : x ⟶ y) {a₁ a₂ : A.obj x} (h : a₁ ⟶ a₂) :
    gHoriz p a₁ ≫ gVert (A := A) ((A.map p).map h) = gVert (A := A) h ≫ gHoriz p a₂ := by
  refine GrothendieckHom.ext ((Category.comp_id p).trans (Category.id_comp p).symm) ?_
  change HEq
    (eqToHom (grpd_map_comp_obj A p (𝟙 y) a₁) ≫
      (A.map (𝟙 y)).map (𝟙 _) ≫ eqToHom (grpd_map_id_obj A y _) ≫ (A.map p).map h)
    (eqToHom (grpd_map_comp_obj A (𝟙 x) p a₁) ≫
      (A.map p).map (eqToHom (grpd_map_id_obj A x a₁) ≫ h) ≫ 𝟙 _)
  have hL : eqToHom (grpd_map_comp_obj A p (𝟙 y) a₁) ≫
      (A.map (𝟙 y)).map (𝟙 _) ≫ eqToHom (grpd_map_id_obj A y _) ≫ (A.map p).map h =
      eqToHom (by rw [Category.comp_id]) ≫ (A.map p).map h := by
    rw [(A.map (𝟙 y)).map_id, Category.id_comp]
    exact eqToHom_two_eq _ _ _
  have hR : eqToHom (grpd_map_comp_obj A (𝟙 x) p a₁) ≫
      (A.map p).map (eqToHom (grpd_map_id_obj A x a₁) ≫ h) ≫ 𝟙 _ =
      eqToHom (by rw [Category.id_comp]) ≫ (A.map p).map h := by
    rw [(A.map p).map_comp, gFunctor_map_eqToHom, Category.comp_id]
    exact eqToHom_two_eq _ _ _
  rw [hL, hR]
  have hdom : (A.map (p ≫ 𝟙 y)).obj a₁ = (A.map (𝟙 x ≫ p)).obj a₁ := by
    rw [Category.comp_id, Category.id_comp]
  exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id])

/-- Commutativity of horizontal lift `gHoriz` with vertical fiber transport in `𝒢`. -/
theorem gSigma_lift_comm {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (B : gExt Γ A ⥤ Grpd.{1, 1})
    {x y : Γ} (p : x ⟶ y) {a₁ a₂ : A.obj x} (h : a₁ ⟶ a₂) :
    B.map (gHoriz p a₁) ⋙ (gFiber B y).map ((A.map p).map h) =
      (gFiber B x).map h ⋙ B.map (gHoriz p a₂) :=
  (B.map_comp (gHoriz p a₁) (gVert (A := A) ((A.map p).map h))).symm.trans
    ((congrArg B.map (gSigma_comm p h)).trans
      (B.map_comp (gVert (A := A) h) (gHoriz p a₂)))

/-- Dependent pair type `Σ(x : A). B` in `𝒢`. -/
@[expose]
def gSigma {Γ : Grpd.{1, 1}} (A : Γ ⥤ Grpd.{1, 1}) (B : gExt Γ A ⥤ Grpd.{1, 1}) :
    Γ ⥤ Grpd.{1, 1} where
  obj x := sigmaGrpd (A.obj x) (gFiber B x)
  map {x y} p :=
    { obj := fun z ↦ ⟨(A.map p).obj z.fst, (B.map (gHoriz p z.fst)).obj z.snd⟩
      map := fun {z₁ z₂} h ↦
        { base := (A.map p).map h.base
          fiber :=
            eqToHom (congrArg
              (fun F : B.obj ⟨x, z₁.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z₂.fst⟩ ↦ F.obj z₁.snd)
              (gSigma_lift_comm B p h.base)) ≫
            (B.map (gHoriz p z₂.fst)).map h.fiber }
      map_id := fun z ↦ by
        refine GrothendieckHom.ext ((A.map p).map_id z.fst) ?_
        have hdom : ((gFiber B y).map ((A.map p).map (𝟙 z.fst))).obj
              ((B.map (gHoriz p z.fst)).obj z.snd) =
            ((gFiber B y).map (𝟙 ((A.map p).obj z.fst))).obj
              ((B.map (gHoriz p z.fst)).obj z.snd) :=
          congrArg (fun r ↦ ((gFiber B y).map r).obj _) ((A.map p).map_id z.fst)
        have hL : eqToHom (congrArg
              (fun F : B.obj ⟨x, z.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z.fst⟩ ↦ F.obj z.snd)
              (gSigma_lift_comm B p (𝟙 z.fst))) ≫
            (B.map (gHoriz p z.fst)).map (eqToHom (grpd_map_id_obj (gFiber B x) z.fst z.snd)) =
            eqToHom _ ≫ eqToHom _ :=
          congrArg (eqToHom _ ≫ ·) (gFunctor_map_eqToHom _ _)
        exact HEq.trans (heq_of_eq hL)
          (eqToHom_heq_two hdom _ _ (grpd_map_id_obj (gFiber B y) ((A.map p).obj z.fst) _))
      map_comp := fun {z₁ z₂ z₃} h₁ h₂ ↦ by
        refine GrothendieckHom.ext ((A.map p).map_comp h₁.base h₂.base) ?_
        have hswap := gFunctor_eq_map (gSigma_lift_comm B p h₂.base) h₁.fiber
        have hh12 := congrArg
          (fun F : B.obj ⟨x, z₁.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z₃.fst⟩ ↦ F.obj z₁.snd)
          (gSigma_lift_comm B p (h₁.base ≫ h₂.base))
        have hc := grpd_map_comp_obj (gFiber B x) h₁.base h₂.base z₁.snd
        have hL := (congrArg (eqToHom hh12 ≫ ·)
            (((B.map (gHoriz p z₃.fst)).map_comp (eqToHom hc)
                (((gFiber B x).map h₂.base).map h₁.fiber ≫ h₂.fiber)).trans
              ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ hc)).trans
                (congrArg (eqToHom _ ≫ ·)
                  ((B.map (gHoriz p z₃.fst)).map_comp
                    (((gFiber B x).map h₂.base).map h₁.fiber) h₂.fiber))))).trans
            (eqToHom_two_eq _ _ _)
        have hh1 := congrArg
          (fun F : B.obj ⟨x, z₁.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z₂.fst⟩ ↦ F.obj z₁.snd)
          (gSigma_lift_comm B p h₁.base)
        have hR1 : ((gFiber B y).map ((A.map p).map h₂.base)).map
              (eqToHom hh1 ≫ (B.map (gHoriz p z₂.fst)).map h₁.fiber) =
            eqToHom _ ≫ eqToHom _ ≫
              (B.map (gHoriz p z₃.fst)).map (((gFiber B x).map h₂.base).map h₁.fiber) ≫
              eqToHom _ :=
          (((gFiber B y).map ((A.map p).map h₂.base)).map_comp (eqToHom hh1) _).trans
            ((congrArg (· ≫ _) (gFunctor_map_eqToHom _ hh1)).trans
              (congrArg (eqToHom _ ≫ ·) hswap))
        have hh2 := congrArg
          (fun F : B.obj ⟨x, z₂.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z₃.fst⟩ ↦ F.obj z₂.snd)
          (gSigma_lift_comm B p h₂.base)
        have hR : eqToHom (grpd_map_comp_obj (gFiber B y) ((A.map p).map h₁.base)
              ((A.map p).map h₂.base) ((B.map (gHoriz p z₁.fst)).obj z₁.snd)) ≫
            ((gFiber B y).map ((A.map p).map h₂.base)).map
              (eqToHom hh1 ≫ (B.map (gHoriz p z₂.fst)).map h₁.fiber) ≫
            eqToHom hh2 ≫ (B.map (gHoriz p z₃.fst)).map h₂.fiber =
            eqToHom _ ≫
              (B.map (gHoriz p z₃.fst)).map (((gFiber B x).map h₂.base).map h₁.fiber) ≫
              (B.map (gHoriz p z₃.fst)).map h₂.fiber :=
          (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom hh2 ≫ _) hR1).trans
            ((eqToHom_sandwich_comp _ _ _ _ _ hh2 _).trans
              (congrArg (fun k ↦ eqToHom _ ≫ _ ≫ k)
                ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _))))
        have hdom : ((gFiber B y).map ((A.map p).map (h₁.base ≫ h₂.base))).obj
              ((B.map (gHoriz p z₁.fst)).obj z₁.snd) =
            ((gFiber B y).map ((A.map p).map h₁.base ≫ (A.map p).map h₂.base)).obj
              ((B.map (gHoriz p z₁.fst)).obj z₁.snd) :=
          congrArg (fun r ↦ ((gFiber B y).map r).obj _) ((A.map p).map_comp h₁.base h₂.base)
        exact HEq.trans (heq_of_eq hL) (HEq.trans (eqToHom_heq_comp hdom _ _ _ _)
          (heq_of_eq hR.symm)) }
  map_id x := by
    have hlift : ∀ a : A.obj x,
        gHoriz (A := A) (𝟙 x) a =
        eqToHom (congrArg (GrothendieckObj.mk x) (grpd_map_id_obj A x a).symm) := by
      intro a
      have ha := grpd_map_id_obj A x a
      refine GrothendieckHom.ext
        ((grothendieckHom_eqToHom_base _).trans (eqToHom_refl x rfl)).symm ?_
      have h1 : ∀ {u : A.obj x} (hu : a = u) (h' : (A.map (𝟙 x)).obj a = u),
          HEq (eqToHom h') ((eqToHom (congrArg (GrothendieckObj.mk x) hu :
            (⟨x, a⟩ : gExt Γ A) = ⟨x, u⟩)).fiber) := by
        intro u hu h'; subst hu; rfl
      exact h1 ha.symm rfl
    have hobj : ∀ z : GrothendieckObj (A.obj x) (gFiber B x),
        (⟨(A.map (𝟙 x)).obj z.fst, (B.map (gHoriz (𝟙 x) z.fst)).obj z.snd⟩ :
          GrothendieckObj (A.obj x) (gFiber B x)) = z := fun z ↦
      GrothendieckObj.ext (grpd_map_id_obj A x z.fst)
        (gObj_map_eqToHom_heq (F := B)
          (congrArg (GrothendieckObj.mk x) (grpd_map_id_obj A x z.fst).symm)
          (hlift z.fst) z.snd)
    refine CategoryTheory.Functor.ext hobj (fun z₁ z₂ h ↦ ?_)
    refine GrothendieckHom.ext
      ((grpd_map_id_map A x h.base).trans
        (grothendieckHom_conj_base (hobj z₁) (hobj z₂) h).symm) ?_
    refine HEq.trans ?_ (grothendieckHom_conj_heq (hobj z₁) (hobj z₂) h).symm
    exact gMap_map_eqToHom_left_heq (F := B)
      (congrArg (GrothendieckObj.mk x) (grpd_map_id_obj A x z₂.fst).symm)
      (hlift z₂.fst) h.fiber _
  map_comp {x y z} p q := by
    have hlift : ∀ a : A.obj x,
        gHoriz (A := A) (p ≫ q) a =
        gHoriz (A := A) p a ≫ gHoriz (A := A) q ((A.map p).obj a) ≫
        eqToHom (congrArg (GrothendieckObj.mk z) (grpd_map_comp_obj A p q a).symm) := by
      intro a
      refine GrothendieckHom.ext ?_ ?_
      · have hb : (eqToHom (congrArg (GrothendieckObj.mk z) (grpd_map_comp_obj A p q a).symm :
            (⟨z, (A.map q).obj ((A.map p).obj a)⟩ : gExt Γ A) = _)).base = 𝟙 z :=
          (grothendieckHom_eqToHom_base _).trans (eqToHom_refl z rfl)
        exact congrArg (p ≫ ·) ((Category.comp_id q).symm.trans (congrArg (q ≫ ·) hb.symm))
      · have h1 : ∀ {u : A.obj z} (hu : (A.map q).obj ((A.map p).obj a) = u)
            (h' : (A.map (p ≫ q)).obj a = u),
            HEq (eqToHom h')
              ((gHoriz (A := A) p a ≫ gHoriz (A := A) q ((A.map p).obj a) ≫
                eqToHom (congrArg (GrothendieckObj.mk z) hu :
                  (⟨z, (A.map q).obj ((A.map p).obj a)⟩ : gExt Γ A) = ⟨z, u⟩)).fiber) := by
          intro u hu h'; subst hu
          rw [eqToHom_refl, Category.comp_id]
          refine heq_of_eq ?_
          change eqToHom _ = eqToHom _ ≫ (A.map q).map (𝟙 _) ≫ 𝟙 _
          rw [(A.map q).map_id, Category.id_comp, Category.comp_id]
        exact h1 (grpd_map_comp_obj A p q a).symm rfl
    have hobj : ∀ w : GrothendieckObj (A.obj x) (gFiber B x),
        (⟨(A.map (p ≫ q)).obj w.fst, (B.map (gHoriz (p ≫ q) w.fst)).obj w.snd⟩ :
          GrothendieckObj (A.obj z) (gFiber B z)) =
        ⟨(A.map q).obj ((A.map p).obj w.fst),
          (B.map (gHoriz q ((A.map p).obj w.fst))).obj
            ((B.map (gHoriz p w.fst)).obj w.snd)⟩ := fun w ↦
      GrothendieckObj.ext (grpd_map_comp_obj A p q w.fst)
        (gObj_map_comp_eqToHom (F := B)
          (congrArg (GrothendieckObj.mk z) (grpd_map_comp_obj A p q w.fst).symm)
          (hlift w.fst) w.snd)
    refine CategoryTheory.Functor.ext hobj (fun z₁ z₂ h ↦ ?_)
    have hfp := congrArg
      (fun F : B.obj ⟨x, z₁.fst⟩ ⥤ B.obj ⟨y, (A.map p).obj z₂.fst⟩ ↦ F.obj z₁.snd)
      (gSigma_lift_comm B p h.base)
    have hfq := congrArg
      (fun F : B.obj ⟨y, (A.map p).obj z₁.fst⟩ ⥤
          B.obj ⟨z, (A.map q).obj ((A.map p).obj z₂.fst)⟩ ↦
        F.obj ((B.map (gHoriz p z₁.fst)).obj z₁.snd))
      (gSigma_lift_comm B q ((A.map p).map h.base))
    let rhs : (⟨(A.map q).obj ((A.map p).obj z₁.fst),
          (B.map (gHoriz q ((A.map p).obj z₁.fst))).obj
            ((B.map (gHoriz p z₁.fst)).obj z₁.snd)⟩ :
          GrothendieckObj (A.obj z) (gFiber B z)) ⟶
        ⟨(A.map q).obj ((A.map p).obj z₂.fst),
          (B.map (gHoriz q ((A.map p).obj z₂.fst))).obj
            ((B.map (gHoriz p z₂.fst)).obj z₂.snd)⟩ :=
      GrothendieckHom.mk ((A.map q).map ((A.map p).map h.base))
        (eqToHom hfq ≫
          (B.map (gHoriz q ((A.map p).obj z₂.fst))).map
            (eqToHom hfp ≫ (B.map (gHoriz p z₂.fst)).map h.fiber))
    refine GrothendieckHom.ext
      ((grpd_map_comp_map A p q h.base).trans
        (grothendieckHom_conj_base (hobj z₁) (hobj z₂) rhs).symm) ?_
    refine HEq.trans ?_ (grothendieckHom_conj_heq (hobj z₁) (hobj z₂) rhs).symm
    have hR := (congrArg (eqToHom hfq ≫ ·)
        (((B.map (gHoriz q ((A.map p).obj z₂.fst))).map_comp (eqToHom hfp)
            ((B.map (gHoriz p z₂.fst)).map h.fiber)).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom _ hfp)))).trans
        (eqToHom_two_eq _ _ _)
    refine HEq.trans ?_ (heq_of_eq hR.symm)
    exact gMap_map_comp_eqToHom_left_heq (F := B)
      (congrArg (GrothendieckObj.mk z) (grpd_map_comp_obj A p q z₂.fst).symm)
      (hlift z₂.fst) h.fiber _ _

/-- Hom / identity type `Id_A(M, N)` in `𝒢`. -/
@[expose]
def gIdTy {Γ : Grpd.{1, 1}} (A : Γ ⥤ Grpd.{1, 1}) (M N : DepSection Γ A) :
    Γ ⥤ Grpd.{1, 1} where
  obj x := idGrpd (A.obj x) (M.obj x) (N.obj x)
  map {x y} p :=
    { obj := fun q ↦ Discrete.mk (Groupoid.inv (M.map p) ≫ (A.map p).map q.as ≫ N.map p)
      map := fun f ↦ eqToHom (congrArg
        (fun r ↦ Discrete.mk (Groupoid.inv (M.map p) ≫ (A.map p).map r ≫ N.map p))
        (Discrete.eq_of_hom f))
      map_id := fun _ ↦ gDiscrete_hom_eq _ _
      map_comp := fun _ _ ↦ gDiscrete_hom_eq _ _ }
  map_id x := by
    refine CategoryTheory.Functor.ext (fun q ↦ ?_) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
    apply congrArg Discrete.mk
    rw [M.map_id x, N.map_id x, grpd_map_id_map A x q.as, grpd_eqToHom_inv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  map_comp {x y z} p q := by
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
    apply congrArg Discrete.mk
    rw [M.map_comp p q, N.map_comp p q, grpd_map_comp_map A p q r.as]
    have hinv : Groupoid.inv (eqToHom (grpd_map_comp_obj A p q (M.obj x)) ≫
          (A.map q).map (M.map p) ≫ M.map q) =
        Groupoid.inv (M.map q) ≫ (A.map q).map (Groupoid.inv (M.map p)) ≫
          eqToHom (grpd_map_comp_obj A p q (M.obj x)).symm := by
      apply grpd_inv_eq_of_comp_eq_id
      have hpq := grpd_map_comp_obj A p q (M.obj x)
      calc (eqToHom hpq ≫ (A.map q).map (M.map p) ≫ M.map q) ≫
            (Groupoid.inv (M.map q) ≫ (A.map q).map (Groupoid.inv (M.map p)) ≫ eqToHom hpq.symm)
          = eqToHom hpq ≫ (A.map q).map (M.map p) ≫ (M.map q ≫ Groupoid.inv (M.map q)) ≫
              (A.map q).map (Groupoid.inv (M.map p)) ≫ eqToHom hpq.symm := by
              simp only [Category.assoc]
        _ = eqToHom hpq ≫ ((A.map q).map (M.map p) ≫ (A.map q).map (Groupoid.inv (M.map p))) ≫
              eqToHom hpq.symm := by
              rw [Groupoid.comp_inv, Category.id_comp]; simp only [Category.assoc]
        _ = 𝟙 _ := by
              rw [← (A.map q).map_comp, Groupoid.comp_inv, (A.map q).map_id, Category.id_comp,
                eqToHom_trans, eqToHom_refl]
    rw [hinv, (A.map q).map_comp, (A.map q).map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-! ### Strict Substitution Laws for `El`, `Id`, `Σ`, and `Π` in `𝒢` -/

/-- Substitution law `(El c)[θ] = El (c[θ])` in `𝒢`. -/
theorem gEl_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) (c : DepSection Δ (gConst Δ gUnivGrpd)) :
    gEl (gSubstTm c θ) = θ ⋙ gEl c := by
  refine CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun x y p ↦ ?_)
  refine Eq.trans ?_ (eqToHom_rfl_conj _)
  exact CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)

/-- Substitution law `(Id_A(M, N))[θ] = Id_{A[θ]}(M[θ], N[θ])` in `𝒢`. -/
theorem gIdTy_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) (A : Δ ⥤ Grpd.{1, 1})
    (M N : DepSection Δ A) :
    gIdTy (θ ⋙ A) (gSubstTm M θ) (gSubstTm N θ) = θ ⋙ gIdTy A M N := by
  refine CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun x y p ↦ ?_)
  refine Eq.trans ?_ (eqToHom_rfl_conj _)
  exact CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)

private lemma gFunctor_map_eqToHom_comp_heq {C : Grpd.{1, 1}} (F : C ⥤ Grpd.{1, 1})
    {x y z : C} (h : x = y) (g : y ⟶ z) :
    HEq (F.map (eqToHom h ≫ g)) (F.map g) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private lemma gSigmaMap_congr {A₁ A₂ : Grpd.{1, 1}}
    {Fx₁ Fx₂ : A₁ ⥤ Grpd.{1, 1}} {Fy₁ Fy₂ : A₂ ⥤ Grpd.{1, 1}}
    (hx : Fx₁ = Fx₂) (hy : Fy₁ = Fy₂)
    (fA : A₁ ⥤ A₂)
    (fB₁ : ∀ a : A₁, Fx₁.obj a ⥤ Fy₁.obj (fA.obj a))
    (fB₂ : ∀ a : A₁, Fx₂.obj a ⥤ Fy₂.obj (fA.obj a))
    (hfB : ∀ a : A₁, HEq (fB₁ a) (fB₂ a))
    (P : sigmaGrpd A₁ Fx₁ ⥤ sigmaGrpd A₂ Fy₁) (Q : sigmaGrpd A₁ Fx₂ ⥤ sigmaGrpd A₂ Fy₂)
    (hPobj : ∀ z : GrothendieckObj A₁ Fx₁, P.obj z = ⟨fA.obj z.fst, (fB₁ z.fst).obj z.snd⟩)
    (hQobj : ∀ z : GrothendieckObj A₁ Fx₂, Q.obj z = ⟨fA.obj z.fst, (fB₂ z.fst).obj z.snd⟩)
    (hPbase : ∀ {z₁ z₂ : GrothendieckObj A₁ Fx₁} (h : z₁ ⟶ z₂), HEq (P.map h).base (fA.map h.base))
    (hQbase : ∀ {z₁ z₂ : GrothendieckObj A₁ Fx₂} (h : z₁ ⟶ z₂), HEq (Q.map h).base (fA.map h.base))
    (hPfib : ∀ {z₁ z₂ : GrothendieckObj A₁ Fx₁} (h : z₁ ⟶ z₂),
      ∃ (u : Fy₁.obj (fA.obj z₂.fst)) (e : u = (fB₁ z₂.fst).obj ((Fx₁.map h.base).obj z₁.snd)),
        HEq (P.map h).fiber (eqToHom e ≫ (fB₁ z₂.fst).map h.fiber))
    (hQfib : ∀ {z₁ z₂ : GrothendieckObj A₁ Fx₂} (h : z₁ ⟶ z₂),
      ∃ (u : Fy₂.obj (fA.obj z₂.fst)) (e : u = (fB₂ z₂.fst).obj ((Fx₂.map h.base).obj z₁.snd)),
        HEq (Q.map h).fiber (eqToHom e ≫ (fB₂ z₂.fst).map h.fiber)) :
    P = eqToHom (congrArg (sigmaGrpd A₁) hx) ≫ Q ≫ eqToHom (congrArg (sigmaGrpd A₂) hy).symm := by
  subst hx; subst hy
  have hB : fB₁ = fB₂ := funext fun a ↦ eq_of_heq (hfB a)
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hobj : ∀ z, P.obj z = Q.obj z := fun z ↦ (hPobj z).trans (hQobj z).symm
  refine CategoryTheory.Functor.ext hobj (fun z₁ z₂ h ↦ ?_)
  refine GrothendieckHom.ext ?_ ?_
  · rw [grothendieckHom_conj_base (hobj z₁) (hobj z₂) (Q.map h)]
    exact eq_of_heq (((hPbase h).trans (hQbase h).symm).trans
      (eqToHom_conj_heq _ _ (Q.map h).base).symm)
  · refine HEq.trans ?_ (grothendieckHom_conj_heq (hobj z₁) (hobj z₂) (Q.map h)).symm
    have ⟨u₁, e₁, hm₁⟩ := hPfib h
    have ⟨u₂, e₂, hm₂⟩ := hQfib h
    have hu : u₁ = u₂ := e₁.trans e₂.symm
    subst hu
    exact hm₁.trans hm₂.symm

/-- Substitution law `(Σ(x : A). B)[θ] = Σ(x : A[θ]). B[θ⁺]` in `𝒢`. -/
theorem gSigma_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) :
    gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B) = θ ⋙ gSigma A B := by
  refine CategoryTheory.Functor.ext
    (fun x ↦ congrArg (sigmaGrpd (A.obj (θ.obj x))) (gFiber_liftSub A B θ x))
    (fun x y p ↦ ?_)
  exact gSigmaMap_congr (gFiber_liftSub A B θ x) (gFiber_liftSub A B θ y)
    (A.map (θ.map p))
    (fun a ↦ B.map (gHoriz (θ.map p) a)) (fun a ↦ B.map (gHoriz (θ.map p) a))
    (fun _ ↦ HEq.rfl)
    ((gSigma (θ ⋙ A) (gLiftSub A θ ⋙ B)).map p) ((gSigma A B).map (θ.map p))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun {z₁ z₂} h ↦ ⟨_, _, HEq.rfl⟩) (fun {z₁ z₂} h ↦ ⟨_, _, HEq.rfl⟩)

/-- Action of `gLiftSub A θ` on `gLiftBase p a` in `gExt Δ A`. -/
theorem gLiftSub_map_gLiftBase {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1})
    (θ : Γ ⥤ Δ) {x y : Γ} (p : x ⟶ y) (a : A.obj (θ.obj y)) :
    (gLiftSub A θ).map (gLiftBase (A := θ ⋙ A) p a) =
      eqToHom (congrArg (GrothendieckObj.mk (θ.obj x))
        (congrArg (fun r ↦ (A.map r).obj a) (grpd_functor_map_inv θ p))) ≫
      gLiftBase (A := A) (θ.map p) a := by
  refine GrothendieckHom.ext ?_ ?_
  · have hb := (grothendieckHom_eqToHom_base (congrArg (GrothendieckObj.mk (θ.obj x))
        (congrArg (fun r ↦ (A.map r).obj a) (grpd_functor_map_inv θ p)))).trans (eqToHom_refl _ rfl)
    exact (Category.id_comp (θ.map p)).symm.trans (congrArg (· ≫ θ.map p) hb.symm)
  · have hinv := grpd_functor_map_inv θ p
    have h1 : ∀ {u : A.obj (θ.obj x)} (hu : u = (A.map (Groupoid.inv (θ.map p))).obj a)
        (h' : (A.map (θ.map p)).obj u = a),
        HEq (eqToHom h')
          ((eqToHom (congrArg (GrothendieckObj.mk (θ.obj x)) hu :
              (⟨θ.obj x, u⟩ : gExt Δ A) = ⟨θ.obj x, _⟩) ≫
            gLiftBase (A := A) (θ.map p) a).fiber) := by
      intro u hu h'; subst hu
      rw [eqToHom_refl, Category.id_comp]
      rfl
    exact h1 (congrArg (fun r ↦ (A.map r).obj a) hinv) (grpd_map_inv_comp_obj' (θ ⋙ A) p a)

private lemma gPiMap_congr {A₁ A₂ : Grpd.{1, 1}}
    {Fx₁ Fx₂ : A₁ ⥤ Grpd.{1, 1}} {Fy₁ Fy₂ : A₂ ⥤ Grpd.{1, 1}}
    (hx : Fx₁ = Fx₂) (hy : Fy₁ = Fy₂)
    {fAinv₁ fAinv₂ : A₂ ⥤ A₁} (hA : fAinv₁ = fAinv₂)
    (fB₁ : ∀ a : A₂, Fx₁.obj (fAinv₁.obj a) ⥤ Fy₁.obj a)
    (fB₂ : ∀ a : A₂, Fx₂.obj (fAinv₂.obj a) ⥤ Fy₂.obj a)
    (hfB : ∀ a : A₂, HEq (fB₁ a) (fB₂ a))
    (P : piGrpd A₁ Fx₁ ⥤ piGrpd A₂ Fy₁) (Q : piGrpd A₁ Fx₂ ⥤ piGrpd A₂ Fy₂)
    (hPobj : ∀ s a, (P.obj s).obj a = (fB₁ a).obj (s.obj (fAinv₁.obj a)))
    (hQobj : ∀ s a, (Q.obj s).obj a = (fB₂ a).obj (s.obj (fAinv₂.obj a)))
    (hPmap : ∀ s {a₁ a₂} (β : a₁ ⟶ a₂),
      ∃ (u : Fy₁.obj a₂)
        (e : u = (fB₁ a₂).obj ((Fx₁.map (fAinv₁.map β)).obj (s.obj (fAinv₁.obj a₁)))),
        HEq ((P.obj s).map β) (eqToHom e ≫ (fB₁ a₂).map (s.map (fAinv₁.map β))))
    (hQmap : ∀ s {a₁ a₂} (β : a₁ ⟶ a₂),
      ∃ (u : Fy₂.obj a₂)
        (e : u = (fB₂ a₂).obj ((Fx₂.map (fAinv₂.map β)).obj (s.obj (fAinv₂.obj a₁)))),
        HEq ((Q.obj s).map β) (eqToHom e ≫ (fB₂ a₂).map (s.map (fAinv₂.map β))))
    (hPapp : ∀ {s₁ s₂} (α : s₁ ⟶ s₂) a,
      HEq ((P.map α).app a) ((fB₁ a).map (α.app (fAinv₁.obj a))))
    (hQapp : ∀ {s₁ s₂} (α : s₁ ⟶ s₂) a,
      HEq ((Q.map α).app a) ((fB₂ a).map (α.app (fAinv₂.obj a)))) :
    P = eqToHom (congrArg (piGrpd A₁) hx) ≫ Q ≫ eqToHom (congrArg (piGrpd A₂) hy).symm := by
  subst hx; subst hy; subst hA
  have hB : fB₁ = fB₂ := funext fun a ↦ eq_of_heq (hfB a)
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hobj : ∀ s, P.obj s = Q.obj s := fun s ↦ by
    refine depSection_ext_eqToHom (fun a ↦ (hPobj s a).trans (hQobj s a).symm) (fun {a₁ a₂} β ↦ ?_)
    have ⟨u₁, e₁, hm₁⟩ := hPmap s β
    have ⟨u₂, e₂, hm₂⟩ := hQmap s β
    have hu : u₁ = u₂ := e₁.trans e₂.symm
    subst hu
    have hheq : HEq ((P.obj s).map β) ((Q.obj s).map β) := hm₁.trans hm₂.symm
    exact eq_of_heq (hheq.trans (eqToHom_conj_heq _ _ ((Q.obj s).map β)).symm)
  refine CategoryTheory.Functor.ext hobj (fun s₁ s₂ α ↦ ?_)
  apply DepHomotopy.ext; funext a
  refine Eq.trans ?_ (depHomotopy_conj_app (hobj s₁) (hobj s₂) (Q.map α) a).symm
  have hheq : HEq ((P.map α).app a) ((Q.map α).app a) := (hPapp α a).trans (hQapp α a).symm
  exact eq_of_heq (hheq.trans (eqToHom_conj_heq _ _ ((Q.map α).app a)).symm)

/-- Substitution law `(Π(x : A). B)[θ] = Π(x : A[θ]). B[θ⁺]` in `𝒢`. -/
theorem gPi_subst {Γ Δ : Grpd.{1, 1}} (θ : Γ ⥤ Δ) (A : Δ ⥤ Grpd.{1, 1})
    (B : gExt Δ A ⥤ Grpd.{1, 1}) :
    gPi (θ ⋙ A) (gLiftSub A θ ⋙ B) = θ ⋙ gPi A B := by
  refine CategoryTheory.Functor.ext
    (fun x ↦ congrArg (piGrpd (A.obj (θ.obj x))) (gFiber_liftSub A B θ x))
    (fun x y p ↦ ?_)
  exact gPiMap_congr (gFiber_liftSub A B θ x) (gFiber_liftSub A B θ y)
    (congrArg A.map (grpd_functor_map_inv θ p))
    (fun a ↦ (gLiftSub A θ ⋙ B).map (gLiftBase (A := θ ⋙ A) p a))
    (fun a ↦ B.map (gLiftBase (A := A) (θ.map p) a))
    (fun a ↦ by
      change HEq (B.map ((gLiftSub A θ).map (gLiftBase (A := θ ⋙ A) p a))) _
      rw [gLiftSub_map_gLiftBase A θ p a]
      exact gFunctor_map_eqToHom_comp_heq B _ _)
    ((gPi (θ ⋙ A) (gLiftSub A θ ⋙ B)).map p) ((gPi A B).map (θ.map p))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ {_ _} _ ↦ ⟨_, _, HEq.rfl⟩) (fun _ {_ _} _ ↦ ⟨_, _, HEq.rfl⟩)
    (fun _ _ ↦ HEq.rfl) (fun _ _ ↦ HEq.rfl)

end Papers.arxiv_2308_09621
