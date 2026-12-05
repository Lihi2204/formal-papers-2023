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

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Papers.arxiv_2308_09621.MlttIdentity

/-!
# Pure Groupoid Model `𝒢` of Two-Dimensional Type Theory (2DTT)

Semantic primitives and equations for the categorical interpretation of Two-Dimensional Type
Theory in the category of groupoids `Grpd.{1, 1}` (Hofmann–Streicher / Licata–Harper,
`main.tex:1057-1067`) of Dmitry Filippov, *Canonicity and Computability in Homotopy Type
Theory* (`arXiv:2308.09621`).

## Main definitions

* `Papers.arxiv_2308_09621.SetUniv`, `gUnivGrpd`, `gEl`, `gUa`: univalent universe of small
  discrete types with computational transport along equivalences `Equiv`.
* `Papers.arxiv_2308_09621.gEmpty`, `gExt`, `gBool`, `gUnit`, `gPi`, `gSigma`, `gIdTy`:
  semantic contexts and type formers in `Grpd.{1, 1}`.
* `Papers.arxiv_2308_09621.gMap`, `gMapEq`, `gResp`, `gBoolInd`, `gLam`, `gApp`, `gPair`,
  `gFst`, `gSnd`, `gHomIntro`, `gHomElim`: semantic term and equivalence constructors in `𝒢`.

## Main results

* Strict substitution, groupoid, comprehension, functoriality (`gMap`, `gResp`, `gMapEq`),
  transport coherence (`grpd_map_inv_comp_obj'`), `β`/`η`, and computational univalence equations
  in `𝒢`.
-/

public section

namespace Papers.arxiv_2308_09621

open CategoryTheory

/-! ### General `Grpd.{1, 1}` Coherence Helpers -/

/-- Rewriting `F.map f` along a functor equality `F = G`. -/
theorem gFunctor_eq_map {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    {a b : C} (f : a ⟶ b) :
    F.map f = eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj a) h) ≫ G.map f ≫
      eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj b) h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Helper: `F.map (eqToHom h) = eqToHom (congrArg F.obj h)`. -/
theorem gFunctor_map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b : C} (h : a = b) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h
  exact F.map_id a

/-- Transport along `p⁻¹` followed by `p` is the identity on objects. -/
theorem grpd_map_inv_comp_obj' {A : Grpd.{1, 1}} (P : A ⥤ Grpd.{1, 1}) {x y : A} (p : x ⟶ y)
    (b : P.obj y) : (P.map p).obj ((P.map (Groupoid.inv p)).obj b) = b := by
  rw [← grpd_map_comp_obj P (Groupoid.inv p) p b, Groupoid.inv_comp, grpd_map_id_obj]

/-- Helper: rewriting `P.map (𝟙 x)` on morphisms via `eqToHom`. -/
theorem grpd_map_id_map {A : Grpd.{1, 1}} (P : A ⥤ Grpd.{1, 1}) (x : A) {a b : P.obj x}
    (f : a ⟶ b) :
    (P.map (𝟙 x)).map f = eqToHom (grpd_map_id_obj P x a) ≫ f ≫
      eqToHom (grpd_map_id_obj P x b).symm := by
  have hid : P.map (𝟙 x) = 𝟭 (P.obj x) := by rw [P.map_id, Grpd.id_eq_id]
  exact gFunctor_eq_map hid f

/-- Helper: rewriting `P.map (p ≫ q)` on morphisms via `eqToHom`. -/
theorem grpd_map_comp_map {A : Grpd.{1, 1}} (P : A ⥤ Grpd.{1, 1}) {x y z : A} (p : x ⟶ y)
    (q : y ⟶ z) {a b : P.obj x} (f : a ⟶ b) :
    (P.map (p ≫ q)).map f = eqToHom (grpd_map_comp_obj P p q a) ≫
      (P.map q).map ((P.map p).map f) ≫ eqToHom (grpd_map_comp_obj P p q b).symm := by
  have hc : P.map (p ≫ q) = P.map p ⋙ P.map q := by rw [P.map_comp, Grpd.comp_eq_comp]
  exact gFunctor_eq_map hc f

/-- Helper: rewriting `P.map p` applied to `P.map p⁻¹` on morphisms via `eqToHom`. -/
theorem grpd_map_inv_comp_map' {A : Grpd.{1, 1}} (P : A ⥤ Grpd.{1, 1}) {x y : A} (p : x ⟶ y)
    {a b : P.obj y} (f : a ⟶ b) :
    (P.map p).map ((P.map (Groupoid.inv p)).map f) =
      eqToHom (grpd_map_inv_comp_obj' P p a) ≫ f ≫
      eqToHom (grpd_map_inv_comp_obj' P p b).symm := by
  have hc : P.map (Groupoid.inv p) ⋙ P.map p = 𝟭 (P.obj y) := by
    rw [← Grpd.comp_eq_comp, ← P.map_comp, Groupoid.inv_comp, P.map_id, Grpd.id_eq_id]
  exact gFunctor_eq_map hc f

/-- Helper: rewriting `P.map p` along a morphism equality `h : p = q`. -/
theorem grpd_map_eq_map {A : Grpd.{1, 1}} (P : A ⥤ Grpd.{1, 1}) {x y : A} {p q : x ⟶ y}
    (h : p = q) {a b : P.obj x} (f : a ⟶ b) :
    (P.map p).map f = eqToHom (congrArg (fun r ↦ (P.map r).obj a) h) ≫ (P.map q).map f ≫
      eqToHom (congrArg (fun r ↦ (P.map r).obj b) h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Helper: equality of two `Discrete` morphisms. -/
theorem gDiscrete_hom_eq {X : Type*} {x y : Discrete X} (f g : x ⟶ y) : f = g := by
  cases f; cases g; rfl

/-- Helper: `HEq` between two `Discrete` morphisms with equal endpoints. -/
theorem gDiscrete_hom_heq {X : Type*} {x₁ x₂ y₁ y₂ : Discrete X}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) : HEq f g := by
  subst hx; subst hy
  exact heq_of_eq (gDiscrete_hom_eq f g)

/-- Extensionality helper for `DepSection` using `eqToHom` on the `map` field. -/
theorem depSection_ext_eqToHom {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} {M N : DepSection Γ A}
    (hobj : ∀ x, M.obj x = N.obj x)
    (hmap : ∀ {x y} (p : x ⟶ y),
      M.map p = eqToHom (congrArg (A.map p).obj (hobj x)) ≫ N.map p ≫ eqToHom (hobj y).symm) :
    M = N := by
  have ho : M.obj = N.obj := funext hobj
  cases M with | mk mo mm mid mcomp =>
  cases N with | mk no nm nid ncomp =>
  dsimp only at ho hobj hmap
  subst ho
  congr 1
  funext x y p
  have h := hmap p
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma eqToHom_conj_heq {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : a₂ ⟶ b₂) :
    HEq (eqToHom ha ≫ f ≫ eqToHom hb.symm) f := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma grothendieckHom_conj_fiber_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {z₁ w₁ z₂ w₂ : GrothendieckObj A P} (h₁ : z₁ = w₁) (h₂ : z₂ = w₂) (f : w₁ ⟶ w₂) :
    HEq ((eqToHom h₁ ≫ f ≫ eqToHom h₂.symm : z₁ ⟶ z₂)).fiber f.fiber := by
  subst h₁; subst h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma grothendieckHom_comp_heq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}}
    {z₁ z₂ : GrothendieckObj A P} (f g : z₁ ⟶ z₂) (hb : f.base = g.base)
    (hf : HEq f.fiber g.fiber) : f = g :=
  GrothendieckHom.ext hb hf

/-! ### Contexts, Substitutions, and Substitution Equivalences in `𝒢` -/

/-- Empty context `•` in `𝒢`: the terminal one-object discrete groupoid. -/
abbrev gEmpty : Grpd.{1, 1} := Grpd.of (Discrete PUnit.{2})

/-- Terminal substitution `• : Γ ⥤ •` in `𝒢`. -/
@[expose]
def gEmp (Γ : Grpd.{1, 1}) : Γ ⥤ gEmpty where
  obj _ := Discrete.mk PUnit.unit
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

/-- Unique substitution equivalence `• : emp Γ ⟶ emp Γ` in `𝒢`. -/
@[expose]
def gEmpEq (Γ : Grpd.{1, 1}) : gEmp Γ ⟶ gEmp Γ := 𝟙 (gEmp Γ)

/-- Inverse of a substitution equivalence (natural transformation) in `𝒢`. -/
@[expose]
def gSubEqSymm {Γ Δ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) : θ₂ ⟶ θ₁ where
  app x := Groupoid.inv (δ.app x)
  naturality {x y} f := by
    have hnat := δ.naturality f
    calc θ₂.map f ≫ Groupoid.inv (δ.app y)
        = (Groupoid.inv (δ.app x) ≫ δ.app x) ≫ θ₂.map f ≫ Groupoid.inv (δ.app y) := by
            rw [Groupoid.inv_comp, Category.id_comp]
      _ = Groupoid.inv (δ.app x) ≫ (δ.app x ≫ θ₂.map f) ≫ Groupoid.inv (δ.app y) := by
            simp only [Category.assoc]
      _ = Groupoid.inv (δ.app x) ≫ (θ₁.map f ≫ δ.app y) ≫ Groupoid.inv (δ.app y) := by
            rw [← hnat]
      _ = Groupoid.inv (δ.app x) ≫ θ₁.map f := by
            rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]

/-- Uniqueness of substitutions into `gEmpty`. -/
theorem gEmp_uniq {Γ : Grpd.{1, 1}} (θ : Γ ⥤ gEmpty) : θ = gEmp Γ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
  rcases θ.obj x with ⟨⟨⟩⟩
  rfl

/-- Uniqueness of substitution equivalences into `gEmpty`. -/
theorem gEmpEq_uniq {Γ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ gEmpty} (δ : θ₁ ⟶ θ₂) :
    HEq δ (gEmpEq Γ) := by
  have h1 := gEmp_uniq θ₁
  have h2 := gEmp_uniq θ₂
  subst h1; subst h2
  refine heq_of_eq ?_
  ext x
  exact gDiscrete_hom_eq _ _

/-- Left inverse law on `gSubEqSymm`. -/
theorem gSubEqSymm_trans {Γ Δ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    gSubEqSymm δ ≫ δ = 𝟙 θ₂ := by
  ext x; exact Groupoid.inv_comp (δ.app x)

/-- Right inverse law on `gSubEqSymm`. -/
theorem gSubEq_trans_symm {Γ Δ : Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂) :
    δ ≫ gSubEqSymm δ = 𝟙 θ₁ := by
  ext x; exact Groupoid.comp_inv (δ.app x)

/-- Context extension `Γ, A` in `𝒢`: the Grothendieck construction `sigmaGrpd Γ A`. -/
abbrev gExt (Γ : Grpd.{1, 1}) (A : Γ ⥤ Grpd.{1, 1}) : Grpd.{1, 1} := sigmaGrpd Γ A

/-- Weakening projection `wk : (Γ, A) ⥤ Γ` in `𝒢`. -/
@[expose]
def gWk (Γ : Grpd.{1, 1}) (A : Γ ⥤ Grpd.{1, 1}) : gExt Γ A ⥤ Γ where
  obj z := z.fst
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Top variable `q : (Γ, A) ⊢ A[wk]` in `𝒢`. -/
@[expose]
def gQ (Γ : Grpd.{1, 1}) (A : Γ ⥤ Grpd.{1, 1}) : DepSection (gExt Γ A) (gWk Γ A ⋙ A) where
  obj z := z.snd
  map f := f.fiber
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Substitution extension `(θ, M) : Γ ⥤ (Δ, A)` in `𝒢`. -/
@[expose]
def gExtSub {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} (θ : Γ ⥤ Δ) (M : DepSection Γ (θ ⋙ A)) :
    Γ ⥤ gExt Δ A where
  obj x := ⟨θ.obj x, M.obj x⟩
  map f := ⟨θ.map f, M.map f⟩
  map_id x := by
    refine GrothendieckHom.ext (θ.map_id x) ?_
    change HEq (M.map (𝟙 x)) (eqToHom (grpd_map_id_obj A (θ.obj x) (M.obj x)))
    rw [M.map_id x]
    have hdom : ((θ ⋙ A).map (𝟙 x)).obj (M.obj x) = (A.map (𝟙 (θ.obj x))).obj (M.obj x) := by
      change (A.map (θ.map (𝟙 x))).obj (M.obj x) = _
      rw [θ.map_id x]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans, eqToHom_refl, Category.comp_id])
  map_comp f g := by
    refine GrothendieckHom.ext (θ.map_comp f g) ?_
    change HEq (M.map (f ≫ g))
      (eqToHom (grpd_map_comp_obj A (θ.map f) (θ.map g) (M.obj _)) ≫
        (A.map (θ.map g)).map (M.map f) ≫ M.map g)
    rw [M.map_comp f g]
    have hdom : ((θ ⋙ A).map (f ≫ g)).obj (M.obj _) =
        (A.map (θ.map f ≫ θ.map g)).obj (M.obj _) := by
      change (A.map (θ.map (f ≫ g))).obj (M.obj _) = _
      rw [θ.map_comp f g]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]; rfl)

/-- Substitution on terms `M[θ]` in `𝒢`. -/
@[expose]
def gSubstTm {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} (M : DepSection Δ A) (θ : Γ ⥤ Δ) :
    DepSection Γ (θ ⋙ A) where
  obj x := M.obj (θ.obj x)
  map f := M.map (θ.map f)
  map_id x := by
    have hid := θ.map_id x
    have h : HEq (M.map (θ.map (𝟙 x))) (M.map (𝟙 (θ.obj x))) := by rw [hid]
    rw [M.map_id (θ.obj x)] at h
    refine eq_of_heq (h.trans ?_)
    have hdom : (A.map (𝟙 (θ.obj x))).obj (M.obj (θ.obj x)) =
        ((θ ⋙ A).map (𝟙 x)).obj (M.obj (θ.obj x)) := by
      change _ = (A.map (θ.map (𝟙 x))).obj (M.obj (θ.obj x))
      rw [hid]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans, eqToHom_refl, Category.comp_id])
  map_comp {x y z} f g := by
    have hc := θ.map_comp f g
    have h : HEq (M.map (θ.map (f ≫ g))) (M.map (θ.map f ≫ θ.map g)) := by rw [hc]
    rw [M.map_comp (θ.map f) (θ.map g)] at h
    refine eq_of_heq (h.trans ?_)
    have hdom : (A.map (θ.map f ≫ θ.map g)).obj (M.obj (θ.obj x)) =
        ((θ ⋙ A).map (f ≫ g)).obj (M.obj (θ.obj x)) := by
      change _ = (A.map (θ.map (f ≫ g))).obj (M.obj (θ.obj x))
      rw [hc]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]; rfl)

/-- Substitution on term equivalences `α[θ]` in `𝒢`. -/
@[expose]
def gSubstTmEq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {M₁ M₂ : DepSection Δ A}
    (α : DepHomotopy M₁ M₂) (θ : Γ ⥤ Δ) :
    DepHomotopy (gSubstTm M₁ θ) (gSubstTm M₂ θ) where
  app x := α.app (θ.obj x)
  naturality f := α.naturality (θ.map f)

/-- Type-family functorial transport `map_A δ M` in `𝒢` (`main.tex:1034-1039`). -/
@[expose]
def gMap {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (M : DepSection Γ (θ₁ ⋙ A)) : DepSection Γ (θ₂ ⋙ A) where
  obj x := (A.map (δ.app x)).obj (M.obj x)
  map {x y} f :=
    eqToHom (by
      change (A.map (θ₂.map f)).obj ((A.map (δ.app x)).obj (M.obj x)) =
        (A.map (δ.app y)).obj ((A.map (θ₁.map f)).obj (M.obj x))
      rw [← grpd_map_comp_obj A (δ.app x) (θ₂.map f), ← δ.naturality f,
        grpd_map_comp_obj A (θ₁.map f) (δ.app y)]) ≫
      (A.map (δ.app y)).map (M.map f)
  map_id x := by
    rw [M.map_id x, gFunctor_map_eqToHom (A.map (δ.app x)), eqToHom_trans]
  map_comp {x y z} f g := by
    have hnat := δ.naturality g
    have hcomm : ((θ₂ ⋙ A).map g).map ((A.map (δ.app y)).map (M.map f)) =
        eqToHom (by
          change (A.map (θ₂.map g)).obj ((A.map (δ.app y)).obj _) =
            (A.map (δ.app z)).obj ((A.map (θ₁.map g)).obj _)
          rw [← grpd_map_comp_obj A (δ.app y) (θ₂.map g), ← hnat,
            grpd_map_comp_obj A (θ₁.map g) (δ.app z)]) ≫
        (A.map (δ.app z)).map (((θ₁ ⋙ A).map g).map (M.map f)) ≫
        eqToHom (by
          change (A.map (δ.app z)).obj ((A.map (θ₁.map g)).obj _) =
            (A.map (θ₂.map g)).obj ((A.map (δ.app y)).obj _)
          rw [← grpd_map_comp_obj A (θ₁.map g) (δ.app z), hnat,
            grpd_map_comp_obj A (δ.app y) (θ₂.map g)]) := by
      have h1 : A.map (δ.app y) ⋙ A.map (θ₂.map g) = A.map (θ₁.map g) ⋙ A.map (δ.app z) := by
        rw [← Grpd.comp_eq_comp, ← A.map_comp, ← hnat, A.map_comp, Grpd.comp_eq_comp]
      exact gFunctor_eq_map h1 (M.map f)
    rw [M.map_comp f g, (A.map (δ.app z)).map_comp, (A.map (δ.app z)).map_comp,
      gFunctor_map_eqToHom (A.map (δ.app z)), ((θ₂ ⋙ A).map g).map_comp,
      gFunctor_map_eqToHom ((θ₂ ⋙ A).map g), hcomm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Action of `gMap` on term equivalences `mapEq_A δ α` in `𝒢`. -/
@[expose]
def gMapEq {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {M₁ M₂ : DepSection Γ (θ₁ ⋙ A)} (α : DepHomotopy M₁ M₂) :
    DepHomotopy (gMap A δ M₁) (gMap A δ M₂) where
  app x := (A.map (δ.app x)).map (α.app x)
  naturality {x y} f := by
    dsimp only [gMap]
    have hnat := δ.naturality f
    have hcomm : ((θ₂ ⋙ A).map f).map ((A.map (δ.app x)).map (α.app x)) =
        eqToHom (by
          change (A.map (θ₂.map f)).obj ((A.map (δ.app x)).obj _) =
            (A.map (δ.app y)).obj ((A.map (θ₁.map f)).obj _)
          rw [← grpd_map_comp_obj A (δ.app x) (θ₂.map f), ← hnat,
            grpd_map_comp_obj A (θ₁.map f) (δ.app y)]) ≫
        (A.map (δ.app y)).map (((θ₁ ⋙ A).map f).map (α.app x)) ≫
        eqToHom (by
          change (A.map (δ.app y)).obj ((A.map (θ₁.map f)).obj _) =
            (A.map (θ₂.map f)).obj ((A.map (δ.app x)).obj _)
          rw [← grpd_map_comp_obj A (θ₁.map f) (δ.app y), hnat,
            grpd_map_comp_obj A (δ.app x) (θ₂.map f)]) := by
      have h1 : A.map (δ.app x) ⋙ A.map (θ₂.map f) = A.map (θ₁.map f) ⋙ A.map (δ.app y) := by
        rw [← Grpd.comp_eq_comp, ← A.map_comp, ← hnat, A.map_comp, Grpd.comp_eq_comp]
      exact gFunctor_eq_map h1 (α.app x)
    rw [hcomm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← (A.map (δ.app y)).map_comp, α.naturality f, (A.map (δ.app y)).map_comp]

private lemma eqToHom_self_conj {C : Type*} [Category C] {a b : C}
    (ha : a = a) (hb : b = b) (f : a ⟶ b) : eqToHom ha ≫ f ≫ eqToHom hb = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_eqToHom_comp_eq {C : Type*} [Category C] {a b c d : C}
    (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (f : c ⟶ d) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f = eqToHom h₃ ≫ f := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_triple_comp_eq {C : Type*} [Category C] {a b c d e : C}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h₄ : a = d) (f : d ⟶ e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ f = eqToHom h₄ ≫ f := by
  subst h₁; subst h₂; subst h₃
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_two_eq_two {C : Type*} [Category C] {a b₁ b₂ c d e : C}
    (h₁ : a = b₁) (h₂ : b₁ = c) (k₁ : a = b₂) (k₂ : b₂ = c) (f : c ⟶ d) (h₃ : d = e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃ = eqToHom k₁ ≫ (eqToHom k₂ ≫ f) ≫ eqToHom h₃ := by
  subst h₁; subst h₂; subst k₁; subst h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_two_eq_three {C : Type*} [Category C] {a b₁ b₂ b₃ c d e : C}
    (h₁ : a = b₁) (h₂ : b₁ = c) (k₁ : a = b₂) (k₂ : b₂ = b₃) (k₃ : b₃ = c)
    (f : c ⟶ d) (h₃ : d = e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃ =
      eqToHom k₁ ≫ (eqToHom k₂ ≫ eqToHom k₃ ≫ f) ≫ eqToHom h₃ := by
  subst h₁; subst h₂; subst k₁; subst k₂; subst h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_cancel_mid {C : Type*} [Category C] {a b c d e f : C}
    (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (g : c ⟶ d) (h₄ : d = e) (h₅ : e = d) (k : d ⟶ f) :
    (eqToHom h₁ ≫ eqToHom h₂ ≫ g ≫ eqToHom h₄) ≫ eqToHom h₅ ≫ k = eqToHom h₃ ≫ g ≫ k := by
  subst h₁; subst h₂; subst h₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma depSection_map_eq {A : Grpd.{1, 1}} {P : A ⥤ Grpd.{1, 1}} (M : DepSection A P)
    {x y : A} {p q : x ⟶ y} (h : p = q) :
    M.map p = eqToHom (congrArg (fun r ↦ (P.map r).obj (M.obj x)) h) ≫ M.map q := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]

/-- Term-family functoriality `resp M δ` in `𝒢` (`main.tex:1041-1045`). -/
@[expose]
def gResp {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (M : DepSection Δ A) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) : DepHomotopy (gMap A δ (gSubstTm M θ₁)) (gSubstTm M θ₂) where
  app x := M.map (δ.app x)
  naturality {x y} f := by
    dsimp only [gMap, gSubstTm]
    have h1 := M.map_comp (δ.app x) (θ₂.map f)
    have h2 := M.map_comp (θ₁.map f) (δ.app y)
    have hnat : δ.app x ≫ θ₂.map f = θ₁.map f ≫ δ.app y := (δ.naturality f).symm
    have h3 : eqToHom (by
        change (A.map (θ₂.map f)).obj ((A.map (δ.app x)).obj (M.obj (θ₁.obj x))) =
          (A.map (δ.app x ≫ θ₂.map f)).obj (M.obj (θ₁.obj x))
        rw [grpd_map_comp_obj]) ≫ M.map (δ.app x ≫ θ₂.map f) =
        ((θ₂ ⋙ A).map f).map (M.map (δ.app x)) ≫ M.map (θ₂.map f) := by
      rw [h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl
    have h4 : eqToHom (by
        rw [grpd_map_comp_obj]) ≫ M.map (θ₁.map f ≫ δ.app y) =
        (A.map (δ.app y)).map (M.map (θ₁.map f)) ≫ M.map (δ.app y) := by
      rw [h2, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [Category.assoc, ← h3, ← h4, depSection_map_eq M hnat]
    simp only [eqToHom_trans_assoc]

/-- Substitution equivalence extension `(δ, α) : (θ₁, M₁) ⟶ (θ₂, M₂)` in `𝒢`. -/
@[expose]
def gExtSubEq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {M₁ : DepSection Γ (θ₁ ⋙ A)} {M₂ : DepSection Γ (θ₂ ⋙ A)}
    (α : DepHomotopy (gMap A δ M₁) M₂) : gExtSub θ₁ M₁ ⟶ gExtSub θ₂ M₂ where
  app x := ⟨δ.app x, α.app x⟩
  naturality {x y} f := by
    refine GrothendieckHom.ext (δ.naturality f) ?_
    change HEq
      (eqToHom (grpd_map_comp_obj A (θ₁.map f) (δ.app y) (M₁.obj x)) ≫
        (A.map (δ.app y)).map (M₁.map f) ≫ α.app y)
      (eqToHom (grpd_map_comp_obj A (δ.app x) (θ₂.map f) (M₁.obj x)) ≫
        (A.map (θ₂.map f)).map (α.app x) ≫ M₂.map f)
    have hnat : (A.map (θ₂.map f)).map (α.app x) ≫ M₂.map f =
        eqToHom (by
          change (A.map (θ₂.map f)).obj ((A.map (δ.app x)).obj (M₁.obj x)) =
            (A.map (δ.app y)).obj ((A.map (θ₁.map f)).obj (M₁.obj x))
          rw [← grpd_map_comp_obj A (δ.app x) (θ₂.map f), ← δ.naturality f,
            grpd_map_comp_obj A (θ₁.map f) (δ.app y)]) ≫
        (A.map (δ.app y)).map (M₁.map f) ≫ α.app y := by
      simpa only [gMap, Functor.comp_map, Category.assoc] using α.naturality f
    have hstep : eqToHom (by rw [δ.naturality f]) ≫
        eqToHom (grpd_map_comp_obj A (δ.app x) (θ₂.map f) (M₁.obj x)) ≫
        (A.map (θ₂.map f)).map (α.app x) ≫ M₂.map f =
        eqToHom (grpd_map_comp_obj A (θ₁.map f) (δ.app y) (M₁.obj x)) ≫
        (A.map (δ.app y)).map (M₁.map f) ≫ α.app y :=
      (congrArg (fun k ↦ eqToHom _ ≫ eqToHom _ ≫ k) hnat).trans
        (eqToHom_triple_comp_eq _ _ _ _ _)
    have hdom : (A.map (θ₁.map f ≫ δ.app y)).obj (M₁.obj x) =
        (A.map (δ.app x ≫ θ₂.map f)).obj (M₁.obj x) := by
      rw [δ.naturality f]
    exact (conj_eqToHom_iff_heq _ _ hdom rfl).mp (by
      simpa only [eqToHom_refl, Category.comp_id] using hstep.symm)

/-- Second projection of a substitution equivalence `qEq δ` in `𝒢`. -/
@[expose]
def gQEq {Γ Δ : Grpd.{1, 1}} {A : Δ ⥤ Grpd.{1, 1}} {θ₁ θ₂ : Γ ⥤ gExt Δ A} (δ : θ₁ ⟶ θ₂) :
    DepHomotopy (gMap A (δ ◫ 𝟙 (gWk Δ A)) (gSubstTm (gQ Δ A) θ₁)) (gSubstTm (gQ Δ A) θ₂) where
  app x :=
    eqToHom (by
      change (A.map ((δ ◫ 𝟙 (gWk Δ A)).app x)).obj (θ₁.obj x).snd =
        (A.map (δ.app x).base).obj (θ₁.obj x).snd
      rw [NatTrans.hcomp_app]
      change (A.map (𝟙 (θ₁.obj x).fst ≫ (δ.app x).base)).obj (θ₁.obj x).snd = _
      rw [Category.id_comp]) ≫ (δ.app x).fiber
  naturality {x y} f := by
    have hnat := δ.naturality f
    have hbase : (θ₁.map f).base ≫ (δ.app y).base = (δ.app x).base ≫ (θ₂.map f).base :=
      congrArg GrothendieckHom.base hnat
    have hfib : HEq
        (eqToHom (grpd_map_comp_obj A (θ₁.map f).base (δ.app y).base (θ₁.obj x).snd) ≫
          (A.map (δ.app y).base).map (θ₁.map f).fiber ≫ (δ.app y).fiber)
        (eqToHom (grpd_map_comp_obj A (δ.app x).base (θ₂.map f).base (θ₁.obj x).snd) ≫
          (A.map (θ₂.map f).base).map (δ.app x).fiber ≫ (θ₂.map f).fiber) :=
      (GrothendieckHom.ext_iff.mp hnat).2
    have hdom : (A.map ((θ₁.map f).base ≫ (δ.app y).base)).obj (θ₁.obj x).snd =
        (A.map ((δ.app x).base ≫ (θ₂.map f).base)).obj (θ₁.obj x).snd :=
      congrArg (fun r ↦ (A.map r).obj (θ₁.obj x).snd) hbase
    have hfib' : eqToHom hdom ≫
        eqToHom (grpd_map_comp_obj A (δ.app x).base (θ₂.map f).base (θ₁.obj x).snd) ≫
          (A.map (θ₂.map f).base).map (δ.app x).fiber ≫ (θ₂.map f).fiber =
        eqToHom (grpd_map_comp_obj A (θ₁.map f).base (δ.app y).base (θ₁.obj x).snd) ≫
          (A.map (δ.app y).base).map (θ₁.map f).fiber ≫ (δ.app y).fiber := by
      have := ((conj_eqToHom_iff_heq _ _ hdom rfl).mpr hfib).symm
      simpa only [eqToHom_refl, Category.comp_id, Category.assoc] using this
    have heq_y : (δ ◫ 𝟙 (gWk Δ A)).app y = (δ.app y).base := by
      rw [NatTrans.hcomp_app]; exact Category.id_comp _
    have heq_x : (δ ◫ 𝟙 (gWk Δ A)).app x = (δ.app x).base := by
      rw [NatTrans.hcomp_app]; exact Category.id_comp _
    have hx_obj : (A.map ((δ ◫ 𝟙 (gWk Δ A)).app x)).obj (θ₁.obj x).snd =
        (A.map (δ.app x).base).obj (θ₁.obj x).snd := congrArg (fun r ↦ (A.map r).obj _) heq_x
    have hy_obj : (A.map ((δ ◫ 𝟙 (gWk Δ A)).app y)).obj (θ₁.obj y).snd =
        (A.map (δ.app y).base).obj (θ₁.obj y).snd := congrArg (fun r ↦ (A.map r).obj _) heq_y
    have hstep_obj : (A.map (θ₂.map f).base).obj
          ((A.map ((δ ◫ 𝟙 (gWk Δ A)).app x)).obj (θ₁.obj x).snd) =
        (A.map (δ.app y).base).obj ((A.map (θ₁.map f).base).obj (θ₁.obj x).snd) := by
      rw [hx_obj, ← grpd_map_comp_obj A (δ.app x).base (θ₂.map f).base, ← hbase,
        grpd_map_comp_obj A (θ₁.map f).base (δ.app y).base]
    have hL : (A.map (θ₂.map f).base).map (eqToHom hx_obj ≫ (δ.app x).fiber) ≫ (θ₂.map f).fiber =
        eqToHom (congrArg (A.map (θ₂.map f).base).obj hx_obj) ≫
          (A.map (θ₂.map f).base).map (δ.app x).fiber ≫ (θ₂.map f).fiber :=
      (congrArg (· ≫ (θ₂.map f).fiber)
        (((A.map (θ₂.map f).base).map_comp (eqToHom hx_obj) (δ.app x).fiber).trans
          (congrArg (· ≫ _) (gFunctor_map_eqToHom (A.map (θ₂.map f).base) hx_obj)))).trans
        (Category.assoc _ _ _)
    have hR_obj : (A.map (θ₂.map f).base).obj
          ((A.map ((δ ◫ 𝟙 (gWk Δ A)).app x)).obj (θ₁.obj x).snd) =
        (A.map ((δ ◫ 𝟙 (gWk Δ A)).app y)).obj ((A.map (θ₁.map f).base).obj (θ₁.obj x).snd) :=
      hstep_obj.trans (congrArg (fun r ↦ (A.map r).obj ((A.map (θ₁.map f).base).obj (θ₁.obj x).snd))
        heq_y.symm)
    have hR : (eqToHom hR_obj ≫ (A.map ((δ ◫ 𝟙 (gWk Δ A)).app y)).map (θ₁.map f).fiber) ≫
          eqToHom hy_obj ≫ (δ.app y).fiber =
        eqToHom hstep_obj ≫ (A.map (δ.app y).base).map (θ₁.map f).fiber ≫ (δ.app y).fiber :=
      (congrArg (fun k ↦ (eqToHom hR_obj ≫ k) ≫ eqToHom hy_obj ≫ (δ.app y).fiber)
        (grpd_map_eq_map A heq_y (θ₁.map f).fiber)).trans
        (eqToHom_cancel_mid _ _ _ _ _ _ _)
    have hprefix : (A.map (θ₂.map f).base).obj
          ((A.map ((δ ◫ 𝟙 (gWk Δ A)).app x)).obj (θ₁.obj x).snd) =
        (A.map ((θ₁.map f).base ≫ (δ.app y).base)).obj (θ₁.obj x).snd :=
      (congrArg (A.map (θ₂.map f).base).obj hx_obj).trans
        ((grpd_map_comp_obj A (δ.app x).base (θ₂.map f).base (θ₁.obj x).snd).symm.trans hdom.symm)
    have hmid : eqToHom (congrArg (A.map (θ₂.map f).base).obj hx_obj) ≫
          (A.map (θ₂.map f).base).map (δ.app x).fiber ≫ (θ₂.map f).fiber =
        eqToHom hstep_obj ≫ (A.map (δ.app y).base).map (θ₁.map f).fiber ≫ (δ.app y).fiber :=
      (eqToHom_triple_comp_eq hprefix hdom
          (grpd_map_comp_obj A (δ.app x).base (θ₂.map f).base (θ₁.obj x).snd)
          (congrArg (A.map (θ₂.map f).base).obj hx_obj) _).symm.trans
        ((congrArg (eqToHom hprefix ≫ ·) hfib').trans
          (eqToHom_eqToHom_comp_eq hprefix
            (grpd_map_comp_obj A (θ₁.map f).base (δ.app y).base (θ₁.obj x).snd) hstep_obj _))
    exact hL.trans (hmid.trans hR.symm)

/-! ### `gMap` Functoriality Equations in `𝒢` -/

/-- `gMap A (𝟙 θ) M = M` in `𝒢`. -/
theorem gMap_refl {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ)
    (M : DepSection Γ (θ ⋙ A)) : gMap A (𝟙 θ) M = M := by
  refine depSection_ext_eqToHom (fun x ↦ grpd_map_id_obj A (θ.obj x) (M.obj x)) (fun {x y} f ↦ ?_)
  dsimp only [gMap, NatTrans.id_app, Functor.comp_obj]
  exact (congrArg (eqToHom _ ≫ ·) (grpd_map_id_map A (θ.obj y) (M.map f))).trans
    (eqToHom_eqToHom_comp_eq _ _ _ _)

/-- `gMap A (δ₁ ≫ δ₂) M = gMap A δ₂ (gMap A δ₁ M)` in `𝒢`. -/
theorem gMap_trans {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ θ₃ : Γ ⥤ Δ}
    (δ₁ : θ₁ ⟶ θ₂) (δ₂ : θ₂ ⟶ θ₃) (M : DepSection Γ (θ₁ ⋙ A)) :
    gMap A (δ₁ ≫ δ₂) M = gMap A δ₂ (gMap A δ₁ M) := by
  refine depSection_ext_eqToHom
    (fun x ↦ grpd_map_comp_obj A (δ₁.app x) (δ₂.app x) (M.obj x)) (fun {x y} f ↦ ?_)
  dsimp only [gMap, NatTrans.comp_app]
  have h1 := grpd_map_comp_map A (δ₁.app y) (δ₂.app y) (M.map f)
  have hnat₁ : (A.map (θ₂.map f)).obj ((A.map (δ₁.app x)).obj (M.obj x)) =
      (A.map (δ₁.app y)).obj ((A.map (θ₁.map f)).obj (M.obj x)) := by
    rw [← grpd_map_comp_obj A (δ₁.app x) (θ₂.map f), ← δ₁.naturality f,
      grpd_map_comp_obj A (θ₁.map f) (δ₁.app y)]
  have h2 : (A.map (δ₂.app y)).map (eqToHom hnat₁ ≫ (A.map (δ₁.app y)).map (M.map f)) =
      eqToHom (congrArg (A.map (δ₂.app y)).obj hnat₁) ≫
        (A.map (δ₂.app y)).map ((A.map (δ₁.app y)).map (M.map f)) :=
    ((A.map (δ₂.app y)).map_comp (eqToHom hnat₁) _).trans
      (congrArg (· ≫ _) (gFunctor_map_eqToHom (A.map (δ₂.app y)) hnat₁))
  exact (congrArg (eqToHom _ ≫ ·) h1).trans
    ((eqToHom_two_eq_three _ _ _ _ _ _ _).trans
      (congrArg (fun k ↦ eqToHom _ ≫ (eqToHom _ ≫ k) ≫ eqToHom _) h2.symm))

/-- `gMap (σ ⋙ A) δ M = gMap A (δ ◫ 𝟙 σ) M` in `𝒢`. -/
theorem gMap_substTy {Γ Δ Ξ : Grpd.{1, 1}} (σ : Δ ⥤ Ξ) (A : Ξ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (M : DepSection Γ ((θ₁ ⋙ σ) ⋙ A)) :
    gMap (σ ⋙ A) δ M = gMap A (δ ◫ 𝟙 σ) M := by
  have heq : ∀ x, (δ ◫ 𝟙 σ).app x = σ.map (δ.app x) := fun x ↦ by
    rw [NatTrans.hcomp_app]; exact Category.id_comp _
  refine depSection_ext_eqToHom (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · change (A.map (σ.map (δ.app x))).obj (M.obj x) = (A.map ((δ ◫ 𝟙 σ).app x)).obj (M.obj x)
    rw [heq x]
  · dsimp only [gMap]
    have hm := grpd_map_eq_map A (heq y).symm (M.map f)
    exact (congrArg (eqToHom _ ≫ ·) hm).trans (eqToHom_two_eq_two _ _ _ _ _ _)

/-- `gSubstTm (gMap A δ M) σ = gMap A (𝟙 σ ◫ δ) (gSubstTm M σ)` in `𝒢`. -/
theorem gMap_subst {Γ' Γ Δ : Grpd.{1, 1}} (σ : Γ' ⥤ Γ) (A : Δ ⥤ Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ}
    (δ : θ₁ ⟶ θ₂) (M : DepSection Γ (θ₁ ⋙ A)) :
    gSubstTm (gMap A δ M) σ = gMap A (𝟙 σ ◫ δ) (gSubstTm M σ) := by
  have heq : ∀ x, (𝟙 σ ◫ δ).app x = δ.app (σ.obj x) := fun x ↦ by
    rw [NatTrans.hcomp_app]
    change δ.app (σ.obj x) ≫ θ₂.map (𝟙 (σ.obj x)) = _
    rw [θ₂.map_id, Category.comp_id]
  refine depSection_ext_eqToHom (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · change (A.map (δ.app (σ.obj x))).obj (M.obj (σ.obj x)) =
      (A.map ((𝟙 σ ◫ δ).app x)).obj (M.obj (σ.obj x))
    rw [heq x]
  · dsimp only [gMap, gSubstTm]
    have hm := grpd_map_eq_map A (heq y).symm (M.map (σ.map f))
    exact (congrArg (eqToHom _ ≫ ·) hm).trans (eqToHom_two_eq_two _ _ _ _ _ _)

/-! ### Constant Types (`Bool`, `Unit`, `U`) and `El` / `BoolInd` in `𝒢` -/

/-- Constant type family in `𝒢`. -/
abbrev gConst (Γ : Grpd.{1, 1}) (B : Grpd.{1, 1}) : Γ ⥤ Grpd.{1, 1} := (Functor.const Γ).obj B

/-- Action of a constant type family `gConst Γ B` on morphisms is the identity functor. -/
theorem gConst_map (Γ B : Grpd.{1, 1}) {x y : Γ} (p : x ⟶ y) :
    (gConst Γ B).map p = 𝟙 B :=
  rfl

/-- Boolean groupoid `Discrete (ULift Bool)` in `𝒢` (`main.tex:1065`). -/
abbrev gBool : Grpd.{1, 1} := Grpd.of (Discrete (ULift.{1, 0} Bool))

/-- Unit groupoid `Discrete (ULift PUnit.{1})` in `𝒢`. -/
abbrev gUnit : Grpd.{1, 1} := Grpd.of (Discrete (ULift.{1, 0} PUnit.{1}))

/-- Small set wrapper for objects of the univalent universe `U` in `𝒢`. -/
structure SetUniv : Type 1 where
  /-- Underlying `Type 0` set. -/
  carrier : Type 0

/-- Groupoid structure on `SetUniv` whose morphisms are equivalences `X ≃ Y`. -/
instance instGroupoidSetUniv : Groupoid.{1, 1} SetUniv where
  Hom X Y := ULift.{1, 0} (X.carrier ≃ Y.carrier)
  id X := ULift.up (Equiv.refl X.carrier)
  comp f g := ULift.up (f.down.trans g.down)
  inv f := ULift.up f.down.symm
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl
  inv_comp f := by
    apply ULift.ext
    ext x
    exact f.down.apply_symm_apply x
  comp_inv f := by
    apply ULift.ext
    ext x
    exact f.down.symm_apply_apply x

/-- Univalent universe groupoid `U` in `𝒢`. -/
abbrev gUnivGrpd : Grpd.{1, 1} := Grpd.of SetUniv

/-- `gMap` on any constant type family `gConst Δ B` is the identity on terms. -/
theorem gMap_const {Γ Δ : Grpd.{1, 1}} (B : Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    (M : DepSection Γ (θ₁ ⋙ gConst Δ B)) : gMap (gConst Δ B) δ M = M := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {x y} f ↦ ?_)
  dsimp only [gMap, gConst]
  change eqToHom _ ≫ (𝟙 B : B ⥤ B).map (M.map f) = eqToHom _ ≫ M.map f ≫ eqToHom _
  rw [gFunctor_eq_map (Grpd.id_eq_id (C := B)) (M.map f)]
  simp only [Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (eqToHom_self_conj _ _ _).symm

/-- `gMapEq` on any constant type family `gConst Δ B` is the identity on term equivalences. -/
theorem gMapEq_const {Γ Δ : Grpd.{1, 1}} (B : Grpd.{1, 1}) {θ₁ θ₂ : Γ ⥤ Δ} (δ : θ₁ ⟶ θ₂)
    {M₁ M₂ : DepSection Γ (θ₁ ⋙ gConst Δ B)} (α : DepHomotopy M₁ M₂) :
    HEq (gMapEq (gConst Δ B) δ α) α := by
  have h1 := gMap_const B δ M₁
  have h2 := gMap_const B δ M₂
  refine (conj_eqToHom_iff_heq (C := DepSection Γ (θ₂ ⋙ gConst Δ B)) _ _ h1 h2).mp ?_
  apply DepHomotopy.ext
  funext x
  have happ : ∀ {s t : DepSection Γ (θ₂ ⋙ gConst Δ B)} (h : s = t),
      (eqToHom h : s ⟶ t).app x = eqToHom (congrArg (fun u ↦ u.obj x) h) := by
    intro s t h; subst h; rfl
  change (gMapEq (gConst Δ B) δ α).app x =
    (eqToHom h1 : _ ⟶ _).app x ≫ α.app x ≫ (eqToHom h2.symm : _ ⟶ _).app x
  rw [happ, happ]
  change (𝟙 B : B ⥤ B).map (α.app x) = eqToHom _ ≫ α.app x ≫ eqToHom _
  rw [gFunctor_eq_map (Grpd.id_eq_id (C := B)) (α.app x)]
  simp only [Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (eqToHom_self_conj _ _ _).symm

/-- Constant section `x ↦ b` into a constant type family `gConst Γ B`. -/
@[expose]
def gConstTm (Γ : Grpd.{1, 1}) (B : Grpd.{1, 1}) (b : B) : DepSection Γ (gConst Γ B) where
  obj _ := b
  map _ := 𝟙 b
  map_id _ := rfl
  map_comp _ _ := by
    change 𝟙 b = 𝟙 b ≫ (𝟙 B : B ⥤ B).map (𝟙 b) ≫ 𝟙 b
    rw [gFunctor_eq_map (Grpd.id_eq_id (C := B)) (𝟙 b)]
    simp only [Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Boolean constant `true` in `𝒢`. -/
@[expose]
def gTrue (Γ : Grpd.{1, 1}) : DepSection Γ (gConst Γ gBool) :=
  gConstTm Γ gBool (Discrete.mk (ULift.up true))

/-- Boolean constant `false` in `𝒢`. -/
@[expose]
def gFalse (Γ : Grpd.{1, 1}) : DepSection Γ (gConst Γ gBool) :=
  gConstTm Γ gBool (Discrete.mk (ULift.up false))

/-- Unit constant `*` in `𝒢`. -/
@[expose]
def gTt (Γ : Grpd.{1, 1}) : DepSection Γ (gConst Γ gUnit) :=
  gConstTm Γ gUnit (Discrete.mk (ULift.up PUnit.unit))

/-- Universe code `boolCode : U` in `𝒢`. -/
@[expose]
def gBoolCode (Γ : Grpd.{1, 1}) : DepSection Γ (gConst Γ gUnivGrpd) :=
  gConstTm Γ gUnivGrpd ⟨Bool⟩

/-- Universe code `unitCode : U` in `𝒢`. -/
@[expose]
def gUnitCode (Γ : Grpd.{1, 1}) : DepSection Γ (gConst Γ gUnivGrpd) :=
  gConstTm Γ gUnivGrpd ⟨PUnit.{1}⟩

/-- Singleton substitution `(𝟭 Γ, M) : Γ ⥤ (Γ, A)` in `𝒢`. -/
@[expose]
def gSubSingle {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}} (M : DepSection Γ A) :
    Γ ⥤ gExt Γ A :=
  gExtSub (𝟭 Γ) M

/-- Dependent Boolean eliminator `boolInd C t f b` on objects. -/
private def gBoolIndObj {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (x : Γ) : (u : gBool) → C.obj ⟨x, u⟩
  | ⟨⟨true⟩⟩ => t.obj x
  | ⟨⟨false⟩⟩ => f.obj x

private lemma gSubSingle_bool_map_eq {Γ : Grpd.{1, 1}}
    {b₁ b₂ : DepSection Γ (gConst Γ gBool)} {x y : Γ} (p : x ⟶ y)
    (hx : b₁.obj x = b₂.obj x) (hy : b₁.obj y = b₂.obj y) :
    (gSubSingle b₁).map p =
      eqToHom (by change (⟨x, b₁.obj x⟩ : gExt Γ (gConst Γ gBool)) = ⟨x, b₂.obj x⟩; rw [hx]) ≫
      (gSubSingle b₂).map p ≫
      eqToHom (by change (⟨y, b₂.obj y⟩ : gExt Γ (gConst Γ gBool)) = ⟨y, b₁.obj y⟩; rw [hy]) := by
  have hx' : (gSubSingle b₁).obj x = (gSubSingle b₂).obj x := by
    change (⟨x, b₁.obj x⟩ : gExt Γ (gConst Γ gBool)) = ⟨x, b₂.obj x⟩; rw [hx]
  have hy' : (gSubSingle b₂).obj y = (gSubSingle b₁).obj y := by
    change (⟨y, b₂.obj y⟩ : gExt Γ (gConst Γ gBool)) = ⟨y, b₁.obj y⟩; rw [hy]
  have hbase : ∀ {u v : gExt Γ (gConst Γ gBool)} (h : u = v) (hf : u.fst = v.fst),
      ((eqToHom h : u ⟶ v)).base = eqToHom hf := by
    intro u v h hf; subst h; rfl
  refine GrothendieckHom.ext ?_ ?_
  · change p = (eqToHom hx' : _ ⟶ _).base ≫ p ≫ (eqToHom hy' : _ ⟶ _).base
    rw [hbase hx' rfl, hbase hy' rfl]
    exact (Category.id_comp p).symm.trans (congrArg (𝟙 x ≫ ·) (Category.comp_id p).symm)
  · exact gDiscrete_hom_heq rfl rfl _ _

private lemma gBool_map_obj_eq {Γ : Grpd.{1, 1}} (b : DepSection Γ (gConst Γ gBool))
    {x y : Γ} (p : x ⟶ y) : b.obj x = b.obj y := by
  have h := b.map p
  change (Discrete.mk (b.obj x).as : Discrete _) ⟶ Discrete.mk (b.obj y).as at h
  have heq := Discrete.eq_of_hom h
  cases hx : b.obj x; cases hy : b.obj y
  rw [hx, hy] at heq
  exact congrArg Discrete.mk heq

private lemma gCmap_eqToHom_conj {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    {b₁ b₂ : DepSection Γ (gConst Γ gBool)} {x y : Γ} (p : x ⟶ y)
    (hx : b₁.obj x = b₂.obj x) (hy : b₁.obj y = b₂.obj y) :
    C.map ((gSubSingle b₁).map p) =
      eqToHom (congrArg (fun u ↦ C.obj ⟨x, u⟩) hx) ≫ C.map ((gSubSingle b₂).map p) ≫
      eqToHom (congrArg (fun u ↦ C.obj ⟨y, u⟩) hy.symm) := by
  have hm := gSubSingle_bool_map_eq p hx hy
  rw [hm]
  simp only [Functor.map_comp, gFunctor_map_eqToHom]
  rfl

private lemma gBoolInd_obj_eq {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    {x : Γ} {u v : gBool} (h : u = v) :
    (eqToHom (congrArg (fun w ↦ C.obj ⟨x, w⟩) h) : C.obj ⟨x, u⟩ ⥤ C.obj ⟨x, v⟩).obj
      (gBoolIndObj C t f x u) = gBoolIndObj C t f x v := by
  subst h
  simp only [eqToHom_refl, Grpd.id_eq_id, Functor.id_obj]

private lemma gBoolInd_map_eq_aux {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    {b₁ b₂ : DepSection Γ (gConst Γ gBool)} {x y : Γ} (p : x ⟶ y)
    (hx : b₁.obj x = b₂.obj x) (hy : b₁.obj y = b₂.obj y) :
    (C.map ((gSubSingle b₁).map p)).obj (gBoolIndObj C t f x (b₁.obj x)) =
      (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) :
        C.obj ⟨y, b₂.obj y⟩ ⥤ C.obj ⟨y, b₁.obj y⟩).obj
        ((C.map ((gSubSingle b₂).map p)).obj (gBoolIndObj C t f x (b₂.obj x))) := by
  rw [gCmap_eqToHom_conj C p hx hy, Grpd.comp_eq_comp, Grpd.comp_eq_comp]
  dsimp only [Functor.comp_obj]
  rw [gBoolInd_obj_eq C t f hx]
  rfl

private lemma gBoolInd_eqToHom_obj {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    {y : Γ} {u v : gBool} (h : u = v) :
    (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) h.symm) :
      C.obj ⟨y, v⟩ ⥤ C.obj ⟨y, u⟩).obj (gBoolIndObj C t f y v) = gBoolIndObj C t f y u := by
  subst h
  simp only [eqToHom_refl, Grpd.id_eq_id, Functor.id_obj]

private lemma gBoolInd_eqToHom_comp {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    {y z : Γ} {b₁ b₂ : DepSection Γ (gConst Γ gBool)} (q : y ⟶ z)
    (hy : b₁.obj y = b₂.obj y) (hz : b₁.obj z = b₂.obj z)
    {u v : C.obj ⟨y, b₂.obj y⟩} (k : u ⟶ v) :
    (C.map ((gSubSingle b₁).map q)).map
        ((eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) :
          C.obj ⟨y, b₂.obj y⟩ ⥤ C.obj ⟨y, b₁.obj y⟩).map k) =
      eqToHom (by
        rw [gCmap_eqToHom_conj C q hy hz, Grpd.comp_eq_comp, Grpd.comp_eq_comp]
        dsimp only [Functor.comp_obj]
        have h1 : ∀ {a b : gBool} (hab : a = b) (m : C.obj ⟨y, b⟩),
            (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hab) : C.obj ⟨y, a⟩ ⥤ C.obj ⟨y, b⟩).obj
              ((eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hab.symm) :
                C.obj ⟨y, b⟩ ⥤ C.obj ⟨y, a⟩).obj m) = m := by
          intro a b hab m; subst hab; simp [Grpd.id_eq_id]
        rw [h1 hy u]; rfl) ≫
      (eqToHom (congrArg (fun w ↦ C.obj ⟨z, w⟩) hz.symm) :
        C.obj ⟨z, b₂.obj z⟩ ⥤ C.obj ⟨z, b₁.obj z⟩).map
        ((C.map ((gSubSingle b₂).map q)).map k) ≫
      eqToHom (by
        rw [gCmap_eqToHom_conj C q hy hz, Grpd.comp_eq_comp, Grpd.comp_eq_comp]
        dsimp only [Functor.comp_obj]
        have h1 : ∀ {a b : gBool} (hab : a = b) (m : C.obj ⟨y, b⟩),
            (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hab) : C.obj ⟨y, a⟩ ⥤ C.obj ⟨y, b⟩).obj
              ((eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hab.symm) :
                C.obj ⟨y, b⟩ ⥤ C.obj ⟨y, a⟩).obj m) = m := by
          intro a b hab m; subst hab; simp [Grpd.id_eq_id]
        rw [h1 hy v]; rfl) := by
  have hF : (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) :
      C.obj ⟨y, b₂.obj y⟩ ⥤ C.obj ⟨y, b₁.obj y⟩) ⋙ C.map ((gSubSingle b₁).map q) =
      C.map ((gSubSingle b₂).map q) ⋙
      (eqToHom (congrArg (fun w ↦ C.obj ⟨z, w⟩) hz.symm) :
        C.obj ⟨z, b₂.obj z⟩ ⥤ C.obj ⟨z, b₁.obj z⟩) := by
    have hconj := gCmap_eqToHom_conj C q hy hz
    exact (congrArg (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) ≫ ·) hconj).trans
      ((eqToHom_eqToHom_comp_eq _ _ rfl _).trans
        ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans
          ((Category.id_comp _).trans (Grpd.comp_eq_comp _ _))))
  exact gFunctor_eq_map hF k

private def gBoolIndMapBranch {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) {x y : Γ} (p : x ⟶ y) :
    (bx : Bool) → b.obj x = ⟨⟨bx⟩⟩ →
      (((gSubSingle b ⋙ C).map p).obj (gBoolIndObj C t f x (b.obj x)) ⟶
        gBoolIndObj C t f y (b.obj y))
  | true, hx =>
    have hy : b.obj y = ⟨⟨true⟩⟩ := (gBool_map_obj_eq b p).symm.trans hx
    eqToHom (gBoolInd_map_eq_aux C t f (b₁ := b) (b₂ := gTrue Γ) p hx hy) ≫
    (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) :
      C.obj ⟨y, ⟨⟨true⟩⟩⟩ ⥤ C.obj ⟨y, b.obj y⟩).map (t.map p) ≫
    eqToHom (gBoolInd_eqToHom_obj C t f hy)
  | false, hx =>
    have hy : b.obj y = ⟨⟨false⟩⟩ := (gBool_map_obj_eq b p).symm.trans hx
    eqToHom (gBoolInd_map_eq_aux C t f (b₁ := b) (b₂ := gFalse Γ) p hx hy) ≫
    (eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hy.symm) :
      C.obj ⟨y, ⟨⟨false⟩⟩⟩ ⥤ C.obj ⟨y, b.obj y⟩).map (f.map p) ≫
    eqToHom (gBoolInd_eqToHom_obj C t f hy)

private lemma gBoolIndMapBranch_irrel {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) {x y : Γ} (p : x ⟶ y)
    {bx₁ bx₂ : Bool} (h₁ : b.obj x = ⟨⟨bx₁⟩⟩) (h₂ : b.obj x = ⟨⟨bx₂⟩⟩) :
    gBoolIndMapBranch C t f b p bx₁ h₁ = gBoolIndMapBranch C t f b p bx₂ h₂ := by
  have heq : bx₁ = bx₂ := congrArg (fun u : gBool ↦ u.as.down) (h₁.symm.trans h₂)
  subst heq
  rfl

private lemma eqToHom_nested_conj {C : Type*} [Category C] {a b c d e f : C}
    (h1 : a = b) (h2 : b = c) (k1 : a = c) (m : c ⟶ d) (h3 : d = e) (h4 : e = f) (k2 : d = f) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 = eqToHom k1 ≫ m ≫ eqToHom k2 := by
  subst h1; subst h2; subst h3; subst h4
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_triple_eq {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 = eqToHom h4 := by
  subst h1; subst h2; subst h3
  simp only [eqToHom_refl, Category.id_comp]

private lemma gBoolInd_map_id_branch {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) (x : Γ) :
    (bx : Bool) → (hbx : b.obj x = ⟨⟨bx⟩⟩) →
      gBoolIndMapBranch C t f b (𝟙 x) bx hbx =
        eqToHom (grpd_map_id_obj (gSubSingle b ⋙ C) x (gBoolIndObj C t f x (b.obj x)))
  | true, hbx => by
    dsimp only [gBoolIndMapBranch]
    let Fx : C.obj ⟨x, ⟨⟨true⟩⟩⟩ ⥤ C.obj ⟨x, b.obj x⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨x, w⟩) ((gBool_map_obj_eq b (𝟙 x)).symm.trans hbx).symm)
    have h1 : Fx.map (t.map (𝟙 x)) =
        eqToHom (congrArg Fx.obj (grpd_map_id_obj (gSubSingle (gTrue Γ) ⋙ C) x (t.obj x))) :=
      (congrArg Fx.map (t.map_id x)).trans (gFunctor_map_eqToHom Fx _)
    exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) h1).trans (eqToHom_triple_eq _ _ _ _)
  | false, hbx => by
    dsimp only [gBoolIndMapBranch]
    let Fx : C.obj ⟨x, ⟨⟨false⟩⟩⟩ ⥤ C.obj ⟨x, b.obj x⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨x, w⟩) ((gBool_map_obj_eq b (𝟙 x)).symm.trans hbx).symm)
    have h1 : Fx.map (f.map (𝟙 x)) =
        eqToHom (congrArg Fx.obj (grpd_map_id_obj (gSubSingle (gFalse Γ) ⋙ C) x (f.obj x))) :=
      (congrArg Fx.map (f.map_id x)).trans (gFunctor_map_eqToHom Fx _)
    exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) h1).trans (eqToHom_triple_eq _ _ _ _)

private lemma eqToHom_bool_comp_align {C : Type*} [Category C]
    {a b₁ b₂ b₃ c₁ d e f g h : C}
    (h1 : a = b₁) (h2 : b₁ = c₁) (k1 : a = b₂) (k2 : b₂ = b₃) (k3 : b₃ = c₁)
    (m₁ : c₁ ⟶ d) (r1 : d = e) (r2 : e = f) (r3 : f = d) (m₂ : d ⟶ g) (s : g = h) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m₁ ≫ m₂) ≫ eqToHom s =
      eqToHom k1 ≫ (eqToHom k2 ≫ (eqToHom k3 ≫ m₁ ≫ eqToHom r1) ≫ eqToHom r2) ≫
        eqToHom r3 ≫ m₂ ≫ eqToHom s := by
  subst h1; subst h2; subst k1; subst k2; subst r1; subst r2; subst s
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma gBoolInd_map_comp_branch {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) {x y z : Γ} (p : x ⟶ y) (q : y ⟶ z) :
    (bx : Bool) → (hbx : b.obj x = ⟨⟨bx⟩⟩) →
      gBoolIndMapBranch C t f b (p ≫ q) bx hbx =
        eqToHom (grpd_map_comp_obj (gSubSingle b ⋙ C) p q (gBoolIndObj C t f x (b.obj x))) ≫
        ((gSubSingle b ⋙ C).map q).map (gBoolIndMapBranch C t f b p bx hbx) ≫
        gBoolIndMapBranch C t f b q bx ((gBool_map_obj_eq b p).symm.trans hbx)
  | true, hbx => by
    have hby : b.obj y = ⟨⟨true⟩⟩ := (gBool_map_obj_eq b p).symm.trans hbx
    have hbz : b.obj z = ⟨⟨true⟩⟩ := (gBool_map_obj_eq b q).symm.trans hby
    dsimp only [gBoolIndMapBranch]
    let Fz : C.obj ⟨z, ⟨⟨true⟩⟩⟩ ⥤ C.obj ⟨z, b.obj z⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨z, w⟩) hbz.symm)
    let Fy : C.obj ⟨y, ⟨⟨true⟩⟩⟩ ⥤ C.obj ⟨y, b.obj y⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hby.symm)
    let Cq : C.obj ⟨y, b.obj y⟩ ⥤ C.obj ⟨z, b.obj z⟩ := C.map ((gSubSingle b).map q)
    have hL : Fz.map (t.map (p ≫ q)) =
        eqToHom (congrArg Fz.obj (grpd_map_comp_obj (gSubSingle (gTrue Γ) ⋙ C) p q (t.obj x))) ≫
          Fz.map ((C.map ((gSubSingle (gTrue Γ)).map q)).map (t.map p)) ≫
          Fz.map (t.map q) :=
      (congrArg Fz.map (t.map_comp p q)).trans
        ((Fz.map_comp _ _).trans
          ((congrArg (· ≫ _) (gFunctor_map_eqToHom Fz _)).trans
            (congrArg (eqToHom _ ≫ ·) (Fz.map_comp _ _))))
    have hR :=
      (Cq.map_comp (eqToHom (gBoolInd_map_eq_aux C t f (b₁ := b) (b₂ := gTrue Γ) p hbx hby))
        (Fy.map (t.map p) ≫ eqToHom (gBoolInd_eqToHom_obj C t f hby))).trans
        ((congrArg (· ≫ _) (gFunctor_map_eqToHom Cq _)).trans
          (congrArg (eqToHom _ ≫ ·)
            ((Cq.map_comp (Fy.map (t.map p)) (eqToHom (gBoolInd_eqToHom_obj C t f hby))).trans
              ((congrArg (· ≫ _) (gBoolInd_eqToHom_comp C (b₁ := b) (b₂ := gTrue Γ)
                  q hby hbz (t.map p))).trans
                (congrArg (_ ≫ ·) (gFunctor_map_eqToHom Cq _))))))
    exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) hL).trans
      ((eqToHom_bool_comp_align _ _ _ _ _ _ _ _ _ _ _).trans
        (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _ ≫ Fz.map (t.map q) ≫ eqToHom _) hR.symm))
  | false, hbx => by
    have hby : b.obj y = ⟨⟨false⟩⟩ := (gBool_map_obj_eq b p).symm.trans hbx
    have hbz : b.obj z = ⟨⟨false⟩⟩ := (gBool_map_obj_eq b q).symm.trans hby
    dsimp only [gBoolIndMapBranch]
    let Fz : C.obj ⟨z, ⟨⟨false⟩⟩⟩ ⥤ C.obj ⟨z, b.obj z⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨z, w⟩) hbz.symm)
    let Fy : C.obj ⟨y, ⟨⟨false⟩⟩⟩ ⥤ C.obj ⟨y, b.obj y⟩ :=
      eqToHom (congrArg (fun w ↦ C.obj ⟨y, w⟩) hby.symm)
    let Cq : C.obj ⟨y, b.obj y⟩ ⥤ C.obj ⟨z, b.obj z⟩ := C.map ((gSubSingle b).map q)
    have hL : Fz.map (f.map (p ≫ q)) =
        eqToHom (congrArg Fz.obj (grpd_map_comp_obj (gSubSingle (gFalse Γ) ⋙ C) p q (f.obj x))) ≫
          Fz.map ((C.map ((gSubSingle (gFalse Γ)).map q)).map (f.map p)) ≫
          Fz.map (f.map q) :=
      (congrArg Fz.map (f.map_comp p q)).trans
        ((Fz.map_comp _ _).trans
          ((congrArg (· ≫ _) (gFunctor_map_eqToHom Fz _)).trans
            (congrArg (eqToHom _ ≫ ·) (Fz.map_comp _ _))))
    have hR :=
      (Cq.map_comp (eqToHom (gBoolInd_map_eq_aux C t f (b₁ := b) (b₂ := gFalse Γ) p hbx hby))
        (Fy.map (f.map p) ≫ eqToHom (gBoolInd_eqToHom_obj C t f hby))).trans
        ((congrArg (· ≫ _) (gFunctor_map_eqToHom Cq _)).trans
          (congrArg (eqToHom _ ≫ ·)
            ((Cq.map_comp (Fy.map (f.map p)) (eqToHom (gBoolInd_eqToHom_obj C t f hby))).trans
              ((congrArg (· ≫ _) (gBoolInd_eqToHom_comp C (b₁ := b) (b₂ := gFalse Γ)
                  q hby hbz (f.map p))).trans
                (congrArg (_ ≫ ·) (gFunctor_map_eqToHom Cq _))))))
    exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) hL).trans
      ((eqToHom_bool_comp_align _ _ _ _ _ _ _ _ _ _ _).trans
        (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _ ≫ Fz.map (f.map q) ≫ eqToHom _) hR.symm))

/-- Dependent Boolean eliminator `boolInd C t f b` in `𝒢`. -/
def gBoolInd {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) : DepSection Γ (gSubSingle b ⋙ C) where
  obj x := gBoolIndObj C t f x (b.obj x)
  map {x _} p := gBoolIndMapBranch C t f b p (b.obj x).as.down rfl
  map_id x := gBoolInd_map_id_branch C t f b x (b.obj x).as.down rfl
  map_comp {x _ _} p q :=
    (gBoolInd_map_comp_branch C t f b p q (b.obj x).as.down rfl).trans
      (congrArg (eqToHom _ ≫ ((gSubSingle b ⋙ C).map q).map _ ≫ ·)
        (gBoolIndMapBranch_irrel C t f b q _ rfl))

/-- `boolInd` β-rule at `true` in `𝒢`. -/
theorem gBoolInd_true {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C)) :
    gBoolInd C t f (gTrue Γ) = t := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {x y} p ↦ ?_)
  dsimp only [gBoolInd, gBoolIndMapBranch, gTrue, gConstTm]
  have hid : (eqToHom (rfl : C.obj ⟨y, ⟨⟨true⟩⟩⟩ = C.obj ⟨y, ⟨⟨true⟩⟩⟩) :
      C.obj ⟨y, ⟨⟨true⟩⟩⟩ ⥤ C.obj ⟨y, ⟨⟨true⟩⟩⟩) = 𝟭 (C.obj ⟨y, ⟨⟨true⟩⟩⟩) := by
    rw [eqToHom_refl, Grpd.id_eq_id]
  exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) (gFunctor_eq_map hid (t.map p))).trans
    (eqToHom_nested_conj _ _ _ (t.map p) _ _ _)

/-- `boolInd` β-rule at `false` in `𝒢`. -/
theorem gBoolInd_false {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C)) :
    gBoolInd C t f (gFalse Γ) = f := by
  refine depSection_ext_eqToHom (fun _ ↦ by rfl) (fun {x y} p ↦ ?_)
  dsimp only [gBoolInd, gBoolIndMapBranch, gFalse, gConstTm]
  have hid : (eqToHom (rfl : C.obj ⟨y, ⟨⟨false⟩⟩⟩ = C.obj ⟨y, ⟨⟨false⟩⟩⟩) :
      C.obj ⟨y, ⟨⟨false⟩⟩⟩ ⥤ C.obj ⟨y, ⟨⟨false⟩⟩⟩) = 𝟭 (C.obj ⟨y, ⟨⟨false⟩⟩⟩) := by
    rw [eqToHom_refl, Grpd.id_eq_id]
  exact (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) (gFunctor_eq_map hid (f.map p))).trans
    (eqToHom_nested_conj _ _ _ (f.map p) _ _ _)

private lemma eqToHom_conj_heq_m {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) (m : b ⟶ c) : HEq (eqToHom h1 ≫ m ≫ eqToHom h2) m := by
  subst h1; subst h2; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]

private lemma eqToHom_functor_map_heq {G₁ G₂ : Grpd.{1, 1}} (h : G₁ = G₂) {u v : G₁} (m : u ⟶ v) :
    HEq ((eqToHom h : G₁ ⥤ G₂).map m) m := by
  subst h
  have hid : (eqToHom (rfl : G₁ = G₁) : G₁ ⥤ G₁) = 𝟭 G₁ := by
    rw [eqToHom_refl, Grpd.id_eq_id]
  exact (heq_of_eq (gFunctor_eq_map hid m)).trans (eqToHom_conj_heq_m _ _ m)

/-- Pointwise object value of `gBoolInd` when `b.obj x = true`. -/
theorem gBoolInd_obj_true_heq {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) (x : Γ) (h : b.obj x = ⟨⟨true⟩⟩) :
    HEq ((gBoolInd C t f b).obj x) (t.obj x) := by
  change HEq (gBoolIndObj C t f x (b.obj x)) (gBoolIndObj C t f x ⟨⟨true⟩⟩)
  have haux : ∀ {u v : gBool}, u = v → HEq (gBoolIndObj C t f x u) (gBoolIndObj C t f x v) := by
    intro u v huv; subst huv; rfl
  exact haux h

/-- Pointwise object value of `gBoolInd` when `b.obj x = false`. -/
theorem gBoolInd_obj_false_heq {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) (x : Γ) (h : b.obj x = ⟨⟨false⟩⟩) :
    HEq ((gBoolInd C t f b).obj x) (f.obj x) := by
  change HEq (gBoolIndObj C t f x (b.obj x)) (gBoolIndObj C t f x ⟨⟨false⟩⟩)
  have haux : ∀ {u v : gBool}, u = v → HEq (gBoolIndObj C t f x u) (gBoolIndObj C t f x v) := by
    intro u v huv; subst huv; rfl
  exact haux h

/-- Pointwise morphism action of `gBoolInd` when `b.obj x = true`. -/
theorem gBoolInd_map_true_heq {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) {x y : Γ} (p : x ⟶ y) (h : b.obj x = ⟨⟨true⟩⟩) :
    HEq ((gBoolInd C t f b).map p) (t.map p) := by
  have heq : (gBoolInd C t f b).map p = gBoolIndMapBranch C t f b p true h :=
    gBoolIndMapBranch_irrel C t f b p rfl h
  rw [heq]
  dsimp only [gBoolIndMapBranch]
  exact (eqToHom_conj_heq_m _ _ _).trans (eqToHom_functor_map_heq _ (t.map p))

/-- Pointwise morphism action of `gBoolInd` when `b.obj x = false`. -/
theorem gBoolInd_map_false_heq {Γ : Grpd.{1, 1}} (C : gExt Γ (gConst Γ gBool) ⥤ Grpd.{1, 1})
    (t : DepSection Γ (gSubSingle (gTrue Γ) ⋙ C))
    (f : DepSection Γ (gSubSingle (gFalse Γ) ⋙ C))
    (b : DepSection Γ (gConst Γ gBool)) {x y : Γ} (p : x ⟶ y) (h : b.obj x = ⟨⟨false⟩⟩) :
    HEq ((gBoolInd C t f b).map p) (f.map p) := by
  have heq : (gBoolInd C t f b).map p = gBoolIndMapBranch C t f b p false h :=
    gBoolIndMapBranch_irrel C t f b p rfl h
  rw [heq]
  dsimp only [gBoolIndMapBranch]
  exact (eqToHom_conj_heq_m _ _ _).trans (eqToHom_functor_map_heq _ (f.map p))

/-- Unit η-rule in `𝒢`: every term of `gUnit` equals `gTt`. -/
theorem gUnit_eta {Γ : Grpd.{1, 1}} (M : DepSection Γ (gConst Γ gUnit)) : M = gTt Γ := by
  refine depSection_ext_eqToHom (fun x ↦ ?_) (fun {x y} p ↦ gDiscrete_hom_eq _ _)
  rcases M.obj x with ⟨⟨⟨⟩⟩⟩
  rfl

/-- Unit uniqueness on term equivalences in `𝒢`. -/
theorem gUnit_hom_uniq {Γ : Grpd.{1, 1}} {M₁ M₂ : DepSection Γ (gConst Γ gUnit)}
    (α : DepHomotopy M₁ M₂) : HEq α (𝟙 (gTt Γ)) := by
  have h1 := gUnit_eta M₁
  have h2 := gUnit_eta M₂
  subst h1; subst h2
  refine heq_of_eq ?_
  apply DepHomotopy.ext
  funext x
  exact gDiscrete_hom_eq _ _

/-- Decoding `El c` of a universe term `c : Γ ⊢ U` into a discrete type family in `𝒢`. -/
@[expose]
def gEl {Γ : Grpd.{1, 1}} (c : DepSection Γ (gConst Γ gUnivGrpd)) : Γ ⥤ Grpd.{1, 1} where
  obj x := Grpd.of (Discrete (ULift.{1, 0} (c.obj x).carrier))
  map {x y} p :=
    { obj := fun u ↦ Discrete.mk (ULift.up ((c.map p).down u.as.down))
      map := fun f ↦ eqToHom (congrArg
        (fun v ↦ Discrete.mk (ULift.up ((c.map p).down v.down))) (Discrete.eq_of_hom f))
      map_id := fun _ ↦ gDiscrete_hom_eq _ _
      map_comp := fun _ _ ↦ gDiscrete_hom_eq _ _ }
  map_id x := by
    refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
    change Discrete.mk (ULift.up ((c.map (𝟙 x)).down u.as.down)) = u
    rw [c.map_id x]
    rfl
  map_comp {x y z} p q := by
    refine CategoryTheory.Functor.ext (fun u ↦ ?_) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)
    change Discrete.mk (ULift.up ((c.map (p ≫ q)).down u.as.down)) =
      Discrete.mk (ULift.up ((c.map q).down ((c.map p).down u.as.down)))
    rw [c.map_comp p q]
    rfl

/-- `gEl (gBoolCode Γ) = gConst Γ gBool` in `𝒢`. -/
theorem gEl_boolCode (Γ : Grpd.{1, 1}) : gEl (gBoolCode Γ) = gConst Γ gBool := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  change _ = 𝟙 gBool ≫ 𝟙 gBool ≫ 𝟙 gBool
  rw [Category.id_comp, Category.comp_id, Grpd.id_eq_id]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)

/-- `gEl (gUnitCode Γ) = gConst Γ gUnit` in `𝒢`. -/
theorem gEl_unitCode (Γ : Grpd.{1, 1}) : gEl (gUnitCode Γ) = gConst Γ gUnit := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  change _ = 𝟙 gUnit ≫ 𝟙 gUnit ≫ 𝟙 gUnit
  rw [Category.id_comp, Category.comp_id, Grpd.id_eq_id]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ gDiscrete_hom_eq _ _)

end Papers.arxiv_2308_09621
