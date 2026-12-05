module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Janelidze, Manuela Sobral, "Strict
   monadic topology II: descent for closure spaces", arXiv:2310.16636,
   https://arxiv.org/abs/2310.16636v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_16636/README.md.
-/

public import Papers.arxiv_2310_16636.ClosureSpaces
public import Mathlib.Order.Category.Preord
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Preorders as Closure Spaces and Non-Effective Descent

Formalizes Section 5 of George Janelidze and Manuela Sobral, *"Strict monadic topology II:
descent for closure spaces"* (`arXiv:2310.16636v1`, `main.tex`
lines 363–420):

- Full and faithful embeddings `preordToTopCat : Preord.{u} ⥤ TopCat.{u}`,
  `topCatToClosureSpaceCat : TopCat.{u} ⥤ ClosureSpaceCat.{u}`, and
  `preordToClosureSpaceCat : Preord.{u} ⥤ ClosureSpaceCat.{u}` equipping a preorder with the
  Alexandrov / upper-set-closed topology (`Topology.lowerSet`) and the upper-set closure space
  (`ClosureSpace.ofPreorder`), satisfying $\overline{X} = \uparrow X = \{b \mid \exists x \in X,\,
  x \le b\}$.
- **Proposition 5.1** (`isDescentMorphism_preord_iff_cls`): a morphism `p : E ⟶ B` in `Preord.{u}`
  is a descent morphism in `Preord.{u}` if and only if
  `∀ b₁ b₂ : B, b₁ ≤ b₂ → ∃ e₁ e₂ : E, e₁ ≤ e₂ ∧ p e₁ = b₁ ∧ p e₂ = b₂`, if and only if
  `preordToClosureSpaceCat.map p` is a descent morphism in `ClosureSpaceCat.{u}`.
- **Worked Section 5 counterexample**: the finite descent morphism `sec5Proj : Sec5Total ⟶ Sec5Base`
  in `Preord.{0}`, the non-transitive reflexive relation `Sec5ReflRel` obtained by removing
  `(b₁, b₃)`, the induced preorder `Sec5Prime` ($E' = E \times_B A$), observations `(a)–(d)`
  showing `¬ DescentCategory.HasEffectiveDescent sec5Proj` in `Preord.{0}` while $\pi_1$ fails to
  be a closure map in `ClosureSpaceCat.{0}`, and the explicit union non-additivity calculation
  $\overline{U} = U$, $\overline{V} = V$, $\overline{U \cup V} \neq U \cup V$ in the
  `ClosureSpaceCat.{0}` pullback.

## Main declarations

- `preordToTopCat`, `topCatToClosureSpaceCat`, `preordToClosureSpaceCat`: full and faithful
  inclusion functors $\mathbf{Preord} \to \mathbf{Top} \to \mathbf{CLS}$.
- `isDescentMorphism_preord_iff`, `isDescentMorphism_preord_iff_cls`: Janelidze–Sobral
  characterization and invariance of descent morphisms between $\mathbf{Preord}$ and $\mathbf{CLS}$
  (Proposition 5.1).
- `Sec5Base`, `Sec5Total`, `sec5Proj`, `Sec5ReflRel`, `Sec5Prime`, `sec5IdMap`,
  `sec5DescentDatum`, `not_hasEffectiveDescent_sec5Proj`: the 3- and 4-element counterexample and
  observation `(a)`.
- `sec5SetY`, `sec5SetZ`, `isClosed_sec5SetY`, `isClosed_sec5PreordPullback_preimage`,
  `closure_sec5ClsPullback_eq`, `not_isClosed_sec5ClsPullback`, `not_isClosureMap_sec5ClsFst`,
  `isEmpty_sec5ClsDescentDatum`: observations `(b)–(d)`.
- `sec5SetU`, `sec5SetV`, `closure_sec5SetU`, `closure_sec5SetV`,
  `closure_sec5SetU_union_sec5SetV_ne`: union non-additivity in the $\mathbf{CLS}$ pullback.
-/

@[expose] public section

namespace Papers.arxiv_2310_16636

open CategoryTheory CategoryTheory.Limits ClosureSpace PaperLib.CategoryTheory

universe u

/-! ### Full inclusions $\mathbf{Preord} \to \mathbf{Top} \to \mathbf{CLS}$ -/

section FullInclusions

/-- Equipping a preorder `P` with `Topology.lowerSet P` (where open sets are lower sets and
closed sets are upper sets) defines a functor `Preord.{u} ⥤ TopCat.{u}`. -/
def preordToTopCat : Preord.{u} ⥤ TopCat.{u} where
  obj P := @TopCat.of P (Topology.lowerSet P)
  map {P Q} f := by
    let _ : TopologicalSpace P := Topology.lowerSet P
    let _ : TopologicalSpace Q := Topology.lowerSet Q
    exact TopCat.ofHom
      ⟨f.hom, (Topology.IsLowerSet.monotone_iff_continuous (α := P) (β := Q)).mp f.hom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma isClosed_preordToTopCat_iff {P : Preord.{u}} (s : Set P) :
    @IsClosed P (Topology.lowerSet P) s ↔ ∀ x ∈ s, ∀ y : P, x ≤ y → y ∈ s := by
  let _ : TopologicalSpace P := Topology.lowerSet P
  exact Topology.IsLowerSet.isClosed_iff_isUpper.trans
    ⟨fun h x hx y hxy ↦ h hxy hx, fun h _ _ hxy hx ↦ h _ hx _ hxy⟩

instance instFaithfulPreordToTopCat : preordToTopCat.{u}.Faithful where
  map_injective {X Y} _ _ h := Preord.ext fun x ↦
    congrArg (fun φ : preordToTopCat.obj X ⟶ preordToTopCat.obj Y ↦ φ.hom x) h

instance instFullPreordToTopCat : preordToTopCat.{u}.Full where
  map_surjective {P Q} g := by
    let _ : TopologicalSpace P := Topology.lowerSet P
    let _ : TopologicalSpace Q := Topology.lowerSet Q
    exact ⟨Preord.ofHom
      ⟨g.hom, (Topology.IsLowerSet.monotone_iff_continuous (α := P) (β := Q)).mpr
        g.hom.continuous⟩, rfl⟩

/-- Viewing a topological space as a closure space (`ClosureSpace.ofTopologicalSpace`) defines a
functor `TopCat.{u} ⥤ ClosureSpaceCat.{u}`. -/
def topCatToClosureSpaceCat : TopCat.{u} ⥤ ClosureSpaceCat.{u} where
  obj X := @ClosureSpaceCat.of X (@ClosureSpace.ofTopologicalSpace X X.str)
  map {X Y} f :=
    ⟨f.hom, (@ClosureSpace.isClosureMap_ofTopologicalSpace_iff_continuous X Y X.str Y.str f.hom).mpr
      f.hom.continuous⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulTopCatToClosureSpaceCat : topCatToClosureSpaceCat.{u}.Faithful where
  map_injective {X Y} _ _ h := TopCat.ext fun x ↦
    congrArg (fun φ : topCatToClosureSpaceCat.obj X ⟶ topCatToClosureSpaceCat.obj Y ↦
      ClosureSpaceCat.toFun φ x) h

instance instFullTopCatToClosureSpaceCat : topCatToClosureSpaceCat.{u}.Full where
  map_surjective {X Y} g :=
    ⟨TopCat.ofHom ⟨ClosureSpaceCat.toFun g,
      (@ClosureSpace.isClosureMap_ofTopologicalSpace_iff_continuous X Y X.str Y.str _).mp
        (ClosureSpaceCat.toFun_isClosureMap g)⟩, rfl⟩

/-- Viewing a preorder as a closure space (`ClosureSpace.ofPreorder`, whose closed subsets are
upper sets) defines a functor `Preord.{u} ⥤ ClosureSpaceCat.{u}`. -/
def preordToClosureSpaceCat : Preord.{u} ⥤ ClosureSpaceCat.{u} where
  obj P := @ClosureSpaceCat.of P (@ClosureSpace.ofPreorder P P.str)
  map {P Q} f :=
    ⟨f.hom, (@ClosureSpace.isClosureMap_ofPreorder_iff_monotone P Q P.str Q.str f.hom).mpr
      f.hom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulPreordToClosureSpaceCat : preordToClosureSpaceCat.{u}.Faithful where
  map_injective {P Q} _ _ h := Preord.ext fun x ↦
    congrArg (fun φ : preordToClosureSpaceCat.obj P ⟶ preordToClosureSpaceCat.obj Q ↦
      ClosureSpaceCat.toFun φ x) h

instance instFullPreordToClosureSpaceCat : preordToClosureSpaceCat.{u}.Full where
  map_surjective {P Q} g :=
    ⟨Preord.ofHom ⟨ClosureSpaceCat.toFun g,
      (@ClosureSpace.isClosureMap_ofPreorder_iff_monotone P Q P.str Q.str _).mp
        (ClosureSpaceCat.toFun_isClosureMap g)⟩, rfl⟩

/-- The composite `preordToTopCat ⋙ topCatToClosureSpaceCat` coincides strictly with
`preordToClosureSpaceCat`. -/
theorem preordToTopCat_comp_topCatToClosureSpaceCat :
    preordToTopCat.{u} ⋙ topCatToClosureSpaceCat.{u} = preordToClosureSpaceCat.{u} := by
  have hobj (P : Preord.{u}) :
      (preordToTopCat.{u} ⋙ topCatToClosureSpaceCat.{u}).obj P =
        preordToClosureSpaceCat.{u}.obj P := by
    cases P with | of α =>
    rename_i strP
    dsimp [preordToTopCat, topCatToClosureSpaceCat, preordToClosureSpaceCat]
    congr 1
    exact (@ClosureSpace.ofPreorder_eq_ofTopologicalSpace_lowerSet α strP).symm
  refine CategoryTheory.Functor.ext hobj (fun {P Q} f ↦ ClosureSpaceCat.hom_ext fun x ↦ ?_)
  have h1 (A B : ClosureSpaceCat.{u}) (h : A = B) (y : A) :
      ClosureSpaceCat.toFun (eqToHom h) y = cast (congrArg ClosureSpaceCat.carrier h) y := by
    subst h; rfl
  change ClosureSpaceCat.toFun (topCatToClosureSpaceCat.map (preordToTopCat.map f)) x =
    ClosureSpaceCat.toFun (eqToHom (hobj Q).symm)
      (ClosureSpaceCat.toFun (preordToClosureSpaceCat.map f)
        (ClosureSpaceCat.toFun (eqToHom (hobj P)) x))
  rw [h1, h1]
  rfl

/-- In `preordToClosureSpaceCat.obj P`, the closure of `X : Set P` is the upward closure
$\uparrow X = \{b \in P \mid \exists x \in X,\, x \le b\}$. -/
theorem closure_preordToClosureSpaceCat_eq (P : Preord.{u}) (X : Set P) :
    @ClosureSpace.closure (preordToClosureSpaceCat.obj P)
        (preordToClosureSpaceCat.obj P).str X =
      {b : P | ∃ x ∈ X, x ≤ b} :=
  @ClosureSpace.closure_ofPreorder_eq_setOf P P.str X

end FullInclusions

/-! ### Topological forgetful functor and limits/colimits in $\mathbf{Preord}$ -/

private lemma preord_forget_apply {X Y : Preord.{u}} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f x = g x :=
  congrArg (fun φ : (forget Preord.{u}).obj X ⟶ (forget Preord.{u}).obj Y ↦ φ x)
    ((forget Preord.{u}).congr_map h)

private def preordHomOf {X Y : Preord.{u}} (f : ↑X → ↑Y)
    (hf : ∀ a b : ↑X, X.str.le a b → Y.str.le (f a) (f b)) : X ⟶ Y :=
  @Preord.ofHom (↑X) (↑Y) X.str Y.str { toFun := f, monotone' := hf }

@[instance_reducible]
private def initialPreorderStr {ι : Sort*} {x : Type u} {B : ι → Preord.{u}}
    (f : ∀ i : ι, x → B i) : Preorder x where
  le a b := ∀ i, f i a ≤ f i b
  lt a b := (∀ i, f i a ≤ f i b) ∧ ¬ ∀ i, f i b ≤ f i a
  le_refl _ _ := le_refl _
  le_trans _ _ _ h1 h2 i := le_trans (h1 i) (h2 i)
  lt_iff_le_not_ge _ _ := Iff.rfl

private theorem isInitialSourceLift_initialPreorderStr {ι : Sort*} {x : Type u}
    {B : ι → Preord.{u}} (f : ∀ i : ι, x ⟶ (forget Preord.{u}).obj (B i)) :
    IsInitialSourceLift (forget Preord.{u}) f
      (@Preord.of x (initialPreorderStr (fun i (z : x) ↦ f i z))) rfl
      (fun i ↦ preordHomOf
        (X := @Preord.of x (initialPreorderStr (fun j (z : x) ↦ f j z))) (Y := B i)
        (fun z ↦ f i z) (fun _ _ h ↦ h i)) := by
  let dom₀ : Preord.{u} := @Preord.of x (initialPreorderStr (fun j (z : x) ↦ f j z))
  let proj (i : ι) : dom₀ ⟶ B i :=
    preordHomOf (X := dom₀) (Y := B i) (fun z ↦ f i z) (fun _ _ h ↦ h i)
  refine (isInitialSourceLift_iff _ _ _ _ _).mpr ⟨(isSourceLifting_iff _ _ _ _ _).mpr (fun _ ↦ by
    ext z; rfl), fun C g ↦ ⟨fun ⟨h, hh⟩ i ↦ ⟨h ≫ proj i, ?_⟩, fun hg ↦ ?_⟩⟩
  · rw [← hh]; ext z; rfl
  · refine ⟨preordHomOf (X := C) (Y := dom₀) (fun z ↦ g z) (fun a b hab i ↦ ?_), by ext z; rfl⟩
    obtain ⟨w, hw⟩ := hg i
    have hwg (z : C) : w z = f i (g z) :=
      congrArg (fun φ : (forget Preord.{u}).obj C ⟶ (forget Preord.{u}).obj (B i) ↦ φ z) hw
    change (B i).str.le (f i (g a)) (f i (g b))
    rw [← hwg a, ← hwg b]; exact w.hom.monotone hab

private theorem eq_of_isInitialSourceLift_preord {ι : Sort*} {x : Type u}
    {B : ι → Preord.{u}} (f : ∀ i : ι, x ⟶ (forget Preord.{u}).obj (B i))
    (A₀ : Preord.{u}) (e : (forget Preord.{u}).obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i)
    (h : IsInitialSourceLift (forget Preord.{u}) f A₀ e a) :
    A₀ = @Preord.of x (initialPreorderStr (fun i (z : x) ↦ f i z)) := by
  cases A₀ with | of cA =>
  rename_i strA
  dsimp [forget] at e; subst e; congr
  refine Preorder.ext fun u v ↦ ⟨fun huv i ↦ ?_, fun huv ↦ ?_⟩
  · have hmap (z : cA) : (a i : cA → B i) z = (f i : cA → B i) z :=
      congrArg (fun φ : cA ⟶ (forget Preord.{u}).obj (B i) ↦ φ z) (h.map_eq i)
    change (f i : cA → B i) u ≤ (f i : cA → B i) v
    rw [← hmap u, ← hmap v]; exact (a i).hom.monotone huv
  · let dom₀ : Preord.{u} := @Preord.of cA (initialPreorderStr (fun i (z : cA) ↦ f i z))
    have hg : ∀ i, ∃ w : dom₀ ⟶ B i,
        (forget Preord.{u}).map w =
          TypeCat.ofHom (id : cA → cA) ≫ (forget Preord.{u}).map (a i) := fun i ↦ by
      refine ⟨preordHomOf (X := dom₀) (Y := B i) (fun z ↦ f i z) (fun _ _ hle ↦ hle i), ?_⟩
      ext z; exact (congrArg (fun φ : cA ⟶ (forget Preord.{u}).obj (B i) ↦ φ z) (h.map_eq i)).symm
    obtain ⟨k, hk⟩ := h.exists_lift (C := dom₀) (TypeCat.ofHom id) hg
    have hkid (z : cA) : k z = z := congrArg (fun φ : cA ⟶ cA ↦ φ z) hk
    have hmon : strA.le (k u) (k v) :=
      @OrderHom.monotone (↑dom₀) cA dom₀.str strA k.hom u v huv
    rwa [hkid u, hkid v] at hmon

local instance instIsTopologicalFunctorForgetPreord :
    IsTopologicalFunctor (forget Preord.{u}) where
  toFaithful := inferInstance
  exists_unique_initialSourceLift {ι x B} f := by
    refine ⟨⟨@Preord.of x (initialPreorderStr (fun i (z : x) ↦ f i z)), rfl, _,
      isInitialSourceLift_initialPreorderStr f⟩, ?_⟩
    intro A₁ A₂ e₁ e₂ a₁ a₂ h₁ h₂
    exact (eq_of_isInitialSourceLift_preord f A₁ e₁ a₁ h₁).trans
      (eq_of_isInitialSourceLift_preord f A₂ e₂ a₂ h₂).symm

local instance instHasLimitsPreord : HasLimitsOfSize.{u, u} Preord.{u} :=
  IsTopologicalFunctor.hasLimitsOfSize (forget Preord.{u})

local instance instPreservesLimitsPreord :
    PreservesLimitsOfSize.{u, u} (forget Preord.{u}) :=
  IsTopologicalFunctor.preservesLimitsOfSize (forget Preord.{u})

local instance instHasColimitsPreord : HasColimitsOfSize.{u, u} Preord.{u} :=
  IsTopologicalFunctor.hasColimitsOfSize (forget Preord.{u})

local instance instPreservesColimitsPreord :
    PreservesColimitsOfSize.{u, u} (forget Preord.{u}) :=
  IsTopologicalFunctor.preservesColimitsOfSize (forget Preord.{u})

/-! ### Proposition 5.1: Descent morphisms in $\mathbf{Preord}$ and $\mathbf{CLS}$ -/

section Proposition51

private lemma surjective_of_isRegularEpi_preord {X Y : Preord.{u}} (f : X ⟶ Y)
    [IsRegularEpi f] : Function.Surjective f := by
  classical
  have _ : EffectiveEpi f := inferInstance
  let hc : IsColimit (Cofork.ofπ f (pullback.cone f f).condition) :=
    isColimitCoforkOfEffectiveEpi f _ (pullback.isLimit f f)
  let topStr : Preorder (ULift.{u} Bool) :=
    { le := fun _ _ ↦ True
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun h ↦ h.2 trivial⟩ }
  let Z₂ : Preord.{u} := @Preord.of (ULift.{u} Bool) topStr
  let φ₁ : Y ⟶ Z₂ := @Preord.ofHom Y (ULift.{u} Bool) Y.str topStr
    ({ toFun := fun y ↦ if y ∈ Set.range f then ULift.up true else ULift.up false,
       monotone' := fun _ _ _ ↦ trivial } : @OrderHom Y (ULift.{u} Bool) Y.str topStr)
  let φ₂ : Y ⟶ Z₂ := @Preord.ofHom Y (ULift.{u} Bool) Y.str topStr
    ({ toFun := fun _ ↦ ULift.up true, monotone' := fun _ _ _ ↦ trivial } :
      @OrderHom Y (ULift.{u} Bool) Y.str topStr)
  have heq : φ₁ = φ₂ := hc.hom_ext (by
    rintro (_ | _)
    · exact Preord.ext fun w ↦ by
        change (if f ((pullback.fst f f) w) ∈ Set.range f then ULift.up true else ULift.up false) =
          ULift.up true
        rw [ite_eq_left_iff]
        intro hnot
        exact absurd ⟨(pullback.fst f f) w, rfl⟩ hnot
    · exact Preord.ext fun x ↦ by
        change (if f x ∈ Set.range f then ULift.up true else ULift.up false) = ULift.up true
        rw [ite_eq_left_iff]
        intro hnot
        exact absurd ⟨x, rfl⟩ hnot)
  intro y
  have hy : φ₁ y = φ₂ y := congrArg (fun φ : Y ⟶ Z₂ ↦ φ y) heq
  by_contra hnot
  change (if y ∈ Set.range f then ULift.up true else ULift.up false) = ULift.up true at hy
  rw [ite_eq_left_iff] at hy
  exact absurd (hy hnot) (by decide)

private lemma isRegularEpi_of_lifts_le {X Y : Preord.{u}} (f : X ⟶ Y)
    (hsurj : Function.Surjective f)
    (hlift : ∀ y₁ y₂ : Y, y₁ ≤ y₂ → ∃ x₁ x₂ : X, x₁ ≤ x₂ ∧ f x₁ = y₁ ∧ f x₂ = y₂) :
    IsRegularEpi f := by
  let U := forget Preord.{u}
  have _ : IsSplitEpi (U.map f) :=
    ⟨⟨{ section_ := TypeCat.ofHom (Function.surjInv hsurj)
        id := by ext y; exact Function.surjInv_eq hsurj y }⟩⟩
  have heffSet : EffectiveEpi (U.map f) := inferInstance
  let hpbSet := (IsPullback.of_hasPullback f f).map U
  have hset : IsColimit (Cofork.ofπ (U.map f) hpbSet.cone.condition) :=
    isColimitCoforkOfEffectiveEpi (U.map f) hpbSet.cone hpbSet.isLimit
  let cSet (s : Cofork (pullback.fst f f) (pullback.snd f f)) :
      Cofork (U.map (pullback.fst f f)) (U.map (pullback.snd f f)) :=
    Cofork.ofπ (U.map s.π) (by simp only [← Functor.map_comp, s.condition])
  refine ⟨⟨{ W := pullback f f
             left := pullback.fst f f
             right := pullback.snd f f
             w := pullback.condition
             isColimit := Cofork.IsColimit.mk _
               (fun s ↦ ConcreteCategory.ofHom (C := Preord) ⟨hset.desc (cSet s), by
                 intro y₁ y₂ hy
                 obtain ⟨x₁, x₂, hx, rfl, rfl⟩ := hlift y₁ y₂ hy
                 have hfac := hset.fac (cSet s) WalkingParallelPair.one
                 have hx₁ : (hset.desc (cSet s)) (f x₁) = s.π x₁ :=
                   congrArg (fun φ : U.obj X ⟶ U.obj s.pt ↦ φ x₁) hfac
                 have hx₂ : (hset.desc (cSet s)) (f x₂) = s.π x₂ :=
                   congrArg (fun φ : U.obj X ⟶ U.obj s.pt ↦ φ x₂) hfac
                 rw [hx₁, hx₂]; exact s.π.hom.monotone hx⟩)
               (fun s ↦ Preord.ext fun x ↦
                 congrArg (fun φ : U.obj X ⟶ U.obj s.pt ↦ φ x)
                   (hset.fac (cSet s) WalkingParallelPair.one))
               (fun s m hm ↦ Preord.ext fun y ↦ by
                 have hm' : f ≫ m = s.π := hm
                 have huniq := hset.uniq (cSet s) (U.map m) (by
                   rintro (_ | _)
                   · change (U.map (pullback.fst f f) ≫ U.map f) ≫ U.map m =
                       U.map (pullback.fst f f) ≫ U.map s.π
                     rw [Category.assoc, ← Functor.map_comp, hm']
                   · exact congrArg U.map hm')
                 exact congrArg (fun φ : U.obj Y ⟶ U.obj s.pt ↦ φ y) huniq) }⟩⟩

/-- **Janelidze–Sobral [JS2002] characterization**: a morphism `p : E ⟶ B` in `Preord.{u}` is a
descent morphism if and only if every inequality `b₁ ≤ b₂` in `B` lifts to an inequality
`e₁ ≤ e₂` in `E`. -/
theorem isDescentMorphism_preord_iff {E B : Preord.{u}} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔
      ∀ b₁ b₂ : B, b₁ ≤ b₂ → ∃ e₁ e₂ : E, e₁ ≤ e₂ ∧ p e₁ = b₁ ∧ p e₂ = b₂ := by
  let U := forget Preord.{u}
  rw [DescentCategory.isDescentMorphism_iff_forall_isPullback_isRegularEpi]
  constructor
  · intro hreg b₁ b₂ hb
    let A : Preord.{u} := Preord.of (ULift.{u} Bool)
    let α : A ⟶ B := Preord.ofHom
      ⟨fun a : ULift.{u} Bool ↦ if a.down then b₂ else b₁, by
        rintro ⟨a₁⟩ ⟨a₂⟩ ha
        have ha' : a₁ ≤ a₂ := ULift.up_le.{0, u}.mp ha
        cases a₁ <;> cases a₂ <;> first | exact absurd ha' (by decide) | exact le_rfl | exact hb⟩
    let P : Preord.{u} := pullback α p
    have hpb : IsPullback (pullback.fst α p) (pullback.snd α p) α p :=
      IsPullback.of_hasPullback α p
    have _ : IsRegularEpi (pullback.fst α p) := hreg hpb
    have _ : EffectiveEpi (pullback.fst α p) := inferInstance
    let hc : IsColimit (Cofork.ofπ (pullback.fst α p)
        (pullback.cone (pullback.fst α p) (pullback.fst α p)).condition) :=
      isColimitCoforkOfEffectiveEpi (pullback.fst α p) _
        (pullback.isLimit (pullback.fst α p) (pullback.fst α p))
    let rel' (x y : ULift.{u} Bool) : Prop :=
      x = y ∨ (x = ULift.up false ∧ y = ULift.up true ∧
        ∃ e₁ e₂ : E, e₁ ≤ e₂ ∧ p e₁ = b₁ ∧ p e₂ = b₂)
    let strA' : Preorder (ULift.{u} Bool) :=
      { le := rel', lt := fun x y ↦ rel' x y ∧ ¬ rel' y x, le_refl := fun _ ↦ Or.inl rfl
        le_trans := by
          rintro x y z (rfl | ⟨hx, hy, hex⟩) (rfl | ⟨hy', hz', hex'⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hy', hz', hex'⟩
          · exact Or.inr ⟨hx, hy, hex⟩
          · cases hy.symm.trans hy'
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
    let A' : Preord.{u} := @Preord.of (ULift.{u} Bool) strA'
    let q' : P ⟶ A' := @Preord.ofHom P A' P.str strA'
      ({ toFun := fun z : P ↦ pullback.fst α p z,
         monotone' := by
           intro z₁ z₂ hz
           change rel' (pullback.fst α p z₁) (pullback.fst α p z₂)
           by_cases heq : pullback.fst α p z₁ = pullback.fst α p z₂
           · exact Or.inl heq
           · have hleA : @LE.le (ULift.{u} Bool) (@Preorder.toLE _ A.str)
                 (pullback.fst α p z₁) (pullback.fst α p z₂) :=
               @OrderHom.monotone P A P.str A.str (pullback.fst α p).hom z₁ z₂ hz
             have hz12 : pullback.fst α p z₁ = ULift.up false ∧
                 pullback.fst α p z₂ = ULift.up true := by
               rcases h1 : pullback.fst α p z₁ with _ | _ <;>
                 rcases h2 : pullback.fst α p z₂ with _ | _
               · exact False.elim (heq (h1.trans h2.symm))
               · exact ⟨rfl, rfl⟩
               · rw [h1, h2] at hleA
                 exact False.elim (absurd (ULift.up_le.{0, u}.mp hleA) (by decide))
               · exact False.elim (heq (h1.trans h2.symm))
             have hcond₁ : p (pullback.snd α p z₁) = b₁ := by
               have hc1 := preord_forget_apply hpb.w z₁
               rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz12.1] at hc1
               exact hc1.symm
             have hcond₂ : p (pullback.snd α p z₂) = b₂ := by
               have hc2 := preord_forget_apply hpb.w z₂
               rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz12.2] at hc2
               exact hc2.symm
             exact Or.inr ⟨hz12.1, hz12.2, pullback.snd α p z₁, pullback.snd α p z₂,
               (pullback.snd α p).hom.monotone hz, hcond₁, hcond₂⟩ } :
        @OrderHom P A' P.str strA')
    have hq' : pullback.fst (pullback.fst α p) (pullback.fst α p) ≫ q' =
        pullback.snd (pullback.fst α p) (pullback.fst α p) ≫ q' := by
      ext w; exact congrArg ULift.down (preord_forget_apply
        (pullback.condition (f := pullback.fst α p) (g := pullback.fst α p)) w)
    let d : A ⟶ A' := hc.desc (Cofork.ofπ q' hq')
    have hd : pullback.fst α p ≫ d = q' := hc.fac (Cofork.ofπ q' hq') WalkingParallelPair.one
    have hdid : ∀ a : ULift.{u} Bool, d a = a := fun a ↦ by
      obtain ⟨z, rfl⟩ := surjective_of_isRegularEpi_preord (pullback.fst α p) a
      exact preord_forget_apply hd z
    have hrel : strA'.le (ULift.up false) (ULift.up true) := by
      have hmon : strA'.le (d (ULift.up false)) (d (ULift.up true)) :=
        @OrderHom.monotone A A' A.str strA' d.hom (ULift.up false) (ULift.up true)
          (ULift.up_le.{0, u}.mpr (by decide))
      rwa [hdid (ULift.up false), hdid (ULift.up true)] at hmon
    rcases hrel with hft | ⟨_, _, hex⟩
    · cases hft
    · exact hex
  · intro hlift P A fst snd α hpb
    have hpbSet := hpb.map U
    refine isRegularEpi_of_lifts_le fst (fun a ↦ ?_) (fun a₁ a₂ ha ↦ ?_)
    · obtain ⟨e₁, _, _, he₁, _⟩ := hlift (α a) (α a) le_rfl
      let c : PullbackCone (U.map α) (U.map p) :=
        PullbackCone.mk (TypeCat.ofHom (fun _ : ULift.{u} Unit ↦ a))
          (TypeCat.ofHom (fun _ : ULift.{u} Unit ↦ e₁)) (by ext ⟨⟩; exact he₁.symm)
      refine ⟨hpbSet.isLimit.lift c ⟨()⟩, ?_⟩
      exact congrArg (fun φ : ULift.{u} Unit ⟶ U.obj A ↦ φ ⟨()⟩)
        (hpbSet.isLimit.fac c WalkingCospan.left)
    · obtain ⟨e₁, e₂, he, he₁, he₂⟩ := hlift (α a₁) (α a₂) (α.hom.monotone ha)
      let I₂ : Preord.{u} := Preord.of (ULift.{u} Bool)
      let gA : I₂ ⟶ A := Preord.ofHom
        ⟨fun b : ULift.{u} Bool ↦ if b.down then a₂ else a₁, by
          rintro ⟨x⟩ ⟨y⟩ hxy
          have hxy' : x ≤ y := ULift.up_le.{0, u}.mp hxy
          cases x <;> cases y <;> first | exact absurd hxy' (by decide) | exact le_rfl | exact ha⟩
      let gE : I₂ ⟶ E := Preord.ofHom
        ⟨fun b : ULift.{u} Bool ↦ if b.down then e₂ else e₁, by
          rintro ⟨x⟩ ⟨y⟩ hxy
          have hxy' : x ≤ y := ULift.up_le.{0, u}.mp hxy
          cases x <;> cases y <;> first | exact absurd hxy' (by decide) | exact le_rfl | exact he⟩
      have hw : gA ≫ α = gE ≫ p := by
        ext ⟨b⟩; cases b <;> [exact he₁.symm; exact he₂.symm]
      let g : I₂ ⟶ P := hpb.lift gA gE hw
      refine ⟨g (ULift.up false), g (ULift.up true),
        g.hom.monotone (a := (ULift.up false : I₂)) (b := (ULift.up true : I₂))
          (ULift.up_le.mpr (by decide)), ?_, ?_⟩
      · exact preord_forget_apply (hpb.lift_fst gA gE hw) (ULift.up false)
      · exact preord_forget_apply (hpb.lift_fst gA gE hw) (ULift.up true)

/-- **Proposition 5.1**: A morphism `p : E ⟶ B` in `Preord.{u}` is a descent morphism in
`Preord.{u}` if and only if `preordToClosureSpaceCat.map p` is a descent morphism in
`ClosureSpaceCat.{u}`. -/
theorem isDescentMorphism_preord_iff_cls {E B : Preord.{u}} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔
      DescentCategory.IsDescentMorphism (preordToClosureSpaceCat.map p) := by
  rw [isDescentMorphism_preord_iff,
    ClosureSpaceCat.isDescentMorphism_iff_closure_subset_image (preordToClosureSpaceCat.map p)]
  constructor
  · intro hlift X b₂ hb₂
    obtain ⟨b₁, hb₁X, hb₁₂⟩ := (closure_preordToClosureSpaceCat_eq B X) ▸ hb₂
    obtain ⟨e₁, e₂, he₁₂, hpe₁, hpe₂⟩ := hlift b₁ b₂ hb₁₂
    exact ⟨e₂, (closure_preordToClosureSpaceCat_eq E _).symm ▸
      ⟨e₁, show p e₁ ∈ X from hpe₁.symm ▸ hb₁X, he₁₂⟩, hpe₂⟩
  · intro hsub b₁ b₂ hb₁₂
    have hb₂ : b₂ ∈ @ClosureSpace.closure (preordToClosureSpaceCat.obj B)
        (preordToClosureSpaceCat.obj B).str ({b₁} : Set B) :=
      (closure_preordToClosureSpaceCat_eq B {b₁}).symm ▸ ⟨b₁, rfl, hb₁₂⟩
    obtain ⟨e₂, he₂, hpe₂⟩ := hsub ({b₁} : Set B) hb₂
    obtain ⟨e₁, hpe₁, he₁₂⟩ := (closure_preordToClosureSpaceCat_eq E _) ▸ he₂
    exact ⟨e₁, e₂, he₁₂, hpe₁, hpe₂⟩

end Proposition51

/-! ### Worked Section 5 Counterexample: Descent without Effective Descent in $\mathbf{FPreord}$ -/

section Section5Counterexample

/-- Base 3-element chain $B = \{b_1 < b_2 < b_3\}$ of Section 5 (`main.tex:383`). -/
inductive Sec5Base : Type
  | b₁
  | b₂
  | b₃
  deriving DecidableEq, Repr

/-- Order relation $b_1 < b_2 < b_3$ on `Sec5Base`. -/
def Sec5Base.le : Sec5Base → Sec5Base → Prop
  | .b₁, _ | .b₂, .b₂ | .b₂, .b₃ | .b₃, .b₃ => True
  | _, _ => False

instance : PartialOrder Sec5Base where
  le := Sec5Base.le
  le_refl x := by cases x <;> trivial
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> cases h1 <;> cases h2 <;> trivial
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> cases h1 <;> cases h2 <;> rfl

instance : DecidableRel (· ≤ · : Sec5Base → Sec5Base → Prop)
  | .b₁, _ | .b₂, .b₂ | .b₂, .b₃ | .b₃, .b₃ => isTrue trivial
  | .b₂, .b₁ | .b₃, .b₁ | .b₃, .b₂ => isFalse id

/-- Total 4-element poset $E = \{e_1, e_{2-}, e_{2+}, e_3\}$ with $e_1 < e_{2-}$, $e_{2+} < e_3$,
and $e_1 < e_3$ (`main.tex:384`). -/
inductive Sec5Total : Type
  | e₁
  | e₂m
  | e₂p
  | e₃
  deriving DecidableEq, Repr

/-- Order relation on `Sec5Total`. -/
def Sec5Total.le : Sec5Total → Sec5Total → Prop
  | .e₁, .e₁ | .e₁, .e₂m | .e₁, .e₃ | .e₂m, .e₂m | .e₂p, .e₂p | .e₂p, .e₃ | .e₃, .e₃ => True
  | _, _ => False

instance : PartialOrder Sec5Total where
  le := Sec5Total.le
  le_refl x := by cases x <;> trivial
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> cases h1 <;> cases h2 <;> trivial
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> cases h1 <;> cases h2 <;> rfl

instance : DecidableRel (· ≤ · : Sec5Total → Sec5Total → Prop)
  | .e₁, .e₁ | .e₁, .e₂m | .e₁, .e₃ | .e₂m, .e₂m
  | .e₂p, .e₂p | .e₂p, .e₃ | .e₃, .e₃ => isTrue trivial
  | .e₁, .e₂p | .e₂m, .e₁ | .e₂m, .e₂p | .e₂m, .e₃
  | .e₂p, .e₁ | .e₂p, .e₂m | .e₃, .e₁ | .e₃, .e₂m | .e₃, .e₂p => isFalse id

/-- Underlying projection $p : E \to B$ sending $e_1 \mapsto b_1$, $e_{2-}, e_{2+} \mapsto b_2$,
and $e_3 \mapsto b_3$ (`main.tex:385`). -/
def sec5ProjFun : Sec5Total → Sec5Base
  | .e₁ => .b₁
  | .e₂m => .b₂
  | .e₂p => .b₂
  | .e₃ => .b₃

/-- Monotone projection `sec5Proj : Preord.of Sec5Total ⟶ Preord.of Sec5Base`. -/
def sec5Proj : Preord.of Sec5Total ⟶ Preord.of Sec5Base :=
  Preord.ofHom ⟨sec5ProjFun, fun x y h ↦ by cases x <;> cases y <;> cases h <;> decide⟩

/-- `sec5Proj` is a descent morphism in `Preord.{0}`. -/
theorem isDescentMorphism_sec5Proj : DescentCategory.IsDescentMorphism sec5Proj := by
  rw [isDescentMorphism_preord_iff]
  intro x y h
  cases x <;> cases y <;> first
    | exact False.elim h
    | exact ⟨.e₁, .e₁, le_rfl, rfl, rfl⟩
    | exact ⟨.e₁, .e₂m, trivial, rfl, rfl⟩
    | exact ⟨.e₁, .e₃, trivial, rfl, rfl⟩
    | exact ⟨.e₂m, .e₂m, le_rfl, rfl, rfl⟩
    | exact ⟨.e₂p, .e₃, trivial, rfl, rfl⟩
    | exact ⟨.e₃, .e₃, le_rfl, rfl, rfl⟩

/-- `preordToClosureSpaceCat.map sec5Proj` is a descent morphism in `ClosureSpaceCat.{0}`. -/
theorem isDescentMorphism_cls_sec5Proj :
    DescentCategory.IsDescentMorphism (preordToClosureSpaceCat.map sec5Proj) :=
  (isDescentMorphism_preord_iff_cls sec5Proj).mp isDescentMorphism_sec5Proj

/-- Reflexive relation $A$ on `Sec5Base` with $(b_1, b_3)$ removed (`main.tex:386`). -/
def Sec5ReflRel : Sec5Base → Sec5Base → Prop
  | .b₁, .b₁ | .b₁, .b₂ | .b₂, .b₂ | .b₂, .b₃ | .b₃, .b₃ => True
  | _, _ => False

theorem sec5ReflRel_refl (x : Sec5Base) : Sec5ReflRel x x := by cases x <;> trivial

theorem not_sec5ReflRel_b₁_b₃ : ¬ Sec5ReflRel .b₁ .b₃ := id

/-- Fiber product $E' = E \times_B A$ carrying the same 4 elements as `Sec5Total` with
$e_1 < e_{2-}$, $e_{2+} < e_3$, and $\neg (e_1 \le e_3)$ (`main.tex:389`). -/
@[ext]
structure Sec5Prime : Type where
  /-- Underlying element of `Sec5Total`. -/
  val : Sec5Total
  deriving DecidableEq, Repr

/-- Pullback order on `Sec5Prime` induced by `(sec5ProjFun, id)` against `Sec5ReflRel`. -/
instance : Preorder Sec5Prime where
  le x y := x.val ≤ y.val ∧ Sec5ReflRel (sec5ProjFun x.val) (sec5ProjFun y.val)
  lt x y := (x.val ≤ y.val ∧ Sec5ReflRel (sec5ProjFun x.val) (sec5ProjFun y.val)) ∧
    ¬ (y.val ≤ x.val ∧ Sec5ReflRel (sec5ProjFun y.val) (sec5ProjFun x.val))
  le_refl x := ⟨le_rfl, sec5ReflRel_refl _⟩
  le_trans x y z h1 h2 := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    cases x <;> cases y <;> cases z <;>
      cases h1.1 <;> cases h1.2 <;> cases h2.1 <;> cases h2.2 <;> exact ⟨trivial, trivial⟩
  lt_iff_le_not_ge _ _ := Iff.rfl

instance : DecidableRel (· ≤ · : Sec5Prime → Sec5Prime → Prop)
  | ⟨.e₁⟩, ⟨.e₁⟩ | ⟨.e₁⟩, ⟨.e₂m⟩ | ⟨.e₂m⟩, ⟨.e₂m⟩
  | ⟨.e₂p⟩, ⟨.e₂p⟩ | ⟨.e₂p⟩, ⟨.e₃⟩ | ⟨.e₃⟩, ⟨.e₃⟩ => isTrue ⟨trivial, trivial⟩
  | ⟨.e₁⟩, ⟨.e₃⟩ => isFalse (fun h ↦ h.2)
  | ⟨.e₁⟩, ⟨.e₂p⟩ | ⟨.e₂m⟩, ⟨.e₁⟩ | ⟨.e₂m⟩, ⟨.e₂p⟩ | ⟨.e₂m⟩, ⟨.e₃⟩
  | ⟨.e₂p⟩, ⟨.e₁⟩ | ⟨.e₂p⟩, ⟨.e₂m⟩ | ⟨.e₃⟩, ⟨.e₁⟩ | ⟨.e₃⟩, ⟨.e₂m⟩
  | ⟨.e₃⟩, ⟨.e₂p⟩ => isFalse (fun h ↦ h.1)

theorem not_sec5Prime_le_e₁_e₃ : ¬ ((⟨.e₁⟩ : Sec5Prime) ≤ ⟨.e₃⟩) := by decide

/-- Monotone projection $1_E : E' \to E$ (`sec5IdMap : Preord.of Sec5Prime ⟶ Preord.of Sec5Total`).
-/
def sec5IdMap : Preord.of Sec5Prime ⟶ Preord.of Sec5Total :=
  Preord.ofHom ⟨Sec5Prime.val, fun _ _ h ↦ h.1⟩

/-- `sec5IdMap` is not an isomorphism in `Preord.{0}`. -/
theorem not_isIso_sec5IdMap : ¬ IsIso sec5IdMap := by
  intro hiso
  let inv : Preord.of Sec5Total ⟶ Preord.of Sec5Prime := inv sec5IdMap
  have h1 : (inv .e₁).val = .e₁ :=
    congrArg (fun φ : Preord.of Sec5Prime ⟶ Preord.of Sec5Prime ↦ (φ ⟨.e₁⟩).val)
      (IsIso.hom_inv_id sec5IdMap)
  have h3 : (inv .e₃).val = .e₃ :=
    congrArg (fun φ : Preord.of Sec5Prime ⟶ Preord.of Sec5Prime ↦ (φ ⟨.e₃⟩).val)
      (IsIso.hom_inv_id sec5IdMap)
  have hle : inv .e₁ ≤ inv .e₃ := inv.hom.monotone (by decide : Sec5Total.e₁ ≤ .e₃)
  rw [Sec5Prime.ext h1, Sec5Prime.ext h3] at hle
  exact not_sec5Prime_le_e₁_e₃ hle

/-- **Observation `(a)` (`main.tex:393`)**: `(E', 1_E, π₁)` forms a valid descent datum in
`DescentCategory sec5Proj` over `Preord.{0}`. -/
noncomputable def sec5DescentDatum : DescentCategory sec5Proj where
  obj := Over.mk sec5IdMap
  datum :=
    let P₅ : Preord.{0} := pullback sec5Proj (sec5IdMap ≫ sec5Proj)
    { act :=
        ConcreteCategory.ofHom (C := Preord)
          ⟨fun z : P₅ ↦ ⟨pullback.fst (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj) z⟩, by
            intro z₁ z₂ hz
            have h1 := (pullback.fst (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj)).hom.monotone hz
            have h2 := (pullback.snd (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj)).hom.monotone hz
            have hc (z : P₅) :
                sec5ProjFun (pullback.fst (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj) z) =
                  sec5ProjFun (pullback.snd (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj) z).val :=
              preord_forget_apply
                (pullback.condition (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj)) z
            exact ⟨h1, hc z₁ ▸ hc z₂ ▸ h2.2⟩⟩
      act_hom := by ext z; rfl
      lift_act := by
        ext ⟨e⟩
        exact Sec5Prime.ext (preord_forget_apply
          (pullback.lift_fst sec5IdMap (𝟙 (Preord.of Sec5Prime)) (Category.id_comp _).symm) ⟨e⟩)
      act_assoc := by
        ext w; apply Sec5Prime.ext
        exact (preord_forget_apply (pullback.lift_fst _ _ _) w).trans
          (preord_forget_apply (pullback.lift_fst _ _ _) w).symm }

/-- **Observation `(a)` (`main.tex:393`)**: `sec5Proj` is a descent morphism in `Preord.{0}` that
is NOT an effective descent morphism (`¬ DescentCategory.HasEffectiveDescent sec5Proj`). -/
theorem not_hasEffectiveDescent_sec5Proj :
    ¬ DescentCategory.HasEffectiveDescent sec5Proj := by
  intro hp
  let U := forget Preord.{0}
  let q := sec5DescentDatum.obj.hom ≫ sec5Proj
  have hq : sec5DescentDatum.datum.act ≫ q = sec5DescentDatum.snd ≫ q :=
    sec5DescentDatum.datum.act_comp_hom_comp
  let P₅ : Preord.{0} := pullback sec5Proj (sec5IdMap ≫ sec5Proj)
  let hpbSet := (IsPullback.of_hasPullback sec5Proj (sec5IdMap ≫ sec5Proj)).map U
  let c : PullbackCone (U.map sec5Proj) (U.map (sec5IdMap ≫ sec5Proj)) :=
    PullbackCone.mk (TypeCat.ofHom (fun _ : Unit ↦ Sec5Total.e₂m))
      (TypeCat.ofHom (fun _ : Unit ↦ (⟨.e₂p⟩ : Sec5Prime))) rfl
  let z₀ : P₅ := (hpbSet.isLimit.lift c : Unit → P₅) ()
  have hz₀_fst : pullback.fst (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj) z₀ = .e₂m :=
    congrArg (fun φ : Unit ⟶ U.obj (Preord.of Sec5Total) ↦ φ ())
      (hpbSet.isLimit.fac c WalkingCospan.left)
  have hz₀_snd : pullback.snd (f := sec5Proj) (g := sec5IdMap ≫ sec5Proj) z₀ = ⟨.e₂p⟩ :=
    congrArg (fun φ : Unit ⟶ U.obj (Preord.of Sec5Prime) ↦ φ ())
      (hpbSet.isLimit.fac c WalkingCospan.right)
  have heq₂_of : ∀ (s : Cofork sec5DescentDatum.datum.act sec5DescentDatum.snd),
      s.π ⟨.e₂m⟩ = s.π ⟨.e₂p⟩ := fun s ↦ by
    have hcond := preord_forget_apply s.condition z₀
    change s.π ⟨pullback.fst sec5Proj (sec5IdMap ≫ sec5Proj) z₀⟩ =
      s.π (pullback.snd sec5Proj (sec5IdMap ≫ sec5Proj) z₀) at hcond
    rwa [hz₀_fst, hz₀_snd] at hcond
  have hc : IsColimit (Cofork.ofπ q hq) :=
    Cofork.IsColimit.mk _
      (fun s ↦ Preord.ofHom
        ⟨fun b : Sec5Base ↦ match b with
          | .b₁ => s.π ⟨.e₁⟩ | .b₂ => s.π ⟨.e₂m⟩ | .b₃ => s.π ⟨.e₃⟩, by
          intro x y hxy; cases x <;> cases y <;> cases hxy
          · exact le_rfl
          · exact s.π.hom.monotone (by decide : (⟨.e₁⟩ : Sec5Prime) ≤ ⟨.e₂m⟩)
          · exact (s.π.hom.monotone (by decide : (⟨.e₁⟩ : Sec5Prime) ≤ ⟨.e₂m⟩)).trans
              (heq₂_of s ▸ s.π.hom.monotone (by decide : (⟨.e₂p⟩ : Sec5Prime) ≤ ⟨.e₃⟩))
          · exact le_rfl
          · exact heq₂_of s ▸ s.π.hom.monotone (by decide : (⟨.e₂p⟩ : Sec5Prime) ≤ ⟨.e₃⟩)
          · exact le_rfl⟩)
      (fun s ↦ Preord.ext fun ⟨e⟩ ↦ by
        change (match sec5ProjFun e with
          | .b₁ => s.π ⟨.e₁⟩ | .b₂ => s.π ⟨.e₂m⟩ | .b₃ => s.π ⟨.e₃⟩) = s.π ⟨e⟩
        cases e <;> simp [sec5ProjFun, heq₂_of s])
      (fun s m hm ↦ Preord.ext fun b ↦ by
        cases b
        · exact preord_forget_apply hm ⟨.e₁⟩
        · exact preord_forget_apply hm ⟨.e₂m⟩
        · exact preord_forget_apply hm ⟨.e₃⟩)
  exact not_isIso_sec5IdMap
    (hp.isIso_hom_of_isColimit_cofork sec5DescentDatum q hq hc (𝟙 _) (Category.comp_id _))

/-- The closed subset $Y = \{e_1, e_{2-}\} \subseteq E'$ (`main.tex:394`). -/
def sec5SetY : Set Sec5Prime := {⟨.e₁⟩, ⟨.e₂m⟩}

/-- **Observation `(b)` (`main.tex:394`)**: $Y = \{e_1, e_{2-}\}$ is closed in $E'$
(`ClosureSpace.ofPreorder Sec5Prime`). -/
theorem isClosed_sec5SetY :
    @ClosureSpace.IsClosed Sec5Prime (ClosureSpace.ofPreorder Sec5Prime) sec5SetY := by
  rintro ⟨x⟩ ⟨y⟩ ⟨hxy1, hxy2⟩ (hx | hx) <;>
    (cases hx; cases y <;> first
      | exact False.elim hxy1 | exact False.elim hxy2 | exact Or.inl rfl | exact Or.inr rfl)

/-- Explicit preorder fiber product $E \times_B E' = \{(e, e') \mid p(e) = p(e')\}$ with the
product order (`main.tex:390`). -/
abbrev Sec5PreordPullback : Type :=
  {q : Sec5Total × Sec5Prime // sec5ProjFun q.1 = sec5ProjFun q.2.val}

/-- **Observation `(b)` (`main.tex:395–396`)**: $Z = \pi_1^{-1}(Y) =
\{(e_1, e_1), (e_{2-}, e_{2-}), (e_{2-}, e_{2+})\}$ is closed in the preorder fiber product
$E \times_B E'$. -/
theorem isClosed_sec5PreordPullback_preimage :
    @ClosureSpace.IsClosed Sec5PreordPullback (ClosureSpace.ofPreorder Sec5PreordPullback)
      ((fun q : Sec5PreordPullback ↦ (⟨q.1.1⟩ : Sec5Prime)) ⁻¹' sec5SetY) := by
  rintro ⟨⟨a₁, ⟨b₁⟩⟩, h1⟩ ⟨⟨a₂, ⟨b₂⟩⟩, h2⟩ ⟨hle1, hle21, hle22⟩ (ha₁ | ha₁) <;>
    (cases ha₁; cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp only [sec5ProjFun] at h1 h2 <;> first
      | contradiction | exact Or.inl rfl | exact Or.inr rfl)

/-- Canonical $\mathbf{CLS}$ pullback $E \times_B E'$ of `sec5Proj` and `sec5IdMap ≫ sec5Proj`
(`main.tex:397`). -/
abbrev Sec5ClsPullback : ClosureSpaceCat.{0} :=
  ClosureSpaceCat.pullbackObj (preordToClosureSpaceCat.map sec5Proj)
    (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))

/-- The subset $Z = \pi_1^{-1}(Y) = \{(e_1, e_1), (e_{2-}, e_{2-}), (e_{2-}, e_{2+})\}$ inside the
$\mathbf{CLS}$ pullback `Sec5ClsPullback` (`main.tex:395`). -/
def sec5SetZ : Set Sec5ClsPullback :=
  (fun q : Sec5ClsPullback ↦ (⟨q.1.1⟩ : Sec5Prime)) ⁻¹' sec5SetY

private lemma mem_closure_sec5ClsPullback_iff (S : Set Sec5ClsPullback) (q : Sec5ClsPullback) :
    q ∈ ClosureSpace.closure S ↔
      (∃ a ∈ S, @LE.le Sec5Total _ a.1.1 q.1.1) ∧
      (∃ b ∈ S, @LE.le Sec5Prime _ b.1.2 q.1.2) := by
  rw [ClosureSpaceCat.closure_pullbackObj_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage]
  have h1 : (ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst
      (preordToClosureSpaceCat.map sec5Proj)
      (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))) q ∈
      @ClosureSpace.closure Sec5Total (ClosureSpace.ofPreorder Sec5Total)
        (ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjFst
          (preordToClosureSpaceCat.map sec5Proj)
          (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))) '' S)) ↔
      ∃ a ∈ S, @LE.le Sec5Total _ a.1.1 q.1.1 := by
    rw [ClosureSpace.closure_ofPreorder_eq]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hle⟩ ↦ ⟨a, ha, hle⟩,
      fun ⟨a, ha, hle⟩ ↦ ⟨a.1.1, ⟨a, ha, rfl⟩, hle⟩⟩
  have h2 : (ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjSnd
      (preordToClosureSpaceCat.map sec5Proj)
      (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))) q ∈
      @ClosureSpace.closure Sec5Prime (ClosureSpace.ofPreorder Sec5Prime)
        (ClosureSpaceCat.toFun (ClosureSpaceCat.pullbackObjSnd
          (preordToClosureSpaceCat.map sec5Proj)
          (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))) '' S)) ↔
      ∃ b ∈ S, @LE.le Sec5Prime _ b.1.2 q.1.2 := by
    rw [ClosureSpace.closure_ofPreorder_eq]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hle⟩ ↦ ⟨b, hb, hle⟩,
      fun ⟨b, hb, hle⟩ ↦ ⟨b.1.2, ⟨b, hb, rfl⟩, hle⟩⟩
  exact and_congr h1 h2

private lemma mem_sec5SetZ_iff (q : Sec5ClsPullback) :
    q ∈ sec5SetZ ↔ (q.1.1 : Sec5Total) = .e₁ ∨ (q.1.1 : Sec5Total) = .e₂m := by
  rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
  constructor
  · rintro (h | h) <;> cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Observation `(c)` (`main.tex:397–401`)**: in the $\mathbf{CLS}$ pullback $E \times_B E'$,
$\overline{Z} = \{(e_1, e_1), (e_{2-}, e_{2-}), (e_{2-}, e_{2+}), (e_3, e_3)\}$. -/
theorem closure_sec5ClsPullback_eq :
    ClosureSpace.closure sec5SetZ =
      {q : Sec5ClsPullback | q.1.1 = .e₁ ∨ q.1.1 = .e₂m ∨ q.1.1 = .e₃} := by
  ext q
  rw [mem_closure_sec5ClsPullback_iff]
  change ((∃ a ∈ sec5SetZ, @LE.le Sec5Total _ a.1.1 q.1.1) ∧
      (∃ b ∈ sec5SetZ, @LE.le Sec5Prime _ b.1.2 q.1.2)) ↔
    (q.1.1 : Sec5Total) = .e₁ ∨ (q.1.1 : Sec5Total) = .e₂m ∨ (q.1.1 : Sec5Total) = .e₃
  simp only [mem_sec5SetZ_iff]
  rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
  simp only [preordToClosureSpaceCat, sec5Proj, sec5IdMap] at hq
  (cases e <;> cases e' <;> cases hq) <;> constructor
  · intro _; exact Or.inl rfl
  · intro _; exact ⟨⟨⟨(.e₁, ⟨.e₁⟩), rfl⟩, Or.inl rfl, le_rfl⟩,
      ⟨⟨(.e₁, ⟨.e₁⟩), rfl⟩, Or.inl rfl, le_rfl⟩⟩
  · intro _; exact Or.inr (Or.inl rfl)
  · intro _; exact ⟨⟨⟨(.e₂m, ⟨.e₂m⟩), rfl⟩, Or.inr rfl, le_rfl⟩,
      ⟨⟨(.e₂m, ⟨.e₂m⟩), rfl⟩, Or.inr rfl, le_rfl⟩⟩
  · intro _; exact Or.inr (Or.inl rfl)
  · intro _; exact ⟨⟨⟨(.e₂m, ⟨.e₂p⟩), rfl⟩, Or.inr rfl, le_rfl⟩,
      ⟨⟨(.e₂m, ⟨.e₂p⟩), rfl⟩, Or.inr rfl, le_rfl⟩⟩
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (rfl | rfl), hle⟩, _⟩ <;> cases hle
  · intro h; simp at h
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (rfl | rfl), hle⟩, _⟩ <;> cases hle
  · intro h; simp at h
  · intro _; exact Or.inr (Or.inr rfl)
  · intro _; exact ⟨⟨⟨(.e₁, ⟨.e₁⟩), rfl⟩, Or.inl rfl, trivial⟩,
      ⟨⟨(.e₂m, ⟨.e₂p⟩), rfl⟩, Or.inr rfl, ⟨trivial, trivial⟩⟩⟩

/-- **Observation `(c)` (`main.tex:401`)**: $Z$ is NOT closed in the $\mathbf{CLS}$ pullback
$E \times_B E'$. -/
theorem not_isClosed_sec5ClsPullback : ¬ ClosureSpace.IsClosed sec5SetZ := by
  intro hcl
  have hmem : (⟨(.e₃, ⟨.e₃⟩), rfl⟩ : Sec5ClsPullback) ∈ ClosureSpace.closure sec5SetZ := by
    rw [closure_sec5ClsPullback_eq]; exact Or.inr (Or.inr rfl)
  rw [hcl.closure_eq] at hmem
  rcases hmem with h1 | h2 <;> cases ‹_›

/-- **Observation `(d)` (`main.tex:402`)**: the first projection $\pi_1 : E \times_B E' \to E'$ in
$\mathbf{CLS}$ is NOT a closure map. -/
theorem not_isClosureMap_sec5ClsFst :
    ¬ @ClosureSpace.IsClosureMap Sec5ClsPullback
      (preordToClosureSpaceCat.obj (Preord.of Sec5Prime))
      Sec5ClsPullback.str (preordToClosureSpaceCat.obj (Preord.of Sec5Prime)).str
      (fun q : Sec5ClsPullback ↦ (⟨q.1.1⟩ : Sec5Prime)) :=
  fun hmap ↦ not_isClosed_sec5ClsPullback (hmap sec5SetY isClosed_sec5SetY)

/-- **Observation `(d)` (`main.tex:402–403`)**: there is no descent datum on $(E', 1_E)$ in
`DescentCategory (preordToClosureSpaceCat.map sec5Proj)`. -/
theorem isEmpty_sec5ClsDescentDatum :
    IsEmpty {D : DescentCategory (preordToClosureSpaceCat.map sec5Proj) //
      D.obj = Over.mk (preordToClosureSpaceCat.map sec5IdMap)} := by
  refine ⟨fun ⟨D, hobj⟩ ↦ ?_⟩
  cases D with | mk obj datum =>
  dsimp at hobj; subst hobj
  let p := preordToClosureSpaceCat.map sec5Proj
  let idCls := preordToClosureSpaceCat.map sec5IdMap
  let fst₀ := ClosureSpaceCat.pullbackObjFst p (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))
  let snd₀ := ClosureSpaceCat.pullbackObjSnd p (preordToClosureSpaceCat.map (sec5IdMap ≫ sec5Proj))
  let liftToPb : Sec5ClsPullback ⟶ pullback p (idCls ≫ p) :=
    pullback.lift fst₀ snd₀
      ((ClosureSpaceCat.isPullback_pullbackObj _ _).w.trans
        (congrArg (snd₀ ≫ ·) (Functor.map_comp preordToClosureSpaceCat sec5IdMap sec5Proj)))
  let actCls : Sec5ClsPullback ⟶ preordToClosureSpaceCat.obj (Preord.of Sec5Prime) :=
    liftToPb ≫ datum.act
  have hact_hom : datum.act ≫ idCls = pullback.fst p (idCls ≫ p) := datum.act_hom
  have hact_fst : actCls ≫ idCls = fst₀ := by
    dsimp [actCls]; rw [Category.assoc, hact_hom, pullback.lift_fst]
  have hfun : ClosureSpaceCat.toFun actCls =
      fun q : Sec5ClsPullback ↦ (⟨q.1.1⟩ : Sec5Prime) := by
    ext q; apply Sec5Prime.ext
    exact congrArg (fun φ : Sec5ClsPullback ⟶
      preordToClosureSpaceCat.obj (Preord.of Sec5Total) ↦ ClosureSpaceCat.toFun φ q) hact_fst
  have hmap : @ClosureSpace.IsClosureMap Sec5ClsPullback
      (preordToClosureSpaceCat.obj (Preord.of Sec5Prime))
      Sec5ClsPullback.str (preordToClosureSpaceCat.obj (Preord.of Sec5Prime)).str
      (fun q : Sec5ClsPullback ↦ (⟨q.1.1⟩ : Sec5Prime)) := by
    rw [← hfun]; exact ClosureSpaceCat.toFun_isClosureMap actCls
  exact not_isClosureMap_sec5ClsFst hmap

/-! ### Union non-additivity in the $\mathbf{CLS}$ pullback (`main.tex:406–419`) -/

/-- The subset $U = \{(e_1, e_1), (e_{2-}, e_{2-})\} \subseteq E \times_B E'$ (`main.tex:407`). -/
def sec5SetU : Set Sec5ClsPullback :=
  {⟨(.e₁, ⟨.e₁⟩), rfl⟩, ⟨(.e₂m, ⟨.e₂m⟩), rfl⟩}

/-- The subset $V = \{(e_{2-}, e_{2+})\} \subseteq E \times_B E'$ (`main.tex:407`). -/
def sec5SetV : Set Sec5ClsPullback :=
  {⟨(.e₂m, ⟨.e₂p⟩), rfl⟩}

private lemma mem_sec5SetU_iff (q : Sec5ClsPullback) :
    q ∈ sec5SetU ↔
      ((q.1.1 : Sec5Total) = .e₁ ∧ q.1.2.val = .e₁) ∨
      ((q.1.1 : Sec5Total) = .e₂m ∧ q.1.2.val = .e₂m) := by
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma mem_sec5SetV_iff (q : Sec5ClsPullback) :
    q ∈ sec5SetV ↔ (q.1.1 : Sec5Total) = .e₂m ∧ q.1.2.val = .e₂p := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
    rintro ⟨rfl, rfl⟩; rfl

theorem sec5SetU_union_sec5SetV : sec5SetU ∪ sec5SetV = sec5SetZ := by
  ext q
  change q ∈ sec5SetU ∨ q ∈ sec5SetV ↔ q ∈ sec5SetZ
  rw [mem_sec5SetU_iff, mem_sec5SetV_iff, mem_sec5SetZ_iff]
  rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
  simp only [preordToClosureSpaceCat, sec5Proj, sec5IdMap] at hq
  cases e <;> cases e' <;> cases hq <;> simp

/-- $\overline{U} = U$ in the $\mathbf{CLS}$ pullback $E \times_B E'$ (`main.tex:408–411`). -/
theorem closure_sec5SetU : ClosureSpace.closure sec5SetU = sec5SetU := by
  ext q
  rw [mem_closure_sec5ClsPullback_iff]
  simp only [mem_sec5SetU_iff]
  rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
  dsimp only
  simp only [preordToClosureSpaceCat, sec5Proj, sec5IdMap] at hq
  (cases e <;> cases e' <;> cases hq) <;> constructor
  · intro _; exact Or.inl ⟨rfl, rfl⟩
  · intro _; exact ⟨⟨⟨(.e₁, ⟨.e₁⟩), rfl⟩, Or.inl ⟨rfl, rfl⟩, le_rfl⟩,
      ⟨⟨(.e₁, ⟨.e₁⟩), rfl⟩, Or.inl ⟨rfl, rfl⟩, le_rfl⟩⟩
  · intro _; exact Or.inr ⟨rfl, rfl⟩
  · intro _; exact ⟨⟨⟨(.e₂m, ⟨.e₂m⟩), rfl⟩, Or.inr ⟨rfl, rfl⟩, le_rfl⟩,
      ⟨⟨(.e₂m, ⟨.e₂m⟩), rfl⟩, Or.inr ⟨rfl, rfl⟩, le_rfl⟩⟩
  · rintro ⟨_, ⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hle⟩⟩
    · dsimp only at hle; cases hle.1
    · dsimp only at hle; cases hle.1
  · intro h; simp at h
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hle⟩, _⟩ <;> cases hle
  · intro h; simp at h
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hle⟩, _⟩ <;> cases hle
  · intro h; simp at h
  · rintro ⟨_, ⟨⟨⟨a, ⟨a'⟩⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hle⟩⟩
    · dsimp only at hle; cases hle.2
    · dsimp only at hle; cases hle.1
  · intro h; simp at h

/-- $\overline{V} = V$ in the $\mathbf{CLS}$ pullback $E \times_B E'$ (`main.tex:412–414`). -/
theorem closure_sec5SetV : ClosureSpace.closure sec5SetV = sec5SetV := by
  ext q
  rw [mem_closure_sec5ClsPullback_iff]
  simp only [mem_sec5SetV_iff]
  rcases q with ⟨⟨e, ⟨e'⟩⟩, hq⟩
  dsimp only
  simp only [preordToClosureSpaceCat, sec5Proj, sec5IdMap] at hq
  (cases e <;> cases e' <;> cases hq) <;> constructor
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, ⟨rfl, rfl⟩, hle⟩, _⟩; cases hle
  · intro h; simp at h
  · rintro ⟨_, ⟨⟨⟨a, ⟨a'⟩⟩, _⟩, ⟨rfl, rfl⟩, hle⟩⟩; dsimp only at hle; cases hle.1
  · intro h; simp at h
  · intro _; exact ⟨rfl, rfl⟩
  · intro _; exact ⟨⟨⟨(.e₂m, ⟨.e₂p⟩), rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩,
      ⟨⟨(.e₂m, ⟨.e₂p⟩), rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩⟩
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, ⟨rfl, rfl⟩, hle⟩, _⟩; cases hle
  · intro h; simp at h
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, ⟨rfl, rfl⟩, hle⟩, _⟩; cases hle
  · intro h; simp at h
  · rintro ⟨⟨⟨⟨a, ⟨a'⟩⟩, _⟩, ⟨rfl, rfl⟩, hle⟩, _⟩; cases hle
  · intro h; simp at h

/-- **Union non-additivity (`main.tex:417`)**: in the $\mathbf{CLS}$ pullback $E \times_B E'$,
$\overline{U \cup V} \neq \overline{U} \cup \overline{V}$. -/
theorem closure_sec5SetU_union_sec5SetV_ne :
    ClosureSpace.closure (sec5SetU ∪ sec5SetV) ≠
      ClosureSpace.closure sec5SetU ∪ ClosureSpace.closure sec5SetV := by
  rw [sec5SetU_union_sec5SetV, closure_sec5SetU, closure_sec5SetV]
  intro h
  have hmem : (⟨(.e₃, ⟨.e₃⟩), rfl⟩ : Sec5ClsPullback) ∈ ClosureSpace.closure sec5SetZ := by
    rw [closure_sec5ClsPullback_eq]; exact Or.inr (Or.inr rfl)
  rw [h] at hmem
  rcases hmem with (h1 | h2) | h3 <;> cases ‹_›

end Section5Counterexample

end Papers.arxiv_2310_16636
