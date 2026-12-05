module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, Miroslav Husek, Jiri Rosicky,
   Walter Tholen, "Smallness in Topology", arXiv:2302.00050 (arXiv:2302.00050v1),
   https://arxiv.org/abs/2302.00050v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Metrizable.Urysohn
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat

import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite Presentability in `T₀`-Subcategories and Smallness in `Haus`

This module formalizes Section 3.2 (Examples 3.12, 3.13, Theorem 3.15, and Example 3.16) and
Section 4 (Example 4.1, Lemma 4.2, Corollary 4.3, and Remark 4.4) of `arXiv:2302.00050v1` under
standard Lean axioms:

- **Example 3.12** (`main.tex:554-558`): in `CompHausCat.{u}` and `CompHaus.{u}`, only the empty
  space is finitely generated or finitely small relative to open embeddings.
- **Example 3.13** (, `main.tex:564-575`): directed diagram `ratIrratDiagram` of
  compact metrizable quotients `S_{A,B}` of `[0, 1]` whose colimit in `TopCat.{u}` is the two-point
  indiscrete space `IndiscreteTwoPt`.
- **Theorem 3.15 & Example 3.16** (, , `main.tex:582-596`): in every
  full reflective subcategory `P ≤ isTop0` containing all compact metrizable spaces (including
  `Top0Cat`, `Top1Cat`, `HausCat`, `TychCat`), only the empty space is finitely presentable.
- **Sorgenfrey plane, Example 4.1 & Lemma 4.2** (, ,
  `main.tex:604-650`): `SorgenfreyPlane` is Tychonoff (`T₃.₅`) yet non-normal (via Jones's Lemma),
  feeding into Herrlich's space `HerrlichSpace C A B` (`T₁`, non-Hausdorff) expressed as the
  colimit in `TopCat.{u}` of the `ω`-chain of closed Tychonoff subspaces `HerrlichStage C A B m`.
- **Corollary 4.3 & Remark 4.4** (, , `main.tex:652-663`): for
  every full reflective subcategory `P` with `isTych ≤ P ≤ isHaus` (in particular `HausCat` and
  `TychCat`), only the empty space is finitely generated or finitely small relative to embeddings,
  closed embeddings, or monomorphisms.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace Cardinal

universe u

private theorem isOpen_of_eq {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hV : IsOpen V) (hUV : U = V) : IsOpen U := hUV ▸ hV

private theorem isClosed_of_eq {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hV : IsClosed V) (hUV : U = V) : IsClosed U := hUV ▸ hV

private noncomputable def isInitial_of_isEmpty {P : ObjectProperty TopCat.{u}}
    {X : P.FullSubcategory} (hX : IsEmpty X.obj) : IsInitial X where
  desc _ := ObjectProperty.homMk (TopCat.ofHom ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩)
  fac _ j := j.as.elim
  uniq _ _ _ := P.hom_ext <| TopCat.ext fun x ↦ hX.elim x

private noncomputable def isInitialCompHaus_of_isEmpty {X : CompHaus.{u}} (hX : IsEmpty X) :
    IsInitial X where
  desc _ := CompHausLike.ofHom _ ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩
  fac _ j := j.as.elim
  uniq _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ hX.elim x

private noncomputable def topCatIsColimitOfFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ TopCat.{u}} (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ j y, x = c.ι.app j y)
    (hinj : ∀ j x y, c.ι.app j x = c.ι.app j y → ∃ (k : J) (f : j ⟶ k), F.map f x = F.map f y)
    (hopen : ∀ U : Set c.pt, (∀ j, IsOpen (c.ι.app j ⁻¹' U)) → IsOpen U) :
    IsColimit c := by
  let hc_type : IsColimit ((forget TopCat).mapCocone c) :=
    Types.FilteredColimit.isColimitOf' _ ((forget TopCat).mapCocone c) hsurj hinj
  refine
    { desc := fun s ↦ TopCat.ofHom ⟨hc_type.desc ((forget TopCat).mapCocone s), ?_⟩
      fac := fun s j ↦ TopCat.ext fun x ↦ congr($(hc_type.fac ((forget TopCat).mapCocone s) j) x)
      uniq := fun s m hm ↦ TopCat.ext fun x ↦ congr($(hc_type.uniq ((forget TopCat).mapCocone s)
        ((forget TopCat).map m) fun j ↦ by
          rw [Functor.mapCocone_ι_app, ← (forget TopCat).map_comp, hm j]; rfl) x) }
  refine continuous_def.mpr fun V hV ↦ hopen _ fun j ↦ ?_
  have hfac : ∀ x, hc_type.desc ((forget TopCat).mapCocone s) (c.ι.app j x) = s.ι.app j x :=
    fun x ↦ congr($(hc_type.fac ((forget TopCat).mapCocone s) j) x)
  exact isOpen_of_eq ((s.ι.app j).hom.continuous.isOpen_preimage V hV)
    (Set.ext fun x ↦ by simp [← hfac x])

private local instance instLinearOrderULiftNat : LinearOrder (ULift.{u} ℕ) :=
  let toDLT : DecidableLT (ULift.{u} ℕ) := fun a b ↦ Nat.decLt a.down b.down
  { (inferInstance : PartialOrder (ULift.{u} ℕ)) with
    le_total := fun a b ↦ Nat.le_total a.down b.down
    toDecidableLE := fun a b ↦ Nat.decLe a.down b.down
    toDecidableEq := inferInstance
    toDecidableLT := toDLT
    min := fun a b ↦ if a.down ≤ b.down then a else b
    max := fun a b ↦ if a.down ≤ b.down then b else a
    min_def := fun _ _ ↦ rfl
    max_def := fun _ _ ↦ rfl
    compare := fun a b ↦ @compareOfLessAndEq (ULift.{u} ℕ) a b _ (toDLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

private local instance instWellFoundedLTULiftNat : WellFoundedLT (ULift.{u} ℕ) :=
  StrictMono.wellFoundedLT (f := ULift.down) fun _ _ h ↦ h

private local instance instNoMaxOrderULiftNat : NoMaxOrder (ULift.{u} ℕ) :=
  ⟨fun a ↦ ⟨⟨a.down + 1⟩, Nat.lt_succ_self a.down⟩⟩

private theorem uliftNat_not_isSuccLimit (m : ULift.{u} ℕ) : ¬ Order.IsSuccLimit m := by
  rw [Order.not_isSuccLimit_iff]
  rcases Nat.eq_zero_or_pos m.down with hm0 | hpos
  · exact Or.inl fun b _ ↦ show m.down ≤ b.down by omega
  · refine Or.inr (by
      rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]; push Not
      refine ⟨⟨m.down - 1⟩, show m.down - 1 < m.down by omega, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h₁, h₂⟩ ↦ by change m.down - 1 < x.down at h₁; change x.down < m.down at h₂; omega)

private local instance instIsWellOrderContinuousULiftNat {C : Type*} [Category* C]
    (D : ULift.{u} ℕ ⥤ C) : D.IsWellOrderContinuous :=
  ⟨fun m hm ↦ (uliftNat_not_isSuccLimit m hm).elim⟩

private theorem preservesColimitFactorization_of_equivalence
    {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (E : C₁ ≌ C₂)
    {J : Type u} [SmallCategory J] {D : J ⥤ C₂} {c : Cocone D}
    {X : C₁} (hX : PreservesColimitFactorization (D ⋙ E.inverse) (E.inverse.mapCocone c) X) :
    PreservesColimitFactorization D c (E.functor.obj X) := by
  rw [preservesColimitFactorization_iff] at hX ⊢
  let η := E.unitIso.hom.app X
  let ε := E.counitIso
  have hnat : ∀ {A B : C₂} (k : A ⟶ B),
      E.functor.map (E.inverse.map k) ≫ ε.hom.app B = ε.hom.app A ≫ k :=
    fun k ↦ ε.hom.naturality k
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
  · obtain ⟨i, g₀, hg₀⟩ := hX.1 (η ≫ E.inverse.map f)
    refine ⟨i, E.functor.map g₀ ≫ ε.hom.app (D.obj i), ?_⟩
    have h1 := congrArg E.functor.map hg₀
    simp only [Functor.map_comp, Functor.mapCocone_pt, Functor.comp_obj,
      Functor.mapCocone_ι_app] at h1
    calc
      (E.functor.map g₀ ≫ ε.hom.app (D.obj i)) ≫ c.ι.app i
        = (E.functor.map g₀ ≫ E.functor.map (E.inverse.map (c.ι.app i))) ≫ ε.hom.app c.pt := by
            rw [Category.assoc, ← hnat (c.ι.app i), Category.assoc]; rfl
      _ = E.functor.map η ≫ E.functor.map (E.inverse.map f) ≫ ε.hom.app c.pt := by
            rw [h1, Category.assoc]
      _ = (E.functor.map η ≫ ε.hom.app (E.functor.obj X)) ≫ f := by rw [hnat f, Category.assoc]
      _ = f := by simp [η, ε, E.functor_unitIso_comp X]
  · let g₁ : X ⟶ E.inverse.obj (D.obj i) := η ≫ E.inverse.map g
    let g₂ : X ⟶ E.inverse.obj (D.obj i) := η ≫ E.inverse.map g'
    have heq₀ : g₁ ≫ (E.inverse.mapCocone c).ι.app i = g₂ ≫ (E.inverse.mapCocone c).ι.app i := by
      simp only [g₁, g₂, Functor.mapCocone_ι_app, Category.assoc, ← E.inverse.map_comp, hgg']
    obtain ⟨j, hij, hmerge⟩ := hX.2 i g₁ g₂ heq₀
    have h2 := congrArg (fun k ↦ E.functor.map k ≫ ε.hom.app (D.obj j)) hmerge
    dsimp [g₁, g₂] at h2
    have hsimp : ∀ h : E.functor.obj X ⟶ D.obj i,
        E.functor.map ((η ≫ E.inverse.map h) ≫ E.inverse.map (D.map hij)) ≫
          ε.hom.app (D.obj j) = h ≫ D.map hij := fun h ↦ by
      rw [Category.assoc, ← E.inverse.map_comp, Functor.map_comp, Category.assoc,
        hnat (h ≫ D.map hij), ← Category.assoc]
      simp [η, ε, E.functor_unitIso_comp X]
    exact ⟨j, hij, by simpa only [hsimp] using h2⟩

section CompHausOpenSmallness

/-- The object property on `TopCat.{u}` cutting out compact Hausdorff spaces. -/
def isCompHaus : ObjectProperty TopCat.{u} := fun X ↦ CompactSpace X ∧ T2Space X

theorem isCompHaus_def : isCompHaus.{u} = fun X : TopCat.{u} ↦ CompactSpace X ∧ T2Space X := by
  rfl

@[simp, grind =]
theorem isCompHaus_iff {X : TopCat.{u}} : isCompHaus X ↔ CompactSpace X ∧ T2Space X := Iff.rfl

/-- The full subcategory of `TopCat.{u}` spanned by compact Hausdorff spaces. -/
abbrev CompHausCat := isCompHaus.{u}.FullSubcategory

/-- Every object of `CompHausCat` is compact. -/
instance instCompactSpaceCompHausCatObj (X : CompHausCat.{u}) : CompactSpace X.obj :=
  (isCompHaus_iff.mp X.property).1

/-- Every object of `CompHausCat` is Hausdorff. -/
instance instT2SpaceCompHausCatObj (X : CompHausCat.{u}) : T2Space X.obj :=
  (isCompHaus_iff.mp X.property).2

/-- `isCompHaus` is closed under categorical isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsIsCompHaus : isCompHaus.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    obtain ⟨_, _⟩ := isCompHaus_iff.mp hX
    exact isCompHaus_iff.mpr ⟨(TopCat.homeoOfIso e).compactSpace, (TopCat.homeoOfIso e).t2Space⟩

/-- Inclusion `isCompHaus ≤ isTych`: every compact Hausdorff space is Tychonoff (`T₃.₅`). -/
theorem isCompHaus_le_isTych : isCompHaus.{u} ≤ isTych.{u} := by
  intro X hX
  obtain ⟨_, _⟩ := isCompHaus_iff.mp hX
  exact isTych_iff.mpr inferInstance

/-- `CompHausCat` is reflective in `TopCat.{u}` via Stone–Čech compactification `StoneCech`. -/
noncomputable instance instReflectiveIsCompHaus : Reflective isCompHaus.{u}.ι := by
  let R₀ (X : TopCat.{u}) : CompHausCat.{u} :=
    ⟨TopCat.of (StoneCech X), isCompHaus_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let e (X : TopCat.{u}) (Y : CompHausCat.{u}) : (R₀ X ⟶ Y) ≃ (X ⟶ isCompHaus.ι.obj Y) :=
    have : CompactSpace (isCompHaus.ι.obj Y) := (isCompHaus_iff.mp Y.property).1
    have : T2Space (isCompHaus.ι.obj Y) := (isCompHaus_iff.mp Y.property).2
    { toFun := fun f ↦ TopCat.ofHom ⟨f.hom ∘ stoneCechUnit,
        f.hom.hom.continuous.comp continuous_stoneCechUnit⟩
      invFun := fun g ↦ ObjectProperty.homMk (TopCat.ofHom
        ⟨stoneCechExtend g.hom.continuous, continuous_stoneCechExtend g.hom.continuous⟩)
      left_inv := fun f ↦ isCompHaus.hom_ext <| TopCat.ext <| congr_fun <|
        stoneCech_hom_ext (continuous_stoneCechExtend _) f.hom.hom.continuous
          (stoneCechExtend_extends (f.hom.hom.continuous.comp continuous_stoneCechUnit))
      right_inv := fun g ↦ TopCat.ext (congr_fun (stoneCechExtend_extends g.hom.continuous)) }
  have he : ∀ (X : TopCat.{u}) (Y Z : CompHausCat.{u}) (f : Y ⟶ Z) (u : R₀ X ⟶ Y),
      e X Z (u ≫ f) = e X Y u ≫ isCompHaus.ι.map f := fun _ _ _ _ _ ↦ rfl
  exact ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he⟩

/-- Open embeddings in `CompHaus.{u}`, pulled back along `compHausToTop`. -/
def compHausOpenEmbeddings : MorphismProperty CompHaus.{u} :=
  TopCat.isOpenEmbedding.inverseImage compHausToTop

theorem compHausOpenEmbeddings_def :
    compHausOpenEmbeddings.{u} = TopCat.isOpenEmbedding.inverseImage compHausToTop := by rfl

@[simp, grind =]
theorem compHausOpenEmbeddings_iff {X Y : CompHaus.{u}} {f : X ⟶ Y} :
    compHausOpenEmbeddings f ↔ Topology.IsOpenEmbedding f := Iff.rfl

/-- Canonical categorical equivalence between `CompHausCat.{u}` and Mathlib's `CompHaus.{u}`. -/
noncomputable def compHausCatEquiv : CompHausCat.{u} ≌ CompHaus.{u} where
  functor := { obj := fun X ↦ CompHaus.of X.obj, map := fun f ↦ CompHausLike.ofHom _ f.hom.hom }
  inverse :=
    { obj := fun Y ↦ ⟨compHausToTop.obj Y, isCompHaus_iff.mpr ⟨inferInstance, inferInstance⟩⟩
      map := fun g ↦ ObjectProperty.homMk (compHausToTop.map g) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦ CompHausLike.isoOfBijective (CompHausLike.ofHom _ (ContinuousMap.id Y))
      Function.bijective_id) (fun _ ↦ by ext; rfl)

/-- The Stone–Čech unit on the discrete space `ULift.{u} ℕ` is not surjective
(`arXiv:2302.00050v1`, Example 3.12). -/
theorem not_surjective_stoneCechUnit_uliftNat :
    ¬ Function.Surjective (stoneCechUnit : ULift.{u} ℕ → StoneCech (ULift.{u} ℕ)) := by
  intro hsurj
  have hinj : Function.Injective (stoneCechUnit : ULift.{u} ℕ → StoneCech (ULift.{u} ℕ)) :=
    injective_stoneCechUnit_of_t35Space
  have : DiscreteTopology (StoneCech (ULift.{u} ℕ)) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    have hcont : Continuous (fun y : ULift.{u} ℕ ↦ decide (y = x)) :=
      continuous_of_discreteTopology
    refine isOpen_of_eq ((continuous_stoneCechExtend hcont).isOpen_preimage ({true} : Set Bool)
      (isOpen_discrete _)) (Set.ext fun w ↦ ?_)
    obtain ⟨y, rfl⟩ := hsurj w
    simp [hinj.eq_iff, stoneCechExtend_stoneCechUnit]
  have : Finite (StoneCech (ULift.{u} ℕ)) :=
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have : Finite (ULift.{u} ℕ) := Finite.of_injective _ hinj
  have : Finite ℕ := Finite.of_injective ULift.up ULift.up_injective
  exact not_finite ℕ

private def finNatChain : ULift.{u} ℕ ⥤ CompHausCat.{u} where
  obj n := ⟨TopCat.of (ULift.{u} (Fin n.down)), isCompHaus_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  map {m n} h := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x ↦ ⟨Fin.castLE (ULift.down_le.mpr (leOfHom h)) x.down⟩, continuous_of_discreteTopology⟩)

private theorem diagramIn_openEmbeddings_finNatChain :
    DiagramIn (subcatOpenEmbeddings isCompHaus.{u}) finNatChain.{u} := by
  rw [diagramIn_iff]
  intro m n h
  rw [subcatOpenEmbeddings_iff]
  have : DiscreteTopology ((finNatChain.{u}.obj m).obj) :=
    inferInstanceAs (DiscreteTopology (ULift.{u} (Fin m.down)))
  have : DiscreteTopology ((finNatChain.{u}.obj n).obj) :=
    inferInstanceAs (DiscreteTopology (ULift.{u} (Fin n.down)))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (fun _ _ hab ↦ ?_) (fun _ _ ↦ isOpen_discrete _)
  exact ULift.ext (Fin.ext (congrArg (fun z : ULift.{u} (Fin n.down) ↦ z.down.val) hab))

private def finNatTopCocone : Cocone (finNatChain.{u} ⋙ isCompHaus.{u}.ι) where
  pt := TopCat.of (ULift.{u} ℕ)
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨fun x ↦ ⟨x.down.val⟩, continuous_of_discreteTopology⟩
      naturality := fun _ _ _ ↦ by ext; rfl }

private noncomputable def isColimitFinNatTopCocone : IsColimit finNatTopCocone.{u} := by
  have : DiscreteTopology finNatTopCocone.{u}.pt :=
    inferInstanceAs (DiscreteTopology (ULift.{u} ℕ))
  exact topCatIsColimitOfFiltered finNatTopCocone.{u}
    (fun x ↦ ⟨⟨x.down + 1⟩, ⟨⟨x.down, Nat.lt_succ_self x.down⟩⟩, rfl⟩)
    (fun n _ _ hxy ↦ ⟨n, 𝟙 n, ULift.ext (Fin.ext (congrArg ULift.down hxy))⟩)
    (fun _ _ ↦ isOpen_discrete _)

/-- In `CompHausCat.{u}`, the empty space is the only object finitely small relative to open
embeddings (`arXiv:2302.00050v1`, Example 3.12). -/
theorem isFinitelySmallWRT_openEmbeddings_compHausCat_iff {X : CompHausCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isCompHaus.{u}) X ↔ IsEmpty X.obj := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ isFinitelySmallWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩
  by_contra hne
  have hbij := bijective_unit_of_isFinitelySmallWRT (not_isEmpty_iff.mp hne) hX
    (D := finNatChain.{u}) diagramIn_openEmbeddings_finNatChain.{u}
    (c := finNatTopCocone.{u}) isColimitFinNatTopCocone.{u}
  exact not_surjective_stoneCechUnit_uliftNat.{u} hbij.2

/-- In `CompHausCat.{u}`, the empty space is the only object finitely generated relative to open
embeddings (`arXiv:2302.00050v1`, Example 3.12). -/
theorem isFinitelyGeneratedWRT_openEmbeddings_compHausCat_iff {X : CompHausCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isCompHaus.{u}) X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ isFinitelySmallWRT_openEmbeddings_compHausCat_iff.mp hX.isFinitelySmallWRT,
    fun hX ↦ isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩

/-- In Mathlib's `CompHaus.{u}`, the empty space is the only object finitely small relative to open
embeddings (`arXiv:2302.00050v1`, Example 3.12). -/
theorem isFinitelySmallWRT_openEmbeddings_compHaus_iff {X : CompHaus.{u}} :
    IsFinitelySmallWRT.{u} compHausOpenEmbeddings.{u} X ↔ IsEmpty X := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ isFinitelySmallWRT_of_isInitial _ (isInitialCompHaus_of_isEmpty hX)⟩
  have hcat : IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isCompHaus.{u})
      (compHausCatEquiv.{u}.inverse.obj X) := by
    rw [isFinitelySmallWRT_iff]
    intro J _ _ _ _ D _ hD c hc
    have : (D ⋙ compHausCatEquiv.{u}.functor).IsWellOrderContinuous :=
      ⟨fun m hm ↦ ⟨isColimitOfPreserves compHausCatEquiv.{u}.functor
        (D.isColimitOfIsWellOrderContinuous m hm)⟩⟩
    have hD' : DiagramIn compHausOpenEmbeddings.{u} (D ⋙ compHausCatEquiv.{u}.functor) :=
      diagramIn_iff.mpr fun _ _ u ↦ compHausOpenEmbeddings_iff.mpr
        (subcatOpenEmbeddings_iff.mp (diagramIn_iff.mp hD u))
    have hc' : IsColimit (compHausCatEquiv.{u}.functor.mapCocone c) :=
      isColimitOfPreserves compHausCatEquiv.{u}.functor hc
    exact preservesColimitFactorization_of_equivalence compHausCatEquiv.{u}.symm
      (isFinitelySmallWRT_iff.mp hX J _ hD' _ hc')
  exact isFinitelySmallWRT_openEmbeddings_compHausCat_iff.mp hcat

/-- In Mathlib's `CompHaus.{u}`, the empty space is the only object finitely generated relative to
open embeddings (`arXiv:2302.00050v1`, Example 3.12). -/
theorem isFinitelyGeneratedWRT_openEmbeddings_compHaus_iff {X : CompHaus.{u}} :
    IsFinitelyGeneratedWRT.{u} compHausOpenEmbeddings.{u} X ↔ IsEmpty X :=
  ⟨fun hX ↦ isFinitelySmallWRT_openEmbeddings_compHaus_iff.mp hX.isFinitelySmallWRT,
    fun hX ↦ isFinitelyGeneratedWRT_of_isInitial _ (isInitialCompHaus_of_isEmpty hX)⟩

end CompHausOpenSmallness

section RatIrratQuotientDiagram

/-- Rational points of the Euclidean unit interval `[0, 1]` (`arXiv:2302.00050v1`, Example 3.13). -/
abbrev RatIcc01 : Type := {x : Set.Icc (0 : ℝ) 1 // ∃ q : ℚ, (q : ℝ) = x.1}

/-- Irrational points of the Euclidean unit interval `[0, 1]`
(`arXiv:2302.00050v1`, Example 3.13). -/
abbrev IrratIcc01 : Type := {x : Set.Icc (0 : ℝ) 1 // Irrational x.1}

/-- Universe-polymorphic directed poset of pairs `(A, B)` of nonempty finite sets of rational and
irrational points in `[0, 1]`, ordered componentwise by inclusion
(`arXiv:2302.00050v1`, Example 3.13). -/
@[ext]
structure RatIrratPoset : Type u where
  /-- Nonempty finite subset `A` of rational points in `[0, 1]`. -/
  rats : Finset RatIcc01
  /-- Nonempty finite subset `B` of irrational points in `[0, 1]`. -/
  irrats : Finset IrratIcc01
  /-- Nonemptiness of `A`. -/
  rats_nonempty : rats.Nonempty
  /-- Nonemptiness of `B`. -/
  irrats_nonempty : irrats.Nonempty
  /-- Universe-lifting tag into `Type u`. -/
  uliftTag : PUnit.{u + 1} := PUnit.unit

/-- Componentwise inclusion partial order on `RatIrratPoset`. -/
instance instPartialOrderRatIrratPoset : PartialOrder RatIrratPoset.{u} where
  le i j := i.rats ⊆ j.rats ∧ i.irrats ⊆ j.irrats
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := RatIrratPoset.ext (Finset.Subset.antisymm h₁.1 h₂.1)
    (Finset.Subset.antisymm h₁.2 h₂.2) (Subsingleton.elim _ _)

/-- `RatIrratPoset` is upward directed by componentwise union. -/
instance instIsDirectedRatIrratPoset : IsDirected RatIrratPoset.{u} (· ≤ ·) := by
  classical
  exact ⟨fun i j ↦ ⟨⟨i.rats ∪ j.rats, i.irrats ∪ j.irrats,
      i.rats_nonempty.mono Finset.subset_union_left,
      i.irrats_nonempty.mono Finset.subset_union_left, PUnit.unit⟩,
    ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩

private def zeroRatIcc01 : RatIcc01 :=
  ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, 0, Rat.cast_zero⟩

private theorem irrational_sqrtTwo_sub_one : Irrational (Real.sqrt 2 - 1) := by
  simpa using irrational_sqrt_two.sub_natCast 1

private theorem sqrtTwo_sub_one_mem_Icc : Real.sqrt 2 - 1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)),
    sub_le_iff_le_add.mpr (by
      rw [one_add_one_eq_two]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)⟩

private noncomputable def sqrtTwoSubOneIrratIcc01 : IrratIcc01 :=
  ⟨⟨Real.sqrt 2 - 1, sqrtTwo_sub_one_mem_Icc⟩, irrational_sqrtTwo_sub_one⟩

/-- `RatIrratPoset` is nonempty (`({0}, {√2 - 1})`). -/
instance instNonemptyRatIrratPoset : Nonempty RatIrratPoset.{u} :=
  ⟨⟨{zeroRatIcc01}, {sqrtTwoSubOneIrratIcc01},
    Finset.singleton_nonempty _, Finset.singleton_nonempty _, PUnit.unit⟩⟩

private def ratSetOf (i : RatIrratPoset.{u}) : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val '' (i.rats : Set RatIcc01)

private def irratSetOf (i : RatIrratPoset.{u}) : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val '' (i.irrats : Set IrratIcc01)

private theorem finite_ratSetOf (i : RatIrratPoset.{u}) : (ratSetOf i).Finite :=
  i.rats.finite_toSet.image _

private theorem finite_irratSetOf (i : RatIrratPoset.{u}) : (irratSetOf i).Finite :=
  i.irrats.finite_toSet.image _

private theorem disjoint_ratSetOf_irratSetOf (i : RatIrratPoset.{u}) :
    Disjoint (ratSetOf i) (irratSetOf i) := by
  rw [Set.disjoint_left]
  rintro x ⟨r, _, rfl⟩ ⟨s, _, hsx⟩
  obtain ⟨q, hq⟩ := r.2
  exact (hsx ▸ s.2).ne_rat q hq.symm

/-- Equivalence relation on `[0, 1]` collapsing `A` to a point and `B` to a point. -/
def ratIrratSetoid (i : RatIrratPoset.{u}) : Setoid (Set.Icc (0 : ℝ) 1) where
  r x y := x = y ∨ (x ∈ ratSetOf i ∧ y ∈ ratSetOf i) ∨ (x ∈ irratSetOf i ∧ y ∈ irratSetOf i)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr ⟨hy, hx⟩)
      trans := by
        rintro _ _ _ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) h₂
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hz⟩ | ⟨hyB, _⟩
          · exact Or.inr (Or.inl ⟨hx, hy⟩)
          · exact Or.inr (Or.inl ⟨hx, hz⟩)
          · exact (Set.disjoint_left.mp (disjoint_ratSetOf_irratSetOf i) hy hyB).elim
        · rcases h₂ with rfl | ⟨hyA, _⟩ | ⟨_, hz⟩
          · exact Or.inr (Or.inr ⟨hx, hy⟩)
          · exact (Set.disjoint_left.mp (disjoint_ratSetOf_irratSetOf i) hyA hy).elim
          · exact Or.inr (Or.inr ⟨hx, hz⟩) }

/-- The quotient space `S_{A,B}` of `[0, 1]` identifying `A` to a point and `B` to a point
(`arXiv:2302.00050v1`, Example 3.13). -/
abbrev RatIrratQuot (i : RatIrratPoset.{u}) : Type := Quotient (ratIrratSetoid i)

private def fiberClass (i : RatIrratPoset.{u}) (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {y | (ratIrratSetoid i).r x y}

private theorem finite_fiberClass (i : RatIrratPoset.{u}) (x : Set.Icc (0 : ℝ) 1) :
    (fiberClass i x).Finite := by
  refine (((Set.finite_singleton x).union (finite_ratSetOf i)).union
    (finite_irratSetOf i)).subset ?_
  rintro y (rfl | ⟨_, hy⟩ | ⟨_, hy⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr hy)
  · exact Or.inr hy

private def satOpen (i : RatIrratPoset.{u}) (U : Set (Set.Icc (0 : ℝ) 1)) :
    Set (Set.Icc (0 : ℝ) 1) := {x | fiberClass i x ⊆ U}

private theorem satOpen_eq_sdiff (i : RatIrratPoset.{u}) (U : Set (Set.Icc (0 : ℝ) 1)) :
    satOpen i U = U \ ({x ∈ ratSetOf i | ¬ ratSetOf i ⊆ U} ∪
      {x ∈ irratSetOf i | ¬ irratSetOf i ⊆ U}) := by
  ext x
  simp only [satOpen, fiberClass, Set.mem_ofPred, Set.mem_sdiff, Set.mem_union, not_or, not_and,
    Classical.not_not]
  exact ⟨fun hx ↦ ⟨hx (Or.inl rfl), fun hxA _ hzA ↦ hx (Or.inr (Or.inl ⟨hxA, hzA⟩)),
      fun hxB _ hzB ↦ hx (Or.inr (Or.inr ⟨hxB, hzB⟩))⟩,
    by rintro ⟨hxU, hA, hB⟩ y (rfl | ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩); exacts [hxU, hA hxA hyA, hB hxB hyB]⟩

private theorem isOpen_satOpen (i : RatIrratPoset.{u}) {U : Set (Set.Icc (0 : ℝ) 1)}
    (hU : IsOpen U) : IsOpen (satOpen i U) := by
  rw [satOpen_eq_sdiff]
  refine hU.sdiff (IsClosed.union ?_ ?_)
  · by_cases hAU : ratSetOf i ⊆ U
    · exact isClosed_of_eq isClosed_empty (Set.ext fun x ↦ by simp [hAU])
    · exact isClosed_of_eq (finite_ratSetOf i).isClosed (Set.ext fun x ↦ by simp [hAU])
  · by_cases hBU : irratSetOf i ⊆ U
    · exact isClosed_of_eq isClosed_empty (Set.ext fun x ↦ by simp [hBU])
    · exact isClosed_of_eq (finite_irratSetOf i).isClosed (Set.ext fun x ↦ by simp [hBU])

private theorem preimage_image_satOpen (i : RatIrratPoset.{u}) (U : Set (Set.Icc (0 : ℝ) 1)) :
    Quotient.mk (ratIrratSetoid i) ⁻¹' (Quotient.mk (ratIrratSetoid i) '' satOpen i U) =
      satOpen i U := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, @Quotient.eq _ (ratIrratSetoid i)]
  exact ⟨fun ⟨_, hy, hxy⟩ _ hxz ↦ hy ((ratIrratSetoid i).trans hxy hxz),
    fun hx ↦ ⟨x, hx, Or.inl rfl⟩⟩

private theorem isOpen_image_satOpen (i : RatIrratPoset.{u}) {U : Set (Set.Icc (0 : ℝ) 1)}
    (hU : IsOpen U) : IsOpen (Quotient.mk (ratIrratSetoid i) '' satOpen i U) := by
  change IsOpen (Quotient.mk (ratIrratSetoid i) ⁻¹' _)
  rw [preimage_image_satOpen]
  exact isOpen_satOpen i hU

/-- Each quotient space `RatIrratQuot i` is Hausdorff (`arXiv:2302.00050v1`, Example 3.13). -/
instance instT2SpaceRatIrratQuot (i : RatIrratPoset.{u}) : T2Space (RatIrratQuot i) := by
  refine ⟨fun a b hab ↦ ?_⟩
  induction a using Quotient.ind with | _ x => ?_
  induction b using Quotient.ind with | _ y => ?_
  have hdisj_fib : Disjoint (fiberClass i x) (fiberClass i y) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hab (@Quotient.sound _ (ratIrratSetoid i) _ _
      ((ratIrratSetoid i).trans h₁ ((ratIrratSetoid i).symm h₂)))
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    normal_separation (finite_fiberClass i x).isClosed (finite_fiberClass i y).isClosed hdisj_fib
  refine ⟨Quotient.mk (ratIrratSetoid i) '' satOpen i U,
    Quotient.mk (ratIrratSetoid i) '' satOpen i V,
    isOpen_image_satOpen i hU, isOpen_image_satOpen i hV, ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hv
  have hu' : u ∈ satOpen i V := preimage_image_satOpen i V ▸ hv
  exact Set.disjoint_left.mp hUV (hu (Or.inl rfl)) (hu' (Or.inl rfl))

/-- Each quotient space `RatIrratQuot i` is second-countable
(`arXiv:2302.00050v1`, Example 3.13). -/
instance instSecondCountableTopologyRatIrratQuot (i : RatIrratPoset.{u}) :
    SecondCountableTopology (RatIrratQuot i) := by
  classical
  let B₀ : Set (Set (Set.Icc (0 : ℝ) 1)) := TopologicalSpace.countableBasis (Set.Icc (0 : ℝ) 1)
  have hB₀ : IsTopologicalBasis B₀ := TopologicalSpace.isBasis_countableBasis _
  have : Countable B₀ := (TopologicalSpace.countable_countableBasis _).to_subtype
  let finUnion : Finset B₀ → Set (Set.Icc (0 : ℝ) 1) := fun F ↦ ⋃ b ∈ F, b.1
  let B : Set (Set (RatIrratQuot i)) :=
    Set.range fun F : Finset B₀ ↦ Quotient.mk (ratIrratSetoid i) '' satOpen i (finUnion F)
  have hB_basis : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨F, hF⟩ ↦ hF ▸ isOpen_image_satOpen i (isOpen_biUnion fun b _ ↦ hB₀.isOpen b.2)) ?_
    intro s W hsW hW
    induction s using Quotient.ind with | _ x => ?_
    have hpre : IsOpen (Quotient.mk (ratIrratSetoid i) ⁻¹' W) :=
      (@continuous_quotient_mk' _ _ (ratIrratSetoid i)).isOpen_preimage W hW
    have hfib : fiberClass i x ⊆ Quotient.mk (ratIrratSetoid i) ⁻¹' W := fun z hxz ↦ by
      change Quotient.mk (ratIrratSetoid i) z ∈ W
      rwa [← @Quotient.sound _ (ratIrratSetoid i) _ _ hxz]
    let S := (finite_fiberClass i x).toFinset
    have hchoose : ∀ z : {z // z ∈ S},
        ∃ b : B₀, z.1 ∈ b.1 ∧ b.1 ⊆ Quotient.mk (ratIrratSetoid i) ⁻¹' W := fun z ↦ by
      obtain ⟨b, hbB₀, hzb, hbW⟩ := hB₀.exists_subset_of_mem_open
        (hfib ((finite_fiberClass i x).mem_toFinset.mp z.2)) hpre
      exact ⟨⟨b, hbB₀⟩, hzb, hbW⟩
    choose bOf hb_mem hb_sub using hchoose
    let F : Finset B₀ := S.attach.image bOf
    refine ⟨Quotient.mk (ratIrratSetoid i) '' satOpen i (finUnion F), ⟨F, rfl⟩,
      ⟨x, fun z hxz ↦ ?_, rfl⟩, ?_⟩
    · let zS : {w // w ∈ S} := ⟨z, (finite_fiberClass i x).mem_toFinset.mpr hxz⟩
      exact Set.mem_biUnion (Finset.mem_image_of_mem bOf (Finset.mem_attach S zS)) (hb_mem zS)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, hcF, hyc⟩ := Set.mem_iUnion₂.mp (hy (Or.inl rfl))
      obtain ⟨zS, _, rfl⟩ := Finset.mem_image.mp hcF
      exact hb_sub zS hyc
  exact ⟨⟨B, Set.countable_range _, hB_basis.eq_generateFrom⟩⟩

/-- Each quotient space `RatIrratQuot i` is metrizable (`arXiv:2302.00050v1`, Example 3.13). -/
instance instMetrizableSpaceRatIrratQuot (i : RatIrratPoset.{u}) :
    MetrizableSpace (RatIrratQuot i) := inferInstance

/-- Two-element indiscrete carrier `C = {rat, irr}` in `Type u`
(`arXiv:2302.00050v1`, Example 3.13). -/
structure IndiscreteTwoPt : Type u where
  /-- Boolean tag distinguishing the rational class `true` from the irrational class `false`. -/
  isRat : Bool

/-- Indiscrete topology (`⊤`) on `IndiscreteTwoPt`. -/
instance instTopologicalSpaceIndiscreteTwoPt : TopologicalSpace IndiscreteTwoPt.{u} := ⊤

/-- `IndiscreteTwoPt` carries the indiscrete topology. -/
instance instIndiscreteTopologyIndiscreteTwoPt : IndiscreteTopology IndiscreteTwoPt.{u} := ⟨rfl⟩

private theorem ratIrratSetoid_mono {i j : RatIrratPoset.{u}} (hij : i ≤ j)
    {x y : Set.Icc (0 : ℝ) 1} (hxy : (ratIrratSetoid i).r x y) :
    (ratIrratSetoid j).r x y := by
  rcases hxy with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨Set.image_mono hij.1 hx, Set.image_mono hij.1 hy⟩)
  · exact Or.inr (Or.inr ⟨Set.image_mono hij.2 hx, Set.image_mono hij.2 hy⟩)

/-- Directed diagram `(A, B) ↦ ULift.{u} S_{A,B}` of compact metrizable spaces in `TopCat.{u}`
(`arXiv:2302.00050v1`, Example 3.13). -/
def ratIrratDiagram : RatIrratPoset.{u} ⥤ TopCat.{u} where
  obj i := TopCat.of (ULift.{u} (RatIrratQuot i))
  map {i j} hij := TopCat.ofHom
    ⟨ULift.up ∘ @Quotient.lift (Set.Icc (0 : ℝ) 1) (RatIrratQuot j) (ratIrratSetoid i)
        (Quotient.mk (ratIrratSetoid j))
        (fun _ _ h ↦ Quotient.sound (ratIrratSetoid_mono (leOfHom hij) h)) ∘ ULift.down,
      continuous_uliftUp.comp (((@continuous_quotient_mk' _ _ (ratIrratSetoid j)).quotient_lift
        (s := ratIrratSetoid i) (fun _ _ h ↦ Quotient.sound
          (ratIrratSetoid_mono (leOfHom hij) h))).comp continuous_uliftDown)⟩
  map_id _ := by ext ⟨s⟩; induction s using Quotient.ind; rfl
  map_comp _ _ := by ext ⟨s⟩; induction s using Quotient.ind; rfl

/-- Every object of `ratIrratDiagram` is compact. -/
theorem compactSpace_ratIrratDiagram_obj (i : RatIrratPoset.{u}) :
    CompactSpace (ratIrratDiagram.{u}.obj i) := Homeomorph.ulift.symm.compactSpace

/-- Every object of `ratIrratDiagram` is metrizable. -/
theorem metrizableSpace_ratIrratDiagram_obj (i : RatIrratPoset.{u}) :
    MetrizableSpace (ratIrratDiagram.{u}.obj i) := Homeomorph.ulift.isEmbedding.metrizableSpace

private noncomputable def isRatTag (x : Set.Icc (0 : ℝ) 1) : IndiscreteTwoPt.{u} :=
  @ite _ (∃ q : ℚ, (q : ℝ) = x.1) (Classical.propDecidable _) ⟨true⟩ ⟨false⟩

private theorem isRatTag_respects (i : RatIrratPoset.{u}) {x y : Set.Icc (0 : ℝ) 1}
    (hxy : (ratIrratSetoid i).r x y) : isRatTag.{u} x = isRatTag.{u} y := by
  rcases hxy with rfl | ⟨⟨rx, _, rfl⟩, ⟨ry, _, rfl⟩⟩ | ⟨⟨ix, _, hix⟩, ⟨iy, _, hiy⟩⟩
  · rfl
  · rw [isRatTag, isRatTag, ite_eq_left rx.2, ite_eq_left ry.2]
  · rw [isRatTag, isRatTag, ite_eq_right fun ⟨q, hq⟩ ↦ ix.2.ne_rat q (by rw [hix, hq]),
      ite_eq_right fun ⟨q, hq⟩ ↦ iy.2.ne_rat q (by rw [hiy, hq])]

/-- Cocone on `ratIrratDiagram` with vertex the two-point indiscrete space `IndiscreteTwoPt`
(`arXiv:2302.00050v1`, Example 3.13). -/
noncomputable def ratIrratCocone : Cocone ratIrratDiagram.{u} where
  pt := TopCat.of IndiscreteTwoPt.{u}
  ι :=
    { app := fun i ↦ TopCat.ofHom
        ⟨fun s ↦ @Quotient.lift _ _ (ratIrratSetoid i) isRatTag.{u}
            (fun _ _ ↦ isRatTag_respects i) s.down, continuous_top⟩
      naturality := fun _ _ _ ↦ by ext ⟨s⟩; induction s using Quotient.ind; rfl }

private theorem not_isOpen_ratIcc01 :
    ¬ IsOpen {x : Set.Icc (0 : ℝ) 1 | ∃ q : ℚ, (q : ℝ) = x.1} := by
  intro hopen
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen
  have h0 : (0 : ℝ) ∈ V := by
    change (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V
    exact hVeq.symm ▸ ⟨0, Rat.cast_zero⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min hε zero_lt_one)
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  let y : ℝ := (q : ℝ) * (Real.sqrt 2 - 1)
  have hy0 : 0 ≤ y := mul_nonneg hq0.le sqrtTwo_sub_one_mem_Icc.1
  have hy_lt_q : y < (q : ℝ) := mul_lt_of_lt_one_right hq0
    (by linarith [(Real.sqrt_lt' zero_lt_two).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)])
  have hy1 : y ≤ 1 := (hy_lt_q.trans hq1).le.trans (min_le_right ε 1)
  have hy_rat : (⟨y, hy0, hy1⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    exact (hy_lt_q.trans hq1).trans_le (min_le_left ε 1))
  rw [hVeq] at hy_rat
  obtain ⟨r, hr⟩ := hy_rat
  exact (irrational_sqrtTwo_sub_one.ratCast_mul hq0'.ne').ne_rat r hr.symm

private theorem not_isOpen_irratIcc01 :
    ¬ IsOpen {x : Set.Icc (0 : ℝ) 1 | ¬ ∃ q : ℚ, (q : ℝ) = x.1} := by
  intro hopen
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen
  let s₀ : ℝ := Real.sqrt 2 - 1
  have hs₀_lt1 : s₀ < 1 := by
    dsimp [s₀]; linarith [(Real.sqrt_lt' zero_lt_two).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hs₀V : s₀ ∈ V := by
    change (⟨s₀, sqrtTwo_sub_one_mem_Icc⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V
    rw [hVeq]; exact fun ⟨q, hq⟩ ↦ irrational_sqrtTwo_sub_one.ne_rat q hq.symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV s₀ hs₀V
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right s₀ hε) hs₀_lt1)
  have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sqrtTwo_sub_one_mem_Icc.1.trans hq_lo.le, hq_hi.le.trans (min_le_right _ _)⟩
  have hq_irrat : (⟨(q : ℝ), hq_mem⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_lo)]
    linarith [hq_hi.trans_le (min_le_left (s₀ + ε) 1)])
  rw [hVeq] at hq_irrat
  exact hq_irrat ⟨q, rfl⟩

/-- `ratIrratCocone` exhibits the two-point indiscrete space `IndiscreteTwoPt` as the colimit in
`TopCat.{u}` of the directed diagram `ratIrratDiagram` of compact metrizable spaces
(`arXiv:2302.00050v1`, Example 3.13). -/
noncomputable def isColimitRatIrratCocone : IsColimit ratIrratCocone.{u} := by
  classical
  refine topCatIsColimitOfFiltered ratIrratCocone.{u} ?_ ?_ ?_
  · rintro ⟨b⟩
    let i₀ : RatIrratPoset.{u} := Classical.arbitrary _
    cases b
    · refine ⟨i₀, ULift.up (Quotient.mk (ratIrratSetoid i₀) sqrtTwoSubOneIrratIcc01.1), ?_⟩
      change (⟨false⟩ : IndiscreteTwoPt.{u}) = isRatTag.{u} sqrtTwoSubOneIrratIcc01.1
      exact (ite_eq_right fun ⟨q, hq⟩ ↦ sqrtTwoSubOneIrratIcc01.2.ne_rat q hq.symm).symm
    · refine ⟨i₀, ULift.up (Quotient.mk (ratIrratSetoid i₀) zeroRatIcc01.1), ?_⟩
      change (⟨true⟩ : IndiscreteTwoPt.{u}) = isRatTag.{u} zeroRatIcc01.1
      exact (ite_eq_left zeroRatIcc01.2).symm
  · rintro i ⟨s₁⟩ ⟨s₂⟩ hs
    induction s₁ using Quotient.ind with | _ x₁ => ?_
    induction s₂ using Quotient.ind with | _ x₂ => ?_
    change isRatTag.{u} x₁ = isRatTag.{u} x₂ at hs
    by_cases hx₁ : ∃ q : ℚ, (q : ℝ) = x₁.1
    · have hx₂ : ∃ q : ℚ, (q : ℝ) = x₂.1 := by
        by_contra hx₂; rw [isRatTag, ite_eq_left hx₁, isRatTag, ite_eq_right hx₂] at hs; nomatch hs
      let j : RatIrratPoset.{u} := ⟨i.rats ∪ {⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩}, i.irrats,
        i.rats_nonempty.mono Finset.subset_union_left, i.irrats_nonempty, PUnit.unit⟩
      refine ⟨j, homOfLE ⟨Finset.subset_union_left, Finset.Subset.refl _⟩,
        congrArg ULift.up (@Quotient.sound _ (ratIrratSetoid j) _ _ (Or.inr (Or.inl ?_)))⟩
      exact ⟨⟨⟨x₁, hx₁⟩, by simp [j], rfl⟩, ⟨⟨x₂, hx₂⟩, by simp [j], rfl⟩⟩
    · have hx₂ : ¬ ∃ q : ℚ, (q : ℝ) = x₂.1 := fun hx₂ ↦ by
        rw [isRatTag, ite_eq_right hx₁, isRatTag, ite_eq_left hx₂] at hs; nomatch hs
      let s₁' : IrratIcc01 := ⟨x₁, fun ⟨q, hq⟩ ↦ hx₁ ⟨q, hq⟩⟩
      let s₂' : IrratIcc01 := ⟨x₂, fun ⟨q, hq⟩ ↦ hx₂ ⟨q, hq⟩⟩
      let j : RatIrratPoset.{u} := ⟨i.rats, i.irrats ∪ {s₁', s₂'},
        i.rats_nonempty, i.irrats_nonempty.mono Finset.subset_union_left, PUnit.unit⟩
      refine ⟨j, homOfLE ⟨Finset.Subset.refl _, Finset.subset_union_left⟩,
        congrArg ULift.up (@Quotient.sound _ (ratIrratSetoid j) _ _ (Or.inr (Or.inr ?_)))⟩
      exact ⟨⟨s₁', by simp [j], rfl⟩, ⟨s₂', by simp [j], rfl⟩⟩
  · intro U hU
    let U' : Set IndiscreteTwoPt.{u} := U
    change IsOpen U'
    rw [IndiscreteTopology.isOpen_iff U']
    let i₀ : RatIrratPoset.{u} := Classical.arbitrary _
    have hopen_pre : IsOpen ((fun x : Set.Icc (0 : ℝ) 1 ↦ isRatTag.{u} x) ⁻¹' U') :=
      (continuous_uliftUp.comp
        (@continuous_quotient_mk' _ _ (ratIrratSetoid i₀))).isOpen_preimage _ (hU i₀)
    by_cases ht : (⟨true⟩ : IndiscreteTwoPt.{u}) ∈ U'
    · by_cases hf : (⟨false⟩ : IndiscreteTwoPt.{u}) ∈ U'
      · exact Or.inr (Set.ext fun ⟨b⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by cases b; exacts [hf, ht]⟩)
      · refine (not_isOpen_ratIcc01 (isOpen_of_eq hopen_pre (Set.ext fun x ↦ ?_))).elim
        change (∃ q : ℚ, (q : ℝ) = x.1) ↔ isRatTag.{u} x ∈ U'
        by_cases hx : ∃ q : ℚ, (q : ℝ) = x.1
        · rw [isRatTag, ite_eq_left hx]; exact ⟨fun _ ↦ ht, fun _ ↦ hx⟩
        · rw [isRatTag, ite_eq_right hx]; exact ⟨fun h ↦ (hx h).elim, fun h ↦ (hf h).elim⟩
    · by_cases hf : (⟨false⟩ : IndiscreteTwoPt.{u}) ∈ U'
      · refine (not_isOpen_irratIcc01 (isOpen_of_eq hopen_pre (Set.ext fun x ↦ ?_))).elim
        change (¬ ∃ q : ℚ, (q : ℝ) = x.1) ↔ isRatTag.{u} x ∈ U'
        by_cases hx : ∃ q : ℚ, (q : ℝ) = x.1
        · rw [isRatTag, ite_eq_left hx]; exact ⟨fun h ↦ (h hx).elim, fun h ↦ (ht h).elim⟩
        · rw [isRatTag, ite_eq_right hx]; exact ⟨fun _ ↦ hf, fun _ ↦ hx⟩
      · exact Or.inl (Set.ext fun ⟨b⟩ ↦ ⟨fun h ↦ by cases b; exacts [hf h, ht h], False.elim⟩)

end RatIrratQuotientDiagram

section FinitePresentabilityInTop0

/-- **Theorem 3.15** (poset-directed version): in any full reflective subcategory
`P` of `TopCat.{u}` contained in `Top₀` and containing all compact metrizable spaces, the empty
space is the lone finitely presentable object (`arXiv:2302.00050v1`, Theorem 3.15). -/
theorem isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] (hP0 : P ≤ isTop0.{u})
    (hCM : ∀ Y : TopCat.{u}, CompactSpace Y → MetrizableSpace Y → P Y)
    {X : P.FullSubcategory} :
    IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ isFinitelyPresentableObj_of_isInitial (isInitial_of_isEmpty hX)⟩
  by_contra hne
  let D : RatIrratPoset.{u} ⥤ P.FullSubcategory :=
    { obj := fun i ↦ ⟨ratIrratDiagram.{u}.obj i,
        hCM _ (compactSpace_ratIrratDiagram_obj i) (metrizableSpace_ratIrratDiagram_obj i)⟩
      map := fun u ↦ ObjectProperty.homMk (ratIrratDiagram.{u}.map u) }
  have hbij := bijective_unit_of_isFinitelyGeneratedWRT (not_isEmpty_iff.mp hne)
    (isFinitelyPresentableObj_iff_isFinitelyGeneratedWRT_top.mp hX)
    (diagramIn_top D) (c := ratIrratCocone.{u}) isColimitRatIrratCocone.{u}
  let Z : TopCat.{u} := TopCat.of IndiscreteTwoPt.{u}
  let η : Z ⟶ P.ι.obj ((reflector P.ι).obj Z) := (reflectorAdjunction P.ι).unit.app Z
  have : T0Space (P.ι.obj ((reflector P.ι).obj Z)) :=
    isTop0_iff.mp (hP0 _ ((reflector P.ι).obj Z).property)
  have hinsep : Inseparable (⟨true⟩ : IndiscreteTwoPt.{u}) ⟨false⟩ :=
    inseparable_iff_forall_isOpen.mpr fun U hU ↦ by
      rcases (IndiscreteTopology.isOpen_iff U).mp hU with rfl | rfl <;> simp
  have htf : (⟨true⟩ : IndiscreteTwoPt.{u}) = ⟨false⟩ :=
    hbij.1 (hinsep.map η.hom.continuous).eq
  exact Bool.noConfusion (congrArg IndiscreteTwoPt.isRat htf)

/-- **Theorem 3.15** (categorical filtered-colimit version): in any full
reflective subcategory `P` of `TopCat.{u}` contained in `Top₀` and containing all compact
metrizable spaces, the empty space is the lone categorically finitely presentable object. -/
theorem isFinitelyPresentable_iff_isEmpty_of_le_isTop0
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] (hP0 : P ≤ isTop0.{u})
    (hCM : ∀ Y : TopCat.{u}, CompactSpace Y → MetrizableSpace Y → P Y)
    {X : P.FullSubcategory} :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ IsEmpty X.obj :=
  ⟨fun _ ↦ (isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0 hP0 hCM).mp
      isFinitelyPresentableObj_of_isFinitelyPresentable,
    fun hX ↦ isFinitelyPresentable_of_isInitial (isInitial_of_isEmpty hX)⟩

private theorem isTych_of_compact_metrizable (Y : TopCat.{u}) (_ : CompactSpace Y)
    (_ : MetrizableSpace Y) : isTych.{u} Y :=
  isTych_iff.mpr inferInstance

/-- **Example 3.16** for `Top₀`: only the empty space is finitely presentable. -/
theorem isFinitelyPresentableObj_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0 le_rfl fun Y hC hM ↦
    isTop1_le_isTop0 _ (isHaus_le_isTop1 _
      (isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM)))

/-- Categorical finite presentability in `Top₀` holds if and only if the space is empty. -/
theorem isFinitelyPresentable_top0Cat_iff {X : Top0Cat.{u}} :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentable_iff_isEmpty_of_le_isTop0 le_rfl fun Y hC hM ↦
    isTop1_le_isTop0 _ (isHaus_le_isTop1 _
      (isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM)))

/-- **Example 3.16** for `Top₁`: only the empty space is finitely presentable. -/
theorem isFinitelyPresentableObj_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0 isTop1_le_isTop0 fun Y hC hM ↦
    isHaus_le_isTop1 _ (isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM))

/-- Categorical finite presentability in `Top₁` holds if and only if the space is empty. -/
theorem isFinitelyPresentable_top1Cat_iff {X : Top1Cat.{u}} :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentable_iff_isEmpty_of_le_isTop0 isTop1_le_isTop0 fun Y hC hM ↦
    isHaus_le_isTop1 _ (isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM))

/-- **Example 3.16** for `Haus`: only the empty space is finitely presentable. -/
theorem isFinitelyPresentableObj_hausCat_iff {X : HausCat.{u}} :
    IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0 (isHaus_le_isTop1.trans isTop1_le_isTop0)
    fun Y hC hM ↦ isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM)

/-- Categorical finite presentability in `Haus` holds if and only if the space is empty. -/
theorem isFinitelyPresentable_hausCat_iff {X : HausCat.{u}} :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentable_iff_isEmpty_of_le_isTop0 (isHaus_le_isTop1.trans isTop1_le_isTop0)
    fun Y hC hM ↦ isTych_le_isHaus _ (isTych_of_compact_metrizable Y hC hM)

/-- **Example 3.16** for `Tych`: only the empty space is finitely presentable. -/
theorem isFinitelyPresentableObj_tychCat_iff {X : TychCat.{u}} :
    IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentableObj_iff_isEmpty_of_le_isTop0
    (isTych_le_isHaus.trans (isHaus_le_isTop1.trans isTop1_le_isTop0)) isTych_of_compact_metrizable

/-- Categorical finite presentability in `Tych` holds if and only if the space is empty. -/
theorem isFinitelyPresentable_tychCat_iff {X : TychCat.{u}} :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ IsEmpty X.obj :=
  isFinitelyPresentable_iff_isEmpty_of_le_isTop0
    (isTych_le_isHaus.trans (isHaus_le_isTop1.trans isTop1_le_isTop0)) isTych_of_compact_metrizable

end FinitePresentabilityInTop0

section SorgenfreyPlaneNonNormal

/-- The Sorgenfrey plane `SorgenfreyLine × SorgenfreyLine`. -/
abbrev SorgenfreyPlane : Type := SorgenfreyLine × SorgenfreyLine

/-- The Sorgenfrey plane is a Tychonoff (`T₃.₅`) space. -/
theorem t35Space_sorgenfreyPlane : T35Space SorgenfreyPlane := inferInstance

private def sorgenfreyAntiDiag : Set SorgenfreyPlane := {p | p.2 = -p.1}

private theorem isClosed_sorgenfreyAntiDiag : IsClosed sorgenfreyAntiDiag := by
  have hcont : Continuous (fun p : SorgenfreyPlane ↦ p.1.toReal + p.2.toReal) :=
    (SorgenfreyLine.continuous_toReal.comp continuous_fst).add
      (SorgenfreyLine.continuous_toReal.comp continuous_snd)
  refine isClosed_of_eq ((isClosed_singleton : IsClosed ({0} : Set ℝ)).preimage hcont)
    (Set.ext fun ⟨x, y⟩ ↦ ?_)
  simp only [sorgenfreyAntiDiag, Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff,
    ← SorgenfreyLine.toReal_injective.eq_iff, SorgenfreyLine.toReal_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem discreteTopology_sorgenfreyAntiDiag : DiscreteTopology sorgenfreyAntiDiag := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨⟨x, y⟩, hxy⟩
  dsimp [sorgenfreyAntiDiag] at hxy
  subst hxy
  let R : Set SorgenfreyPlane :=
    Set.Ico x (x + SorgenfreyLine.ofReal 1) ×ˢ Set.Ico (-x) (-x + SorgenfreyLine.ofReal 1)
  have hR_open : IsOpen R :=
    (SorgenfreyLine.isOpen_Ico _ _).prod (SorgenfreyLine.isOpen_Ico _ _)
  refine isOpen_of_eq (hR_open.preimage continuous_subtype_val) ?_
  ext ⟨⟨u, v⟩, huv⟩
  dsimp [sorgenfreyAntiDiag] at huv
  subst huv
  simp only [R, Set.mem_preimage, Set.mem_prod, Set.mem_Ico, Set.mem_singleton_iff]
  constructor
  · intro heq
    have hu : u = x := congrArg (fun p : sorgenfreyAntiDiag ↦ p.1.1) heq
    subst hu
    have hlt1 : ∀ z : SorgenfreyLine, z < z + SorgenfreyLine.ofReal 1 := fun z ↦ by
      rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add,
        SorgenfreyLine.toReal_ofReal]
      linarith
    exact ⟨⟨le_rfl, hlt1 u⟩, ⟨le_rfl, hlt1 (-u)⟩⟩
  · rintro ⟨⟨hxu, _⟩, ⟨hvx, _⟩⟩
    have h1 : x.toReal ≤ u.toReal := SorgenfreyLine.toReal_le_toReal.mpr hxu
    have h2 : -x.toReal ≤ -u.toReal := by
      simpa [SorgenfreyLine.toReal_neg] using SorgenfreyLine.toReal_le_toReal.mpr hvx
    have hu : u = x := SorgenfreyLine.toReal_injective (by linarith)
    exact Subtype.ext (Prod.ext hu (by rw [hu]))

private def equivRealSorgenfreyAntiDiag : ℝ ≃ sorgenfreyAntiDiag where
  toFun r := ⟨(SorgenfreyLine.ofReal r, -SorgenfreyLine.ofReal r), rfl⟩
  invFun p := p.1.1.toReal
  left_inv := SorgenfreyLine.toReal_ofReal
  right_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    dsimp [sorgenfreyAntiDiag] at hxy
    subst hxy
    refine Subtype.ext (Prod.ext (SorgenfreyLine.ofReal_toReal x) ?_)
    change -SorgenfreyLine.ofReal x.toReal = -x
    rw [SorgenfreyLine.ofReal_toReal]

/-- The Sorgenfrey plane is not normal (`¬ NormalSpace SorgenfreyPlane`), proved via Jones's Lemma
comparing subsets of the continuum-sized closed discrete anti-diagonal against traces on a
countable dense subset. -/
theorem not_normalSpace_sorgenfreyPlane : ¬ NormalSpace SorgenfreyPlane := by
  intro _
  have : DiscreteTopology sorgenfreyAntiDiag := discreteTopology_sorgenfreyAntiDiag
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense SorgenfreyPlane
  have hclosed_img : ∀ S : Set sorgenfreyAntiDiag, IsClosed (Subtype.val '' S) := fun S ↦
    isClosed_sorgenfreyAntiDiag.isClosedEmbedding_subtypeVal.isClosedMap S (isClosed_discrete S)
  choose U V hU hV hSU hSV hUV using fun S : Set sorgenfreyAntiDiag ↦
    normal_separation (hclosed_img S) (hclosed_img Sᶜ)
      (Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  let φ : Set sorgenfreyAntiDiag → Set Q := fun S ↦ Subtype.val ⁻¹' U S
  have hstep : ∀ {S₁ S₂ : Set sorgenfreyAntiDiag}, φ S₁ = φ S₂ → S₁ ⊆ S₂ := by
    intro S₁ S₂ hφ p hp₁
    by_contra hp₂
    obtain ⟨q, ⟨hqU₁, hqV₂⟩, hqQ⟩ := hQ_dense.inter_open_nonempty (U S₁ ∩ V S₂)
      ((hU S₁).inter (hV S₂)) ⟨p.1, hSU S₁ ⟨p, hp₁, rfl⟩, hSV S₂ ⟨p, hp₂, rfl⟩⟩
    have hqφ : (⟨q, hqQ⟩ : Q) ∈ φ S₁ := hqU₁
    rw [hφ] at hqφ
    exact Set.disjoint_left.mp (hUV S₂) hqφ hqV₂
  have hφ_inj : Function.Injective φ := fun _ _ hφ ↦ Set.Subset.antisymm (hstep hφ) (hstep hφ.symm)
  have hcard_D : #sorgenfreyAntiDiag = 𝔠 :=
    (Cardinal.mk_congr equivRealSorgenfreyAntiDiag).symm.trans Cardinal.mk_real
  have hle₁ : (2 : Cardinal.{0}) ^ 𝔠 ≤ #(Set Q) := by
    rw [← hcard_D, ← Cardinal.mk_set]; exact Cardinal.mk_le_of_injective hφ_inj
  have hle₂ : #(Set Q) ≤ 𝔠 := by
    rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left (by norm_num) hQ_count.le_aleph0
  exact not_lt_of_ge (hle₁.trans hle₂) (Cardinal.cantor 𝔠)

private theorem exists_unseparated_closed_uliftSorgenfreyPlane :
    ∃ A B : Set (ULift.{u} SorgenfreyPlane),
      IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ ¬ SeparatedNhds A B := by
  have hnot_norm : ¬ NormalSpace (ULift.{u} SorgenfreyPlane) := fun h ↦ by
    have : NormalSpace (ULift.{u} SorgenfreyPlane) := h
    exact not_normalSpace_sorgenfreyPlane (Homeomorph.ulift (X := SorgenfreyPlane)).normalSpace
  by_contra! hall
  refine hnot_norm ⟨fun A B hA hB hAB ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.Subset.refl _, Set.subset_univ _,
      Set.empty_disjoint _⟩
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.subset_univ _, Set.Subset.refl _,
        Set.disjoint_empty _⟩
    · exact hall A B hA hB hAB hAne hBne

end SorgenfreyPlaneNonNormal

section HerrlichChain

/-- Underlying carrier of Herrlich's space `X = {a, b} ∪ ⋃_{n ∈ ℕ} C_n` associated to a space `C`
and subsets `A, B ⊆ C` (`arXiv:2302.00050v1`, Example 4.1). -/
inductive HerrlichSpace (C : Type u) [TopologicalSpace C] (A B : Set C) : Type u
  /-- Ideal limit point `a` attached to the sequence `(A_n)_{n ∈ ℕ}`. -/
  | ptA : HerrlichSpace C A B
  /-- Ideal limit point `b` attached to the sequence `(B_n)_{n ∈ ℕ}`. -/
  | ptB : HerrlichSpace C A B
  /-- Point `(n, c)` in the `n`-th copy `C_n` of `C`. -/
  | copy (n : ℕ) (c : C) : HerrlichSpace C A B

/-- Open-set predicate for Herrlich's topology on `HerrlichSpace C A B`
(`arXiv:2302.00050v1`, Example 4.1, conditions 1–3). -/
def IsHerrlichOpen {C : Type u} [TopologicalSpace C] (A B : Set C)
    (U : Set (HerrlichSpace C A B)) : Prop :=
  (∀ n : ℕ, IsOpen {c : C | .copy n c ∈ U}) ∧
    (.ptA ∈ U → ∃ m : ℕ, ∀ n ≥ m, A ⊆ {c : C | .copy n c ∈ U}) ∧
    (.ptB ∈ U → ∃ m : ℕ, ∀ n ≥ m, B ⊆ {c : C | .copy n c ∈ U})

theorem isHerrlichOpen_def {C : Type u} [TopologicalSpace C] (A B : Set C)
    (U : Set (HerrlichSpace C A B)) :
    IsHerrlichOpen A B U =
      ((∀ n : ℕ, IsOpen {c : C | .copy n c ∈ U}) ∧
        (.ptA ∈ U → ∃ m : ℕ, ∀ n ≥ m, A ⊆ {c : C | .copy n c ∈ U}) ∧
        (.ptB ∈ U → ∃ m : ℕ, ∀ n ≥ m, B ⊆ {c : C | .copy n c ∈ U})) := by rfl

@[simp, grind =]
theorem isHerrlichOpen_iff {C : Type u} [TopologicalSpace C] {A B : Set C}
    {U : Set (HerrlichSpace C A B)} :
    IsHerrlichOpen A B U ↔
      (∀ n : ℕ, IsOpen {c : C | .copy n c ∈ U}) ∧
        (.ptA ∈ U → ∃ m : ℕ, ∀ n ≥ m, A ⊆ {c : C | .copy n c ∈ U}) ∧
        (.ptB ∈ U → ∃ m : ℕ, ∀ n ≥ m, B ⊆ {c : C | .copy n c ∈ U}) := Iff.rfl

/-- Herrlich's topology on `HerrlichSpace C A B` (`arXiv:2302.00050v1`, Example 4.1). -/
instance instTopologicalSpaceHerrlichSpace (C : Type u) [TopologicalSpace C] (A B : Set C) :
    TopologicalSpace (HerrlichSpace C A B) where
  IsOpen := IsHerrlichOpen A B
  isOpen_univ := isHerrlichOpen_iff.mpr
    ⟨fun _ ↦ isOpen_univ, fun _ ↦ ⟨0, fun _ _ _ _ ↦ trivial⟩, fun _ ↦ ⟨0, fun _ _ _ _ ↦ trivial⟩⟩
  isOpen_inter _ _ hU hV := by
    obtain ⟨hU₁, hUa, hUb⟩ := isHerrlichOpen_iff.mp hU
    obtain ⟨hV₁, hVa, hVb⟩ := isHerrlichOpen_iff.mp hV
    refine isHerrlichOpen_iff.mpr ⟨fun n ↦ (hU₁ n).inter (hV₁ n), fun ⟨haU, haV⟩ ↦ ?_,
      fun ⟨hbU, hbV⟩ ↦ ?_⟩
    · obtain ⟨m₁, hm₁⟩ := hUa haU; obtain ⟨m₂, hm₂⟩ := hVa haV
      exact ⟨max m₁ m₂, fun n hn c hc ↦
        ⟨hm₁ n (le_of_max_le_left hn) hc, hm₂ n (le_of_max_le_right hn) hc⟩⟩
    · obtain ⟨m₁, hm₁⟩ := hUb hbU; obtain ⟨m₂, hm₂⟩ := hVb hbV
      exact ⟨max m₁ m₂, fun n hn c hc ↦
        ⟨hm₁ n (le_of_max_le_left hn) hc, hm₂ n (le_of_max_le_right hn) hc⟩⟩
  isOpen_sUnion S hS := by
    refine isHerrlichOpen_iff.mpr ⟨fun n ↦ ?_,
      fun ⟨U, hUS, haU⟩ ↦ let ⟨m, hm⟩ := (isHerrlichOpen_iff.mp (hS U hUS)).2.1 haU
        ⟨m, fun n hn c hc ↦ Set.mem_sUnion_of_mem (hm n hn hc) hUS⟩,
      fun ⟨U, hUS, hbU⟩ ↦ let ⟨m, hm⟩ := (isHerrlichOpen_iff.mp (hS U hUS)).2.2 hbU
        ⟨m, fun n hn c hc ↦ Set.mem_sUnion_of_mem (hm n hn hc) hUS⟩⟩
    have heq : {c : C | .copy n c ∈ ⋃₀ S} = ⋃ U ∈ S, {c : C | .copy n c ∈ U} := by ext; simp
    rw [heq]; exact isOpen_biUnion fun U hUS ↦ (isHerrlichOpen_iff.mp (hS U hUS)).1 n

/-- Open sets in `HerrlichSpace C A B` are characterized by `IsHerrlichOpen`. -/
theorem isOpen_herrlichSpace_iff {C : Type u} [TopologicalSpace C] {A B : Set C}
    {U : Set (HerrlichSpace C A B)} : IsOpen U ↔ IsHerrlichOpen A B U := Iff.rfl

/-- Whenever `C` is `T₁`, Herrlich's space `HerrlichSpace C A B` is `T₁`
(`arXiv:2302.00050v1`, Lemma 4.2). -/
instance instT1SpaceHerrlichSpace {C : Type u} [TopologicalSpace C] [T1Space C] (A B : Set C) :
    T1Space (HerrlichSpace C A B) := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  rw [isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
  cases x with
  | ptA =>
      exact ⟨fun _ ↦ isOpen_of_eq isOpen_univ (Set.ext fun _ ↦ by simp),
        fun h ↦ (h rfl).elim, fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩⟩
  | ptB =>
      exact ⟨fun _ ↦ isOpen_of_eq isOpen_univ (Set.ext fun _ ↦ by simp),
        fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩, fun h ↦ (h rfl).elim⟩
  | copy k c₀ =>
      refine ⟨fun n ↦ ?_, fun _ ↦ ⟨k + 1, fun n hn _ _ ↦ ?_⟩, fun _ ↦ ⟨k + 1, fun n hn _ _ ↦ ?_⟩⟩
      · by_cases hnk : n = k
        · subst hnk; exact isOpen_of_eq (isOpen_compl_singleton (x := c₀)) (Set.ext fun _ ↦ by simp)
        · exact isOpen_of_eq isOpen_univ (Set.ext fun _ ↦ by simp [hnk])
      · simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_singleton_iff,
          HerrlichSpace.copy.injEq]; omega
      · simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_singleton_iff,
          HerrlichSpace.copy.injEq]; omega

/-- Every continuous map from `HerrlichSpace C A B` into a Hausdorff space merges `ptA` and `ptB`
whenever `A` and `B` cannot be separated by disjoint open sets (`arXiv:2302.00050v1`,
Corollary 4.3). -/
theorem eq_ptA_ptB_of_continuous_t2 {C : Type u} [TopologicalSpace C] {A B : Set C}
    (hsep : ¬ SeparatedNhds A B) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : HerrlichSpace C A B → Y} (hf : Continuous f) : f .ptA = f .ptB := by
  by_contra hne
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne
  obtain ⟨hUo₁, hUoa, _⟩ :=
    isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp (hf.isOpen_preimage U hU))
  obtain ⟨hVo₁, _, hVob⟩ :=
    isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp (hf.isOpen_preimage V hV))
  obtain ⟨m₁, hm₁⟩ := hUoa haU; obtain ⟨m₂, hm₂⟩ := hVob hbV
  let n := max m₁ m₂
  exact hsep ⟨{c | .copy n c ∈ f ⁻¹' U}, {c | .copy n c ∈ f ⁻¹' V}, hUo₁ n, hVo₁ n,
    hm₁ n (le_max_left _ _), hm₂ n (le_max_right _ _),
    Set.disjoint_left.mpr fun _ hcU hcV ↦ Set.disjoint_left.mp hUV hcU hcV⟩

/-- Whenever `¬ SeparatedNhds A B`, Herrlich's space `HerrlichSpace C A B` is not Hausdorff
(`arXiv:2302.00050v1`, Lemma 4.2). -/
theorem not_t2Space_herrlichSpace {C : Type u} [TopologicalSpace C] {A B : Set C}
    (hsep : ¬ SeparatedNhds A B) : ¬ T2Space (HerrlichSpace C A B) := fun hT2 ↦ by
  have : T2Space (HerrlichSpace C A B) := hT2
  exact nomatch eq_ptA_ptB_of_continuous_t2 hsep continuous_id

/-- Underlying subset `X_m = {a, b} ∪ A* ∪ B* ∪ ⋃_{n ≤ m} C_n` of `HerrlichSpace C A B` at stage
`m : ℕ` (`arXiv:2302.00050v1`, Lemma 4.2). -/
def HerrlichStageSet {C : Type u} [TopologicalSpace C] (A B : Set C) (m : ℕ) :
    Set (HerrlichSpace C A B) :=
  {x | match x with | .ptA | .ptB => True | .copy n c => n ≤ m ∨ c ∈ A ∨ c ∈ B}

/-- The subspace `X_m` of `HerrlichSpace C A B` at stage `m : ℕ` (`arXiv:2302.00050v1`,
Lemma 4.2). -/
abbrev HerrlichStage (C : Type u) [TopologicalSpace C] (A B : Set C) (m : ℕ) : Type u :=
  HerrlichStageSet A B m

/-- Each `HerrlichStageSet A B m` is closed in `HerrlichSpace C A B` when `A` and `B` are closed
(`arXiv:2302.00050v1`, Lemma 4.2). -/
theorem isClosed_herrlichStageSet {C : Type u} [TopologicalSpace C] {A B : Set C}
    (hA : IsClosed A) (hB : IsClosed B) (m : ℕ) : IsClosed (HerrlichStageSet A B m) := by
  rw [← isOpen_compl_iff, isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
  refine ⟨fun n ↦ ?_, fun ha ↦ (ha trivial).elim, fun hb ↦ (hb trivial).elim⟩
  by_cases hnm : n ≤ m
  · exact isOpen_of_eq isOpen_empty (Set.ext fun _ ↦ by simp [HerrlichStageSet, hnm])
  · exact isOpen_of_eq (hA.union hB).isOpen_compl
      (Set.ext fun _ ↦ by simp [HerrlichStageSet, hnm, not_or])

private theorem herrlichStageSet_mono {C : Type u} [TopologicalSpace C] (A B : Set C)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : HerrlichStageSet A B m₁ ⊆ HerrlichStageSet A B m₂
  | .ptA, _ | .ptB, _ => trivial
  | .copy _ _, hx => hx.imp_left fun h ↦ h.trans hm

private theorem isOpen_image_copy {C : Type u} [TopologicalSpace C] (A B : Set C) (n : ℕ)
    {V : Set C} (hV : IsOpen V) :
    IsOpen (HerrlichSpace.copy n '' V : Set (HerrlichSpace C A B)) := by
  rw [isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
  refine ⟨fun k ↦ ?_, by rintro ⟨_, _, ⟨⟩⟩, by rintro ⟨_, _, ⟨⟩⟩⟩
  by_cases hkn : k = n
  · subst hkn; exact isOpen_of_eq hV (Set.ext fun _ ↦ by simp)
  · exact isOpen_of_eq isOpen_empty (Set.ext fun _ ↦ by simp [Ne.symm hkn])

private theorem isClopen_range_copy {C : Type u} [TopologicalSpace C] (A B : Set C) (n : ℕ) :
    IsClopen (Set.range (HerrlichSpace.copy n : C → HerrlichSpace C A B)) := by
  refine ⟨?_, by simpa only [Set.image_univ] using isOpen_image_copy A B n isOpen_univ⟩
  rw [← isOpen_compl_iff, isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
  refine ⟨fun k ↦ ?_, fun _ ↦ ⟨n + 1, fun k hk _ _ ↦ ?_⟩, fun _ ↦ ⟨n + 1, fun k hk _ _ ↦ ?_⟩⟩
  · by_cases hkn : k = n
    · subst hkn; exact isOpen_of_eq isOpen_empty (Set.ext fun _ ↦ by simp)
    · exact isOpen_of_eq isOpen_univ (Set.ext fun _ ↦ by simp [Ne.symm hkn])
  · simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_range, HerrlichSpace.copy.injEq,
      not_exists, not_and]; omega
  · simp only [Set.mem_ofPred, Set.mem_compl_iff, Set.mem_range, HerrlichSpace.copy.injEq,
      not_exists, not_and]; omega

private theorem continuous_indicator_clopen {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsClopen D) [DecidablePred (· ∈ D)] :
    Continuous (fun y : X ↦ (if y ∈ D then 0 else 1 : unitInterval)) := by
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y ∈ D
  · exact (continuousAt_const (y := (0 : unitInterval))).congr
      (Filter.eventuallyEq_of_mem (hD.isOpen.mem_nhds hy) fun _ hz ↦ by simp [hz])
  · exact (continuousAt_const (y := (1 : unitInterval))).congr
      (Filter.eventuallyEq_of_mem (hD.isClosed.isOpen_compl.mem_nhds hy)
        fun _ (hz : _ ∉ D) ↦ by simp [hz])

private def herrlichSwapFun {C : Type u} [TopologicalSpace C] (A B : Set C) :
    HerrlichSpace C A B → HerrlichSpace C B A
  | .ptA => .ptB
  | .ptB => .ptA
  | .copy n c => .copy n c

private theorem continuous_herrlichSwapFun {C : Type u} [TopologicalSpace C] (A B : Set C) :
    Continuous (herrlichSwapFun A B) := by
  rw [continuous_def]; intro U hU
  obtain ⟨hU₁, hUa, hUb⟩ := isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hU)
  exact isOpen_herrlichSpace_iff.mpr (isHerrlichOpen_iff.mpr ⟨hU₁, hUb, hUa⟩)

private def herrlichStageSwap {C : Type u} [TopologicalSpace C] (A B : Set C) (m : ℕ) :
    HerrlichStage C A B m → HerrlichStage C B A m := fun ⟨x, hx⟩ ↦
  ⟨herrlichSwapFun A B x, by
    cases x with
    | ptA | ptB => trivial
    | copy _ _ => rcases hx with h | h | h; exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩

private theorem continuous_herrlichStageSwap {C : Type u} [TopologicalSpace C] (A B : Set C)
    (m : ℕ) : Continuous (herrlichStageSwap A B m) :=
  Continuous.subtype_mk ((continuous_herrlichSwapFun A B).comp continuous_subtype_val) _

private theorem exists_clopen_ptA_sep {C : Type u} [TopologicalSpace C] {A B : Set C}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (m : ℕ)
    {W : Set (HerrlichSpace C A B)} (hW : IsOpen W) (haW : .ptA ∈ W) :
    ∃ f : HerrlichStage C A B m → unitInterval, Continuous f ∧
      f ⟨.ptA, trivial⟩ = 0 ∧ Set.EqOn f 1 (Subtype.val ⁻¹' W)ᶜ := by
  classical
  obtain ⟨_, hWa, _⟩ := isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hW)
  obtain ⟨m₀, hm₀⟩ := hWa haW
  let N : ℕ := max (m + 1) m₀
  let E : Set (HerrlichSpace C A B) := {w | w = .ptA ∨ ∃ k ≥ N, ∃ c ∈ A, w = .copy k c}
  let U_A : Set (HerrlichSpace C A B) := {w | w = .ptA ∨ ∃ k ≥ N, ∃ c ∉ B, w = .copy k c}
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
    refine ⟨fun k ↦ ?_, fun ha ↦ (ha (Or.inl rfl)).elim, fun _ ↦ ⟨0, fun k _ c hcB ↦ ?_⟩⟩
    · by_cases hk : N ≤ k
      · exact isOpen_of_eq hA.isOpen_compl (Set.ext fun _ ↦ by simp [E, hk])
      · exact isOpen_of_eq isOpen_univ (Set.ext fun _ ↦ by simp [E, hk])
    · rintro (h | ⟨_, _, _, hdA, hcd⟩); · nomatch h
      cases hcd; exact Set.disjoint_left.mp hAB hdA hcB
  have hUA_open : IsOpen U_A := by
    rw [isOpen_herrlichSpace_iff, isHerrlichOpen_iff]
    refine ⟨fun k ↦ ?_, fun _ ↦ ⟨N, fun k hk c hcA ↦ Or.inr
        ⟨k, hk, c, Set.disjoint_left.mp hAB hcA, rfl⟩⟩, ?_⟩
    · by_cases hk : N ≤ k
      · exact isOpen_of_eq hB.isOpen_compl (Set.ext fun _ ↦ by simp [U_A, hk])
      · exact isOpen_of_eq isOpen_empty (Set.ext fun _ ↦ by simp [U_A, hk])
    · rintro (h | ⟨_, _, _, _, h⟩) <;> nomatch h
  have hpre_eq : (Subtype.val ⁻¹' E : Set (HerrlichStage C A B m)) = Subtype.val ⁻¹' U_A := by
    ext ⟨w, hw⟩
    cases w with
    | ptA | ptB => simp [E, U_A]
    | copy k c =>
        by_cases hk : N ≤ k
        · have hkm : ¬ k ≤ m := by have : m + 1 ≤ N := le_max_left _ _; omega
          have hmemAB : c ∈ A ∨ c ∈ B := by simpa [HerrlichStageSet, hkm] using hw
          have hiff : c ∈ A ↔ c ∉ B :=
            ⟨fun hcA ↦ Set.disjoint_left.mp hAB hcA, fun hncB ↦ hmemAB.resolve_right hncB⟩
          simp [E, U_A, hk, hiff]
        · simp [E, U_A, hk]
  let D : Set (HerrlichStage C A B m) := Subtype.val ⁻¹' E
  have hD_clopen : IsClopen D :=
    ⟨hE_closed.preimage continuous_subtype_val,
      isOpen_of_eq (hUA_open.preimage continuous_subtype_val) hpre_eq⟩
  have hD_sub : D ⊆ Subtype.val ⁻¹' W := by
    rintro ⟨_, _⟩ (rfl | ⟨k, hk, c, hcA, rfl⟩)
    exacts [haW, hm₀ k ((le_max_right _ _).trans hk) hcA]
  refine ⟨fun y ↦ if y ∈ D then 0 else 1, continuous_indicator_clopen hD_clopen, ?_, ?_⟩
  · have hxD : (⟨.ptA, trivial⟩ : HerrlichStage C A B m) ∈ D := Or.inl rfl; simp [hxD]
  · intro y hy; have hyD : y ∉ D := fun h ↦ hy (hD_sub h); simp [hyD]

/-- Every stage `HerrlichStage C A B m` is a Tychonoff (`T₃.₅`) space when `C` is Tychonoff and
`A, B` are disjoint closed subsets of `C` (`arXiv:2302.00050v1`, Lemma 4.2, Cases 1–3). -/
theorem t35Space_herrlichStage {C : Type u} [TopologicalSpace C] [T35Space C] {A B : Set C}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (m : ℕ) :
    T35Space (HerrlichStage C A B m) := by
  have hCR : CompletelyRegularSpace (HerrlichStage C A B m) := by
    rw [completelyRegularSpace_iff_isOpen]; intro ⟨z, hz⟩ K hK hxK
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hK
    cases z with
    | copy n c₀ =>
        obtain ⟨f, hf_cont, hf₀, hf₁⟩ := CompletelyRegularSpace.completely_regular_isOpen c₀
          {c : C | .copy n c ∈ W} ((isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hW)).1 n) hxK
        let R : Set (HerrlichStage C A B m) :=
          Subtype.val ⁻¹' Set.range (HerrlichSpace.copy n : C → HerrlichSpace C A B)
        have hR : IsClopen R := (isClopen_range_copy A B n).preimage continuous_subtype_val
        let g : HerrlichStage C A B m → unitInterval := fun y ↦
          match y.1 with | .copy k c => if k = n then f c else 1 | _ => 1
        refine ⟨g, ?_, by simp [g, hf₀], ?_⟩
        · rw [continuous_iff_continuousAt]; intro y
          by_cases hyR : y ∈ R
          · obtain ⟨c₁, hc₁⟩ := hyR
            let coord : HerrlichStage C A B m → C := fun w ↦
              match w.1 with | .copy _ c => c | _ => c₀
            have hcoord : ContinuousAt coord y := by
              rw [continuousAt_def]; intro V hV
              obtain ⟨V₀, hV₀_sub, hV₀_open, hc₁V₀⟩ :=
                mem_nhds_iff.mp (by simpa [coord, ← hc₁] using hV : V ∈ 𝓝 c₁)
              have hU₀ : IsOpen (Subtype.val ⁻¹' (HerrlichSpace.copy n '' V₀) :
                  Set (HerrlichStage C A B m)) :=
                (isOpen_image_copy A B n hV₀_open).preimage continuous_subtype_val
              refine Filter.mem_of_superset (hU₀.mem_nhds ⟨c₁, hc₁V₀, hc₁⟩) ?_
              rintro w ⟨c₂, hc₂V₀, hwc₂⟩
              have hcw : coord w = c₂ := by simp [coord, ← hwc₂]
              exact hV₀_sub (hcw ▸ hc₂V₀)
            refine (hf_cont.continuousAt.comp hcoord).congr
              (Filter.eventuallyEq_of_mem (hR.isOpen.mem_nhds ⟨c₁, hc₁⟩) ?_)
            rintro w ⟨c₂, hwc₂⟩; change f (coord w) = g w; simp [coord, g, ← hwc₂]
          · refine (continuousAt_const (y := (1 : unitInterval))).congr
              (Filter.eventuallyEq_of_mem (hR.isClosed.isOpen_compl.mem_nhds hyR) ?_)
            rintro ⟨_ | _ | ⟨k, c⟩, _⟩ hw
            · rfl
            · rfl
            · by_cases hkn : k = n
              · subst hkn; exact (hw ⟨c, rfl⟩).elim
              · simp [g, hkn]
        · rintro ⟨_ | _ | ⟨k, c⟩, _⟩ hy
          · rfl
          · rfl
          · by_cases hkn : k = n
            · subst hkn; simpa [g] using hf₁ hy
            · simp [g, hkn]
    | ptA => exact exists_clopen_ptA_sep hA hB hAB m hW hxK
    | ptB =>
        have hW' : IsOpen (herrlichSwapFun B A ⁻¹' W) :=
          (continuous_herrlichSwapFun B A).isOpen_preimage W hW
        obtain ⟨f, hf_cont, hf₀, hf₁⟩ := exists_clopen_ptA_sep hB hA hAB.symm m hW' hxK
        refine ⟨f ∘ herrlichStageSwap A B m, hf_cont.comp (continuous_herrlichStageSwap A B m),
          hf₀, fun ⟨w, _⟩ hy ↦ hf₁ fun hmem ↦ hy ?_⟩
        change herrlichSwapFun B A (herrlichSwapFun A B w) ∈ W at hmem
        cases w <;> exact hmem
  exact @T35Space.mk _ _ inferInstance hCR

/-- The `ω`-chain `(HerrlichStage C A B m.down)_{m : ULift.{u} ℕ}` in `TopCat.{u}`
(`arXiv:2302.00050v1`, Lemma 4.2). -/
def herrlichTopChain (C : Type u) [TopologicalSpace C] (A B : Set C) :
    ULift.{u} ℕ ⥤ TopCat.{u} where
  obj m := TopCat.of (HerrlichStage C A B m.down)
  map {m₁ m₂} hm := TopCat.ofHom
    ⟨Set.inclusion (herrlichStageSet_mono A B (ULift.down_le.mpr (leOfHom hm))),
      continuous_inclusion (herrlichStageSet_mono A B (ULift.down_le.mpr (leOfHom hm)))⟩

/-- Every transition map in `herrlichTopChain C A B` is a closed embedding when `A` and `B` are
closed (`arXiv:2302.00050v1`, Lemma 4.2). -/
theorem isClosedEmbedding_herrlichTopChain_map {C : Type u} [TopologicalSpace C] {A B : Set C}
    (hA : IsClosed A) (hB : IsClosed B) {m₁ m₂ : ULift.{u} ℕ} (hm : m₁ ⟶ m₂) :
    Topology.IsClosedEmbedding ((herrlichTopChain C A B).map hm) := by
  have hle : m₁.down ≤ m₂.down := ULift.down_le.mpr (leOfHom hm)
  have hrange : Set.range (Set.inclusion (herrlichStageSet_mono A B hle)) =
      Subtype.val ⁻¹' HerrlichStageSet A B m₁.down := by
    ext ⟨x, _⟩
    refine ⟨?_, fun hx₁ ↦ ⟨⟨x, hx₁⟩, rfl⟩⟩
    rintro ⟨⟨y, hx₁⟩, hinc⟩
    have hyx : y = x := congrArg Subtype.val hinc
    exact hyx ▸ hx₁
  exact ⟨Topology.IsEmbedding.inclusion (herrlichStageSet_mono A B hle),
    isClosed_of_eq ((isClosed_herrlichStageSet hA hB m₁.down).preimage continuous_subtype_val)
      hrange⟩

/-- Canonical cocone on `herrlichTopChain C A B` with vertex `HerrlichSpace C A B`
(`arXiv:2302.00050v1`, Lemma 4.2). -/
def herrlichTopCocone (C : Type u) [TopologicalSpace C] (A B : Set C) :
    Cocone (herrlichTopChain C A B) where
  pt := TopCat.of (HerrlichSpace C A B)
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun _ _ _ ↦ by ext; rfl }

/-- **Lemma 4.2** (colimit part): `HerrlichSpace C A B` is the colimit in
`TopCat.{u}` of the `ω`-chain `herrlichTopChain C A B` of its subspaces `HerrlichStage C A B m`
(`arXiv:2302.00050v1`, Lemma 4.2). -/
noncomputable def isColimitHerrlichTopCocone (C : Type u) [TopologicalSpace C] (A B : Set C) :
    IsColimit (herrlichTopCocone C A B) := by
  refine topCatIsColimitOfFiltered (herrlichTopCocone C A B) ?_
    (fun m _ _ hxy ↦ ⟨m, 𝟙 m, Subtype.ext hxy⟩) ?_
  · rintro (_ | _ | ⟨n, c⟩)
    · exact ⟨⟨0⟩, ⟨.ptA, trivial⟩, rfl⟩
    · exact ⟨⟨0⟩, ⟨.ptB, trivial⟩, rfl⟩
    · exact ⟨⟨n⟩, ⟨.copy n c, Or.inl le_rfl⟩, rfl⟩
  · intro U hU
    let U' : Set (HerrlichSpace C A B) := U
    change IsHerrlichOpen A B U'
    rw [isHerrlichOpen_iff]
    refine ⟨fun n ↦ ?_, fun haU ↦ ?_, fun hbU ↦ ?_⟩
    · obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp (hU ⟨n⟩)
      exact isOpen_of_eq ((isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hW)).1 n)
        (Set.ext fun c ↦ (Set.ext_iff.mp hWeq ⟨.copy n c, Or.inl le_rfl⟩).symm)
    · obtain ⟨W₀, hW₀, hW₀eq⟩ := isOpen_induced_iff.mp (hU ⟨0⟩)
      obtain ⟨m₀, hm₀⟩ := (isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hW₀)).2.1
        ((Set.ext_iff.mp hW₀eq ⟨.ptA, trivial⟩).mpr haU)
      exact ⟨m₀, fun k hk c hcA ↦
        (Set.ext_iff.mp hW₀eq ⟨.copy k c, Or.inr (Or.inl hcA)⟩).mp (hm₀ k hk hcA)⟩
    · obtain ⟨W₀, hW₀, hW₀eq⟩ := isOpen_induced_iff.mp (hU ⟨0⟩)
      obtain ⟨m₀, hm₀⟩ := (isHerrlichOpen_iff.mp (isOpen_herrlichSpace_iff.mp hW₀)).2.2
        ((Set.ext_iff.mp hW₀eq ⟨.ptB, trivial⟩).mpr hbU)
      exact ⟨m₀, fun k hk c hcB ↦
        (Set.ext_iff.mp hW₀eq ⟨.copy k c, Or.inr (Or.inr hcB)⟩).mp (hm₀ k hk hcB)⟩

end HerrlichChain

section HausdorffSmallnessCorollaries

/-- Core negative result behind Corollary 4.3 and Remark 4.4: for `isTych ≤ P ≤ isHaus`, only the
empty space is finitely small relative to closed embeddings. -/
theorem isFinitelySmallWRT_closedEmbeddings_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelySmallWRT.{u} (subcatClosedEmbeddings P) X ↔ IsEmpty X.obj := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ isFinitelySmallWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩
  by_contra hne
  let SP : Type u := ULift.{u} SorgenfreyPlane
  obtain ⟨A, B, hA, hB, hAB, _, _, hsep⟩ := exists_unseparated_closed_uliftSorgenfreyPlane.{u}
  have : T35Space SP := (Homeomorph.ulift.{u, 0} (X := SorgenfreyPlane)).isEmbedding.t35Space
  let D : ULift.{u} ℕ ⥤ P.FullSubcategory :=
    { obj := fun m ↦ ⟨TopCat.of (HerrlichStage SP A B m.down),
        hTych _ (isTych_iff.mpr (t35Space_herrlichStage hA hB hAB m.down))⟩
      map := fun hm ↦ ObjectProperty.homMk ((herrlichTopChain SP A B).map hm) }
  have hD : DiagramIn (subcatClosedEmbeddings P) D :=
    diagramIn_iff.mpr fun _ _ hm ↦ subcatClosedEmbeddings_iff.mpr
      (isClosedEmbedding_herrlichTopChain_map hA hB hm)
  have hbij := bijective_unit_of_isFinitelySmallWRT (not_isEmpty_iff.mp hne) hX (D := D) hD
    (c := herrlichTopCocone SP A B) (isColimitHerrlichTopCocone SP A B)
  let Z : TopCat.{u} := TopCat.of (HerrlichSpace SP A B)
  let η : Z ⟶ P.ι.obj ((reflector P.ι).obj Z) := (reflectorAdjunction P.ι).unit.app Z
  have : T2Space (P.ι.obj ((reflector P.ι).obj Z)) :=
    isHaus_iff.mp (hHaus _ ((reflector P.ι).obj Z).property)
  have hmerge : η (HerrlichSpace.ptA : HerrlichSpace SP A B) = η .ptB :=
    eq_ptA_ptB_of_continuous_t2 hsep η.hom.continuous
  exact nomatch hbij.1 hmerge

/-- **Remark 4.4**: for `isTych ≤ P ≤ isHaus`, only the empty space is
finitely small relative to embeddings. -/
theorem isFinitelySmallWRT_embeddings_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelySmallWRT.{u} (subcatEmbeddings P) X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ (isFinitelySmallWRT_closedEmbeddings_iff_isEmpty_of_tych_haus hTych hHaus).mp
      (hX.antitone (subcatClosedEmbeddings_le_subcatEmbeddings P)),
    fun hX ↦ isFinitelySmallWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩

/-- For `isTych ≤ P ≤ isHaus`, only the empty space is finitely small relative to monomorphisms. -/
theorem isFinitelySmallWRT_monomorphisms_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms _) X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ (isFinitelySmallWRT_embeddings_iff_isEmpty_of_tych_haus hTych hHaus).mp
      (hX.antitone (subcatEmbeddings_le_monomorphisms P)),
    fun hX ↦ isFinitelySmallWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩

/-- For `isTych ≤ P ≤ isHaus`, only the empty space is finitely generated relative to closed
embeddings. -/
theorem isFinitelyGeneratedWRT_closedEmbeddings_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelyGeneratedWRT.{u} (subcatClosedEmbeddings P) X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ (isFinitelySmallWRT_closedEmbeddings_iff_isEmpty_of_tych_haus hTych hHaus).mp
      hX.isFinitelySmallWRT,
    fun hX ↦ isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩

/-- **Corollary 4.3**: for `isTych ≤ P ≤ isHaus`, only the empty space is
finitely generated relative to embeddings (`arXiv:2302.00050v1`, Corollary 4.3). -/
theorem isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ (isFinitelySmallWRT_embeddings_iff_isEmpty_of_tych_haus hTych hHaus).mp
      hX.isFinitelySmallWRT,
    fun hX ↦ isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty hX)⟩

/-- For `isTych ≤ P ≤ isHaus`, only the empty space is finitely generated. -/
theorem isFinitelyGeneratedObj_iff_isEmpty_of_tych_haus
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hTych : isTych.{u} ≤ P) (hHaus : P ≤ isHaus.{u}) {X : P.FullSubcategory} :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj :=
  ⟨fun hX ↦ (isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_tych_haus hTych hHaus).mp
      ((isFinitelyGeneratedObj_iff.mp hX).antitone (subcatEmbeddings_le_monomorphisms P)),
    fun hX ↦ isFinitelyGeneratedObj_iff.mpr
      (isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty hX))⟩

/-- Corollary 4.3 for `HausCat.{u}` (embeddings). -/
theorem isFinitelyGeneratedWRT_embeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Remark 4.4 for `HausCat.{u}` (embeddings). -/
theorem isFinitelySmallWRT_embeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_embeddings_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Finite generation relative to closed embeddings in `HausCat.{u}`. -/
theorem isFinitelyGeneratedWRT_closedEmbeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatClosedEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedWRT_closedEmbeddings_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Finite smallness relative to closed embeddings in `HausCat.{u}`. -/
theorem isFinitelySmallWRT_closedEmbeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatClosedEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_closedEmbeddings_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Finite generation relative to monomorphisms in `HausCat.{u}`. -/
theorem isFinitelyGeneratedObj_hausCat_iff {X : HausCat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedObj_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Finite smallness relative to monomorphisms in `HausCat.{u}`. -/
theorem isFinitelySmallWRT_monomorphisms_hausCat_iff {X : HausCat.{u}} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms _) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_monomorphisms_iff_isEmpty_of_tych_haus isTych_le_isHaus le_rfl

/-- Corollary 4.3 for `TychCat.{u}` (embeddings). -/
theorem isFinitelyGeneratedWRT_embeddings_tychCat_iff {X : TychCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTych.{u}) X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

/-- Remark 4.4 for `TychCat.{u}` (embeddings). -/
theorem isFinitelySmallWRT_embeddings_tychCat_iff {X : TychCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isTych.{u}) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_embeddings_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

/-- Finite generation relative to closed embeddings in `TychCat.{u}`. -/
theorem isFinitelyGeneratedWRT_closedEmbeddings_tychCat_iff {X : TychCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatClosedEmbeddings isTych.{u}) X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedWRT_closedEmbeddings_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

/-- Finite smallness relative to closed embeddings in `TychCat.{u}`. -/
theorem isFinitelySmallWRT_closedEmbeddings_tychCat_iff {X : TychCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatClosedEmbeddings isTych.{u}) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_closedEmbeddings_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

/-- Finite generation relative to monomorphisms in `TychCat.{u}`. -/
theorem isFinitelyGeneratedObj_tychCat_iff {X : TychCat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedObj_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

/-- Finite smallness relative to monomorphisms in `TychCat.{u}`. -/
theorem isFinitelySmallWRT_monomorphisms_tychCat_iff {X : TychCat.{u}} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms _) X ↔ IsEmpty X.obj :=
  isFinitelySmallWRT_monomorphisms_iff_isEmpty_of_tych_haus le_rfl isTych_le_isHaus

end HausdorffSmallnessCorollaries

end Papers.arxiv_2302_00050
