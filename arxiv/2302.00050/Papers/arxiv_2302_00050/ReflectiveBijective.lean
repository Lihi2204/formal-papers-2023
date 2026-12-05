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

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat
public import Papers.arxiv_2302_00050.GabrielUlmer
public import Papers.arxiv_2302_00050.SmoothnessTop

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.T0Sierpinski
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences

/-!
# Smallness in Reflective Subcategories with Bijective Reflections

Formalization of Section 7.2 of Adámek–Hušek–Rosický–Tholen, *Smallness in Topology*
(`arXiv:2302.00050v1`, `main.tex:925, 1021-1067`), under standard Lean axioms:

- **Bijective reflections & `IndiscreteCat`/`ZeroDimCat`/`R0Cat`** (`main.tex:925, 1023-1030`):
  `isIndiscrete`, `isZeroDim`, `isR0`, `Reflective` instances, `bijective_unit_tfae`,
  `prop_of_initial_source_of_isIndiscrete_le`, `eq_top_of_sierpinski_mem_of_isIndiscrete_le`,
  `r0Space_of_not_sierpinski_mem`, `twoPtDiscrete_mem_of_nontrivialTopology_mem`,
  `isZeroDim_le_of_nontrivialTopology_mem`.
- **Theorem 7.5** (`main.tex:1031-1049`): `CoarsenZeroDimCarrier`, `coarsenZeroDimTop`,
  `coarsenZeroDimChain`, `iSup_coarsenZeroDimTop_eq_top`,
  `isFinitelyGeneratedObj_iff_finite_discrete_of_nontrivial`,
  `isFinitelySmallWRT_monomorphisms_iff_finite_discrete_of_nontrivial`.
- **Corollary 7.6** (`main.tex:1054-1056`): unconditional halves, `ZeroDimCat.{u}` counterexample,
  literal disproof, Section 7.2 non-vacuity witness (`README.md#formalization-notes`), sharp
  repaired equivalence,
  colimit-closed sufficiency, `R0Cat`/`IndiscreteCat`.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace Cardinal

universe u

/-! ### Internal Reflective Closure, Colimit, and Retract Helpers -/

section PrivateHelpers

private theorem not_isOpen_sep_indiscrete {X : Type*} [TopologicalSpace X] [IndiscreteTopology X]
    {U : Set X} (hU : IsOpen U) {a b : X} (ha : a ∈ U) (hb : b ∉ U) : False := by
  rcases (IndiscreteTopology.isOpen_iff _).mp hU with rfl | rfl
  exacts [ha, hb (Set.mem_univ b)]

private noncomputable def isInitial_of_isEmpty_bijective {P : ObjectProperty TopCat.{u}}
    {X : P.FullSubcategory} (hX : IsEmpty X.obj) : IsInitial X where
  desc _ := ObjectProperty.homMk (TopCat.ofHom ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩)
  fac _ j := j.as.elim
  uniq _ _ _ := P.hom_ext <| TopCat.ext fun x ↦ hX.elim x

private theorem prop_of_retract_bijective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {X Y : TopCat.{u}} (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : P Y) : P X := by
  let t : IsSplitEqualizer (r ≫ s) (𝟙 Y) s :=
    { leftRetraction := r, rightRetraction := 𝟙 Y
      condition := by rw [← Category.assoc, hsr, Category.id_comp, Category.comp_id]
      ι_leftRetraction := hsr, bottom_rightRetraction := Category.id_comp _
      top_rightRetraction := Category.comp_id _ }
  have : HasLimitsOfShape WalkingParallelPair P.FullSubcategory :=
    hasLimitsOfShape_of_reflective P.ι
  have : P.IsClosedUnderLimitsOfShape WalkingParallelPair :=
    ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι P WalkingParallelPair
  exact P.prop_of_isLimit t.isEqualizer fun j ↦ by cases j <;> exact hY

private noncomputable def liftSubcatCoconeBijective {P : ObjectProperty TopCat.{u}}
    {J : Type*} [Category* J] (D : J ⥤ P.FullSubcategory) (c : Cocone (D ⋙ P.ι))
    (hP : P c.pt) : Cocone D where
  pt := ⟨c.pt, hP⟩
  ι := { app := fun j ↦ ObjectProperty.homMk (c.ι.app j)
         naturality := fun _ _ u ↦ P.hom_ext (c.w u) }

private noncomputable def isColimitOfMapCoconeBijective {P : ObjectProperty TopCat.{u}}
    {J : Type*} [Category* J] {D : J ⥤ P.FullSubcategory} {c : Cocone D}
    (hc : IsColimit (P.ι.mapCocone c)) : IsColimit c where
  desc s := ObjectProperty.homMk (hc.desc (P.ι.mapCocone s))
  fac s j := P.hom_ext (hc.fac (P.ι.mapCocone s) j)
  uniq s m hm := P.hom_ext <| hc.uniq (P.ι.mapCocone s) m.hom fun j ↦
    congrArg InducedCategory.Hom.hom (hm j)

private noncomputable def topCatIsColimitOfFilteredBijective {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ TopCat.{u}} (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ j y, x = c.ι.app j y)
    (hinj : ∀ j x y, c.ι.app j x = c.ι.app j y → ∃ (k : J) (f : j ⟶ k), F.map f x = F.map f y)
    (hopen : ∀ U : Set c.pt, (∀ j, IsOpen (c.ι.app j ⁻¹' U)) → IsOpen U) : IsColimit c := by
  let ht := Types.FilteredColimit.isColimitOf' _ ((forget TopCat).mapCocone c) hsurj hinj
  refine
    { desc := fun s ↦ TopCat.ofHom ⟨ht.desc ((forget TopCat).mapCocone s),
        continuous_def.mpr fun V hV ↦ hopen _ fun j ↦ ?_⟩
      fac := fun s j ↦ TopCat.ext fun x ↦ congr($(ht.fac ((forget TopCat).mapCocone s) j) x)
      uniq := fun s m hm ↦ TopCat.ext fun x ↦ congr($(ht.uniq ((forget TopCat).mapCocone s)
        ((forget TopCat).map m) fun j ↦ by
          rw [Functor.mapCocone_ι_app, ← (forget TopCat).map_comp, hm j]; rfl) x) }
  have hfac (x) : ht.desc ((forget TopCat).mapCocone s) (c.ι.app j x) = s.ι.app j x :=
    congr($(ht.fac ((forget TopCat).mapCocone s) j) x)
  rw [show (c.ι.app j) ⁻¹' (ht.desc ((forget TopCat).mapCocone s) ⁻¹' V) = s.ι.app j ⁻¹' V from
    Set.ext fun x ↦ by simp [← hfac x]]
  exact (s.ι.app j).hom.continuous.isOpen_preimage V hV

private noncomputable def isColimitOfIndiscreteTop {J : Type u} [Preorder J]
    [IsDirected J (· ≤ ·)] {F : J ⥤ TopCat.{u}} {c : Cocone F}
    (hF : ∀ j, IndiscreteTopology (F.obj j)) (hc_ind : IndiscreteTopology c.pt)
    (hsurj : ∀ z : c.pt, ∃ j x, c.ι.app j x = z)
    (hinj : ∀ j, Function.Injective (c.ι.app j)) : IsColimit c := by
  let dFun (s : Cocone F) (z : c.pt) : s.pt :=
    s.ι.app (hsurj z).choose (hsurj z).choose_spec.choose
  have hfac (s : Cocone F) (j : J) (x : F.obj j) : dFun s (c.ι.app j x) = s.ι.app j x := by
    let j₀ := (hsurj (c.ι.app j x)).choose; let x₀ := (hsurj (c.ι.app j x)).choose_spec.choose
    obtain ⟨k, hj₀, hj⟩ := exists_ge_ge j₀ j
    have heq := hinj k <| (congr($(c.w (homOfLE hj₀)) x₀)).trans
      ((hsurj (c.ι.app j x)).choose_spec.choose_spec.trans (congr($(c.w (homOfLE hj)) x)).symm)
    exact (congr($(s.w (homOfLE hj₀)) x₀)).symm.trans
      ((congrArg (s.ι.app k) heq).trans (congr($(s.w (homOfLE hj)) x)))
  have hdCont (s : Cocone F) : Continuous (dFun s) := continuous_def.mpr fun W hW ↦ by
    rw [IndiscreteTopology.isOpen_iff _]; by_contra hnot; push Not at hnot
    obtain ⟨z₁, hz₁⟩ := hnot.1; obtain ⟨z₂, hz₂⟩ := Set.nonempty_compl.mpr hnot.2
    obtain ⟨j₁, x₁, rfl⟩ := hsurj z₁; obtain ⟨j₂, x₂, rfl⟩ := hsurj z₂
    obtain ⟨k, hj₁, hj₂⟩ := exists_ge_ge j₁ j₂; have : IndiscreteTopology (F.obj k) := hF k
    have hm (j) (hj : j ≤ k) (x) :
        (F.map (homOfLE hj) x ∈ s.ι.app k ⁻¹' W) ↔ (c.ι.app j x ∈ dFun s ⁻¹' W) := by
      simp [Set.mem_preimage, hfac]
    exact not_isOpen_sep_indiscrete (hW.preimage (s.ι.app k).hom.continuous)
      ((hm j₁ hj₁ x₁).mpr hz₁) (fun h ↦ hz₂ ((hm j₂ hj₂ x₂).mp h))
  exact { desc := fun s ↦ TopCat.ofHom ⟨dFun s, hdCont s⟩, fac := fun s j ↦ TopCat.ext (hfac s j)
          uniq := fun s m hm ↦ TopCat.ext fun z ↦ by
            obtain ⟨j, x, rfl⟩ := hsurj z; exact (congr($(hm j) x)).trans (hfac s j x).symm }

private theorem exists_stage_map_of_finite {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {F : I ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
    {α : Type*} [Finite α] (h : α → c.pt) :
    ∃ (i₀ : I) (g₀ : α → F.obj i₀), c.ι.app i₀ ∘ g₀ = h := by
  have hc_type := isColimitOfPreserves (forget TopCat) hc
  have hex : ∀ x : α, ∃ i : I, h x ∈ Set.range (c.ι.app i) := fun x ↦ by
    obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (h x); exact ⟨i, y, hy⟩
  obtain ⟨i₀, hi₀⟩ := (Set.range fun x : α ↦ (hex x).choose).toFinite.bddAbove
  have hmem (x : α) : ∃ y : F.obj i₀, c.ι.app i₀ y = h x :=
    ⟨F.map (homOfLE (hi₀ ⟨x, rfl⟩)) (hex x).choose_spec.choose,
      (congr($(c.w (homOfLE (hi₀ ⟨x, rfl⟩))) _)).trans (hex x).choose_spec.choose_spec⟩
  exact ⟨i₀, fun x ↦ (hmem x).choose, funext fun x ↦ (hmem x).choose_spec⟩

private theorem preservesColimitFactorization_of_finite_inj
    {P : ObjectProperty TopCat.{u}} {X : P.FullSubcategory} [Finite X.obj]
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} {c₀ : Cocone (D ⋙ P.ι)} (hc₀ : IsColimit c₀)
    {c' c : Cocone D} (e : c.pt ≅ c'.pt)
    (he_app : ∀ i : I, c.ι.app i ≫ e.hom = c'.ι.app i) (ηEquiv : c₀.pt ≃ c'.pt.obj)
    (hη_app : ∀ i (y : (D.obj i).obj), ηEquiv (c₀.ι.app i y) = (c'.ι.app i).hom y)
    (hInj : ∀ i : I, Function.Injective (c₀.ι.app i))
    (hCont : ∀ f : X ⟶ c.pt, ∀ (i₀ : I) (g₀ : X.obj → (D.obj i₀).obj),
      c₀.ι.app i₀ ∘ g₀ = (fun x ↦ ηEquiv.symm (e.hom.hom (f.hom x))) → Continuous g₀) :
    PreservesColimitFactorization D c X := by
  rw [preservesColimitFactorization_iff]; refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ⟨i, 𝟙 i, ?_⟩⟩
  · obtain ⟨i₀, g₀, hg₀⟩ :=
      exists_stage_map_of_finite hc₀ (fun x : X.obj ↦ ηEquiv.symm (e.hom.hom (f.hom x)))
    refine ⟨i₀, ObjectProperty.homMk (TopCat.ofHom ⟨g₀, hCont f i₀ g₀ hg₀⟩),
      (cancel_mono e.hom).mp ?_⟩
    rw [Category.assoc, he_app i₀]; apply P.hom_ext; ext x; change (c'.ι.app i₀).hom (g₀ x) = _
    rw [← hη_app i₀ (g₀ x), show c₀.ι.app i₀ (g₀ x) = _ from congrFun hg₀ x,
      ηEquiv.apply_symm_apply]; rfl
  · rw [D.map_id, Category.comp_id]
    have hcomp := hgg' =≫ e.hom; rw [Category.assoc, Category.assoc, he_app i] at hcomp
    apply P.hom_ext; ext x
    exact hInj i (ηEquiv.injective <| by rw [hη_app, hη_app]; exact congr(($hcomp).hom x))

private theorem not_isOpen_singleton_false_sierpinski :
    ¬ IsOpen ({ULift.up.{u} False} : Set (ULift.{u} Prop)) := fun hopen ↦ by
  have hpre : IsOpen ({False} : Set Prop) := by
    rw [show ({False} : Set Prop) = ULift.up ⁻¹' {ULift.up.{u} False} from Set.ext fun _ ↦ by simp]
    exact hopen.preimage continuous_uliftUp
  exact absurd ((Filter.mem_top.mp (nhds_false ▸ hpre.mem_nhds rfl) : {False} = Set.univ) ▸
    Set.mem_univ True) (by simp)

private theorem exists_retract_sierpinski_of_not_r0Space {X : TopCat.{u}} (hR0 : ¬ R0Space X) :
    ∃ (s : TopCat.of (ULift.{u} Prop) ⟶ X) (r : X ⟶ TopCat.of (ULift.{u} Prop)),
      s ≫ r = 𝟙 (TopCat.of (ULift.{u} Prop)) := by
  classical
  have hnot : ¬ ∀ ⦃x y : X⦄, x ⤳ y → y ⤳ x := fun h ↦ hR0 ⟨⟨fun _ _ hxy ↦ h hxy⟩⟩
  push Not at hnot; obtain ⟨x, y, hxy, hyx⟩ := hnot
  let sFun : ULift.{u} Prop → X := fun p ↦ if p.down then x else y
  have hsCont : Continuous sFun := continuous_def.mpr fun U hU ↦
    continuous_uliftDown.isOpen_preimage _ <| by
      by_cases hyU : y ∈ U
      · exact (Set.ext fun p ↦ by by_cases hp : p <;> simp [hp, hxy.mem_open hU hyU, hyU] :
          {p : Prop | (if p then x else y) ∈ U} = Set.univ) ▸ isOpen_univ
      · by_cases hxU : x ∈ U
        · exact (Set.ext fun p ↦ by by_cases hp : p <;> simp [hp, hxU, hyU] :
            {p : Prop | (if p then x else y) ∈ U} = {True}) ▸ isOpen_singleton_true
        · exact (Set.ext fun p ↦ by by_cases hp : p <;> simp [hp, hxU, hyU] :
            {p : Prop | (if p then x else y) ∈ U} = ∅) ▸ isOpen_empty
  obtain ⟨U, hU, hxU, hyU⟩ := not_specializes_iff_exists_open.mp hyx
  refine ⟨TopCat.ofHom ⟨sFun, hsCont⟩, TopCat.ofHom ⟨fun z ↦ ULift.up (z ∈ U),
    continuous_uliftUp.comp (isOpen_iff_continuous_mem.mp hU)⟩, ?_⟩
  ext ⟨p⟩; by_cases hp : p <;> simp [sFun, hp, hxU, hyU]

private def mapOfInseparable {X : TopCat.{u}} {a b : X} (hab : Inseparable a b) :
    TopCat.of (WithTopology (ULift.{u} Bool) ⊤) ⟶ X :=
  let sFun : WithTopology (ULift.{u} Bool) ⊤ → X := fun t ↦ if t.ofTopology.down then b else a
  TopCat.ofHom ⟨sFun, continuous_def.mpr fun U hU ↦ by
    have hiff := hab.mem_open_iff hU
    by_cases ha : a ∈ U
    · convert isOpen_univ; ext t; cases h : t.ofTopology.down <;> simp [sFun, h, ha, hiff.mp ha]
    · have hb : b ∉ U := fun hb ↦ ha (hiff.mpr hb)
      convert isOpen_empty; ext t; cases h : t.ofTopology.down <;> simp [sFun, h, ha, hb]⟩

private theorem exists_retract_twoPtIndiscrete_of_inseparable {X : TopCat.{u}} {a b : X}
    (hab : Inseparable a b) (hne : a ≠ b) :
    ∃ (s : TopCat.of (WithTopology (ULift.{u} Bool) ⊤) ⟶ X)
      (r : X ⟶ TopCat.of (WithTopology (ULift.{u} Bool) ⊤)),
      s ≫ r = 𝟙 (TopCat.of (WithTopology (ULift.{u} Bool) ⊤)) := by
  classical
  refine ⟨mapOfInseparable hab, TopCat.ofHom
    ⟨fun z ↦ WithTopology.toTopology ⊤ (ULift.up (decide (z = b))),
      continuous_of_indiscreteTopology⟩, ?_⟩
  ext ⟨⟨_ | _⟩⟩ <;> simp [mapOfInseparable, hne]

private theorem exists_common_stage_pair_bijective {I : Type u} [PartialOrder I]
    [IsDirected I (· ≤ ·)] {D : I ⥤ TopCat.{u}} {c : Cocone D} (hc : IsColimit c) (z₁ z₂ : c.pt) :
    ∃ (k : I) (x₁ x₂ : D.obj k), c.ι.app k x₁ = z₁ ∧ c.ι.app k x₂ = z₂ := by
  have hc_type := isColimitOfPreserves (forget TopCat) hc
  obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₁
  obtain ⟨i₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₂
  obtain ⟨k, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  exact ⟨k, D.map (homOfLE hi₁) a₁, D.map (homOfLE hi₂) a₂,
    congr($(c.w (homOfLE hi₁)) a₁), congr($(c.w (homOfLE hi₂)) a₂)⟩

end PrivateHelpers

/-! ### Section 7.2a: Indiscrete, Zero-Dimensional, and `R₀` Reflective Subcategories -/

section BijectiveReflections

/-- The object property on `TopCat.{u}` cutting out indiscrete spaces. -/
def isIndiscrete : ObjectProperty TopCat.{u} := fun X ↦ IndiscreteTopology X

/-- Definitional equality for `isIndiscrete`. -/
theorem isIndiscrete_def : isIndiscrete.{u} = fun X : TopCat.{u} ↦ IndiscreteTopology X := by rfl

/-- Membership characterization for `isIndiscrete`. -/
@[simp, grind =]
theorem isIndiscrete_iff {X : TopCat.{u}} : isIndiscrete X ↔ IndiscreteTopology X := by rfl

/-- The full subcategory `IndiscreteCat` of indiscrete spaces in `TopCat.{u}`. -/
abbrev IndiscreteCat := isIndiscrete.{u}.FullSubcategory

/-- Every object of `IndiscreteCat` carries an `IndiscreteTopology` instance. -/
instance instIndiscreteTopologyObj (X : IndiscreteCat.{u}) : IndiscreteTopology X.obj :=
  isIndiscrete_iff.mp X.property

/-- `isIndiscrete` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsIndiscrete :
    isIndiscrete.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := have : IndiscreteTopology _ := isIndiscrete_iff.mp hX
    isIndiscrete_iff.mpr (TopCat.homeoOfIso e).indiscreteTopology

/-- `IndiscreteCat` (`isIndiscrete.{u}`) is a reflective full subcategory of `TopCat.{u}` via
equipping any space with the indiscrete topology `⊤`. -/
noncomputable instance instReflectiveIsIndiscrete : Reflective isIndiscrete.{u}.ι := by
  let R₀ (X : TopCat.{u}) : IndiscreteCat.{u} :=
    ⟨TopCat.of (WithTopology X ⊤), isIndiscrete_iff.mpr inferInstance⟩
  let η (X : TopCat.{u}) : X ⟶ isIndiscrete.{u}.ι.obj (R₀ X) :=
    TopCat.ofHom ⟨WithTopology.toTopology ⊤, continuous_of_indiscreteTopology⟩
  let e (X : TopCat.{u}) (Y : IndiscreteCat.{u}) : (R₀ X ⟶ Y) ≃ (X ⟶ isIndiscrete.{u}.ι.obj Y) :=
    { toFun := fun u ↦ η X ≫ u.hom
      invFun := fun g ↦ ObjectProperty.homMk <|
        TopCat.ofHom ⟨fun z ↦ g z.ofTopology, continuous_of_indiscreteTopology⟩
      left_inv := fun _ ↦ isIndiscrete.hom_ext <| TopCat.ext fun _ ↦ rfl
      right_inv := fun _ ↦ TopCat.ext fun _ ↦ rfl }
  exact ⟨Adjunction.leftAdjointOfEquiv e fun _ _ _ _ _ ↦ TopCat.ext fun _ ↦ rfl,
    Adjunction.adjunctionOfEquivLeft e fun _ _ _ _ _ ↦ TopCat.ext fun _ ↦ rfl⟩

/-- The object property on `TopCat.{u}` cutting out zero-dimensional spaces. -/
def isZeroDim : ObjectProperty TopCat.{u} := fun X ↦ ZeroDimensionalSpace X

/-- Definitional equality for `isZeroDim`. -/
theorem isZeroDim_def : isZeroDim.{u} = fun X : TopCat.{u} ↦ ZeroDimensionalSpace X := by rfl

/-- Membership characterization for `isZeroDim`. -/
@[simp, grind =]
theorem isZeroDim_iff {X : TopCat.{u}} : isZeroDim X ↔ ZeroDimensionalSpace X := by rfl

/-- The full subcategory `ZeroDimCat` of zero-dimensional spaces in `TopCat.{u}`. -/
abbrev ZeroDimCat := isZeroDim.{u}.FullSubcategory

/-- Every object of `ZeroDimCat` carries a `ZeroDimensionalSpace` instance. -/
instance instZeroDimensionalSpaceObj (X : ZeroDimCat.{u}) : ZeroDimensionalSpace X.obj :=
  isZeroDim_iff.mp X.property

/-- `isZeroDim` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsZeroDim :
    isZeroDim.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : ZeroDimensionalSpace _ := isZeroDim_iff.mp hX; let h := TopCat.homeoOfIso e
    refine isZeroDim_iff.mpr (ZeroDimensionalSpace.of_isTopologicalBasis ?_
      (h.symm.isInducing.isTopologicalBasis isTopologicalBasis_isClopen))
    rintro _ ⟨s, hs, rfl⟩; exact hs.preimage h.symm.continuous

/-- `ZeroDimCat` (`isZeroDim.{u}`) is a reflective full subcategory of `TopCat.{u}` via
retopologizing each space by its subbasis of clopen sets. -/
noncomputable instance instReflectiveIsZeroDim : Reflective isZeroDim.{u}.ι := by
  have hZD : ∀ X : TopCat.{u},
      ZeroDimensionalSpace (WithTopology X (generateFrom {S : Set X | IsClopen S})) := by
    intro X
    let B : Set (Set (WithTopology X (generateFrom {S : Set X | IsClopen S}))) :=
      {U | IsClopen (WithTopology.toTopology _ ⁻¹' U)}
    have hgen : (inferInstance :
        TopologicalSpace (WithTopology X (generateFrom {S : Set X | IsClopen S}))) =
        generateFrom B := by
      rw [WithTopology.topology_eq_induced, induced_generateFrom_eq]
      exact congrArg generateFrom (Set.ext fun U ↦
        ⟨fun ⟨S, hS, hSU⟩ ↦ hSU ▸ hS, fun hU ↦ ⟨WithTopology.toTopology _ ⁻¹' U, hU, rfl⟩⟩)
    have hB := isTopologicalBasis_of_subbasis_of_inter hgen fun _ h₁ _ h₂ ↦ h₁.inter h₂
    rw [Set.insert_eq_of_mem (isClopen_univ : Set.univ ∈ B)] at hB
    exact ZeroDimensionalSpace.of_isTopologicalBasis (u := B)
      (fun _ (hU : IsClopen _) ↦ ⟨⟨(WithTopology.isOpen_iff _).mpr
        (isOpen_generateFrom_of_mem hU.compl)⟩,
        (WithTopology.isOpen_iff _).mpr (isOpen_generateFrom_of_mem hU)⟩) hB
  let R₀ (X : TopCat.{u}) : ZeroDimCat.{u} :=
    ⟨TopCat.of (WithTopology X (generateFrom {S : Set X | IsClopen S})), isZeroDim_iff.mpr (hZD X)⟩
  let η (X : TopCat.{u}) : X ⟶ isZeroDim.{u}.ι.obj (R₀ X) :=
    TopCat.ofHom ⟨WithTopology.toTopology _, continuous_def.mpr fun U hU ↦
      (le_generateFrom (g := {S : Set X | IsClopen S}) fun _ (hS : IsClopen _) ↦ hS.isOpen) _
        ((WithTopology.isOpen_iff _).mp hU)⟩
  let e (X : TopCat.{u}) (Y : ZeroDimCat.{u}) : (R₀ X ⟶ Y) ≃ (X ⟶ isZeroDim.{u}.ι.obj Y) :=
    { toFun := fun u ↦ η X ≫ u.hom
      invFun := fun g ↦ ObjectProperty.homMk <| TopCat.ofHom ⟨fun z ↦ g z.ofTopology, by
        have : ZeroDimensionalSpace Y.obj := isZeroDim_iff.mp Y.property
        exact isTopologicalBasis_isClopen.continuous_iff.mpr fun V hV ↦
          (WithTopology.isOpen_iff _).mpr (isOpen_generateFrom_of_mem
            (hV.preimage g.hom.continuous))⟩
      left_inv := fun _ ↦ isZeroDim.hom_ext <| TopCat.ext fun _ ↦ rfl
      right_inv := fun _ ↦ TopCat.ext fun _ ↦ rfl }
  exact ⟨Adjunction.leftAdjointOfEquiv e fun _ _ _ _ _ ↦ TopCat.ext fun _ ↦ rfl,
    Adjunction.adjunctionOfEquivLeft e fun _ _ _ _ _ ↦ TopCat.ext fun _ ↦ rfl⟩

/-- Every indiscrete space is zero-dimensional. -/
theorem isIndiscrete_le_isZeroDim : isIndiscrete.{u} ≤ isZeroDim.{u} := fun X hX ↦
  have : IndiscreteTopology X := isIndiscrete_iff.mp hX; isZeroDim_iff.mpr inferInstance

/-- The object property on `TopCat.{u}` cutting out symmetric (`R₀`) topological spaces. -/
def isR0 : ObjectProperty TopCat.{u} := fun X ↦ R0Space X

/-- Definitional equality for `isR0`. -/
theorem isR0_def : isR0.{u} = fun X : TopCat.{u} ↦ R0Space X := by rfl

/-- Membership characterization for `isR0`. -/
@[simp, grind =]
theorem isR0_iff {X : TopCat.{u}} : isR0 X ↔ R0Space X := by rfl

/-- The full subcategory `R0Cat` of symmetric (`R₀`) topological spaces in `TopCat.{u}`. -/
abbrev R0Cat := isR0.{u}.FullSubcategory

/-- Every object of `R0Cat` carries an `R0Space` instance. -/
instance instR0SpaceObj (X : R0Cat.{u}) : R0Space X.obj := isR0_iff.mp X.property

/-- `isR0` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsR0 : isR0.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := have : R0Space _ := isR0_iff.mp hX
    isR0_iff.mpr (TopCat.homeoOfIso e).symm.isInducing.r0Space

/-- `R0Cat` (`isR0.{u}`) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsR0 : Reflective isR0.{u}.ι :=
  reflective_of_closed_products_embeddings isR0
    (fun _ Y hY ↦ have : ∀ i, R0Space (Y i) := fun i ↦ isR0_iff.mp (hY i)
      isR0_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ have : R0Space _ := isR0_iff.mp hY; isR0_iff.mpr hf.isInducing.r0Space)

/-- Every indiscrete space is symmetric (`R₀`). -/
theorem isIndiscrete_le_isR0 : isIndiscrete.{u} ≤ isR0.{u} := fun X hX ↦
  have : IndiscreteTopology X := isIndiscrete_iff.mp hX
  isR0_iff.mpr ⟨⟨fun x y _ ↦ (Inseparable.all y x).specializes⟩⟩

/-- **Three-way equivalence for bijective reflections** (`main.tex:925, 1023`): for any
isomorphism-closed full reflective subcategory `P` of `TopCat.{u}`, the following are equivalent:
1. `P` contains the two-point indiscrete space `TopCat.of (WithTopology (ULift.{u} Bool) ⊤)`;
2. `P` contains all indiscrete spaces (`isIndiscrete.{u} ≤ P`);
3. Every reflection unit `(reflectorAdjunction P.ι).unit.app X` is bijective. -/
theorem bijective_unit_tfae (P : ObjectProperty TopCat.{u}) [Reflective P.ι]
    [P.IsClosedUnderIsomorphisms] :
    List.TFAE
      [ P (TopCat.of (WithTopology (ULift.{u} Bool) ⊤)),
        isIndiscrete.{u} ≤ P,
        ∀ X : TopCat.{u}, Function.Bijective ((reflectorAdjunction P.ι).unit.app X) ] := by
  tfae_have 2 → 1 := fun h ↦ h _ (isIndiscrete_iff.mpr inferInstance)
  tfae_have 1 → 3 := fun hT X ↦ by
    let T := TopCat.of (WithTopology (ULift.{u} Bool) ⊤); let TObj : P.FullSubcategory := ⟨T, hT⟩
    let η := (reflectorAdjunction P.ι).unit.app X; let R := (reflector P.ι).obj X
    refine ⟨fun {x₁ x₂} hx ↦ ?_, fun y ↦ ?_⟩
    · classical
      let g : X ⟶ P.ι.obj TObj := TopCat.ofHom
        ⟨fun x ↦ WithTopology.toTopology ⊤ (ULift.up (decide (x = x₁))),
          continuous_of_indiscreteTopology⟩
      let u : R ⟶ TObj := ((reflectorAdjunction P.ι).homEquiv X TObj).symm g
      have hu : η ≫ P.ι.map u = g := by simpa only [(reflectorAdjunction P.ι).homEquiv_unit]
        using ((reflectorAdjunction P.ι).homEquiv X TObj).apply_symm_apply g
      have hdec : decide (x₁ = x₁) = decide (x₂ = x₁) := congrArg (fun z : T ↦ z.ofTopology.down)
        ((congr(($hu) x₁)).symm.trans ((congrArg u.hom hx).trans (congr(($hu) x₂))))
      exact (decide_eq_true_iff.mp (hdec.symm.trans (decide_eq_true rfl))).symm
    · by_contra hy; classical
      let f₀ : R ⟶ TObj := ObjectProperty.homMk (TopCat.ofHom
        ⟨fun _ ↦ WithTopology.toTopology ⊤ (ULift.up false), continuous_of_indiscreteTopology⟩)
      let f₁ : R ⟶ TObj := ObjectProperty.homMk (TopCat.ofHom ⟨fun z ↦ WithTopology.toTopology ⊤
        (ULift.up (decide (z ∉ Set.range η))), continuous_of_indiscreteTopology⟩)
      have hcomp : η ≫ P.ι.map f₀ = η ≫ P.ι.map f₁ := by
        ext x; change WithTopology.toTopology ⊤ (ULift.up false) =
          WithTopology.toTopology ⊤ (ULift.up (decide (η x ∉ Set.range η))); simp
      have heq : f₀ = f₁ := ((reflectorAdjunction P.ι).homEquiv X TObj).injective <| by
        simpa only [(reflectorAdjunction P.ι).homEquiv_unit] using hcomp
      have hval : false = decide (y ∉ Set.range η) :=
        congrArg (fun z : T ↦ z.ofTopology.down) (congr(($heq).hom y))
      exact hy (by simpa using hval)
  tfae_have 3 → 2 := fun hbij X hX ↦ by
    have : IndiscreteTopology X := isIndiscrete_iff.mp hX
    let R := (reflector P.ι).obj X; let η : X ⟶ R.obj := (reflectorAdjunction P.ι).unit.app X
    exact P.prop_of_iso (TopCat.isoOfHomeo
      ⟨Equiv.ofBijective η (hbij X), η.hom.continuous, continuous_of_indiscreteTopology⟩).symm R.2
  tfae_finish

/-- Membership of the two-point indiscrete space in `P` is equivalent to `isIndiscrete.{u} ≤ P`. -/
theorem indiscrete_mem_twoPt_iff_isIndiscrete_le (P : ObjectProperty TopCat.{u})
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] :
    P (TopCat.of (WithTopology (ULift.{u} Bool) ⊤)) ↔ isIndiscrete.{u} ≤ P :=
  (bijective_unit_tfae P).out 1 2

/-- Inclusion `isIndiscrete.{u} ≤ P` is equivalent to bijectivity of all reflection units. -/
theorem isIndiscrete_le_iff_forall_bijective_unit (P : ObjectProperty TopCat.{u})
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] :
    isIndiscrete.{u} ≤ P ↔
      ∀ X : TopCat.{u}, Function.Bijective ((reflectorAdjunction P.ι).unit.app X) :=
  (bijective_unit_tfae P).out 2 3

/-- **Initial-source closure** (`main.tex:1025`): if `isIndiscrete.{u} ≤ P`, then `P` contains the
domain `X` of any initial source `f_i : X ⟶ Y_i` (over an arbitrary `ι : Sort*`) with `P (Y_i)`
for all `i`. -/
theorem prop_of_initial_source_of_isIndiscrete_le {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hInd : isIndiscrete.{u} ≤ P)
    {X : TopCat.{u}} {ι : Sort*} {Y : ι → TopCat.{u}} (f : ∀ i : ι, X ⟶ Y i)
    (hinit : X.str = ⨅ i : ι, (Y i).str.induced (f i)) (hPY : ∀ i : ι, P (Y i)) : P X := by
  let η := (reflectorAdjunction P.ι).unit.app X; let R := (reflector P.ι).obj X
  let e : X ≃ R.obj := Equiv.ofBijective η ((isIndiscrete_le_iff_forall_bijective_unit P).mp hInd X)
  have he_symm : Continuous e.symm := by
    rw [hinit, continuous_iInf_rng]; intro i; rw [continuous_induced_rng]
    let g : R ⟶ ⟨Y i, hPY i⟩ := ((reflectorAdjunction P.ι).homEquiv X ⟨Y i, hPY i⟩).symm (f i)
    have hg : η ≫ P.ι.map g = f i := by simpa only [(reflectorAdjunction P.ι).homEquiv_unit]
      using ((reflectorAdjunction P.ι).homEquiv X ⟨Y i, hPY i⟩).apply_symm_apply (f i)
    have hcomp : (f i : X → Y i) ∘ e.symm = g.hom := by
      ext r; exact (congr(($hg) (e.symm r))).symm.trans (congrArg g.hom (e.apply_symm_apply r))
    rw [hcomp]; exact g.hom.hom.continuous
  exact P.prop_of_iso (TopCat.isoOfHomeo ⟨e, η.hom.continuous, he_symm⟩).symm R.property

/-- If `isIndiscrete.{u} ≤ P` and `P` contains the Sierpiński space `TopCat.of (ULift.{u} Prop)`,
then `P = ⊤`. -/
theorem eq_top_of_sierpinski_mem_of_isIndiscrete_le {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hInd : isIndiscrete.{u} ≤ P)
    (hS : P (TopCat.of (ULift.{u} Prop))) : P = ⊤ := by
  ext X; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; let S := TopCat.of (ULift.{u} Prop)
  let f (U : Opens X) : X ⟶ S := TopCat.ofHom
    ⟨fun x ↦ ULift.up (x ∈ U), continuous_uliftUp.comp (isOpen_iff_continuous_mem.mp U.2)⟩
  have hinit : X.str = ⨅ U : Opens X, S.str.induced (f U) := by
    refine (TopologicalSpace.eq_induced_by_maps_to_sierpinski X).trans (congrArg _ (funext fun U ↦
      ?_))
    change sierpinskiSpace.induced (· ∈ U) = (sierpinskiSpace.induced ULift.down).induced (f U)
    rw [induced_compose]; rfl
  exact prop_of_initial_source_of_isIndiscrete_le hInd f hinit fun _ ↦ hS

/-- **Sierpiński vs. `R₀` dichotomy** (`main.tex:1025-1027`): if an isomorphism-closed full
reflective subcategory `P` omits the Sierpiński space `TopCat.of (ULift.{u} Prop)`, then every
space in `P` is symmetric (`R0Space`). -/
theorem r0Space_of_not_sierpinski_mem {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hS : ¬ P (TopCat.of (ULift.{u} Prop))) {X : TopCat.{u}} (hX : P X) : R0Space X := by
  by_contra hnotR0; obtain ⟨s, r, hsr⟩ := exists_retract_sierpinski_of_not_r0Space hnotR0
  exact hS (prop_of_retract_bijective s r hsr hX)

/-- If `isIndiscrete.{u} ≤ P` and `P` contains at least one non-indiscrete space, then `P`
contains the two-point discrete space `TopCat.of (ULift.{u} Bool)`. -/
theorem twoPtDiscrete_mem_of_nontrivialTopology_mem {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hInd : isIndiscrete.{u} ≤ P)
    (hW : ∃ W : TopCat.{u}, P W ∧ ¬ IndiscreteTopology W) :
    P (TopCat.of (ULift.{u} Bool)) := by
  by_cases hS : P (TopCat.of (ULift.{u} Prop))
  · rw [eq_top_of_sierpinski_mem_of_isIndiscrete_le hInd hS]; trivial
  · obtain ⟨W, hPW, hWnot⟩ := hW; have : R0Space W := r0Space_of_not_sierpinski_mem hS hPW
    obtain ⟨x, y, hxy⟩ := TopologicalSpace.nontrivial_iff_exists_not_inseparable.mp
      (TopologicalSpace.not_indiscrete_iff.mp hWnot)
    obtain ⟨U, hU, hyU, hxU⟩ := not_specializes_iff_exists_open.mp
      fun h ↦ hxy (specializes_iff_inseparable.mp h)
    obtain ⟨V, hV, hxV, hyV⟩ := not_specializes_iff_exists_open.mp
      fun h ↦ hxy (specializes_iff_inseparable.mp h).symm
    let D := TopCat.of (ULift.{u} Bool)
    let f : PUnit.{u + 1} → (D ⟶ W) := fun _ ↦
      TopCat.ofHom ⟨fun b ↦ if b.down then y else x, continuous_of_discreteTopology⟩
    have hinit : D.str = ⨅ i : PUnit.{u + 1}, W.str.induced (f i) := by
      refine le_antisymm (le_iInf fun _ ↦ (f PUnit.unit).hom.continuous.le_induced) ?_
      rw [show (⨅ i : PUnit.{u + 1}, W.str.induced (f i)) = ⊥ from eq_bot_of_singletons_open ?_]
      · exact bot_le
      · rintro ⟨_ | _⟩
        · exact (show (f PUnit.unit) ⁻¹' V = {ULift.up false} from by
            ext ⟨_ | _⟩; exacts [iff_of_true hxV rfl, iff_of_false hyV (by rintro ⟨⟩)]) ▸
            iInf_le (fun i : PUnit.{u + 1} ↦ W.str.induced (f i)) PUnit.unit _ ⟨V, hV, rfl⟩
        · exact (show (f PUnit.unit) ⁻¹' U = {ULift.up true} from by
            ext ⟨_ | _⟩; exacts [iff_of_false hxU (by rintro ⟨⟩), iff_of_true hyU rfl]) ▸
            iInf_le (fun i : PUnit.{u + 1} ↦ W.str.induced (f i)) PUnit.unit _ ⟨U, hU, rfl⟩
    exact prop_of_initial_source_of_isIndiscrete_le hInd f hinit fun _ ↦ hPW

/-- **Zero-dimensional containment** (`main.tex:1029`): if `isIndiscrete.{u} ≤ P` and `P`
contains at least one non-indiscrete space, then `isZeroDim.{u} ≤ P`. -/
theorem isZeroDim_le_of_nontrivialTopology_mem {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hInd : isIndiscrete.{u} ≤ P)
    (hW : ∃ W : TopCat.{u}, P W ∧ ¬ IndiscreteTopology W) : isZeroDim.{u} ≤ P := by
  classical
  intro X hX; have : ZeroDimensionalSpace X := isZeroDim_iff.mp hX
  have hD := twoPtDiscrete_mem_of_nontrivialTopology_mem hInd hW
  let D := TopCat.of (ULift.{u} Bool); let Cl := {S : Set X // IsClopen S}
  let f (S : Cl) : X ⟶ D := TopCat.ofHom
    ⟨fun x ↦ ULift.up (decide (x ∈ S.1)), continuous_discrete_rng.mpr fun ⟨b⟩ ↦ by
      cases b; · convert S.2.isClosed.isOpen_compl; ext x; simp
      · convert S.2.isOpen; ext x; simp⟩
  have hinit : X.str = ⨅ S : Cl, D.str.induced (f S) := by
    refine le_antisymm (le_iInf fun S ↦ (f S).hom.continuous.le_induced) fun U hU ↦ ?_
    rw [isTopologicalBasis_isClopen.open_eq_sUnion' hU]
    exact (⨅ S : Cl, D.str.induced (f S)).isOpen_sUnion _ fun V ⟨hVcl, _⟩ ↦
      iInf_le (fun S : Cl ↦ D.str.induced (f S)) ⟨V, hVcl⟩ V
        ⟨{ULift.up true}, isOpen_discrete _, Set.ext fun x ↦ ULift.ext_iff.trans decide_eq_true_iff⟩
  exact prop_of_initial_source_of_isIndiscrete_le hInd f hinit fun _ ↦ hD

end BijectiveReflections

section BijectiveMain

private local instance instLinearOrderULiftNatBijective : LinearOrder (ULift.{u} ℕ) :=
  LinearOrder.lift' ULift.down ULift.down_injective

private local instance instWellFoundedLTULiftNatBijective : WellFoundedLT (ULift.{u} ℕ) :=
  StrictMono.wellFoundedLT (f := ULift.down) fun _ _ h ↦ h

private local instance instNoMaxOrderULiftNatBijective : NoMaxOrder (ULift.{u} ℕ) :=
  ⟨fun a ↦ ⟨ULift.up (a.down + 1), by change a.down < a.down + 1; exact Nat.lt_succ_self _⟩⟩

private theorem uliftNat_not_isSuccLimit_bijective (m : ULift.{u} ℕ) : ¬ Order.IsSuccLimit m := by
  rw [Order.not_isSuccLimit_iff]
  rcases Nat.eq_zero_or_pos m.down with h0 | hpos
  · exact Or.inl fun b _ ↦ show m.down ≤ b.down by omega
  · refine Or.inr ?_
    rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]; push Not
    refine ⟨⟨m.down - 1⟩, show m.down - 1 < m.down by omega, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨h₁, h₂⟩ ↦ by change m.down - 1 < x.down at h₁; change x.down < m.down at h₂; omega

private local instance instIsWellOrderContinuousULiftNatBijective {C : Type*} [Category* C]
    (D : ULift.{u} ℕ ⥤ C) : D.IsWellOrderContinuous :=
  ⟨fun m hm ↦ (uliftNat_not_isSuccLimit_bijective m hm).elim⟩

private theorem finite_of_isFinitelySmallWRT_embeddings_aux {P : ObjectProperty TopCat.{u}}
    (hInd : isIndiscrete.{u} ≤ P) {X : P.FullSubcategory}
    (hSmall : IsFinitelySmallWRT.{u} (subcatEmbeddings P) X) : Finite X.obj := by
  by_contra hinf; have : Infinite X.obj := not_finite_iff_infinite.mp hinf
  obtain ⟨_, _, S, hmono, hcont, hunion, hcard⟩ :=
    exists_continuous_chain_subsets_card_lt (X.obj : Type u)
  let J := (#(X.obj : Type u)).ord.ToType
  let D : J ⥤ P.FullSubcategory :=
    { obj := fun k ↦ ⟨TopCat.of (WithTopology (S k) ⊤), hInd _ (isIndiscrete_iff.mpr inferInstance)⟩
      map := fun u ↦ ObjectProperty.homMk <| TopCat.ofHom
        ⟨fun z ↦ WithTopology.toTopology ⊤ (Set.inclusion (hmono (leOfHom u)) z.ofTopology),
          continuous_of_indiscreteTopology⟩
      map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hD_emb : DiagramIn (subcatEmbeddings P) D := diagramIn_iff.mpr fun _ _ u ↦ by
    rw [subcatEmbeddings_iff]
    refine ⟨⟨le_antisymm continuous_of_indiscreteTopology.le_induced fun U hU ↦ ?_⟩,
      fun _ _ h ↦ WithTopology.ext (Set.inclusion_injective (hmono (leOfHom u))
        (congrArg WithTopology.ofTopology h))⟩
    rcases (IndiscreteTopology.isOpen_iff _).mp hU with rfl | rfl
    exacts [⟨∅, isOpen_empty, rfl⟩, ⟨Set.univ, isOpen_univ, rfl⟩]
  have : D.IsWellOrderContinuous :=
    { nonempty_isColimit := fun m hm ↦ ⟨isColimitOfMapCoconeBijective <| isColimitOfIndiscreteTop
        (fun j ↦ (inferInstance : IndiscreteTopology (WithTopology (S j.1) ⊤)))
        (inferInstance : IndiscreteTopology (WithTopology (S m) ⊤))
        (fun p ↦ by
          have hpm : p.ofTopology.1 ∈ S m := by simp
          rw [hcont m hm] at hpm; obtain ⟨⟨j, hj⟩, hjp⟩ := Set.mem_iUnion.mp hpm
          exact ⟨⟨j, hj⟩, WithTopology.toTopology ⊤ ⟨p.ofTopology.1, hjp⟩, rfl⟩)
        (fun _ _ _ h ↦ WithTopology.ext (Subtype.ext (congrArg (fun z ↦ z.ofTopology.1) h)))⟩ }
  let cTop : Cocone (D ⋙ P.ι) :=
    { pt := TopCat.of (WithTopology X.obj ⊤)
      ι := { app := fun _ ↦ TopCat.ofHom
               ⟨fun z ↦ WithTopology.toTopology ⊤ z.ofTopology.1, continuous_of_indiscreteTopology⟩
             naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  have hcTop : IsColimit cTop := isColimitOfIndiscreteTop
    (fun k ↦ (inferInstance : IndiscreteTopology (WithTopology (S k) ⊤))) inferInstance
    (fun x ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp (by rw [hunion]; exact Set.mem_univ x.ofTopology)
      ⟨k, WithTopology.toTopology ⊤ ⟨x.ofTopology, hk⟩, WithTopology.ext rfl⟩)
    (fun _ _ _ h ↦ WithTopology.ext (Subtype.ext (congrArg WithTopology.ofTopology h)))
  let c := liftSubcatCoconeBijective D cTop (hInd _ (isIndiscrete_iff.mpr inferInstance))
  let f : X ⟶ c.pt := ObjectProperty.homMk <| TopCat.ofHom
    ⟨WithTopology.toTopology ⊤, continuous_of_indiscreteTopology⟩
  obtain ⟨k, g, hg⟩ := (isFinitelySmallWRT_iff.mp hSmall J D hD_emb c
    (isColimitOfMapCoconeBijective (c := c) hcTop)).exists_hom f
  exact (hcard k).not_ge <| Cardinal.mk_le_of_injective fun x₁ x₂ hx ↦
    (congrArg WithTopology.ofTopology (congr(($hg).hom x₁))).symm.trans
      ((congrArg Subtype.val hx).trans (congrArg WithTopology.ofTopology (congr(($hg).hom x₂))))

/-! ### Section 7.2b: Theorem 7.5 — Finitely Generated Objects When `isZeroDim ≤ P` -/

section Theorem75

/-- Carrier `ULift.{u} (OnePoint ℕ ⊕ OnePoint ℕ)` for the zero-dimensional coarsening `ω`-chain. -/
abbrev CoarsenZeroDimCarrier : Type u := ULift.{u} (OnePoint ℕ ⊕ OnePoint ℕ)

private def coarsenP : CoarsenZeroDimCarrier.{u} := ULift.up (Sum.inl OnePoint.infty)
private def coarsenQ : CoarsenZeroDimCarrier.{u} := ULift.up (Sum.inr OnePoint.infty)
private def coarsenX (k : ℕ) : CoarsenZeroDimCarrier.{u} := ULift.up (Sum.inl (k : OnePoint ℕ))
private def coarsenY (k : ℕ) : CoarsenZeroDimCarrier.{u} := ULift.up (Sum.inr (k : OnePoint ℕ))

private theorem coarsen_cases {P : CoarsenZeroDimCarrier.{u} → Prop}
    (hp : P coarsenP) (hq : P coarsenQ) (hx : ∀ k, P (coarsenX k)) (hy : ∀ k, P (coarsenY k)) :
    ∀ z, P z := by
  rintro ⟨a | b⟩
  · cases a using OnePoint.rec with | infty => exact hp | coe k => exact hx k
  · cases b using OnePoint.rec with | infty => exact hq | coe k => exact hy k

/-- The `n`-th zero-dimensional coarsening topology on `CoarsenZeroDimCarrier.{u}`: a set `U` is
open iff it is open in the standard sum compactification topology and glues `x_k` to `q` and
`y_k` to `p` for all `k < n`. -/
@[instance_reducible]
def coarsenZeroDimTop (n : ℕ) : TopologicalSpace CoarsenZeroDimCarrier.{u} where
  IsOpen U :=
    IsOpen U ∧ ∀ k < n,
      (ULift.up (Sum.inl (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inr OnePoint.infty) ∈ U) ∧
      (ULift.up (Sum.inr (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inl OnePoint.infty) ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
  isOpen_inter _ _ hU hV := ⟨hU.1.inter hV.1, fun k hk ↦
    ⟨and_congr (hU.2 k hk).1 (hV.2 k hk).1, and_congr (hU.2 k hk).2 (hV.2 k hk).2⟩⟩
  isOpen_sUnion _ hS := ⟨isOpen_sUnion fun U hU ↦ (hS U hU).1, fun k hk ↦
    ⟨⟨fun ⟨U, hU, hx⟩ ↦ ⟨U, hU, ((hS U hU).2 k hk).1.mp hx⟩,
      fun ⟨U, hU, hq⟩ ↦ ⟨U, hU, ((hS U hU).2 k hk).1.mpr hq⟩⟩,
     ⟨fun ⟨U, hU, hy⟩ ↦ ⟨U, hU, ((hS U hU).2 k hk).2.mp hy⟩,
      fun ⟨U, hU, hp⟩ ↦ ⟨U, hU, ((hS U hU).2 k hk).2.mpr hp⟩⟩⟩⟩

/-- Unfolded equality characterizing open sets in `coarsenZeroDimTop n`. -/
theorem coarsenZeroDimTop_isOpen_def (n : ℕ) (U : Set CoarsenZeroDimCarrier.{u}) :
    (coarsenZeroDimTop.{u} n).IsOpen U =
      (IsOpen U ∧ ∀ k < n,
        (ULift.up (Sum.inl (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inr OnePoint.infty) ∈ U) ∧
        (ULift.up (Sum.inr (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inl OnePoint.infty) ∈ U)) :=
  propext Iff.rfl

/-- Characterization of open sets in `coarsenZeroDimTop n`. -/
@[simp]
theorem isOpen_coarsenZeroDimTop_iff {n : ℕ} {U : Set CoarsenZeroDimCarrier.{u}} :
    (coarsenZeroDimTop.{u} n).IsOpen U ↔
      IsOpen U ∧ ∀ k < n,
        (ULift.up (Sum.inl (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inr OnePoint.infty) ∈ U) ∧
        (ULift.up (Sum.inr (k : OnePoint ℕ)) ∈ U ↔ ULift.up (Sum.inl OnePoint.infty) ∈ U) :=
  Iff.rfl

private theorem isClopen_coarsenZeroDimTop {n : ℕ} {S : Set CoarsenZeroDimCarrier.{u}}
    (hO : IsOpen S) (hC : IsOpen Sᶜ)
    (h : ∀ k < n, (coarsenX k ∈ S ↔ coarsenQ ∈ S) ∧ (coarsenY k ∈ S ↔ coarsenP ∈ S)) :
    IsClopen[coarsenZeroDimTop.{u} n] S :=
  ⟨@IsClosed.mk _ (coarsenZeroDimTop.{u} n) S <| (isOpen_coarsenZeroDimTop_iff).mpr
      ⟨hC, fun k hk ↦ ⟨not_congr (h k hk).1, not_congr (h k hk).2⟩⟩,
    (isOpen_coarsenZeroDimTop_iff).mpr ⟨hO, h⟩⟩

private theorem isOpen_coarsenCarrier_iff {U : Set CoarsenZeroDimCarrier.{u}} :
    IsOpen U ↔
      IsOpen ((fun a : OnePoint ℕ ↦ ULift.up (Sum.inl a)) ⁻¹' U) ∧
        IsOpen ((fun b : OnePoint ℕ ↦ ULift.up (Sum.inr b)) ⁻¹' U) := by
  rw [← Homeomorph.ulift.symm.isOpen_preimage, isOpen_sum_iff]; rfl

private def coarsenSwap (z : CoarsenZeroDimCarrier.{u}) : CoarsenZeroDimCarrier.{u} :=
  Sum.elim (fun a ↦ ULift.up (Sum.inr a)) (fun b ↦ ULift.up (Sum.inl b)) z.down

private theorem isClopen_coarsenSwap {n : ℕ} {S : Set CoarsenZeroDimCarrier.{u}}
    (hS : IsClopen[coarsenZeroDimTop.{u} n] S) :
    IsClopen[coarsenZeroDimTop.{u} n] (coarsenSwap.{u} ⁻¹' S) :=
  have hc : Continuous (coarsenSwap.{u} : CoarsenZeroDimCarrier.{u} → CoarsenZeroDimCarrier.{u}) :=
    (Continuous.sumElim (continuous_uliftUp.comp continuous_inr)
      (continuous_uliftUp.comp continuous_inl)).comp continuous_uliftDown
  isClopen_coarsenZeroDimTop (hS.2.1.preimage hc) (hS.1.1.1.preimage hc)
    fun k hk ↦ ⟨(hS.2.2 k hk).2, (hS.2.2 k hk).1⟩

private def coarsenPN (n M : ℕ) : Set CoarsenZeroDimCarrier.{u} :=
  {z | z = coarsenP ∨ (∃ j < n, z = coarsenY j) ∨ (∃ m ≥ M, z = coarsenX m)}

private def coarsenQN (n M : ℕ) : Set CoarsenZeroDimCarrier.{u} :=
  {z | z = coarsenQ ∨ (∃ j < n, z = coarsenX j) ∨ (∃ m ≥ M, z = coarsenY m)}

private theorem coarsenP_notMem_coarsenQN (n M : ℕ) : coarsenP.{u} ∉ coarsenQN.{u} n M := by
  rintro (h | ⟨j, _, h⟩ | ⟨m, _, h⟩) <;> simp [coarsenP, coarsenQ, coarsenX, coarsenY] at h

private theorem coarsenX_mem_coarsenQN_iff (n M k : ℕ) :
    coarsenX.{u} k ∈ coarsenQN.{u} n M ↔ k < n :=
  ⟨fun h ↦ by
    rcases h with h | ⟨j, hj, h⟩ | ⟨m, _, h⟩
    · simp [coarsenX, coarsenQ] at h
    · exact (by simpa [coarsenX] using h : k = j) ▸ hj
    · simp [coarsenX, coarsenY] at h,
  fun hk ↦ Or.inr (Or.inl ⟨k, hk, rfl⟩)⟩

private theorem coarsenY_mem_coarsenQN_iff (n M k : ℕ) :
    coarsenY.{u} k ∈ coarsenQN.{u} n M ↔ M ≤ k :=
  ⟨fun h ↦ by
    rcases h with h | ⟨j, _, h⟩ | ⟨m, hm, h⟩
    · simp [coarsenY, coarsenQ] at h
    · simp [coarsenY, coarsenX] at h
    · exact (by simpa [coarsenY] using h : k = m) ▸ hm,
  fun hk ↦ Or.inr (Or.inr ⟨k, hk, rfl⟩)⟩

private theorem isClopen_coarsenQN {n M : ℕ} (hM : n ≤ M) :
    IsClopen[coarsenZeroDimTop.{u} n] (coarsenQN.{u} n M) :=
  have hQ : coarsenQ.{u} ∈ coarsenQN.{u} n M := Or.inl rfl
  have hP := coarsenP_notMem_coarsenQN n M
  isClopen_coarsenZeroDimTop (isOpen_coarsenCarrier_iff.mpr
    ⟨(OnePoint.isOpen_iff_of_notMem hP).mpr (isOpen_discrete _),
      (OnePoint.isOpen_iff_of_mem hQ).mpr ⟨isClosed_discrete _, ((Set.finite_lt_nat M).subset
        fun k hk ↦ Nat.lt_of_not_le ((coarsenY_mem_coarsenQN_iff n M k).not.mp hk)).isCompact⟩⟩)
    (isOpen_coarsenCarrier_iff.mpr
      ⟨(OnePoint.isOpen_iff_of_mem hP).mpr ⟨isClosed_discrete _, ((Set.finite_lt_nat n).subset
          fun k hk ↦ (coarsenX_mem_coarsenQN_iff n M k).mp (not_not.mp hk)).isCompact⟩,
        (OnePoint.isOpen_iff_of_notMem (not_not.mpr hQ)).mpr (isOpen_discrete _)⟩)
    fun k hk ↦ by simp [coarsenX_mem_coarsenQN_iff, coarsenY_mem_coarsenQN_iff, hQ, hP, hk,
      show ¬ M ≤ k by omega]

private theorem isClopen_coarsenPN {n M : ℕ} (hM : n ≤ M) :
    IsClopen[coarsenZeroDimTop.{u} n] (coarsenPN.{u} n M) :=
  (show coarsenPN.{u} n M = coarsenSwap.{u} ⁻¹' coarsenQN.{u} n M from by
    ext z; refine coarsen_cases (P := fun w ↦ w ∈ coarsenPN n M ↔ coarsenSwap w ∈ coarsenQN n M)
      ?_ ?_ (fun k ↦ ?_) (fun k ↦ ?_) z <;>
      simp [coarsenPN, coarsenQN, coarsenSwap, coarsenP, coarsenQ, coarsenX, coarsenY]) ▸
    isClopen_coarsenSwap (isClopen_coarsenQN hM)

private theorem isClopen_singleton_coarsenX {n k : ℕ} (hk : n ≤ k) :
    IsClopen[coarsenZeroDimTop.{u} n] {coarsenX.{u} k} :=
  isClopen_coarsenZeroDimTop (isOpen_coarsenCarrier_iff.mpr
    ⟨(OnePoint.isOpen_iff_of_notMem (by simp [coarsenX])).mpr (isOpen_discrete _),
      (OnePoint.isOpen_iff_of_notMem (by simp [coarsenX])).mpr (isOpen_discrete _)⟩)
    (isOpen_coarsenCarrier_iff.mpr
      ⟨(OnePoint.isOpen_iff_of_mem (by simp [coarsenX])).mpr ⟨isClosed_discrete _,
          ((Set.finite_singleton k).subset fun j hj ↦
            Set.mem_singleton_iff.mpr (by simpa [coarsenX] using hj)).isCompact⟩,
        (OnePoint.isOpen_iff_of_mem (by simp [coarsenX])).mpr ⟨isClosed_discrete _,
          (Set.finite_empty.subset fun j hj ↦ by simp [coarsenX] at hj).isCompact⟩⟩)
    fun j hj ↦ by simp [coarsenX, coarsenP, coarsenQ, coarsenY, show j ≠ k by omega]

private theorem isClopen_singleton_coarsenY {n k : ℕ} (hk : n ≤ k) :
    IsClopen[coarsenZeroDimTop.{u} n] {coarsenY.{u} k} :=
  (show ({coarsenY.{u} k} : Set _) = coarsenSwap.{u} ⁻¹' {coarsenX.{u} k} from by
    ext z; refine coarsen_cases (P := fun w ↦ w = coarsenY k ↔ coarsenSwap w = coarsenX k)
      ?_ ?_ (fun j ↦ ?_) (fun j ↦ ?_) z <;>
      simp [coarsenSwap, coarsenP, coarsenQ, coarsenX, coarsenY]) ▸
    isClopen_coarsenSwap (isClopen_singleton_coarsenX hk)

private theorem exists_nat_ge_mem_onePoint {V : Set (OnePoint ℕ)} (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ V) (n : ℕ) : ∃ M ≥ n, ∀ m ≥ M, (m : OnePoint ℕ) ∈ V := by
  have hfin : ((((↑) : ℕ → OnePoint ℕ) ⁻¹' V)ᶜ).Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hinf).mp hV).2
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨max n (N + 1), le_max_left _ _, fun m hm ↦ by by_contra hnot; have := hN hnot; omega⟩

/-- Each stage `WithTopology CoarsenZeroDimCarrier (coarsenZeroDimTop n)` is zero-dimensional. -/
theorem zeroDimensionalSpace_coarsenZeroDimTop (n : ℕ) :
    ZeroDimensionalSpace (WithTopology CoarsenZeroDimCarrier.{u} (coarsenZeroDimTop.{u} n)) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]; intro z; rw [Filter.hasBasis_iff]; intro U
  refine ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ Filter.mem_of_superset (hV.1.isOpen.mem_nhds hV.2) hVU⟩
  obtain ⟨W, hWU, hWopen, hzW⟩ := mem_nhds_iff.mp hU
  let W₀ := WithTopology.toTopology (coarsenZeroDimTop n) ⁻¹' W
  have hW₀ := (WithTopology.isOpen_iff (coarsenZeroDimTop.{u} n)).mp hWopen
  have hP (hp : coarsenP ∈ W₀) : ∃ M ≥ n, coarsenPN.{u} n M ⊆ W₀ :=
    let ⟨M, hMn, hM⟩ := exists_nat_ge_mem_onePoint
      (hW₀.1.preimage (continuous_uliftUp.comp continuous_inl)) hp n
    ⟨M, hMn, fun _ h ↦ by rcases h with rfl | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
                          exacts [hp, (hW₀.2 j hj).2.mpr hp, hM m hm]⟩
  have hQ (hq : coarsenQ ∈ W₀) : ∃ M ≥ n, coarsenQN.{u} n M ⊆ W₀ :=
    let ⟨M, hMn, hM⟩ := exists_nat_ge_mem_onePoint
      (hW₀.1.preimage (continuous_uliftUp.comp continuous_inr)) hq n
    ⟨M, hMn, fun _ h ↦ by rcases h with rfl | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
                          exacts [hq, (hW₀.2 j hj).1.mpr hq, hM m hm]⟩
  obtain ⟨V₀, hV₀cl, hzV₀, hV₀W₀⟩ := coarsen_cases
    (P := fun w ↦ w ∈ W₀ → ∃ V₀, IsClopen[coarsenZeroDimTop.{u} n] V₀ ∧ w ∈ V₀ ∧ V₀ ⊆ W₀)
    (fun hp ↦ let ⟨M, hMn, hM⟩ := hP hp; ⟨coarsenPN n M, isClopen_coarsenPN hMn, Or.inl rfl, hM⟩)
    (fun hq ↦ let ⟨M, hMn, hM⟩ := hQ hq; ⟨coarsenQN n M, isClopen_coarsenQN hMn, Or.inl rfl, hM⟩)
    (fun k hxk ↦ if hkn : k < n then let ⟨M, hMn, hM⟩ := hQ ((hW₀.2 k hkn).1.mp hxk)
        ⟨coarsenQN n M, isClopen_coarsenQN hMn, Or.inr (Or.inl ⟨k, hkn, rfl⟩), hM⟩
      else ⟨{coarsenX k}, isClopen_singleton_coarsenX (Nat.le_of_not_lt hkn), rfl, by simpa⟩)
    (fun k hyk ↦ if hkn : k < n then let ⟨M, hMn, hM⟩ := hP ((hW₀.2 k hkn).2.mp hyk)
        ⟨coarsenPN n M, isClopen_coarsenPN hMn, Or.inr (Or.inl ⟨k, hkn, rfl⟩), hM⟩
      else ⟨{coarsenY k}, isClopen_singleton_coarsenY (Nat.le_of_not_lt hkn), rfl, by simpa⟩)
    z.ofTopology hzW
  exact ⟨WithTopology.ofTopology (t := coarsenZeroDimTop.{u} n) ⁻¹' V₀,
    ⟨⟨⟨(WithTopology.isOpen_iff (t := coarsenZeroDimTop.{u} n)).mpr hV₀cl.1.1⟩,
      (WithTopology.isOpen_iff (t := coarsenZeroDimTop.{u} n)).mpr hV₀cl.2⟩, hzV₀⟩,
    fun _ hw ↦ hWU (hV₀W₀ hw)⟩

/-- The `ω`-chain of zero-dimensional spaces `n ↦ (CoarsenZeroDimCarrier, coarsenZeroDimTop n)`
in `ZeroDimCat.{u}`, connected by identity monomorphisms. -/
def coarsenZeroDimChain : ULift.{u} ℕ ⥤ ZeroDimCat.{u} where
  obj n := ⟨TopCat.of (WithTopology CoarsenZeroDimCarrier.{u} (coarsenZeroDimTop.{u} n.down)),
    isZeroDim_iff.mpr (zeroDimensionalSpace_coarsenZeroDimTop n.down)⟩
  map {m n} h := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun z ↦ WithTopology.toTopology (coarsenZeroDimTop n.down) z.ofTopology,
      continuous_def.mpr fun _ hU ↦ (WithTopology.isOpen_iff (coarsenZeroDimTop.{u} m.down)).mpr
        ⟨((WithTopology.isOpen_iff (coarsenZeroDimTop.{u} n.down)).mp hU).1, fun k hk ↦
          ((WithTopology.isOpen_iff _).mp hU).2 k (hk.trans_le (ULift.down_le.mpr (leOfHom h)))⟩⟩
  map_id _ := isZeroDim.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isZeroDim.hom_ext <| TopCat.ext fun _ ↦ rfl

/-- The supremum topology `⨆ n, coarsenZeroDimTop n.down` is the indiscrete topology `⊤`. -/
theorem iSup_coarsenZeroDimTop_eq_top :
    (⨆ n : ULift.{u} ℕ, coarsenZeroDimTop.{u} n.down) = ⊤ := by
  refine eq_top_iff.mpr fun U hU ↦ ?_; rw [TopologicalSpace.isOpen_top_iff]
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨z, hz⟩
  · exact Or.inl rfl
  · refine Or.inr (Set.eq_univ_iff_forall.mpr ?_); rw [isOpen_iSup_iff] at hU
    have hpq (hp : coarsenP ∈ U) : coarsenQ ∈ U :=
      let ⟨k, _, hk⟩ := exists_nat_ge_mem_onePoint
        ((hU ⟨0⟩).1.preimage (continuous_uliftUp.comp continuous_inl)) hp 0
      ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).1.mp (hk k le_rfl)
    have hqp (hq : coarsenQ ∈ U) : coarsenP ∈ U :=
      let ⟨k, _, hk⟩ := exists_nat_ge_mem_onePoint
        ((hU ⟨0⟩).1.preimage (continuous_uliftUp.comp continuous_inr)) hq 0
      ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).2.mp (hk k le_rfl)
    have both : coarsenP ∈ U ∧ coarsenQ ∈ U := coarsen_cases
      (P := fun w ↦ w ∈ U → coarsenP ∈ U ∧ coarsenQ ∈ U)
      (fun hp ↦ ⟨hp, hpq hp⟩) (fun hq ↦ ⟨hqp hq, hq⟩)
      (fun k hxk ↦ let hq := ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).1.mp hxk; ⟨hqp hq, hq⟩)
      (fun k hyk ↦ let hp := ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).2.mp hyk; ⟨hp, hpq hp⟩)
      z hz
    exact coarsen_cases both.1 both.2
      (fun k ↦ ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).1.mpr both.2)
      (fun k ↦ ((hU ⟨k + 1⟩).2 k (Nat.lt_succ_self k)).2.mpr both.1)

private noncomputable def isColimitCoarsenZeroDimTopCocone : IsColimit
    ({ pt := TopCat.of (WithTopology CoarsenZeroDimCarrier.{u} ⊤)
       ι := { app := fun _ ↦ TopCat.ofHom
                ⟨fun z ↦ WithTopology.toTopology ⊤ z.ofTopology, continuous_of_indiscreteTopology⟩
              naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } } :
      Cocone (coarsenZeroDimChain.{u} ⋙ isZeroDim.{u}.ι)) := by
  refine topCatIsColimitOfFilteredBijective _
    (fun x ↦ ⟨⟨0⟩, WithTopology.toTopology _ x.ofTopology, rfl⟩)
    (fun n _ _ hxy ↦ ⟨n, 𝟙 n, by
      dsimp; exact WithTopology.ext (congrArg (WithTopology.ofTopology (t := ⊤)) hxy)⟩)
    fun U hU ↦ ?_
  have hU' : (⨆ n : ULift.{u} ℕ, coarsenZeroDimTop.{u} n.down).IsOpen
      (WithTopology.toTopology ⊤ ⁻¹' U) := isOpen_iSup_iff.mpr fun n ↦
    (WithTopology.isOpen_iff (coarsenZeroDimTop.{u} n.down)).mp (hU n)
  rw [iSup_coarsenZeroDimTop_eq_top] at hU'; exact (WithTopology.isOpen_iff (t := ⊤)).mpr hU'

/-- Neither the two-point indiscrete space `T` nor (when in `P`) the Sierpiński space `S` is
finitely small with respect to monomorphisms in any full subcategory `P` of `TopCat.{u}`
satisfying `isIndiscrete ≤ P` and `isZeroDim ≤ P`. -/
theorem not_isFinitelySmallWRT_monomorphisms_twoPtIndiscrete {P : ObjectProperty TopCat.{u}}
    (hInd : isIndiscrete.{u} ≤ P) (hZD : isZeroDim.{u} ≤ P) :
    (∀ (hT : P (TopCat.of (WithTopology (ULift.{u} Bool) ⊤))),
      ¬ IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms P.FullSubcategory)
        ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤), hT⟩) ∧
    (∀ (hS : P (TopCat.of (ULift.{u} Prop))),
      ¬ IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms P.FullSubcategory)
        ⟨TopCat.of (ULift.{u} Prop), hS⟩) := by
  let D : ULift.{u} ℕ ⥤ P.FullSubcategory :=
    { obj := fun n ↦ ⟨(coarsenZeroDimChain.{u}.obj n).obj,
        hZD _ (coarsenZeroDimChain.{u}.obj n).property⟩
      map := fun {m n} u ↦ ObjectProperty.homMk (coarsenZeroDimChain.{u}.map u).hom
      map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hD_mono : DiagramIn (MorphismProperty.monomorphisms P.FullSubcategory) D :=
    diagramIn_iff.mpr fun {m n} u ↦ mono_of_injective _ fun _ _ h ↦ WithTopology.ext
      (congrArg (WithTopology.ofTopology (t := coarsenZeroDimTop.{u} n.down)) h)
  let cTop : Cocone (D ⋙ P.ι) :=
    { pt := TopCat.of (WithTopology CoarsenZeroDimCarrier.{u} ⊤)
      ι := { app := fun _ ↦ TopCat.ofHom
               ⟨fun z ↦ WithTopology.toTopology ⊤ z.ofTopology, continuous_of_indiscreteTopology⟩
             naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  let c := liftSubcatCoconeBijective D cTop (hInd _ (isIndiscrete_iff.mpr inferInstance))
  have hc := isColimitOfMapCoconeBijective (c := c) isColimitCoarsenZeroDimTopCocone.{u}
  refine ⟨fun hT hSmall ↦ ?_, fun hS hSmall ↦ ?_⟩
  · let f : ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤), hT⟩ ⟶ c.pt := ObjectProperty.homMk <|
      TopCat.ofHom ⟨fun b ↦ WithTopology.toTopology ⊤
        (if b.ofTopology.down then coarsenQ else coarsenP), continuous_of_indiscreteTopology⟩
    obtain ⟨n, g, hg⟩ :=
      (isFinitelySmallWRT_iff.mp hSmall (ULift.{u} ℕ) D hD_mono c hc).exists_hom f
    have hg_at (b : Bool) : (g.hom (WithTopology.toTopology ⊤ (ULift.up b))).ofTopology =
        if b then coarsenQ else coarsenP := congrArg (@WithTopology.ofTopology _ ⊤)
      (congr(($hg).hom (WithTopology.toTopology ⊤ (ULift.up b))))
    have hQ : IsOpen (WithTopology.ofTopology (t := coarsenZeroDimTop.{u} n.down) ⁻¹'
        coarsenQN n.down n.down) := (WithTopology.isOpen_iff _).mpr (isClopen_coarsenQN le_rfl).2
    refine not_isOpen_sep_indiscrete (hQ.preimage g.hom.hom.continuous)
      (a := WithTopology.toTopology ⊤ (ULift.up true))
      (b := WithTopology.toTopology ⊤ (ULift.up false)) ?_ ?_
    · change (g.hom _).ofTopology ∈ coarsenQN.{u} n.down n.down; rw [hg_at true]; exact Or.inl rfl
    · change (g.hom _).ofTopology ∉ coarsenQN.{u} n.down n.down
      rw [hg_at false]; exact coarsenP_notMem_coarsenQN _ _
  · classical
    let f : ⟨TopCat.of (ULift.{u} Prop), hS⟩ ⟶ c.pt := ObjectProperty.homMk <| TopCat.ofHom
      ⟨fun p ↦ WithTopology.toTopology ⊤ (if p.down then coarsenQ else coarsenP),
        continuous_of_indiscreteTopology⟩
    obtain ⟨n, g, hg⟩ :=
      (isFinitelySmallWRT_iff.mp hSmall (ULift.{u} ℕ) D hD_mono c hc).exists_hom f
    have hPn : IsOpen (WithTopology.ofTopology (t := coarsenZeroDimTop.{u} n.down) ⁻¹'
        coarsenPN n.down n.down) := (WithTopology.isOpen_iff _).mpr (isClopen_coarsenPN le_rfl).2
    have hpre : g.hom ⁻¹' (WithTopology.ofTopology (t := coarsenZeroDimTop.{u} n.down) ⁻¹'
        coarsenPN.{u} n.down n.down) = {ULift.up False} := by
      ext ⟨p⟩
      have hg_at : (g.hom (ULift.up p)).ofTopology = if p then coarsenQ else coarsenP :=
        congrArg (@WithTopology.ofTopology _ ⊤) (congr(($hg).hom (ULift.up p)))
      change (g.hom (ULift.up p)).ofTopology ∈ coarsenPN n.down n.down ↔ _
      rw [hg_at]; by_cases hp : p
      · simp only [hp, ite_true]; refine iff_of_false ?_ (by simp)
        rintro (h | ⟨j, _, h⟩ | ⟨m, _, h⟩) <;> simp [coarsenP, coarsenQ, coarsenX, coarsenY] at h
      · simp only [hp, ite_false]; exact iff_of_true (Or.inl rfl) (by simp)
    exact not_isOpen_singleton_false_sierpinski (hpre ▸ hPn.preimage g.hom.hom.continuous)

/-- **Unconditional sufficiency for finite discrete spaces** (`main.tex:1036`): if
`isIndiscrete.{u} ≤ P`, then every finite discrete space in `P` is finitely generated (and hence
finitely small w.r.t. monomorphisms). -/
theorem isFinitelyGeneratedObj_of_finite_discrete_of_isIndiscrete_le
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hInd : isIndiscrete.{u} ≤ P) (X : P.FullSubcategory)
    [Finite X.obj] [DiscreteTopology X.obj] : IsFinitelyGeneratedObj.{u} X := by
  rw [isFinitelyGeneratedObj_iff, isFinitelyGeneratedWRT_iff]; intro I _ _ _ D hD c hc
  let c₀ := colimit.cocone (D ⋙ P.ι); let hc₀ := colimit.isColimit (D ⋙ P.ι)
  let η := (reflectorAdjunction P.ι).unit.app c₀.pt
  have hη := (isIndiscrete_le_iff_forall_bijective_unit P).mp hInd c₀.pt
  have hD_top : DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (D ⋙ P.ι) :=
    diagramIn_iff.mpr fun _ _ u ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
      (TopCat.mono_iff_injective _).mpr <| by
        have : Mono (D.map u) := (MorphismProperty.monomorphisms.iff _).mp (diagramIn_iff.mp hD u)
        exact mono_imp_injective_of_reflective (D.map u)
  exact preservesColimitFactorization_of_finite_inj hc₀
    (hc.coconePointUniqueUpToIso (isColimitReflectorCocone D hc₀))
    (fun i ↦ hc.comp_coconePointUniqueUpToIso_hom _ i) (Equiv.ofBijective η hη) (fun _ _ ↦ rfl)
    (fun i ↦ (TopCat.mono_iff_injective _).mp <| (MorphismProperty.monomorphisms.iff _).mp <|
      (isClosedUnderDirectedColimits_iff.mp
        isClosedUnderDirectedColimits_monomorphisms_topCat I (D ⋙ P.ι) hD_top c₀ hc₀).1 i)
    fun _ _ _ _ ↦ continuous_of_discreteTopology

/-- **Theorem 7.5 (continuous-chain companion)**: under the same hypotheses as Theorem 7.5,
an object `X` is finitely small with respect to monomorphisms in `P.FullSubcategory` if and only
if `X.obj` is finite and discrete. -/
theorem isFinitelySmallWRT_monomorphisms_iff_finite_discrete_of_nontrivial
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hInd : isIndiscrete.{u} ≤ P) (hW : ∃ W : TopCat.{u}, P W ∧ ¬ IndiscreteTopology W)
    (X : P.FullSubcategory) :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms P.FullSubcategory) X ↔
      Finite X.obj ∧ DiscreteTopology X.obj := by
  refine ⟨fun hSmall ↦ ?_, fun ⟨_, _⟩ ↦
    (isFinitelyGeneratedObj_iff.mp
      (isFinitelyGeneratedObj_of_finite_discrete_of_isIndiscrete_le hInd X)).isFinitelySmallWRT⟩
  have hfin := finite_of_isFinitelySmallWRT_embeddings_aux hInd
    (hSmall.antitone (subcatEmbeddings_le_monomorphisms P))
  refine ⟨hfin, ?_⟩; by_contra hnotDisc
  have hnotT1 : ¬ T1Space X.obj := fun _ ↦ hnotDisc Finite.instDiscreteTopology
  obtain ⟨hNotT, hNotS⟩ := not_isFinitelySmallWRT_monomorphisms_twoPtIndiscrete hInd
    (isZeroDim_le_of_nontrivialTopology_mem hInd hW)
  by_cases hR0 : R0Space X.obj
  · have hnotT0 : ¬ T0Space X.obj := fun _ ↦ hnotT1 (t1Space_iff_t0Space_and_r0Space.mpr ⟨‹_›, hR0⟩)
    rw [t0Space_iff_inseparable] at hnotT0; push Not at hnotT0
    obtain ⟨a, b, hab, hne⟩ := hnotT0
    obtain ⟨s, r, hsr⟩ := exists_retract_twoPtIndiscrete_of_inseparable hab hne
    exact hNotT (hInd _ (isIndiscrete_iff.mpr inferInstance)) (hSmall.of_retract
      (ObjectProperty.homMk s : ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤), _⟩ ⟶ X)
      (ObjectProperty.homMk r) (P.hom_ext hsr))
  · obtain ⟨s, r, hsr⟩ := exists_retract_sierpinski_of_not_r0Space hR0
    exact hNotS (prop_of_retract_bijective s r hsr X.property)
      (hSmall.of_retract (ObjectProperty.homMk s : ⟨TopCat.of (ULift.{u} Prop), _⟩ ⟶ X)
        (ObjectProperty.homMk r) (P.hom_ext hsr))

/-- **Theorem 7.5** (`main.tex:1031-1049`): in any isomorphism-closed full reflective subcategory
`P` of `TopCat.{u}` containing all indiscrete spaces and at least one non-indiscrete space, an
object `X` is finitely generated if and only if `X.obj` is finite and discrete. -/
theorem isFinitelyGeneratedObj_iff_finite_discrete_of_nontrivial
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hInd : isIndiscrete.{u} ≤ P) (hW : ∃ W : TopCat.{u}, P W ∧ ¬ IndiscreteTopology W)
    (X : P.FullSubcategory) :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj ∧ DiscreteTopology X.obj :=
  ⟨fun hfg ↦ (isFinitelySmallWRT_monomorphisms_iff_finite_discrete_of_nontrivial hInd hW X).mp
      (isFinitelyGeneratedObj_iff.mp hfg).isFinitelySmallWRT,
    fun ⟨_, _⟩ ↦ isFinitelyGeneratedObj_of_finite_discrete_of_isIndiscrete_le hInd X⟩

end Theorem75

/-! ### Section 7.2c: Corollary 7.6 — Unconditional Halves, `ZeroDimCat` Counterexample & Repair -/

section Corollary76

/-- **Corollary 7.6 (unconditional finiteness, chain form)**: if `isIndiscrete.{u} ≤ P`, every
object of `P.FullSubcategory` finitely small with respect to embeddings is finite. -/
theorem finite_of_isFinitelySmallWRT_embeddings_of_isIndiscrete_le
    {P : ObjectProperty TopCat.{u}} (hInd : isIndiscrete.{u} ≤ P) {X : P.FullSubcategory}
    (hSmall : IsFinitelySmallWRT.{u} (subcatEmbeddings P) X) : Finite X.obj :=
  finite_of_isFinitelySmallWRT_embeddings_aux hInd hSmall

/-- **Corollary 7.6 (unconditional finiteness, directed form)**: if `isIndiscrete.{u} ≤ P`, every
object of `P.FullSubcategory` finitely generated with respect to embeddings is finite. -/
theorem finite_of_isFinitelyGeneratedWRT_embeddings_of_isIndiscrete_le
    {P : ObjectProperty TopCat.{u}} (hInd : isIndiscrete.{u} ≤ P) {X : P.FullSubcategory}
    (hfg : IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X) : Finite X.obj :=
  finite_of_isFinitelySmallWRT_embeddings_aux hInd hfg.isFinitelySmallWRT

/-- **Corollary 7.6 (unconditional discrete sufficiency)**: if `isIndiscrete.{u} ≤ P`, every
finite discrete space in `P.FullSubcategory` is finitely generated with respect to embeddings. -/
theorem isFinitelyGeneratedWRT_embeddings_of_finite_discrete_of_isIndiscrete_le
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hInd : isIndiscrete.{u} ≤ P) (X : P.FullSubcategory)
    [Finite X.obj] [DiscreteTopology X.obj] :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X :=
  (isFinitelyGeneratedObj_iff.mp
    (isFinitelyGeneratedObj_of_finite_discrete_of_isIndiscrete_le hInd X)).antitone
    (subcatEmbeddings_le_monomorphisms P)

private structure ZeroDimIccIdx : Type u where
  subset : ULift.{u} (Set (Set.Icc (0 : ℝ) 1))
  countable : subset.down.Countable
  mem_zero : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ subset.down
  mem_one : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ subset.down

private instance instPartialOrderZeroDimIccIdx : PartialOrder ZeroDimIccIdx.{u} where
  le A B := A.subset.down ⊆ B.subset.down
  le_refl _ := Set.Subset.rfl; le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := by
    cases ‹ZeroDimIccIdx›; cases ‹ZeroDimIccIdx›; congr 1; exact ULift.ext (h₁.antisymm h₂)

private instance instIsDirectedZeroDimIccIdx : IsDirected ZeroDimIccIdx.{u} (· ≤ ·) :=
  ⟨fun A B ↦ ⟨⟨ULift.up (A.subset.down ∪ B.subset.down), A.countable.union B.countable,
    Or.inl A.mem_zero, Or.inl A.mem_one⟩, Set.subset_union_left, Set.subset_union_right⟩⟩

private instance instNonemptyZeroDimIccIdx : Nonempty ZeroDimIccIdx.{u} :=
  ⟨⟨ULift.up ({⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩}),
    (Set.toFinite _).countable, by simp, by simp⟩⟩

private theorem zeroDimensionalSpace_ulift_of_zeroDimensionalSpace {α : Type*}
    [TopologicalSpace α] [ZeroDimensionalSpace α] : ZeroDimensionalSpace (ULift.{u} α) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (Homeomorph.ulift.isInducing.isTopologicalBasis isTopologicalBasis_isClopen)
  rintro _ ⟨_, hs, rfl⟩; exact hs.preimage continuous_uliftDown

/-- **Corollary 7.6 counterexample (`ZeroDimCat.{u}`, for `README.md#formalization-notes`)**:
`isZeroDim.{u}` is an
isomorphism-closed full reflective subcategory of `TopCat.{u}` containing
`TopCat.of (ULift.{u} Bool)` and satisfying `isIndiscrete.{u} ≤ isZeroDim.{u}`, yet the finite
two-point indiscrete space `TopCat.of (WithTopology (ULift.{u} Bool) ⊤)` in `ZeroDimCat.{u}` is
NOT finitely generated with respect to embeddings. -/
theorem not_isFinitelyGeneratedWRT_embeddings_twoPtIndiscrete_zeroDimCat :
    let T : ZeroDimCat.{u} :=
      ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤),
        isIndiscrete_le_isZeroDim _ (isIndiscrete_iff.mpr inferInstance)⟩
    Finite T.obj ∧ ¬ IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isZeroDim.{u}) T := by
  let T : ZeroDimCat.{u} := ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤),
    isIndiscrete_le_isZeroDim _ (isIndiscrete_iff.mpr inferInstance)⟩
  refine ⟨inferInstance, fun hfg ↦ ?_⟩; let I01 := Set.Icc (0 : ℝ) 1
  let pt0 : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let pt1 : I01 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let D : ZeroDimIccIdx.{u} ⥤ ZeroDimCat.{u} :=
    { obj := fun A ↦ have := A.countable.zeroDimensionalSpace
        ⟨TopCat.of (ULift.{u} A.subset.down),
          isZeroDim_iff.mpr zeroDimensionalSpace_ulift_of_zeroDimensionalSpace⟩
      map := fun {A B} h ↦ have hab : A ≤ B := leOfHom h
        ObjectProperty.homMk <| TopCat.ofHom ⟨fun x ↦ ULift.up ⟨x.down.1, hab x.down.2⟩,
          continuous_uliftUp.comp ((continuous_inclusion hab).comp continuous_uliftDown)⟩
      map_id := fun _ ↦ isZeroDim.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ isZeroDim.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hD_emb : DiagramIn (subcatEmbeddings isZeroDim.{u}) D := diagramIn_iff.mpr fun {A B} u ↦
    have hab : A ≤ B := leOfHom u
    subcatEmbeddings_iff.mpr <| Homeomorph.ulift.symm.isEmbedding.comp
      ((Topology.IsEmbedding.inclusion hab).comp Homeomorph.ulift.isEmbedding)
  let Z := TopCat.of (ULift.{u} I01)
  let c₀ : Cocone (D ⋙ isZeroDim.{u}.ι) :=
    { pt := Z
      ι := { app := fun _ ↦ TopCat.ofHom ⟨fun x ↦ ULift.up x.down.1,
               continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)⟩
             naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  have hc₀ : IsColimit c₀ := topCatIsColimitOfFilteredBijective c₀
    (fun x ↦ ⟨⟨ULift.up {pt0, pt1, x.down}, (Set.toFinite _).countable, by simp [pt0],
      by simp [pt1]⟩, ULift.up ⟨x.down, by simp⟩, rfl⟩)
    (fun A _ _ hxy ↦ ⟨A, 𝟙 A, ULift.ext (Subtype.ext (congrArg (fun z : Z ↦ z.down) hxy))⟩)
    fun U hU ↦ by
      rw [← Homeomorph.ulift.symm.isOpen_preimage, ← isClosed_compl_iff]
      have : FirstCountableTopology I01 := inferInstance; rw [← isSeqClosed_iff_isClosed]
      intro u l hu hl
      let A : ZeroDimIccIdx.{u} := ⟨ULift.up ({pt0, pt1, l} ∪ Set.range u),
        (Set.toFinite _).countable.union (Set.countable_range u),
        Or.inl (by simp [pt0]), Or.inl (by simp [pt1])⟩
      exact ((hU A).preimage continuous_uliftUp).isClosed_compl.mem_of_tendsto
        (f := fun n ↦ (⟨u n, Or.inr ⟨n, rfl⟩⟩ : A.subset.down))
        (x := ⟨l, Or.inl (Or.inr (Or.inr rfl))⟩)
        (tendsto_subtype_rng.mpr hl) (Filter.Eventually.of_forall fun n ↦ hu n)
  let c := reflectorCocone D c₀; let hc := isColimitReflectorCocone D hc₀
  let η := (reflectorAdjunction isZeroDim.{u}.ι).unit.app Z
  have hη : Function.Bijective η :=
    (isIndiscrete_le_iff_forall_bijective_unit isZeroDim.{u}).mp isIndiscrete_le_isZeroDim Z
  have hRInd : IndiscreteTopology c.pt.obj := by
    have : ConnectedSpace I01 := Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hconnZ : ConnectedSpace ((𝟭 TopCat).obj Z) :=
      Homeomorph.ulift.symm.surjective.connectedSpace continuous_uliftUp
    have : ZeroDimensionalSpace c.pt.obj := isZeroDim_iff.mp c.pt.property
    refine ⟨eq_top_iff.mpr fun V hV ↦ ?_⟩; rw [TopologicalSpace.isOpen_top_iff]
    rcases Set.eq_empty_or_nonempty V with rfl | ⟨y, hy⟩
    · exact Or.inl rfl
    · obtain ⟨W, hWcl, hyW, hWV⟩ := exists_isClopen_mem_of_isOpen hV hy
      rcases (@isClopen_iff _ _ hconnZ.toPreconnectedSpace _).mp
          (hWcl.preimage η.hom.continuous) with h | h
      · exfalso; obtain ⟨z, rfl⟩ := hη.2 y; exact (Set.ext_iff.mp h z).mp hyW
      · exact Or.inr <| Set.eq_univ_of_forall fun w ↦ hWV <| by
          obtain ⟨z, rfl⟩ := hη.2 w; exact (Set.ext_iff.mp h z).mpr (Set.mem_univ z)
  let f : T ⟶ c.pt := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun b ↦ η (ULift.up (if b.ofTopology.down then pt1 else pt0)),
      @continuous_of_indiscreteTopology _ _ _ _ hRInd _⟩
  obtain ⟨A, g, hg⟩ := (isFinitelyGeneratedWRT_iff.mp hfg ZeroDimIccIdx D hD_emb c hc).exists_hom f
  have hne : g.hom (WithTopology.toTopology ⊤ (ULift.up false)) ≠
      g.hom (WithTopology.toTopology ⊤ (ULift.up true)) := fun h ↦ by
    have h0 : (g.hom (WithTopology.toTopology ⊤ (ULift.up false))).down.1 = pt0 := congrArg
      (fun z : Z ↦ z.down) (hη.1 (congr(($hg).hom (WithTopology.toTopology ⊤ (ULift.up false)))))
    have h1 : (g.hom (WithTopology.toTopology ⊤ (ULift.up true))).down.1 = pt1 := congrArg
      (fun z : Z ↦ z.down) (hη.1 (congr(($hg).hom (WithTopology.toTopology ⊤ (ULift.up true)))))
    have hval := congrArg (fun z : (D.obj A).obj ↦ z.down.1) h
    rw [h0, h1] at hval; exact absurd (congrArg Subtype.val hval) zero_ne_one
  have : T2Space ((D.obj A).obj) := inferInstance
  exact not_isOpen_sep_indiscrete (isClosed_singleton.isOpen_compl.preimage g.hom.hom.continuous)
    (a := WithTopology.toTopology ⊤ (ULift.up true))
    (b := WithTopology.toTopology ⊤ (ULift.up false)) hne.symm (fun h ↦ h rfl)

/-- **Literal disproof of Corollary 7.6** (`main.tex:1054-1056`): it is false that every
isomorphism-closed full reflective subcategory `P` of `TopCat.{u}` containing
`TopCat.of (ULift.{u} Bool)` and all indiscrete spaces has finite spaces as its objects finitely
generated with respect to embeddings. -/
theorem not_forall_isFinitelyGeneratedWRT_embeddings_iff_finite_of_isIndiscrete_le :
    ¬ ∀ (P : ObjectProperty TopCat.{u}) [Reflective P.ι] [P.IsClosedUnderIsomorphisms],
      P (TopCat.of (ULift.{u} Bool)) → isIndiscrete.{u} ≤ P →
        ∀ X : P.FullSubcategory,
          IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ Finite X.obj := by
  intro h
  let T : ZeroDimCat.{u} := ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤),
    isIndiscrete_le_isZeroDim _ (isIndiscrete_iff.mpr inferInstance)⟩
  obtain ⟨hfin, hnot⟩ := not_isFinitelyGeneratedWRT_embeddings_twoPtIndiscrete_zeroDimCat.{u}
  exact hnot ((h isZeroDim.{u} (isZeroDim_iff.mpr inferInstance) isIndiscrete_le_isZeroDim
    T).mpr hfin)

/-- **Standing-hypothesis non-vacuity witness for Section 7.2 (`ZeroDimCat.{u}`)**:
`isZeroDim.{u}` is an isomorphism-closed proper full reflective subcategory of `TopCat.{u}`
containing `TopCat.of (ULift.{u} Bool)`, all indiscrete spaces, and a non-indiscrete space. -/
theorem nonvacuity_zeroDimCat_sec72 :
    isZeroDim.{u} (TopCat.of (ULift.{u} Bool)) ∧ isIndiscrete.{u} ≤ isZeroDim.{u} ∧
      (∃ W : TopCat.{u}, isZeroDim.{u} W ∧ ¬ IndiscreteTopology W) ∧ isZeroDim.{u} < ⊤ := by
  have hW : ¬ IndiscreteTopology (TopCat.of (ULift.{u} Bool)) := fun h ↦ by
    have : IndiscreteTopology (ULift.{u} Bool) := h
    have h0 := (IndiscreteTopology.isOpen_iff ({ULift.up.{u} true} : Set _)).mp (isOpen_discrete _)
    rcases h0 with h0 | h0
    · exact Set.notMem_empty _ (h0 ▸ Set.mem_singleton (ULift.up.{u} true))
    · exact Bool.false_ne_true <| ULift.up.inj <|
        Set.mem_singleton_iff.mp (h0 ▸ Set.mem_univ (ULift.up.{u} false))
  refine ⟨isZeroDim_iff.mpr inferInstance, isIndiscrete_le_isZeroDim,
    ⟨TopCat.of (ULift.{u} Bool), isZeroDim_iff.mpr inferInstance, hW⟩,
    lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  let Z := TopCat.of (ULift.{u} (Set.Icc (0 : ℝ) 1))
  have : ZeroDimensionalSpace Z :=
    isZeroDim_iff.mp (htop.symm ▸ (trivial : (⊤ : ObjectProperty TopCat.{u}) Z))
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hconn : ConnectedSpace Z :=
    Homeomorph.ulift.symm.surjective.connectedSpace continuous_uliftUp
  let U : Set Z := {z | z.down.1 < 1 / 2}
  have hU : IsOpen U :=
    isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const
  obtain ⟨W, hWcl, h0W, hWU⟩ := exists_isClopen_mem_of_isOpen hU
    (show (ULift.up ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Z) ∈ U by
      change (0 : ℝ) < 1 / 2; norm_num)
  rcases (@isClopen_iff _ _ hconn.toPreconnectedSpace _).mp hWcl with rfl | rfl
  · exact h0W
  · exact absurd (hWU (Set.mem_univ (ULift.up ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩)))
      (fun h ↦ by change (1 : ℝ) < 1 / 2 at h; norm_num at h)

/-- **Sufficient condition for Corollary 7.6**: whenever `P : ObjectProperty TopCat.{u}`
satisfies `isIndiscrete.{u} ≤ P` and is closed in `TopCat.{u}` under colimits of directed
diagrams of embeddings, the objects finitely generated with respect to embeddings in
`P.FullSubcategory` are precisely the finite spaces. -/
theorem isFinitelyGeneratedWRT_embeddings_iff_finite_of_colimit_closed
    {P : ObjectProperty TopCat.{u}} (hInd : isIndiscrete.{u} ≤ P)
    (hColim : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (subcatEmbeddings P) D →
        ∀ (c : Cocone (D ⋙ P.ι)), IsColimit c → P c.pt)
    (X : P.FullSubcategory) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ Finite X.obj := by
  refine ⟨finite_of_isFinitelyGeneratedWRT_embeddings_of_isIndiscrete_le hInd, fun hfin ↦ ?_⟩
  have : Finite X.obj := hfin; rw [isFinitelyGeneratedWRT_iff]; intro I _ _ _ D hD c hc
  let c₀ := colimit.cocone (D ⋙ P.ι); let hc₀ := colimit.isColimit (D ⋙ P.ι)
  have hEmb₀ := fun i ↦ isEmbedding_colimit_ι_of_directed (diagramIn_iff.mpr fun _ _ u ↦
    (TopCat.isEmbedding_iff _).mpr <| subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u)) hc₀ i
  let c₀' := liftSubcatCoconeBijective D c₀ (hColim I D hD c₀ hc₀)
  let hc₀' := isColimitOfMapCoconeBijective (c := c₀') hc₀
  exact preservesColimitFactorization_of_finite_inj hc₀ (hc.coconePointUniqueUpToIso hc₀')
    (fun i ↦ hc.comp_coconePointUniqueUpToIso_hom hc₀' i) (Equiv.refl _) (fun _ _ ↦ rfl)
    (fun i ↦ (hEmb₀ i).injective) fun f i₀ _ hg₀ ↦ (hEmb₀ i₀).continuous_iff.mpr
      (hg₀.symm ▸ (f ≫ (hc.coconePointUniqueUpToIso hc₀').hom).hom.hom.continuous)

/-- **Sharp repaired equivalence for Corollary 7.6**: if `isIndiscrete.{u} ≤ P`, then all
finite spaces in `P.FullSubcategory` are finitely generated with respect to embeddings if and only
if the two-point indiscrete space `TopCat.of (WithTopology (ULift.{u} Bool) ⊤)` is finitely
generated with respect to embeddings. -/
theorem forall_isFinitelyGeneratedWRT_embeddings_iff_finite_iff_twoPtIndiscrete
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hInd : isIndiscrete.{u} ≤ P) :
    (∀ X : P.FullSubcategory, IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ Finite X.obj) ↔
      IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P)
        ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤),
          hInd _ (isIndiscrete_iff.mpr inferInstance)⟩ := by
  let T : P.FullSubcategory :=
    ⟨TopCat.of (WithTopology (ULift.{u} Bool) ⊤), hInd _ (isIndiscrete_iff.mpr inferInstance)⟩
  refine ⟨fun h ↦ (h T).mpr inferInstance, fun hT X ↦
    ⟨finite_of_isFinitelyGeneratedWRT_embeddings_of_isIndiscrete_le hInd, fun hfin ↦ ?_⟩⟩
  have : Finite X.obj := hfin
  by_cases hS : P (TopCat.of (ULift.{u} Prop))
  · have hPtop := eq_top_of_sierpinski_mem_of_isIndiscrete_le hInd hS
    exact (isFinitelyGeneratedWRT_embeddings_iff_finite_of_colimit_closed hInd
      (fun _ _ _ _ _ _ _ _ ↦ hPtop.symm ▸ (trivial : (⊤ : ObjectProperty TopCat.{u}) _)) X).mpr
      hfin
  · have : R0Space X.obj := r0Space_of_not_sierpinski_mem hS X.property
    have : AlexandrovDiscrete X.obj := Finite.toAlexandrovDiscrete
    rw [isFinitelyGeneratedWRT_iff]; intro I _ _ _ D hD c hc
    let c₀ := colimit.cocone (D ⋙ P.ι); let hc₀ := colimit.isColimit (D ⋙ P.ι)
    let e := hc.coconePointUniqueUpToIso (isColimitReflectorCocone D hc₀)
    have he_app (i : I) : c.ι.app i ≫ e.hom = (reflectorCocone D c₀).ι.app i :=
      hc.comp_coconePointUniqueUpToIso_hom _ i
    let η := (reflectorAdjunction P.ι).unit.app c₀.pt
    have hη := (isIndiscrete_le_iff_forall_bijective_unit P).mp hInd c₀.pt
    have hEmb₀ := fun i ↦ isEmbedding_colimit_ι_of_directed (diagramIn_iff.mpr fun _ _ u ↦
      (TopCat.isEmbedding_iff _).mpr <| subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u)) hc₀ i
    refine preservesColimitFactorization_of_finite_inj hc₀ e he_app (Equiv.ofBijective η hη)
      (fun _ _ ↦ rfl) (fun i ↦ (hEmb₀ i).injective) fun f i₀ _ hg₀_comp ↦
        (hEmb₀ i₀).continuous_iff.mpr <| hg₀_comp.symm ▸ continuous_def.mpr fun U hU ↦
          isOpen_iff_forall_specializes.mpr fun x y hxy hy ↦ ?_
    let φ : T ⟶ X := ObjectProperty.homMk (mapOfInseparable (specializes_iff_inseparable.mp hxy))
    obtain ⟨j, ψ, hψ⟩ := (isFinitelyGeneratedWRT_iff.mp hT I D hD c hc).exists_hom (φ ≫ f)
    have hψ' := hψ =≫ e.hom; rw [Category.assoc, Category.assoc, he_app j] at hψ'
    have hhφ : Continuous ((fun x ↦ (Equiv.ofBijective η hη).symm (e.hom.hom (f.hom x))) ∘
        φ.hom) := by
      have heq : (fun x ↦ (Equiv.ofBijective η hη).symm (e.hom.hom (f.hom x))) ∘ φ.hom =
          c₀.ι.app j ∘ ψ.hom := funext fun b ↦ (hη.1 <|
        (congr(($hψ').hom b)).trans ((Equiv.ofBijective η hη).apply_symm_apply _).symm).symm
      rw [heq]; exact (c₀.ι.app j).hom.continuous.comp ψ.hom.hom.continuous
    exact ((Inseparable.all (WithTopology.toTopology ⊤ (ULift.up false))
      (WithTopology.toTopology ⊤ (ULift.up true))).specializes.map hhφ).mem_open hU hy

/-- `R0Cat` (`isR0.{u}`) is closed in `TopCat.{u}` under colimits of directed diagrams of
embeddings. -/
theorem isR0_colimit_of_directed_embeddings (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ R0Cat.{u})
    (hD : DiagramIn (subcatEmbeddings isR0.{u}) D) (c : Cocone (D ⋙ isR0.{u}.ι))
    (hc : IsColimit c) : isR0.{u} c.pt := by
  refine isR0_iff.mpr ⟨⟨fun z₁ z₂ hz ↦ ?_⟩⟩
  obtain ⟨k, x₁, x₂, rfl, rfl⟩ := exists_common_stage_pair_bijective hc z₁ z₂
  have hxk : x₁ ⤳ x₂ := (isEmbedding_colimit_ι_of_directed (diagramIn_iff.mpr fun _ _ u ↦
    (TopCat.isEmbedding_iff _).mpr <| subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u))
    hc k).isInducing.specializes_iff.mp hz
  have : R0Space ((D ⋙ isR0.{u}.ι).obj k) := isR0_iff.mp (D.obj k).property
  exact (Specializes.symm hxk).map (c.ι.app k).hom.continuous

/-- Concrete instance of Corollary 7.6: in `R0Cat.{u}`, an object is finitely generated with
respect to embeddings if and only if it is finite. -/
theorem isFinitelyGeneratedWRT_embeddings_r0Cat_iff (X : R0Cat.{u}) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isR0.{u}) X ↔ Finite X.obj :=
  isFinitelyGeneratedWRT_embeddings_iff_finite_of_colimit_closed
    isIndiscrete_le_isR0 (fun I _ _ _ ↦ isR0_colimit_of_directed_embeddings I) X

/-- Concrete instance of Corollary 7.6: in `IndiscreteCat.{u}`, an object is finitely generated
with respect to embeddings if and only if it is finite. -/
theorem isFinitelyGeneratedWRT_embeddings_indiscreteCat_iff (X : IndiscreteCat.{u}) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isIndiscrete.{u}) X ↔ Finite X.obj := by
  refine isFinitelyGeneratedWRT_embeddings_iff_finite_of_colimit_closed le_rfl
    (fun I _ _ _ D _ c hc ↦ isIndiscrete_iff.mpr ⟨eq_top_iff.mpr fun U hU ↦ ?_⟩) X
  rw [TopologicalSpace.isOpen_top_iff]; rcases Set.eq_empty_or_nonempty U with rfl | ⟨z, hz⟩
  · exact Or.inl rfl
  · refine Or.inr (Set.eq_univ_iff_forall.mpr fun w ↦ by_contra fun hw ↦ ?_)
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_common_stage_pair_bijective hc z w
    have : IndiscreteTopology ((D ⋙ isIndiscrete.{u}.ι).obj k) := isIndiscrete_iff.mp (D.obj k).2
    exact not_isOpen_sep_indiscrete (hU.preimage (c.ι.app k).hom.continuous) hz hw

end Corollary76

end BijectiveMain

end Papers.arxiv_2302_00050
