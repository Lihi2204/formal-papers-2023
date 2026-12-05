module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-E. Porst, "The history of the General
   Adjoint Functor Theorem", arXiv:2310.19528, https://arxiv.org/abs/2310.19528. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19528.FreeGroupExample
public import PaperLib.Topology.Algebra.Group.FreeTopological
public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Ultrafilter

/-!
# Topological Universal-Mapping Examples: Stone–Čech and Free Topological Groups

Formalization of the topological universal-mapping examples in Section 1.2 (Tychonoff and Čech's
Stone–Čech compactification) and Section 1.3 (Markov and Kakutani's free topological groups) of
Hans-E. Porst, *The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`), including
their realization as Samuel structures satisfying Axiom `S₃` and direct applications of Samuel's
universal mapping theorem.

## Main declarations

- `Papers.arxiv_2310_19528.stoneCech_isUniversal`,
  `Papers.arxiv_2310_19528.stoneCech_dense_and_bounded_real_extension`,
  `Papers.arxiv_2310_19528.stoneCech_t35_isDenseEmbedding_and_characterization`: universal
  property, Tychonoff–Čech dense-embedding and bounded-real-extension properties, and uniqueness
  characterization of `StoneCech X`.
- `Papers.arxiv_2310_19528.CompHausStruct`,
  `Papers.arxiv_2310_19528.compHausStructureKind`,
  `Papers.arxiv_2310_19528.isTClosed_compHausStructureKind_iff`,
  `Papers.arxiv_2310_19528.closure_compHausStructureKind`,
  `Papers.arxiv_2310_19528.card_closure_le_ultrafilter`,
  `Papers.arxiv_2310_19528.hasSizeBound_compHausStructureKind`,
  `Papers.arxiv_2310_19528.compHausForgetToTopFunctor`,
  `Papers.arxiv_2310_19528.compHaus_universal_via_samuel`: compact Hausdorff spaces as a Samuel
  structure with ultrafilter cardinality bound and Stone–Čech universal arrow via Samuel's theorem.
- `Papers.arxiv_2310_19528.HausTopGrpStruct`,
  `Papers.arxiv_2310_19528.hausTopGrpStructureKind`,
  `Papers.arxiv_2310_19528.isTClosed_hausTopGrpStructureKind_iff`,
  `Papers.arxiv_2310_19528.closure_hausTopGrpStructureKind`,
  `Papers.arxiv_2310_19528.hasSizeBound_hausTopGrpStructureKind`,
  `Papers.arxiv_2310_19528.hausTopGrpStructureKind_not_reflectsIsomorphisms`,
  `Papers.arxiv_2310_19528.hausTopGrpStructureKind_not_createsLimitsOfSize`,
  `Papers.arxiv_2310_19528.hausTopGrpForgetToTopFunctor`,
  `Papers.arxiv_2310_19528.hausTopGrp_universal_via_samuel`,
  `Papers.arxiv_2310_19528.markovFreeTopologicalGroup_isUniversal_and_embedding`: Hausdorff
  topological groups with Kakutani's `max (#X) ℵ₀` bound (a second structure kind satisfying
  Samuel's axioms without reflecting isomorphisms or creating limits), Samuel's construction of
  universal Hausdorff topological groups, and identification with `MarkovFreeTopologicalGroup`.

## Source correspondence

Anchored to `main.tex`:
- Section 1.2, The Stone–Čech compactification (lines 251–256): `stoneCech_isUniversal`,
  `stoneCech_dense_and_bounded_real_extension`,
  `stoneCech_t35_isDenseEmbedding_and_characterization`, `compHausStructureKind`,
  `card_closure_le_ultrafilter`, `hasSizeBound_compHausStructureKind`,
  `compHaus_universal_via_samuel`.
- Section 1.3, Free topological groups (lines 258–266) & Appendix `\label{rem:4}` (lines 598–609):
  `hausTopGrpStructureKind`, `hasSizeBound_hausTopGrpStructureKind`,
  `hausTopGrpStructureKind_not_reflectsIsomorphisms`,
  `hausTopGrpStructureKind_not_createsLimitsOfSize`, `hausTopGrp_universal_via_samuel`,
  `markovFreeTopologicalGroup_isUniversal_and_embedding`.

## Formalization Notes

- `hausTopGrpStructureKind_not_reflectsIsomorphisms` and
  `hausTopGrpStructureKind_not_createsLimitsOfSize` provide a second counterexample (alongside
  `topStructureKind` in `ConcreteLimits.lean`) to the claim in Appendix `\label{rem:4}` and
  Section 2.1 that Samuel's axioms imply isomorphism reflection and limit creation. A minor prose
  direction note for Section 1.2 line 255 is also recorded in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory Limits
open scoped Cardinal

universe u

section StoneCechCompactification

/-- Universal property of the Stone–Čech compactification: `stoneCechUnit` is a
`compHausToTop`-universal arrow for every topological space `X : TopCat.{u}`. -/
theorem stoneCech_isUniversal (X : TopCat.{u}) :
    Nonempty (StructuredArrow.IsUniversal
      (StructuredArrow.mk (T := compHausToTop.{u}) (Y := stoneCechObj X)
        (TopCat.ofHom ⟨stoneCechUnit, continuous_stoneCechUnit⟩ :
          X ⟶ compHausToTop.obj (stoneCechObj X)))) := by
  let η : X ⟶ compHausToTop.obj (stoneCechObj X) :=
    TopCat.ofHom ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have hη : ∀ {Y : CompHaus.{u}} (f : stoneCechObj X ⟶ Y),
      η ≫ compHausToTop.map f = stoneCechEquivalence X Y f := by
    intro Y f
    ext x
    rfl
  refine (nonempty_isUniversal_iff_existsUnique _).2 fun Y φ ↦ ?_
  refine ⟨(stoneCechEquivalence X Y).symm φ,
    (hη _).trans ((stoneCechEquivalence X Y).apply_symm_apply φ), fun f hf ↦ ?_⟩
  apply (stoneCechEquivalence X Y).injective
  exact (hη f).symm.trans (hf.trans ((stoneCechEquivalence X Y).apply_symm_apply φ).symm)

/-- Tychonoff–Čech property of `StoneCech X`: the canonical map `stoneCechUnit` has dense range,
and every bounded continuous real function `f : X → ℝ` extends uniquely to a continuous function
on `StoneCech X`. -/
theorem stoneCech_dense_and_bounded_real_extension (X : Type u) [TopologicalSpace X] :
    DenseRange (stoneCechUnit : X → StoneCech X) ∧
      ∀ (f : X → ℝ), Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        ∃! g : StoneCech X → ℝ, Continuous g ∧ g ∘ stoneCechUnit = f := by
  refine ⟨denseRange_stoneCechUnit, fun f hf ⟨M, hM⟩ ↦ ?_⟩
  have : CompactSpace (Set.Icc (-M) M) :=
    isCompact_iff_compactSpace.1 (ConditionallyCompleteLinearOrder.isCompact_Icc (-M) M)
  let fIcc : X → Set.Icc (-M) M := fun x ↦ ⟨f x, abs_le.1 (hM x)⟩
  have hfIcc : Continuous fIcc := hf.subtype_mk fun x ↦ abs_le.1 (hM x)
  let gIcc : StoneCech X → Set.Icc (-M) M := stoneCechExtend hfIcc
  let g : StoneCech X → ℝ := fun z ↦ (gIcc z).1
  have hgCont : Continuous g := continuous_subtype_val.comp (continuous_stoneCechExtend hfIcc)
  refine ⟨g, ⟨hgCont, funext fun x ↦ ?_⟩, fun g' ⟨hg'_cont, hg'_ext⟩ ↦ ?_⟩
  · exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit hfIcc x)
  · exact stoneCech_hom_ext hg'_cont hgCont
      (hg'_ext.trans (funext fun x ↦
        (congrArg Subtype.val (stoneCechExtend_stoneCechUnit hfIcc x)).symm))

/-- For any completely regular Hausdorff (`T35Space`) space `X`, `stoneCechUnit` is a dense
embedding into `StoneCech X`, every bounded continuous real function extends uniquely to
`StoneCech X`, and the `compHausToTop`-universal property characterizes `stoneCechObj (TopCat.of X)`
up to unique isomorphism. -/
theorem stoneCech_t35_isDenseEmbedding_and_characterization (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsDenseEmbedding (stoneCechUnit : X → StoneCech X) ∧
      (∀ (f : X → ℝ), Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        ∃! g : StoneCech X → ℝ, Continuous g ∧ g ∘ stoneCechUnit = f) ∧
      ∀ (Y₀ : CompHaus.{u}) (ψ : TopCat.of X ⟶ compHausToTop.obj Y₀),
        StructuredArrow.IsUniversal (StructuredArrow.mk ψ) →
          Nonempty (Y₀ ≅ stoneCechObj (TopCat.of X)) := by
  refine ⟨isDenseEmbedding_stoneCechUnit,
    (stoneCech_dense_and_bounded_real_extension X).2, fun Y₀ ψ hψ ↦ ?_⟩
  obtain ⟨hSC⟩ := stoneCech_isUniversal (TopCat.of X)
  exact ⟨universalArrowUniqueIso hψ hSC⟩

/-- Compact Hausdorff topological space data on a set `Y`. -/
structure CompHausStruct (Y : Type u) : Type u where
  /-- The topology on `Y`. -/
  top : TopologicalSpace Y
  /-- Compactness of `(Y, top)`. -/
  compact : @CompactSpace Y top
  /-- Hausdorff separation of `(Y, top)`. -/
  t2 : @T2Space Y top

/-- The Bourbaki/Samuel `StructureKind` of compact Hausdorff spaces and continuous maps. -/
def compHausStructureKind : StructureKind.{u} where
  Struct Y := CompHausStruct Y
  Hom τ₁ τ₂ := { f | @Continuous _ _ τ₁.top τ₂.top f }
  Iso τ₁ τ₂ := { f | ∃ h : Function.Bijective f,
    @Continuous _ _ τ₁.top τ₂.top f ∧ @Continuous _ _ τ₂.top τ₁.top (Function.surjInv h.2) }
  iso_bijective hf := hf.1
  id_mem_iso {Y} τ := ⟨Function.bijective_id, @continuous_id _ τ.top, by
    have hs : Function.surjInv (Function.bijective_id (α := Y)).2 = id :=
      funext fun y ↦ Function.surjInv_eq (Function.bijective_id (α := Y)).2 y
    rw [hs]
    exact @continuous_id _ τ.top⟩
  iso_subset_hom hf := hf.2.1
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg := @Continuous.comp Y₁ Y₂ Y₃ τ₁.top τ₂.top τ₃.top f g
    hg hf
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · rintro ⟨h, hc, hc'⟩
      refine ⟨hc, ?_⟩
      have hs : (e.symm : Y₂ → Y₁) = Function.surjInv h.2 := funext fun y ↦
        e.injective ((e.apply_symm_apply y).trans (Function.surjInv_eq h.2 y).symm)
      rwa [hs]
    · rintro ⟨hc, hc'⟩
      refine ⟨e.bijective, hc, ?_⟩
      have hs : Function.surjInv e.bijective.2 = e.symm := funext fun y ↦
        e.injective ((Function.surjInv_eq e.bijective.2 y).trans (e.apply_symm_apply y).symm)
      rwa [hs]

/-- `compHausStructureKind` is transportable along bijections. -/
instance instIsTransportableCompHausStructureKind : IsTransportable compHausStructureKind.{u} where
  exists_transport {Y₁ Y₂} τ₁ e := by
    let : TopologicalSpace Y₁ := τ₁.top
    have : CompactSpace Y₁ := τ₁.compact
    have : T2Space Y₁ := τ₁.t2
    let : TopologicalSpace Y₂ := TopologicalSpace.induced e.symm τ₁.top
    have he_cont : Continuous e := by
      refine continuous_induced_rng.2 ?_
      have hid : (e.symm : Y₂ → Y₁) ∘ (e : Y₁ → Y₂) = id := funext e.symm_apply_apply
      rw [hid]
      exact continuous_id
    have he_symm_cont : Continuous e.symm := continuous_induced_dom
    let homeo : Y₁ ≃ₜ Y₂ :=
      { toEquiv := e
        continuous_toFun := he_cont
        continuous_invFun := he_symm_cont }
    let τ₂ : CompHausStruct Y₂ :=
      { top := inferInstance
        compact := homeo.compactSpace
        t2 := homeo.symm.isEmbedding.t2Space }
    exact ⟨τ₂, (compHausStructureKind.mem_iso_iff e).2 ⟨he_cont, he_symm_cont⟩⟩

/-- In `compHausStructureKind`, a subset is `T`-closed if and only if it is topologically closed. -/
theorem isTClosed_compHausStructureKind_iff {Y : Type u}
    [t : TopologicalSpace Y] [hc : CompactSpace Y] [ht2 : T2Space Y] (Z : Set Y) :
    IsTClosed (⟨Y, ⟨t, hc, ht2⟩⟩ : TSet compHausStructureKind.{u}) Z ↔ IsClosed Z := by
  constructor
  · rintro ⟨τ', hInd⟩
    let : TopologicalSpace Z := τ'.top
    have : CompactSpace Z := τ'.compact
    have hcomp : IsCompact (Subtype.val '' (Set.univ : Set Z)) :=
      isCompact_univ.image hInd.1
    simpa [Set.image_univ, Subtype.range_coe] using hcomp.isClosed
  · intro hClosed
    let τ' : CompHausStruct Z :=
      { top := instTopologicalSpaceSubtype
        compact := isCompact_iff_compactSpace.1 hClosed.isCompact
        t2 := inferInstance }
    refine ⟨τ', (isInduced_iff (⟨Y, ⟨t, hc, ht2⟩⟩ : TSet compHausStructureKind.{u}) Z τ').2
      ⟨continuous_subtype_val, fun F f hf ↦ ?_⟩⟩
    let : TopologicalSpace F.carrier := F.struct.top
    exact Continuous.subtype_mk f.mem_hom hf

/-- In `compHausStructureKind`, the `T`-closure of any subset equals its topological closure. -/
theorem closure_compHausStructureKind {Y : Type u}
    [t : TopologicalSpace Y] [hc : CompactSpace Y] [ht2 : T2Space Y] (Z : Set Y) :
    closure (⟨Y, ⟨t, hc, ht2⟩⟩ : TSet compHausStructureKind.{u}) Z = _root_.closure Z := by
  apply Set.Subset.antisymm
  · exact closure_minimal _root_.subset_closure
      ((isTClosed_compHausStructureKind_iff (Y := Y) _).2 isClosed_closure)
  · intro x hx S ⟨hS, hZS⟩
    exact _root_.closure_minimal hZS ((isTClosed_compHausStructureKind_iff (Y := Y) S).1 hS) hx

/-- `compHausStructureKind` satisfies Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂`. -/
instance instIsSamuelStructureCompHausStructureKind :
    IsSamuelStructure compHausStructureKind.{u} where
  eq_isTClosed {ι} E Y f := by
    let : TopologicalSpace E.carrier := E.struct.top
    have : CompactSpace E.carrier := E.struct.compact
    have : T2Space E.carrier := E.struct.t2
    let : TopologicalSpace Y.carrier := Y.struct.top
    have : T2Space Y.carrier := Y.struct.t2
    refine (isTClosed_compHausStructureKind_iff (Y := E.carrier) _).2 ?_
    have hEq : { x : E.carrier | ∀ i j : ι, f i x = f j x } =
        ⋂ p : ι × ι, { x : E.carrier | f p.1 x = f p.2 x } := by
      ext x
      simp [Prod.forall]
    rw [hEq]
    exact isClosed_iInter fun p ↦ isClosed_eq (f p.1).mem_hom (f p.2).mem_hom
  iInter_isTClosed {ι} Y Z hZ := by
    let : TopologicalSpace Y.carrier := Y.struct.top
    have : CompactSpace Y.carrier := Y.struct.compact
    have : T2Space Y.carrier := Y.struct.t2
    exact (isTClosed_compHausStructureKind_iff (Y := Y.carrier) _).2
      (isClosed_iInter fun i ↦
        (isTClosed_compHausStructureKind_iff (Y := Y.carrier) (Z i)).1 (hZ i))
  exists_product {ι} E := by
    let : ∀ i, TopologicalSpace (E i).carrier := fun i ↦ (E i).struct.top
    have : ∀ i, CompactSpace (E i).carrier := fun i ↦ (E i).struct.compact
    have : ∀ i, T2Space (E i).carrier := fun i ↦ (E i).struct.t2
    let τ : CompHausStruct (∀ i, (E i).carrier) :=
      { top := Pi.topologicalSpace
        compact := Pi.compactSpace
        t2 := Pi.t2Space }
    refine ⟨τ, (isProductStruct_iff compHausStructureKind E τ).2 ⟨?_, ?_⟩⟩
    · intro i
      exact continuous_apply i
    · intro X f
      let : TopologicalSpace X.carrier := X.struct.top
      exact continuous_pi fun i ↦ (f i).mem_hom

/-- `forget (TSet compHausStructureKind.{u})` reflects isomorphisms (every continuous bijection
between compact Hausdorff spaces is a homeomorphism). -/
instance instReflectsIsomorphismsCompHausStructureKind :
    (forget (TSet compHausStructureKind.{u})).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    let : TopologicalSpace A.carrier := A.struct.top
    let : TopologicalSpace B.carrier := B.struct.top
    have : CompactSpace A.carrier := A.struct.compact
    have : T2Space B.carrier := B.struct.t2
    have hbij : Function.Bijective (f : A.carrier → B.carrier) := (isIso_iff_bijective _).1 hf
    let e : A.carrier ≃ B.carrier := Equiv.ofBijective f hbij
    have hcont : Continuous e := f.mem_hom
    have hhomeo : Continuous e.symm := (hcont.homeoOfEquivCompactToT2 (f := e)).continuous_invFun
    exact (TSet.isIso_iff_mem_iso f).2 ((compHausStructureKind.mem_iso_iff e).2 ⟨hcont, hhomeo⟩)

/-- `forget (TSet compHausStructureKind.{u})` creates all `u`-small limits. -/
noncomputable instance instCreatesLimitsOfSizeCompHausStructureKind :
    CreatesLimitsOfSize.{u, u} (forget (TSet compHausStructureKind.{u})) :=
  TSet.createsLimitsOfSizeOfReflectsIsomorphisms

/-- In a Hausdorff space, the cardinality of the topological closure of `Z` is bounded by
`#(Ultrafilter Z)` (each point of the closure is the unique limit of an ultrafilter on `Z`). -/
theorem card_closure_le_ultrafilter {Y : Type u} [TopologicalSpace Y] [T2Space Y] (Z : Set Y) :
    #(_root_.closure Z) ≤ #(Ultrafilter Z) := by
  classical
  have hEx : ∀ x : _root_.closure Z,
      ∃ u : Ultrafilter Z, Filter.Tendsto Subtype.val (u : Filter Z) (nhds x.1) := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hZu, hu⟩ := mem_closure_iff_ultrafilter.1 hx
    let F : Filter Z := Filter.comap Subtype.val (u : Filter Y)
    have hNeBot : F.NeBot := Filter.comap_neBot fun t ht ↦ by
      have hInt : Z ∩ t ∈ (u : Filter Y) := Filter.inter_mem hZu ht
      obtain ⟨y, hyZ, hyt⟩ := u.nonempty_of_mem hInt
      exact ⟨⟨y, hyZ⟩, hyt⟩
    let uZ : Ultrafilter Z := Ultrafilter.of F
    refine ⟨uZ, ?_⟩
    have hmap : Filter.map Subtype.val (uZ : Filter Z) ≤ (u : Filter Y) :=
      (Filter.map_mono (Ultrafilter.of_le F)).trans Filter.map_comap_le
    exact hmap.trans hu
  choose u hu using hEx
  refine Cardinal.mk_le_of_injective (f := u) ?_
  intro x₁ x₂ hEq
  apply Subtype.ext
  exact tendsto_nhds_unique (hu x₁) (hEq ▸ hu x₂)

/-- `compHausStructureKind` satisfies Samuel's Axiom `S₃` with `κ(c) = #(Ultrafilter c.out)`. -/
theorem hasSizeBound_compHausStructureKind : HasSizeBound compHausStructureKind.{u} := by
  let κ : Cardinal.{u} → Cardinal.{u} := fun c ↦ #(Ultrafilter c.out)
  have hmono : Monotone κ := by
    intro c₁ c₂ hle
    have hcard : #c₁.out ≤ #c₂.out := by
      rw [Cardinal.mk_out, Cardinal.mk_out]
      exact hle
    obtain ⟨emb⟩ := (Cardinal.le_def c₁.out c₂.out).1 hcard
    refine Cardinal.mk_le_of_injective (f := Ultrafilter.map emb) ?_
    intro u₁ u₂ h
    ext s
    have hs : emb '' s ∈ Ultrafilter.map emb u₁ ↔ emb '' s ∈ Ultrafilter.map emb u₂ := by
      rw [h]
    simpa [Ultrafilter.mem_map, Set.preimage_image_eq _ emb.injective] using hs
  refine ⟨κ, hmono, ?_⟩
  rintro ⟨Y, ⟨t, hc, ht2⟩⟩ Z
  rw [closure_compHausStructureKind (Y := Y)]
  have h1 := card_closure_le_ultrafilter Z
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_out (#Z)).symm
  have hEq : #(Ultrafilter Z) = κ (#Z) :=
    Cardinal.eq.2 ⟨{
      toFun := Ultrafilter.map e
      invFun := Ultrafilter.map e.symm
      left_inv := fun u ↦ by
        rw [Ultrafilter.map_map]
        have hid : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.symm_apply_apply
        rw [hid, Ultrafilter.map_id]
      right_inv := fun u ↦ by
        rw [Ultrafilter.map_map]
        have hid : (e : _ → _) ∘ (e.symm : _ → _) = id := funext e.apply_symm_apply
        rw [hid, Ultrafilter.map_id] }⟩
  exact h1.trans hEq.le

/-- Concrete forgetful functor `TSet compHausStructureKind ⥤ TSet topStructureKind`. -/
def compHausForgetToTopFunctor :
    TSet compHausStructureKind.{u} ⥤ TSet topStructureKind.{u} where
  obj X := ⟨X.carrier, X.struct.top⟩
  map f := ⟨f.toFun, f.mem_hom⟩

/-- `compHausForgetToTopFunctor` preserves all `u`-small products. -/
instance instPreservesProductsCompHausForgetToTop (ι : Type u) :
    PreservesLimitsOfShape (Discrete ι) compHausForgetToTopFunctor.{u} where
  preservesLimit {K} := by
    suffices PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk))
        compHausForgetToTopFunctor.{u} from
      preservesLimit_of_iso_diagram compHausForgetToTopFunctor Discrete.natIsoFunctor.symm
    let E := K.obj ∘ Discrete.mk
    have hP : IsProductStruct topStructureKind (fun i ↦ compHausForgetToTopFunctor.obj (E i))
        (prodObj E).struct.top := by
      let : ∀ i, TopologicalSpace (E i).carrier := fun i ↦ (E i).struct.top
      have : ∀ i, CompactSpace (E i).carrier := fun i ↦ (E i).struct.compact
      have : ∀ i, T2Space (E i).carrier := fun i ↦ (E i).struct.t2
      have hTop : (prodObj E).struct.top = Pi.topologicalSpace := by
        let hpi := isProductStruct_prodObj E
        have h1 : @Continuous _ _ (prodObj E).struct.top Pi.topologicalSpace id :=
          @continuous_pi _ _ _ (prodObj E).struct.top _ _ fun i ↦ hpi.1 i
        let P₀ : TSet compHausStructureKind.{u} :=
          ⟨∀ i, (E i).carrier, ⟨Pi.topologicalSpace, Pi.compactSpace, Pi.t2Space⟩⟩
        have h2 : @Continuous _ _ Pi.topologicalSpace (prodObj E).struct.top id :=
          hpi.2 P₀ fun i ↦ ⟨fun x ↦ x i, continuous_apply i⟩
        exact le_antisymm ((@continuous_id_iff_le _ _ _).1 h1) ((@continuous_id_iff_le _ _ _).1 h2)
      refine (isProductStruct_iff topStructureKind _ _).2 ⟨fun i ↦ (prodProj E i).mem_hom, ?_⟩
      intro X f
      change @Continuous X.carrier (∀ i, (E i).carrier) X.struct (prodObj E).struct.top _
      rw [hTop]
      exact @continuous_pi _ _ _ X.struct (fun i ↦ (E i).struct.top) _ fun i ↦ (f i).mem_hom
    refine preservesLimit_of_preserves_limit_cone (TSet.isLimitProductFan E)
      ((isLimitMapConeFanMkEquiv compHausForgetToTopFunctor E (prodProj E)).symm
        (Fan.IsLimit.mk _
          (fun s ↦ ⟨fun x i ↦ s.proj i x, hP.2 s.pt (fun i ↦ s.proj i)⟩)
          (fun _ _ ↦ by ext _; rfl)
          (fun s m hm ↦ by
            ext x; funext i
            exact ConcreteCategory.congr_hom (hm i) x)))

/-- Samuel's universal mapping theorem yields the Stone–Čech compactification for every topological
space `X : TSet topStructureKind.{u}`. -/
theorem compHaus_universal_via_samuel (X : TSet topStructureKind.{u}) :
    ∃ (Y₀ : TSet compHausStructureKind.{u})
      (ψ : X ⟶ compHausForgetToTopFunctor.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := by
  let hE : compHausForgetToTopFunctor.{u} ⋙ forget (TSet topStructureKind.{u}) ≅
      forget (TSet compHausStructureKind.{u}) := Iso.refl _
  let M : STMapping topStructureKind.{u} compHausStructureKind.{u} :=
    stMappingOfConcreteFunctor compHausForgetToTopFunctor hE
  have h3 : M.HasSubobjectCorestriction := by
    intro S Y Z τ' hInd φ hφ hmem
    obtain ⟨f, hf⟩ := hφ
    have hTop : τ'.top = TopologicalSpace.induced Subtype.val Y.struct.top := by
      let : TopologicalSpace Y.carrier := Y.struct.top
      have : CompactSpace Y.carrier := Y.struct.compact
      have : T2Space Y.carrier := Y.struct.t2
      have hClosed : IsClosed Z :=
        (isTClosed_compHausStructureKind_iff (Y := Y.carrier) Z).1 ⟨τ', hInd⟩
      let τSub : CompHausStruct Z :=
        { top := instTopologicalSpaceSubtype
          compact := isCompact_iff_compactSpace.1 hClosed.isCompact
          t2 := inferInstance }
      have h1 : @Continuous Z Z τ'.top τSub.top id :=
        (@continuous_induced_rng (f := Subtype.val) (g := id)
          (t₂ := Y.struct.top) (t₁ := τ'.top)).2 hInd.1
      have h2 : @Continuous Z Z τSub.top τ'.top id :=
        hInd.2 (F := ⟨Z, τSub⟩) ⟨Subtype.val, continuous_subtype_val⟩ (fun z ↦ z.2)
      exact le_antisymm ((@continuous_id_iff_le _ _ _).1 h1) ((@continuous_id_iff_le _ _ _).1 h2)
    refine ⟨⟨fun x ↦ ⟨φ x, hmem x⟩, ?_⟩, fun _ ↦ rfl⟩
    change @Continuous S.carrier Z S.struct τ'.top (fun x ↦ ⟨φ x, hmem x⟩)
    rw [hTop]
    refine (@continuous_induced_rng (f := Subtype.val) (g := fun x ↦ ⟨φ x, hmem x⟩)
      (t₂ := Y.struct.top) (t₁ := S.struct)).2 ?_
    have hEq : (fun x ↦ φ x) = f.toFun := funext fun x ↦ (hf x).symm
    change @Continuous S.carrier Y.carrier S.struct Y.struct.top (fun x ↦ φ x)
    rw [hEq]
    exact f.mem_hom
  obtain ⟨Y₀, ψ, hU⟩ := samuel_universalMapping_of_hasSizeBound
    hasSizeBound_compHausStructureKind M h3 X
  obtain ⟨ψ₀, hψ₀⟩ := hU.1
  have hψ_eq : ψ = fun x ↦ hE.hom.app Y₀ (ψ₀ x) := funext fun x ↦ (hψ₀ x).symm
  subst hψ_eq
  exact ⟨Y₀, ψ₀, (isUniversalSTMapping_concreteFunHom_iff compHausForgetToTopFunctor hE ψ₀).1 hU⟩

end StoneCechCompactification

section FreeTopologicalGroups

/-- Hausdorff topological group data on a set `Y`. -/
structure HausTopGrpStruct (Y : Type u) : Type u where
  /-- The group structure on `Y`. -/
  grp : Group Y
  /-- The topology on `Y`. -/
  top : TopologicalSpace Y
  /-- Continuity of multiplication and inversion. -/
  topGrp : @IsTopologicalGroup Y top grp
  /-- Hausdorff separation of `(Y, top)`. -/
  t2 : @T2Space Y top

/-- The Bourbaki/Samuel `StructureKind` of Hausdorff topological groups and continuous group
homomorphisms. -/
def hausTopGrpStructureKind : StructureKind.{u} where
  Struct Y := HausTopGrpStruct Y
  Hom τ₁ τ₂ :=
    { f | (∀ x y, f (τ₁.grp.mul x y) = τ₂.grp.mul (f x) (f y)) ∧
      @Continuous _ _ τ₁.top τ₂.top f }
  Iso τ₁ τ₂ :=
    { f | ∃ h : Function.Bijective f,
      ((∀ x y, f (τ₁.grp.mul x y) = τ₂.grp.mul (f x) (f y)) ∧
        @Continuous _ _ τ₁.top τ₂.top f) ∧
      @Continuous _ _ τ₂.top τ₁.top (Function.surjInv h.2) }
  iso_bijective hf := hf.1
  id_mem_iso {Y} τ := ⟨Function.bijective_id, ⟨fun _ _ ↦ rfl, @continuous_id _ τ.top⟩, by
    have hs : Function.surjInv (Function.bijective_id (α := Y)).2 = id :=
      funext fun y ↦ Function.surjInv_eq (Function.bijective_id (α := Y)).2 y
    rw [hs]
    exact @continuous_id _ τ.top⟩
  iso_subset_hom hf := hf.2.1
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg :=
    ⟨fun x y ↦ by
      change g (f (τ₁.grp.mul x y)) = τ₃.grp.mul (g (f x)) (g (f y))
      rw [hf.1 x y, hg.1 (f x) (f y)],
     @Continuous.comp Y₁ Y₂ Y₃ τ₁.top τ₂.top τ₃.top f g hg.2 hf.2⟩
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · rintro ⟨h, ⟨hmul, hc⟩, hc'⟩
      refine ⟨⟨hmul, hc⟩, ?_, ?_⟩
      · intro y₁ y₂
        apply e.injective
        rw [e.apply_symm_apply, hmul, e.apply_symm_apply, e.apply_symm_apply]
      · have hs : (e.symm : Y₂ → Y₁) = Function.surjInv h.2 := funext fun y ↦
          e.injective ((e.apply_symm_apply y).trans (Function.surjInv_eq h.2 y).symm)
        rwa [hs]
    · rintro ⟨⟨hmul, hc⟩, ⟨_, hc'⟩⟩
      refine ⟨e.bijective, ⟨hmul, hc⟩, ?_⟩
      have hs : Function.surjInv e.bijective.2 = e.symm := funext fun y ↦
        e.injective ((Function.surjInv_eq e.bijective.2 y).trans (e.apply_symm_apply y).symm)
      rwa [hs]

/-- `hausTopGrpStructureKind` is transportable along bijections. -/
instance instIsTransportableHausTopGrpStructureKind :
    IsTransportable hausTopGrpStructureKind.{u} where
  exists_transport {Y₁ Y₂} τ₁ e := by
    let : Group Y₁ := τ₁.grp
    let : TopologicalSpace Y₁ := τ₁.top
    have : IsTopologicalGroup Y₁ := τ₁.topGrp
    have : T2Space Y₁ := τ₁.t2
    let : Group Y₂ := e.symm.group
    let : TopologicalSpace Y₂ := TopologicalSpace.induced e.symm τ₁.top
    have he_mul : ∀ x y : Y₁, e (x * y) = e x * e y := fun x y ↦ by
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    have he_symm_mul : ∀ y₁ y₂ : Y₂, e.symm (y₁ * y₂) = e.symm y₁ * e.symm y₂ := fun y₁ y₂ ↦
      e.injective (by rw [e.apply_symm_apply, he_mul, e.apply_symm_apply, e.apply_symm_apply])
    let eSymmHom : Y₂ →* Y₁ := MonoidHom.mk' e.symm he_symm_mul
    have hTG₂ : IsTopologicalGroup Y₂ := isTopologicalGroup_induced eSymmHom
    have he_cont : Continuous e := by
      refine continuous_induced_rng.2 ?_
      have hid : (e.symm : Y₂ → Y₁) ∘ (e : Y₁ → Y₂) = id := funext e.symm_apply_apply
      rw [hid]
      exact continuous_id
    have he_symm_cont : Continuous e.symm := continuous_induced_dom
    let homeo : Y₁ ≃ₜ Y₂ :=
      { toEquiv := e
        continuous_toFun := he_cont
        continuous_invFun := he_symm_cont }
    let τ₂ : HausTopGrpStruct Y₂ :=
      { grp := inferInstance
        top := inferInstance
        topGrp := hTG₂
        t2 := homeo.symm.isEmbedding.t2Space }
    exact ⟨τ₂, (hausTopGrpStructureKind.mem_iso_iff e).2
      ⟨⟨he_mul, he_cont⟩, ⟨he_symm_mul, he_symm_cont⟩⟩⟩

/-- In `hausTopGrpStructureKind`, every subgroup with the subspace topology is `T`-closed, and
every `T`-closed subset is a subgroup. -/
theorem isTClosed_hausTopGrpStructureKind_iff {G : Type u}
    [g : Group G] [t : TopologicalSpace G] [htg : IsTopologicalGroup G] [ht2 : T2Space G]
    (Z : Set G) :
    IsTClosed (⟨G, ⟨g, t, htg, ht2⟩⟩ : TSet hausTopGrpStructureKind.{u}) Z ↔
      ∃ H : Subgroup G, (H : Set G) = Z := by
  constructor
  · rintro ⟨τ', hInd⟩
    let : Group Z := τ'.grp
    let incl : Z →* G := MonoidHom.mk' Subtype.val hInd.1.1
    refine ⟨incl.range, ?_⟩
    ext x
    exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  · rintro ⟨H, rfl⟩
    let τ' : HausTopGrpStruct H :=
      { grp := H.toGroup
        top := instTopologicalSpaceSubtype
        topGrp := isTopologicalGroup_induced H.subtype
        t2 := inferInstance }
    refine ⟨τ', (isInduced_iff (⟨G, ⟨g, t, htg, ht2⟩⟩ : TSet hausTopGrpStructureKind.{u}) H τ').2
      ⟨⟨fun _ _ ↦ rfl, continuous_subtype_val⟩, fun F f hf ↦ ?_⟩⟩
    let : TopologicalSpace F.carrier := F.struct.top
    exact ⟨fun x y ↦ Subtype.ext (f.mem_hom.1 x y), Continuous.subtype_mk f.mem_hom.2 hf⟩

/-- In `hausTopGrpStructureKind`, the `T`-closure of any subset `Z` equals the subgroup
`Subgroup.closure Z` (with the subspace topology). -/
theorem closure_hausTopGrpStructureKind {G : Type u}
    [g : Group G] [t : TopologicalSpace G] [htg : IsTopologicalGroup G] [ht2 : T2Space G]
    (Z : Set G) :
    closure (⟨G, ⟨g, t, htg, ht2⟩⟩ : TSet hausTopGrpStructureKind.{u}) Z =
      (Subgroup.closure Z : Set G) := by
  apply Set.Subset.antisymm
  · exact closure_minimal Subgroup.subset_closure
      ((isTClosed_hausTopGrpStructureKind_iff (G := G) _).2 ⟨Subgroup.closure Z, rfl⟩)
  · intro x hx S ⟨hS, hZS⟩
    obtain ⟨H, rfl⟩ := (isTClosed_hausTopGrpStructureKind_iff (G := G) S).1 hS
    exact (Subgroup.closure_le H).2 hZS hx

/-- `hausTopGrpStructureKind` satisfies Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂`. -/
instance instIsSamuelStructureHausTopGrpStructureKind :
    IsSamuelStructure hausTopGrpStructureKind.{u} where
  eq_isTClosed {ι} E Y f := by
    let : Group E.carrier := E.struct.grp
    let : TopologicalSpace E.carrier := E.struct.top
    have : IsTopologicalGroup E.carrier := E.struct.topGrp
    have : T2Space E.carrier := E.struct.t2
    let : Group Y.carrier := Y.struct.grp
    let hom : ι → (E.carrier →* Y.carrier) := fun i ↦ MonoidHom.mk' (f i) (f i).mem_hom.1
    let H : Subgroup E.carrier :=
      { carrier := { x : E.carrier | ∀ i j : ι, f i x = f j x }
        one_mem' := fun i j ↦ by
          change hom i 1 = hom j 1
          rw [map_one, map_one]
        mul_mem' := fun {a b} ha hb i j ↦ by
          change hom i (a * b) = hom j (a * b)
          rw [map_mul, map_mul]
          exact congrArg₂ (· * ·) (ha i j) (hb i j)
        inv_mem' := fun {a} ha i j ↦ by
          change hom i a⁻¹ = hom j a⁻¹
          rw [map_inv, map_inv]
          exact congrArg Inv.inv (ha i j) }
    exact (isTClosed_hausTopGrpStructureKind_iff (G := E.carrier) _).2 ⟨H, rfl⟩
  iInter_isTClosed {ι} Y Z hZ := by
    let : Group Y.carrier := Y.struct.grp
    let : TopologicalSpace Y.carrier := Y.struct.top
    have : IsTopologicalGroup Y.carrier := Y.struct.topGrp
    have : T2Space Y.carrier := Y.struct.t2
    choose H hH using fun i ↦
      (isTClosed_hausTopGrpStructureKind_iff (G := Y.carrier) (Z i)).1 (hZ i)
    refine (isTClosed_hausTopGrpStructureKind_iff (G := Y.carrier) _).2 ⟨⨅ i, H i, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_iInf, Set.mem_iInter]
    exact forall_congr' fun i ↦ by
      change x ∈ (H i : Set Y.carrier) ↔ x ∈ Z i
      rw [hH i]
  exists_product {ι} E := by
    let : ∀ i, Group (E i).carrier := fun i ↦ (E i).struct.grp
    let : ∀ i, TopologicalSpace (E i).carrier := fun i ↦ (E i).struct.top
    have : ∀ i, IsTopologicalGroup (E i).carrier := fun i ↦ (E i).struct.topGrp
    have : ∀ i, T2Space (E i).carrier := fun i ↦ (E i).struct.t2
    have hTG : @IsTopologicalGroup (∀ i, (E i).carrier) Pi.topologicalSpace Pi.group :=
      isTopologicalGroup_iInf fun i ↦
        isTopologicalGroup_induced (Pi.evalMonoidHom (fun j ↦ (E j).carrier) i)
    let τ : HausTopGrpStruct (∀ i, (E i).carrier) :=
      { grp := Pi.group
        top := Pi.topologicalSpace
        topGrp := hTG
        t2 := Pi.t2Space }
    refine ⟨τ, (isProductStruct_iff hausTopGrpStructureKind E τ).2 ⟨?_, ?_⟩⟩
    · intro i
      exact ⟨fun _ _ ↦ rfl, continuous_apply i⟩
    · intro X f
      let : TopologicalSpace X.carrier := X.struct.top
      exact ⟨fun x y ↦ funext fun i ↦ (f i).mem_hom.1 x y, continuous_pi fun i ↦ (f i).mem_hom.2⟩

/-- `hausTopGrpStructureKind` satisfies Samuel's Axiom `S₃` with Kakutani's exact cardinal bound
`κ(c) = max c ℵ₀`. -/
theorem hasSizeBound_hausTopGrpStructureKind : HasSizeBound hausTopGrpStructureKind.{u} := by
  refine ⟨fun c ↦ max c ℵ₀, fun _ _ h ↦ max_le_max_right ℵ₀ h, ?_⟩
  rintro ⟨G, ⟨g, t, htg, ht2⟩⟩ Z
  rw [closure_hausTopGrpStructureKind (G := G)]
  exact card_subgroup_closure_le_max_aleph0 Z

/-- `forget (TSet hausTopGrpStructureKind.{0})` does not reflect isomorphisms, witnessed by the
identity homomorphism from `Multiplicative ℝ` with the discrete topology `⊥` to `Multiplicative ℝ`
with the Euclidean topology induced along `Multiplicative.toAdd`. -/
theorem hausTopGrpStructureKind_not_reflectsIsomorphisms :
    ¬ (forget (TSet hausTopGrpStructureKind.{0})).ReflectsIsomorphisms := by
  intro _
  let G := Multiplicative ℝ
  let tDisc : TopologicalSpace G := ⊥
  have hDisc : @DiscreteTopology G tDisc := ⟨rfl⟩
  have hTGDisc : @IsTopologicalGroup G tDisc _ := by
    let : TopologicalSpace G := tDisc
    have : DiscreteTopology G := hDisc
    exact { toContinuousMul := ⟨continuous_of_discreteTopology⟩
            toContinuousInv := ⟨continuous_of_discreteTopology⟩ }
  let τDisc : HausTopGrpStruct G :=
    { grp := inferInstance
      top := tDisc
      topGrp := hTGDisc
      t2 := @DiscreteTopology.toT2Space G tDisc hDisc }
  let tEucl : TopologicalSpace G := TopologicalSpace.induced Multiplicative.toAdd inferInstance
  have hEmb : @Topology.IsInducing G ℝ tEucl _ Multiplicative.toAdd := ⟨rfl⟩
  have hTGEucl : @IsTopologicalGroup G tEucl _ := by
    let : TopologicalSpace G := tEucl
    exact
      { toContinuousMul :=
          { continuous_mul := hEmb.continuous_iff.2
              ((hEmb.continuous.comp continuous_fst).add (hEmb.continuous.comp continuous_snd)) }
        toContinuousInv :=
          { continuous_inv := hEmb.continuous_iff.2 hEmb.continuous.neg } }
  have hT2Eucl : @T2Space G tEucl := by
    let : TopologicalSpace G := tEucl
    exact ({ toIsInducing := hEmb, injective := Multiplicative.toAdd.injective } :
      Topology.IsEmbedding (Multiplicative.toAdd : G → ℝ)).t2Space
  let τEucl : HausTopGrpStruct G :=
    { grp := inferInstance
      top := tEucl
      topGrp := hTGEucl
      t2 := hT2Eucl }
  let X : TSet hausTopGrpStructureKind.{0} := ⟨G, τDisc⟩
  let Y : TSet hausTopGrpStructureKind.{0} := ⟨G, τEucl⟩
  let f : X ⟶ Y := ⟨id, ⟨fun _ _ ↦ rfl, (@continuous_id_iff_le G tDisc tEucl).2 bot_le⟩⟩
  have : IsIso ((forget (TSet hausTopGrpStructureKind.{0})).map f) :=
    (isIso_iff_bijective _).2 Function.bijective_id
  have hf_iso : IsIso f := isIso_of_reflects_iso f (forget (TSet hausTopGrpStructureKind.{0}))
  have hcont : @Continuous G G tEucl tDisc id := by
    have hinv := (TSet.isIso_iff_mem_iso f).1 hf_iso
    have hid_inv : Function.surjInv hinv.1.2 = id :=
      funext fun y ↦ Function.surjInv_eq hinv.1.2 y
    have hmem := hinv.2.2
    rw [hid_inv] at hmem
    exact hmem
  have hle : tEucl ≤ tDisc := (@continuous_id_iff_le G tEucl tDisc).1 hcont
  have hOpen1 : @IsOpen G tEucl {(1 : G)} :=
    hle {(1 : G)} (@isOpen_discrete G tDisc hDisc {(1 : G)})
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.1 hOpen1
  have hU_eq : U = {(0 : ℝ)} := by
    ext r
    have hr := congrArg (fun s : Set G ↦ Multiplicative.ofAdd r ∈ s) hU_pre
    simpa using hr
  rw [hU_eq] at hU_open
  exact not_isOpen_singleton (0 : ℝ) hU_open

/-- `forget (TSet hausTopGrpStructureKind.{0})` does not create small limits. -/
theorem hausTopGrpStructureKind_not_createsLimitsOfSize :
    IsEmpty (CreatesLimitsOfSize.{0, 0} (forget (TSet hausTopGrpStructureKind.{0}))) :=
  ⟨fun h ↦ hausTopGrpStructureKind_not_reflectsIsomorphisms
    ((TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms).1 ⟨h⟩)⟩

/-- Concrete forgetful functor `TSet hausTopGrpStructureKind ⥤ TSet topStructureKind`. -/
def hausTopGrpForgetToTopFunctor :
    TSet hausTopGrpStructureKind.{u} ⥤ TSet topStructureKind.{u} where
  obj G := ⟨G.carrier, G.struct.top⟩
  map f := ⟨f.toFun, f.mem_hom.2⟩

/-- `hausTopGrpForgetToTopFunctor` preserves all `u`-small products. -/
instance instPreservesProductsHausTopGrpForgetToTop (ι : Type u) :
    PreservesLimitsOfShape (Discrete ι) hausTopGrpForgetToTopFunctor.{u} where
  preservesLimit {K} := by
    suffices PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk))
        hausTopGrpForgetToTopFunctor.{u} from
      preservesLimit_of_iso_diagram hausTopGrpForgetToTopFunctor Discrete.natIsoFunctor.symm
    let E := K.obj ∘ Discrete.mk
    have hP : IsProductStruct topStructureKind (fun i ↦ hausTopGrpForgetToTopFunctor.obj (E i))
        (prodObj E).struct.top := by
      let : ∀ i, Group (E i).carrier := fun i ↦ (E i).struct.grp
      let : ∀ i, TopologicalSpace (E i).carrier := fun i ↦ (E i).struct.top
      have : ∀ i, IsTopologicalGroup (E i).carrier := fun i ↦ (E i).struct.topGrp
      have : ∀ i, T2Space (E i).carrier := fun i ↦ (E i).struct.t2
      have hTop : (prodObj E).struct.top = Pi.topologicalSpace := by
        let hpi := isProductStruct_prodObj E
        have h1 : @Continuous _ _ (prodObj E).struct.top Pi.topologicalSpace id :=
          @continuous_pi _ _ _ (prodObj E).struct.top _ _ fun i ↦ (hpi.1 i).2
        have hTG : @IsTopologicalGroup (∀ i, (E i).carrier) Pi.topologicalSpace Pi.group :=
          isTopologicalGroup_iInf fun i ↦
            isTopologicalGroup_induced (Pi.evalMonoidHom (fun j ↦ (E j).carrier) i)
        let P₀ : TSet hausTopGrpStructureKind.{u} :=
          ⟨∀ i, (E i).carrier, ⟨Pi.group, Pi.topologicalSpace, hTG, Pi.t2Space⟩⟩
        have h2 : @Continuous _ _ Pi.topologicalSpace (prodObj E).struct.top id :=
          (hpi.2 P₀ fun i ↦ ⟨fun x ↦ x i, fun _ _ ↦ rfl, continuous_apply i⟩).2
        exact le_antisymm ((@continuous_id_iff_le _ _ _).1 h1) ((@continuous_id_iff_le _ _ _).1 h2)
      refine (isProductStruct_iff topStructureKind _ _).2 ⟨fun i ↦ (prodProj E i).mem_hom.2, ?_⟩
      intro X f
      change @Continuous X.carrier (∀ i, (E i).carrier) X.struct (prodObj E).struct.top _
      rw [hTop]
      exact @continuous_pi _ _ _ X.struct (fun i ↦ (E i).struct.top) _ fun i ↦ (f i).mem_hom
    refine preservesLimit_of_preserves_limit_cone (TSet.isLimitProductFan E)
      ((isLimitMapConeFanMkEquiv hausTopGrpForgetToTopFunctor E (prodProj E)).symm
        (Fan.IsLimit.mk _
          (fun s ↦ ⟨fun x i ↦ s.proj i x, hP.2 s.pt (fun i ↦ s.proj i)⟩)
          (fun _ _ ↦ by ext _; rfl)
          (fun s m hm ↦ by
            ext x; funext i
            exact ConcreteCategory.congr_hom (hm i) x)))

/-- Samuel's universal mapping theorem (with Kakutani's `max (#X) ℵ₀` bound) yields a universal
Hausdorff topological group for every topological space `X : TSet topStructureKind.{u}`. -/
theorem hausTopGrp_universal_via_samuel (X : TSet topStructureKind.{u}) :
    ∃ (Y₀ : TSet hausTopGrpStructureKind.{u})
      (ψ : X ⟶ hausTopGrpForgetToTopFunctor.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := by
  let hE : hausTopGrpForgetToTopFunctor.{u} ⋙ forget (TSet topStructureKind.{u}) ≅
      forget (TSet hausTopGrpStructureKind.{u}) := Iso.refl _
  let M : STMapping topStructureKind.{u} hausTopGrpStructureKind.{u} :=
    stMappingOfConcreteFunctor hausTopGrpForgetToTopFunctor hE
  have h3 : M.HasSubobjectCorestriction := by
    intro S Y Z τ' hInd φ hφ hmem
    obtain ⟨f, hf⟩ := hφ
    have hTop : τ'.top = TopologicalSpace.induced Subtype.val Y.struct.top := by
      let : Group Y.carrier := Y.struct.grp
      let : TopologicalSpace Y.carrier := Y.struct.top
      have : IsTopologicalGroup Y.carrier := Y.struct.topGrp
      have : T2Space Y.carrier := Y.struct.t2
      obtain ⟨H, hH⟩ := (isTClosed_hausTopGrpStructureKind_iff (G := Y.carrier) Z).1 ⟨τ', hInd⟩
      subst hH
      let τSub : HausTopGrpStruct H :=
        { grp := H.toGroup
          top := instTopologicalSpaceSubtype
          topGrp := isTopologicalGroup_induced H.subtype
          t2 := inferInstance }
      have h1 : @Continuous H H τ'.top τSub.top id :=
        (@continuous_induced_rng (f := Subtype.val) (g := id)
          (t₂ := Y.struct.top) (t₁ := τ'.top)).2 hInd.1.2
      have h2 : @Continuous H H τSub.top τ'.top id :=
        (hInd.2 (F := ⟨H, τSub⟩) ⟨Subtype.val, fun _ _ ↦ rfl, continuous_subtype_val⟩
          (fun z ↦ z.2)).2
      exact le_antisymm ((@continuous_id_iff_le _ _ _).1 h1) ((@continuous_id_iff_le _ _ _).1 h2)
    refine ⟨⟨fun x ↦ ⟨φ x, hmem x⟩, ?_⟩, fun _ ↦ rfl⟩
    change @Continuous S.carrier Z S.struct τ'.top (fun x ↦ ⟨φ x, hmem x⟩)
    rw [hTop]
    refine (@continuous_induced_rng (f := Subtype.val) (g := fun x ↦ ⟨φ x, hmem x⟩)
      (t₂ := Y.struct.top) (t₁ := S.struct)).2 ?_
    have hEq : (fun x ↦ φ x) = f.toFun := funext fun x ↦ (hf x).symm
    change @Continuous S.carrier Y.carrier S.struct Y.struct.top (fun x ↦ φ x)
    rw [hEq]
    exact f.mem_hom
  obtain ⟨Y₀, ψ, hU⟩ := samuel_universalMapping_of_hasSizeBound
    hasSizeBound_hausTopGrpStructureKind M h3 X
  obtain ⟨ψ₀, hψ₀⟩ := hU.1
  have hψ_eq : ψ = fun x ↦ hE.hom.app Y₀ (ψ₀ x) := funext fun x ↦ (hψ₀ x).symm
  subst hψ_eq
  exact ⟨Y₀, ψ₀, (isUniversalSTMapping_concreteFunHom_iff hausTopGrpForgetToTopFunctor hE ψ₀).1 hU⟩

/-- For any Tychonoff space `X`, `MarkovFreeTopologicalGroup X` is a universal arrow for
`hausTopGrpForgetToTopFunctor`, embeds `X` as a subspace via `MarkovFreeTopologicalGroup.of`,
and is canonically isomorphic to the universal Hausdorff topological group produced by Samuel's
construction. -/
theorem markovFreeTopologicalGroup_isUniversal_and_embedding (X : Type u)
    [tX : TopologicalSpace X] [T35Space X] :
    let FObj : TSet hausTopGrpStructureKind.{u} :=
      ⟨MarkovFreeTopologicalGroup X, ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩⟩
    let η : (⟨X, tX⟩ : TSet topStructureKind.{u}) ⟶ hausTopGrpForgetToTopFunctor.obj FObj :=
      ⟨MarkovFreeTopologicalGroup.of, MarkovFreeTopologicalGroup.continuous_of⟩
    Topology.IsEmbedding (MarkovFreeTopologicalGroup.of : X → MarkovFreeTopologicalGroup X) ∧
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk η)) ∧
      ∀ (Y₀ : TSet hausTopGrpStructureKind.{u})
        (ψ : (⟨X, tX⟩ : TSet topStructureKind.{u}) ⟶ hausTopGrpForgetToTopFunctor.obj Y₀),
        StructuredArrow.IsUniversal (StructuredArrow.mk ψ) → Nonempty (Y₀ ≅ FObj) := by
  intro FObj η
  have hUniv : StructuredArrow.IsUniversal (StructuredArrow.mk η) :=
    isUniversalOfExistsUnique η fun G φ ↦ by
      let : Group G.carrier := G.struct.grp
      let : TopologicalSpace G.carrier := G.struct.top
      have : IsTopologicalGroup G.carrier := G.struct.topGrp
      let fCont : C(X, G.carrier) := ⟨φ.toFun, φ.mem_hom⟩
      let lifted : MarkovFreeTopologicalGroup X →ₜ* G.carrier :=
        MarkovFreeTopologicalGroup.lift fCont
      refine ⟨⟨lifted, fun a b ↦ map_mul lifted a b, lifted.continuous⟩, ?_, fun g hg ↦ ?_⟩
      · ext x
        exact MarkovFreeTopologicalGroup.lift_of fCont x
      · let gHom : MarkovFreeTopologicalGroup X →ₜ* G.carrier :=
          { toFun := g.toFun
            map_one' := map_one (MonoidHom.mk' g.toFun g.mem_hom.1)
            map_mul' := g.mem_hom.1
            continuous_toFun := g.mem_hom.2 }
        have hEq : gHom = lifted :=
          MarkovFreeTopologicalGroup.lift_unique fCont gHom fun x ↦ ConcreteCategory.congr_hom hg x
        exact TSetHom.ext (funext fun w ↦ DFunLike.congr_fun hEq w)
  exact ⟨MarkovFreeTopologicalGroup.isEmbedding_of, ⟨hUniv⟩,
    fun _ _ hY₀ ↦ ⟨universalArrowUniqueIso hY₀ hUniv⟩⟩

end FreeTopologicalGroups

end Papers.arxiv_2310_19528
