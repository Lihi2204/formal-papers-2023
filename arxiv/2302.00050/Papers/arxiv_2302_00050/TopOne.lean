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

public import PaperLib.Topology.Separation.Ultraspace
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat
public import Papers.arxiv_2302_00050.GabrielUlmer
public import Papers.arxiv_2302_00050.SmoothnessTop
public import Papers.arxiv_2302_00050.HausdorffSmallness
public import Papers.arxiv_2302_00050.TopZero

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.WithTopology
import TauCeti.Topology.Category.TopCat.Limits.Basic

/-!
# Smallness in `Top₁` and the Four-Category Summary

This module formalizes Section 6 together with Corollary 3.6 and the Section 1
four-category summary table of Adámek–Hušek–Rosický–Tholen, *Smallness in Topology*
(`arXiv:2302.00050v1`), under standard Lean axioms:

1. **Remark 6.1 (, `main.tex:791-800`)**: `Top1Cat.{u}` (`isTop1.{u}`) is closed in
   `TopCat.{u}` under monomorphisms and under directed colimits of monomorphisms, and free
   ultraspaces (`TopologicalSpace.IsFreeUltraspace`) are precisely the atoms of the lattice of `T₁`
   topologies (co-atoms in the classical coarser-to-finer order), generating every `T₁` topology
   via `TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space`.
2. **Theorem 6.2 (, `main.tex:802-829`)**: an object `X : Top1Cat.{u}` is finitely
   generated (equivalently, finitely small with respect to monomorphisms) if and only if `X.obj`
   is finite.
3. **Example 6.3 (`main.tex:834-861`)**: for every infinite type `X : Type u`, a maximal almost
   disjoint family of infinite subsets covering `X` yields a directed diagram `madCofiniteDiagram X`
   of proper subspaces of `CofiniteTopology X` whose colimit is `CofiniteTopology X`.
4. **Theorem 6.4 (, `main.tex:872-906`)**:
   - Part (1): an object `X : Top1Cat.{u}` is finitely generated with respect to embeddings if and
     only if `X.obj` is finite.
   - Part (2): every countable compact `T₁` space is finitely small with respect to embeddings, and
     every `T₁` space finitely small with respect to embeddings is compact; however, the converse
     direction (`Countable X.obj`) claimed in `arXiv:2302.00050v1` is false — every
     `CofiniteTopology α`, including the uncountable space `CofiniteTopology (ℵ₁).ord.ToType`, is
     finitely small with respect to embeddings in `Top1Cat.{u}`.
5. **Corollary 3.6 (, `main.tex:479-482`) & Section 1 table (`main.tex:225-233`)**:
   complete smallness summary across `TopCat.{u}`, `Top0Cat.{u}`, `Top1Cat.{u}`, and `HausCat.{u}`.

## Main declarations

- `Papers.arxiv_2302_00050.isTop1_of_mono`,
  `Papers.arxiv_2302_00050.isTop1_colimit_of_directed_monomorphisms`,
  `Papers.arxiv_2302_00050.isT1Atom_iff_isFreeUltraspace`: **Remark 6.1**.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedObj_top1Cat_iff`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_monomorphisms_top1Cat_iff`: **Theorem 6.2**.
- `Papers.arxiv_2302_00050.madFamily`, `Papers.arxiv_2302_00050.madCofiniteDiagram`,
  `Papers.arxiv_2302_00050.isColimitMadCofiniteCocone`: **Example 6.3**.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedWRT_embeddings_top1Cat_iff`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_embeddings_top1Cat_of_countable_compact`,
  `Papers.arxiv_2302_00050.compactSpace_of_isFinitelySmallWRT_embeddings_top1Cat`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_embeddings_cofiniteTopology`,
  `Papers.arxiv_2302_00050.exists_uncountable_isFinitelySmallWRT_embeddings_top1Cat` and
  `Papers.arxiv_2302_00050.not_forall_isFinitelySmallWRT_embeddings_top1Cat_iff_countable_compact`
  (with non-vacuity `Papers.arxiv_2302_00050.exists_nontrivial_top1Cat`): **Theorem 6.4**,
  counterexample/disproof to the paper's countability claim, and non-vacuity.
- `Papers.arxiv_2302_00050.cor_finiteGeneration_iff_finitelySmall_monomorphisms`,
  `Papers.arxiv_2302_00050.cor_finiteGeneration_iff_finitelySmall_openEmbeddings`,
  `Papers.arxiv_2302_00050.summary_smallness_topCat`,
  `Papers.arxiv_2302_00050.summary_smallness_top0Cat`,
  `Papers.arxiv_2302_00050.summary_smallness_hausCat`,
  `Papers.arxiv_2302_00050.summary_smallness_top1Cat`: **Corollary 3.6** and the
  four-category summary.

## Source correspondence

- `arXiv:2302.00050v1`, Remark 6.1 (, `main.tex:791-800`):
  `isTop1_of_mono`, `isTop1_colimit_of_directed_monomorphisms`,
  `isColimitMapTop1CoconeOfDirectedMonomorphisms`,
  `mono_colimit_ι_of_directed_monomorphisms_top1Cat`, `isT1Atom_iff_isFreeUltraspace`.
- `arXiv:2302.00050v1`, Theorem 6.2 (, `main.tex:802-829`):
  `isFinitelyGeneratedObj_top1Cat_iff`, `isFinitelySmallWRT_monomorphisms_top1Cat_iff`.
- `arXiv:2302.00050v1`, Example 6.3 (`main.tex:834-861`):
  `madFamily`, `madCofiniteDiagram`, `madCofiniteCocone`, `isColimitMadCofiniteCocone`,
  `madCofiniteStageSet_ne_univ`.
- `arXiv:2302.00050v1`, Theorem 6.4 (, `main.tex:872-906`):
  `isFinitelyGeneratedWRT_embeddings_top1Cat_iff`,
  `isFinitelySmallWRT_embeddings_top1Cat_of_countable_compact`,
  `compactSpace_of_isFinitelySmallWRT_embeddings_top1Cat`,
  `not_forall_isFinitelySmallWRT_embeddings_top1Cat_iff_countable_compact`.
- `arXiv:2302.00050v1`, Corollary 3.6 (, `main.tex:479-482`) & Section 1 table
  (`main.tex:225-233`): `cor_finiteGeneration_iff_finitelySmall_monomorphisms`,
  `cor_finiteGeneration_iff_finitelySmall_openEmbeddings`, `summary_smallness_topCat`,
  `summary_smallness_top0Cat`, `summary_smallness_hausCat`, `summary_smallness_top1Cat`.

## Formalization Notes

- `arXiv:2302.00050v1`, Theorem 6.4(2) (, `main.tex:878, 888-891`; also
  `main.tex:201-202, 230`): the paper asserts that a `T₁` space is finitely small with respect to
  embeddings if and only if it is countable and compact, claiming that for any uncountable `T₁`
  space `X`, `X_cof` is a continuous chain of proper subspaces `(X_j)_cof` via Remark 3.7. Both
  the chain-continuity step (which fails at `j = ω`, where the colimit is discrete rather than
  cofinite) and the countability necessity claim are false:
  `isFinitelySmallWRT_embeddings_cofiniteTopology` proves that `CofiniteTopology α` is finitely
  small with respect to embeddings in `Top1Cat.{u}` for every type `α`, yielding the uncountable
  counterexample `exists_uncountable_isFinitelySmallWRT_embeddings_top1Cat` and literal disproof
  `not_forall_isFinitelySmallWRT_embeddings_top1Cat_iff_countable_compact` (with non-vacuity
  witness `exists_nontrivial_top1Cat`). The sound halves
  `isFinitelySmallWRT_embeddings_top1Cat_of_countable_compact` and
  `compactSpace_of_isFinitelySmallWRT_embeddings_top1Cat` remain valid.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Cardinal Topology TopologicalSpace

universe u

private theorem isOpen_of_eq_top1 {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hV : IsOpen V) (hUV : U = V) : IsOpen U :=
  hUV ▸ hV

private noncomputable def isInitialTop1_of_isEmpty {X : Top1Cat.{u}} (hX : IsEmpty X.obj) :
    IsInitial X where
  desc _ := ObjectProperty.homMk (TopCat.ofHom ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩)
  fac _ j := j.as.elim
  uniq _ _ _ := isTop1.hom_ext <| TopCat.ext fun x ↦ hX.elim x

private noncomputable def topCatIsColimitOfFilteredTop1 {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ TopCat.{u}} (c : Cocone F)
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
  exact isOpen_of_eq_top1 ((s.ι.app j).hom.continuous.isOpen_preimage V hV)
    (Set.ext fun x ↦ by simp [← hfac x])

private noncomputable def isColimitLiftTop1Cocone {I : Type*} [Category* I]
    (D : I ⥤ Top1Cat.{u}) {c : Cocone (D ⋙ isTop1.{u}.ι)} (hc : IsColimit c)
    (hcT1 : isTop1.{u} c.pt) :
    IsColimit
      ({ pt := ⟨c.pt, hcT1⟩
         ι :=
           { app := fun i ↦ ObjectProperty.homMk (c.ι.app i)
             naturality := fun _ _ u ↦ isTop1.hom_ext (c.w u) } } : Cocone D) where
  desc s := ObjectProperty.homMk (hc.desc (isTop1.ι.mapCocone s))
  fac s i := isTop1.hom_ext (hc.fac (isTop1.ι.mapCocone s) i)
  uniq s m hm := isTop1.hom_ext <| hc.uniq (isTop1.ι.mapCocone s) m.hom fun i ↦
    congrArg InducedCategory.Hom.hom (hm i)

/-! ### Section 6a: Remark 6.1 — Directed Monomorphism Closure and Free Ultraspaces -/

section Remark61

/-- `isTop1.{u}` is closed under monomorphisms in `TopCat.{u}`: any space admitting a continuous
injection into a `T₁` space is `T₁`. -/
theorem isTop1_of_mono {X Y : TopCat.{u}} (f : X ⟶ Y) [Mono f] (hY : isTop1.{u} Y) :
    isTop1.{u} X := by
  have : T1Space Y := isTop1_iff.mp hY
  exact isTop1_iff.mpr <|
    t1Space_of_injective_of_continuous ((TopCat.mono_iff_injective f).mp inferInstance)
      f.hom.continuous

/-- **Remark 6.1(1)** (, `main.tex:794`): `Top1Cat.{u}` (`isTop1.{u}`) is closed in
`TopCat.{u}` under colimits of directed diagrams of monomorphisms. -/
theorem isTop1_colimit_of_directed_monomorphisms (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ Top1Cat.{u})
    (hD : DiagramIn (MorphismProperty.monomorphisms Top1Cat.{u}) D)
    (c : Cocone (D ⋙ isTop1.{u}.ι)) (hc : IsColimit c) : isTop1.{u} c.pt := by
  have hinjD : ∀ ⦃i j : I⦄ (hij : i ≤ j),
      Function.Injective ((D ⋙ isTop1.{u}.ι).map (homOfLE hij)) := fun _ _ hij ↦
    (mono_iff_injective_of_reflective (D.map (homOfLE hij))).mp
      ((MorphismProperty.monomorphisms.iff _).mp (diagramIn_iff.mp hD (homOfLE hij)))
  have hinj_ι : ∀ i : I, Function.Injective (c.ι.app i) :=
    TauCeti.TopCat.injective_ι_of_isColimit hinjD hc
  rw [isTop1_iff]
  refine @T1Space.mk c.pt c.pt.str fun z ↦ ?_
  rw [TopCat.isClosed_iff_of_isColimit c hc]
  intro i
  have : T1Space ((D ⋙ isTop1.{u}.ι).obj i) := isTop1_iff.mp (D.obj i).property
  exact Set.Subsingleton.isClosed fun x₁ hx₁ x₂ hx₂ ↦ hinj_ι i (hx₁.trans hx₂.symm)

/-- Every colimit cocone of a directed diagram of monomorphisms in `Top1Cat.{u}` maps via
`isTop1.{u}.ι` to a colimit cocone in `TopCat.{u}`. -/
noncomputable def isColimitMapTop1CoconeOfDirectedMonomorphisms (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ Top1Cat.{u})
    (hD : DiagramIn (MorphismProperty.monomorphisms Top1Cat.{u}) D)
    {c : Cocone D} (hc : IsColimit c) : IsColimit (isTop1.{u}.ι.mapCocone c) := by
  let c₀ := colimit.cocone (D ⋙ isTop1.{u}.ι)
  let hc₀ := colimit.isColimit (D ⋙ isTop1.{u}.ι)
  let hc₀' := isColimitLiftTop1Cocone D hc₀
    (isTop1_colimit_of_directed_monomorphisms I D hD c₀ hc₀)
  let e := hc₀'.coconePointUniqueUpToIso hc
  refine IsColimit.ofIsoColimit hc₀ (Cocone.ext (isTop1.{u}.ι.mapIso e) fun i ↦ ?_)
  exact congrArg InducedCategory.Hom.hom (hc₀'.comp_coconePointUniqueUpToIso_hom hc i)

/-- **Remark 6.1(1)** (, `main.tex:795`): Every colimit leg `c.ι.app i` of a
directed diagram of monomorphisms in `Top1Cat.{u}` is a monomorphism. -/
theorem mono_colimit_ι_of_directed_monomorphisms_top1Cat (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ Top1Cat.{u})
    (hD : DiagramIn (MorphismProperty.monomorphisms Top1Cat.{u}) D)
    {c : Cocone D} (hc : IsColimit c) (i : I) : Mono (c.ι.app i) := by
  have hinjD : ∀ ⦃j k : I⦄ (hjk : j ≤ k),
      Function.Injective ((D ⋙ isTop1.{u}.ι).map (homOfLE hjk)) := fun _ _ hjk ↦
    (mono_iff_injective_of_reflective (D.map (homOfLE hjk))).mp
      ((MorphismProperty.monomorphisms.iff _).mp (diagramIn_iff.mp hD (homOfLE hjk)))
  exact mono_of_injective _ <|
    TauCeti.TopCat.injective_ι_of_isColimit hinjD
      (isColimitMapTop1CoconeOfDirectedMonomorphisms I D hD hc) i

/-- Any supremum (`sSup` in Mathlib's coarser-is-larger order) of `T₁` topologies on `X` is a
`T₁` topology. -/
theorem t1Space_sSup {X : Type u} {T : Set (TopologicalSpace X)}
    (hT : ∀ t ∈ T, @T1Space X t) : @T1Space X (sSup T) :=
  @T1Space.mk X (sSup T) fun x ↦ isClosed_sSup_iff.mpr fun t ht ↦ @T1Space.t1 X t (hT t ht) x

/-- **Remark 6.1(2)** (, `main.tex:797-799`): In Mathlib's lattice
`TopologicalSpace X` (`⊥` discrete, `≤` finer-than), the non-discrete `T₁` topologies whose only
strictly finer `T₁` topology is `⊥` (the co-atoms of the classical lattice of `T₁` topologies) are
precisely the free ultraspaces `TopologicalSpace.IsFreeUltraspace`. -/
theorem isT1Atom_iff_isFreeUltraspace {X : Type u} (t : TopologicalSpace X) :
    (@T1Space X t ∧ t ≠ ⊥ ∧ ∀ u : TopologicalSpace X, @T1Space X u → u < t → u = ⊥) ↔
      TopologicalSpace.IsFreeUltraspace t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ht1, hne, hatom⟩
    have hrep : t = sSup {u : TopologicalSpace X | TopologicalSpace.IsFreeUltraspace u ∧ u ≤ t} :=
      TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space t ht1
    have hneSet :
        {u : TopologicalSpace X | TopologicalSpace.IsFreeUltraspace u ∧ u ≤ t}.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      rw [hEmp, sSup_empty] at hrep
      exact hne hrep
    obtain ⟨u, huFree, hut⟩ := hneSet
    have huT1 : @T1Space X u := TopologicalSpace.T1Space.of_isFreeUltraspace huFree
    rcases TopologicalSpace.isFreeUltraspace_iff.mp huFree with ⟨x, U, hU, rfl⟩
    have huNeBot : ultraspace x U ≠ ⊥ :=
      (TopologicalSpace.bot_lt_ultraspace_of_le_cofinite x hU).ne'
    have huEq : ultraspace x U = t := by
      by_contra hne'
      exact huNeBot (hatom _ huT1 (lt_of_le_of_ne hut hne'))
    exact TopologicalSpace.isFreeUltraspace_iff.mpr ⟨x, U, hU, huEq.symm⟩
  · intro htFree
    rcases TopologicalSpace.isFreeUltraspace_iff.mp htFree with ⟨x, U, hU, rfl⟩
    have hAtom := TopologicalSpace.isAtom_ultraspace_of_le_cofinite x hU
    exact ⟨TopologicalSpace.t1Space_ultraspace_of_le_cofinite x hU, hAtom.1,
      fun u _ hut ↦ hAtom.2 u hut⟩

end Remark61

/-! ### Section 6b: Theorem 6.2 — Finitely Generated Objects in `Top₁` -/

section Theorem62

private theorem exists_infinite_subset_notMem_ultrafilters {X : Type u} :
    ∀ (L : List (Ultrafilter X)) (Y : Set X), Y.Infinite →
      ∃ A ⊆ Y, A.Infinite ∧ ∀ U ∈ L, A ∉ U
  | [], Y, hY => ⟨Y, Set.Subset.rfl, hY, fun _ h ↦ by simp at h⟩
  | U :: L', Y, hY => by
      obtain ⟨A', hA'Y, hA'inf, hA'L⟩ := exists_infinite_subset_notMem_ultrafilters L' Y hY
      let ι : ℕ ↪ A' := hA'inf.natEmbedding
      let f₀ : ℕ → X := fun n ↦ (ι (2 * n)).1
      let f₁ : ℕ → X := fun n ↦ (ι (2 * n + 1)).1
      have hf₀_inj : Function.Injective f₀ := fun m n h ↦ by
        have h' : 2 * m = 2 * n := ι.injective (Subtype.val_injective h)
        omega
      have hf₁_inj : Function.Injective f₁ := fun m n h ↦ by
        have h' : 2 * m + 1 = 2 * n + 1 := ι.injective (Subtype.val_injective h)
        omega
      let A₀ : Set X := Set.range f₀
      let A₁ : Set X := Set.range f₁
      have hA₀sub : A₀ ⊆ A' := by rintro _ ⟨n, rfl⟩; exact (ι (2 * n)).2
      have hA₁sub : A₁ ⊆ A' := by rintro _ ⟨n, rfl⟩; exact (ι (2 * n + 1)).2
      have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ by
        have h' : 2 * m = 2 * n + 1 := ι.injective (Subtype.val_injective (hm.trans hn.symm))
        omega
      by_cases h0 : A₀ ∈ U
      · refine ⟨A₁, hA₁sub.trans hA'Y, Set.infinite_range_of_injective hf₁_inj, fun V hV ↦ ?_⟩
        rcases List.mem_cons.mp hV with rfl | hVL'
        · intro h1
          have hempty : (∅ : Set X) ∈ (V : Filter X) :=
            hdisj.inter_eq ▸ Filter.inter_mem h0 h1
          exact Filter.empty_notMem _ hempty
        · exact fun h1 ↦ hA'L V hVL' (Filter.mem_of_superset h1 hA₁sub)
      · refine ⟨A₀, hA₀sub.trans hA'Y, Set.infinite_range_of_injective hf₀_inj, fun V hV ↦ ?_⟩
        rcases List.mem_cons.mp hV with rfl | hVL'
        · exact h0
        · exact fun h0' ↦ hA'L V hVL' (Filter.mem_of_superset h0' hA₀sub)

private abbrev FreeUltraBelow (X : Top1Cat.{u}) : Type u :=
  {u : TopologicalSpace X.obj // TopologicalSpace.IsFreeUltraspace u ∧ u ≤ X.obj.str}

@[instance_reducible]
private def freeUltraSup (X : Top1Cat.{u}) (F : Finset (FreeUltraBelow X)) :
    TopologicalSpace X.obj :=
  sSup ((fun u : FreeUltraBelow X ↦ u.1) '' (F : Set (FreeUltraBelow X)))

private theorem freeUltraSup_mono {X : Top1Cat.{u}} {F₁ F₂ : Finset (FreeUltraBelow X)}
    (hF : F₁ ≤ F₂) : freeUltraSup X F₁ ≤ freeUltraSup X F₂ :=
  sSup_le_sSup (Set.image_mono (Finset.coe_subset.mpr hF))

private theorem freeUltraSup_le {X : Top1Cat.{u}} (F : Finset (FreeUltraBelow X)) :
    freeUltraSup X F ≤ X.obj.str :=
  sSup_le fun _ ⟨u, _, hut⟩ ↦ hut ▸ u.2.2

private theorem t1Space_freeUltraSup (X : Top1Cat.{u}) (F : Finset (FreeUltraBelow X)) :
    @T1Space X.obj (freeUltraSup X F) :=
  t1Space_sSup fun _ ⟨u, _, hut⟩ ↦ hut ▸ TopologicalSpace.T1Space.of_isFreeUltraspace u.2.1

private abbrev freeUltraDiagram (X : Top1Cat.{u}) : Finset (FreeUltraBelow X) ⥤ Top1Cat.{u} where
  obj F :=
    ⟨TopCat.of (WithTopology X.obj (freeUltraSup X F)),
      isTop1_iff.mpr <| @t1Space_of_injective_of_continuous
        (WithTopology X.obj (freeUltraSup X F)) X.obj inferInstance (freeUltraSup X F)
        WithTopology.ofTopology (WithTopology.ofTopology_injective _)
        (continuous_def.mpr fun _ hU ↦ (WithTopology.isOpen_iff (s := _ ⁻¹' _)).mpr hU)
        (t1Space_freeUltraSup X F)⟩
  map {_ F₂} hF := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun z ↦ WithTopology.toTopology (freeUltraSup X F₂) (WithTopology.ofTopology z),
      continuous_def.mpr fun U hU ↦ (WithTopology.isOpen_iff (s := _ ⁻¹' U)).mpr
        (freeUltraSup_mono (leOfHom hF) _ ((WithTopology.isOpen_iff (s := U)).mp hU))⟩
  map_id _ := isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl

private theorem diagramIn_monomorphisms_freeUltraDiagram (X : Top1Cat.{u}) :
    DiagramIn (MorphismProperty.monomorphisms Top1Cat.{u}) (freeUltraDiagram X) :=
  diagramIn_iff.mpr fun _ F₂ _ ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
    mono_of_injective _ fun _ _ h ↦ by
      have h' := congrArg (WithTopology.ofTopology (t := freeUltraSup X F₂)) h
      exact WithTopology.ofTopology_injective _ (by simpa using h')

private abbrev freeUltraCocone (X : Top1Cat.{u}) : Cocone (freeUltraDiagram X ⋙ isTop1.{u}.ι) where
  pt := X.obj
  ι :=
    { app := fun F ↦ TopCat.ofHom
        ⟨WithTopology.ofTopology, continuous_def.mpr fun U hU ↦
          (WithTopology.isOpen_iff (s := _ ⁻¹' U)).mpr (freeUltraSup_le F U hU)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

private noncomputable def isColimitFreeUltraCocone (X : Top1Cat.{u}) :
    IsColimit (freeUltraCocone X) := by
  refine topCatIsColimitOfFilteredTop1 (freeUltraCocone X) ?_ ?_ ?_
  · intro x
    exact ⟨∅, WithTopology.toTopology (freeUltraSup X ∅) x, rfl⟩
  · intro F x y hxy
    exact ⟨F, 𝟙 F, WithTopology.ofTopology_injective _ hxy⟩
  · intro U hU
    change X.obj.str.IsOpen U
    rw [TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space X.obj.str inferInstance]
    refine isOpen_sSup_iff.mpr fun t ⟨htFree, htLe⟩ ↦ ?_
    let u : FreeUltraBelow X := ⟨t, htFree, htLe⟩
    have hopenU := (WithTopology.isOpen_iff (s := WithTopology.ofTopology ⁻¹' U)).mp (hU {u})
    have hEq : freeUltraSup X {u} = t := by
      simp [freeUltraSup, u]
    rw [hEq] at hopenU
    exact hopenU

private theorem finite_of_isFinitelyGeneratedObj_top1Cat {X : Top1Cat.{u}}
    (hX : IsFinitelyGeneratedObj.{u} X) : Finite X.obj := by
  classical
  have hcTop1 : IsColimit
      ({ pt := X
         ι :=
           { app := fun F ↦ ObjectProperty.homMk ((freeUltraCocone X).ι.app F)
             naturality := fun _ _ _ ↦ isTop1.hom_ext (TopCat.ext fun _ ↦ rfl) } } :
        Cocone (freeUltraDiagram X)) :=
    isColimitLiftTop1Cocone (freeUltraDiagram X) (isColimitFreeUltraCocone X) X.property
  obtain ⟨F, g, hg⟩ := (isFinitelyGeneratedWRT_iff.mp (isFinitelyGeneratedObj_iff.mp hX)
    (Finset (FreeUltraBelow X)) (freeUltraDiagram X)
    (diagramIn_monomorphisms_freeUltraDiagram X) _ hcTop1).exists_hom (𝟙 X)
  have hle : X.obj.str ≤ freeUltraSup X F := continuous_id_iff_le.mp <| by
    have hcont : Continuous g.hom.hom := g.hom.hom.continuous
    have hgf : ∀ x : X.obj, WithTopology.ofTopology (g.hom.hom x) = x := fun x ↦ congr($hg x)
    refine continuous_def.mpr fun U hU ↦ ?_
    have hpre : g.hom.hom ⁻¹' (WithTopology.ofTopology ⁻¹' U) = U := by
      ext x
      change WithTopology.ofTopology (g.hom.hom x) ∈ U ↔ x ∈ U
      rw [hgf x]
    rw [← hpre]
    exact hcont.isOpen_preimage _
      ((WithTopology.isOpen_iff (s := WithTopology.ofTopology ⁻¹' U)).mpr hU)
  have hEq : X.obj.str = freeUltraSup X F := le_antisymm hle (freeUltraSup_le F)
  have hfinNotIso : {x : X.obj | ¬ IsOpen ({x} : Set X.obj)}.Finite := by
    have hsub := TopologicalSpace.finite_not_isOpen_singleton_of_sSup_finite_isFreeUltraspace
      (M := (fun u : FreeUltraBelow X ↦ u.1) '' (F : Set (FreeUltraBelow X)))
      (F.finite_toSet.image _) (fun _ ⟨u, _, hut⟩ ↦ hut ▸ u.2.1)
    rw [show {x : X.obj | ¬ IsOpen ({x} : Set X.obj)} =
        {x : X.obj | ¬ (sSup ((fun u : FreeUltraBelow X ↦ u.1) ''
          (F : Set (FreeUltraBelow X)))).IsOpen {x}} by
      ext x
      change ¬ X.obj.str.IsOpen {x} ↔ ¬ (freeUltraSup X F).IsOpen {x}
      rw [hEq]]
    exact hsub
  by_contra hnotfin
  have : Infinite X.obj := not_finite_iff_infinite.mp hnotfin
  let Y : Set X.obj := {x : X.obj | IsOpen ({x} : Set X.obj)}
  have hYinf : Y.Infinite := by
    simpa [Y, Set.compl_ofPred] using hfinNotIso.infinite_compl
  let ufOf : FreeUltraBelow X → Ultrafilter X.obj := fun u ↦
    (TopologicalSpace.isFreeUltraspace_iff.mp u.2.1).choose_spec.choose
  let L : List (Ultrafilter X.obj) := F.toList.map ufOf
  obtain ⟨A, hAY, hAinf, hAL⟩ := exists_infinite_subset_notMem_ultrafilters L Y hYinf
  have hAclosed : IsClosed A := by
    rw [hEq, freeUltraSup, isClosed_sSup_iff]
    rintro _ ⟨u, huF, rfl⟩
    obtain ⟨_, huEq⟩ := (TopologicalSpace.isFreeUltraspace_iff.mp u.2.1).choose_spec.choose_spec
    have hmemL : ufOf u ∈ L := List.mem_map.mpr ⟨u, Finset.mem_toList.mpr huF, rfl⟩
    change @IsClosed X.obj u.1 A
    rw [huEq, TopologicalSpace.isClosed_ultraspace_iff_mem_imp]
    intro hAU
    exact False.elim (hAL _ hmemL hAU)
  let stage : Finset A → Set X.obj := fun Z ↦ Aᶜ ∪ (Subtype.val '' (Z : Set A))
  have hstage_open : ∀ Z : Finset A, IsOpen (stage Z) := fun Z ↦ by
    have hZopen : IsOpen (Subtype.val '' (Z : Set A)) := by
      rw [show Subtype.val '' (Z : Set A) = ⋃ a ∈ Z, {a.1} by ext x; simp]
      exact isOpen_biUnion fun a _ ↦ hAY a.2
    exact hAclosed.isOpen_compl.union hZopen
  let D : Finset A ⥤ Top1Cat.{u} :=
    { obj := fun Z ↦ ⟨TopCat.of (stage Z), isTop1_iff.mpr inferInstance⟩
      map := fun {_ _} hZ ↦ ObjectProperty.homMk <| TopCat.ofHom
        ⟨Set.inclusion (Set.union_subset_union_right _
          (Set.image_mono (Finset.coe_subset.mpr (leOfHom hZ)))), continuous_inclusion _⟩
      map_id := fun _ ↦ isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hDmono : DiagramIn (MorphismProperty.monomorphisms Top1Cat.{u}) D :=
    diagramIn_iff.mpr fun _ Z₂ _ ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
      mono_of_injective _ fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : stage Z₂ → X.obj) h)
  let cTop : Cocone (D ⋙ isTop1.{u}.ι) :=
    { pt := X.obj
      ι := { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
             naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  have hcTop : IsColimit cTop := by
    refine topCatIsColimitOfFilteredTop1 cTop ?_ ?_ ?_
    · intro x
      by_cases hxA : x ∈ A
      · exact ⟨{⟨x, hxA⟩}, ⟨x, Or.inr ⟨⟨x, hxA⟩, by simp, rfl⟩⟩, rfl⟩
      · exact ⟨∅, ⟨x, Or.inl hxA⟩, rfl⟩
    · intro Z x y hxy
      exact ⟨Z, 𝟙 Z, Subtype.ext hxy⟩
    · intro U hU
      have hunion : U = ⋃ Z : Finset A, Subtype.val '' (Subtype.val ⁻¹' U : Set (stage Z)) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Subtype.exists,
          exists_and_right, exists_eq_right]
        constructor
        · intro hxU
          by_cases hxA : x ∈ A
          · exact ⟨{⟨x, hxA⟩}, Or.inr ⟨⟨x, hxA⟩, by simp, rfl⟩, hxU⟩
          · exact ⟨∅, Or.inl hxA, hxU⟩
        · rintro ⟨_, _, hxU⟩
          exact hxU
      rw [hunion]
      exact isOpen_iUnion fun Z ↦ (hstage_open Z).isOpenEmbedding_subtypeVal.isOpenMap _ (hU Z)
  let cTop1 : Cocone D :=
    { pt := X
      ι := { app := fun Z ↦ ObjectProperty.homMk (cTop.ι.app Z)
             naturality := fun _ _ _ ↦ isTop1.hom_ext (TopCat.ext fun _ ↦ rfl) } }
  have hcTop1' : IsColimit cTop1 := isColimitLiftTop1Cocone D hcTop X.property
  obtain ⟨Z, k, hk⟩ := (isFinitelyGeneratedWRT_iff.mp (isFinitelyGeneratedObj_iff.mp hX)
    (Finset A) D hDmono cTop1 hcTop1').exists_hom (𝟙 X)
  have hAsubZ : A ⊆ Subtype.val '' (Z : Set A) := fun a ha ↦ by
    have haeq : (k.hom.hom a).1 = a := congr($hk a)
    rcases (k.hom.hom a).2 with hac | haZ
    · exact False.elim (hac (by rwa [haeq]))
    · rwa [haeq] at haZ
  exact hAinf ((Z.finite_toSet.image _).subset hAsubZ)

/-- **Theorem 6.2** (, `main.tex:802-829`): An object `X : Top1Cat.{u}` is finitely
generated (with respect to monomorphisms) if and only if its underlying set `X.obj` is finite. -/
theorem isFinitelyGeneratedObj_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj := by
  refine ⟨finite_of_isFinitelyGeneratedObj_top1Cat, fun _ ↦ ?_⟩
  have : DiscreteTopology X.obj := Finite.instDiscreteTopology
  have htop : IsFinitelyGeneratedObj.{u} X.obj := isFinitelyGeneratedObj_of_finite_discrete
  rw [isFinitelyGeneratedObj_iff, isFinitelyGeneratedWRT_iff] at htop ⊢
  intro I _ _ _ D hD c hc
  have hD_top : DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (D ⋙ isTop1.{u}.ι) :=
    diagramIn_iff.mpr fun _ _ u ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
      (TopCat.mono_iff_injective _).mpr <|
        (mono_iff_injective_of_reflective (D.map u)).mp
          ((MorphismProperty.monomorphisms.iff _).mp (diagramIn_iff.mp hD u))
  have hc_top : IsColimit (isTop1.{u}.ι.mapCocone c) :=
    isColimitMapTop1CoconeOfDirectedMonomorphisms I D hD hc
  have hfac := htop I (D ⋙ isTop1.{u}.ι) hD_top (isTop1.{u}.ι.mapCocone c) hc_top
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
  · obtain ⟨i, g, hg⟩ := hfac.exists_hom f.hom
    exact ⟨i, ObjectProperty.homMk g, isTop1.hom_ext hg⟩
  · obtain ⟨j, hij, heq⟩ := hfac.exists_eq g.hom g'.hom (congrArg InducedCategory.Hom.hom hgg')
    exact ⟨j, hij, isTop1.hom_ext heq⟩

/-- Finite-and-discrete equivalence form of **Theorem 6.2** (, `main.tex:230`): an
object `X : Top1Cat.{u}` is finitely generated if and only if `X.obj` is finite and discrete. -/
theorem isFinitelyGeneratedObj_top1Cat_iff_finite_discrete {X : Top1Cat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj ∧ DiscreteTopology X.obj :=
  isFinitelyGeneratedObj_top1Cat_iff.trans
    ⟨fun _ ↦ ⟨inferInstance, Finite.instDiscreteTopology⟩, fun h ↦ h.1⟩

/-- **Theorem 6.2 & Corollary 3.3(1) for `Top₁`**: An object `X : Top1Cat.{u}` is finitely small
with respect to monomorphisms if and only if `X.obj` is finite. -/
theorem isFinitelySmallWRT_monomorphisms_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top1Cat.{u}) X ↔ Finite X.obj :=
  (isFinitelySmallWRT_monomorphisms_subcat_iff_isFinitelyGeneratedObj isTop1.{u}
    (fun _ _ f _ hY ↦ isTop1_of_mono f hY)
    (fun I _ _ _ D hD c hc ↦ isTop1_colimit_of_directed_monomorphisms I D hD c hc) X).trans
    isFinitelyGeneratedObj_top1Cat_iff

end Theorem62

/-! ### Section 6c: Example 6.3 — Maximal Almost Disjoint Cofinite Subspace Diagram -/

section Example63

private noncomputable def madDisjointSeq (X : Type u) [Infinite X] : ℕ → Set X :=
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let φ : ℕ × ℕ ↪ X := ⟨fun p ↦ ι (Nat.pairEquiv p), ι.injective.comp Nat.pairEquiv.injective⟩
  fun k ↦ match k with
    | 0 => (Set.range fun n : ℕ ↦ φ (0, n)) ∪ (Set.range φ)ᶜ
    | k + 1 => Set.range fun n : ℕ ↦ φ (k + 1, n)

private theorem madDisjointSeq_infinite (X : Type u) [Infinite X] (k : ℕ) :
    (madDisjointSeq X k).Infinite := by
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let φ : ℕ × ℕ ↪ X := ⟨fun p ↦ ι (Nat.pairEquiv p), ι.injective.comp Nat.pairEquiv.injective⟩
  have hrow : ∀ m : ℕ, (Set.range fun n : ℕ ↦ φ (m, n)).Infinite := fun m ↦
    Set.infinite_range_of_injective fun n₁ n₂ h ↦ (Prod.ext_iff.mp (φ.injective h)).2
  cases k with
  | zero => exact (hrow 0).mono Set.subset_union_left
  | succ k => exact hrow (k + 1)

private theorem madDisjointSeq_pairwise_disjoint (X : Type u) [Infinite X] :
    Pairwise fun k₁ k₂ ↦ Disjoint (madDisjointSeq X k₁) (madDisjointSeq X k₂) := by
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let φ : ℕ × ℕ ↪ X := ⟨fun p ↦ ι (Nat.pairEquiv p), ι.injective.comp Nat.pairEquiv.injective⟩
  have hrow : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
      Disjoint (Set.range fun n : ℕ ↦ φ (k₁, n)) (Set.range fun n : ℕ ↦ φ (k₂, n)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨n₁, rfl⟩ ⟨n₂, hn₂⟩
    exact hne (Prod.ext_iff.mp (φ.injective hn₂)).1.symm
  intro k₁ k₂ hne
  rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂
  · exact (hne rfl).elim
  · refine Set.disjoint_union_left.mpr ⟨hrow hne, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨n, rfl⟩
    exact hx ⟨(k₂ + 1, n), rfl⟩
  · refine Set.disjoint_union_right.mpr ⟨hrow hne, ?_⟩
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hx ⟨(k₁ + 1, n), rfl⟩
  · exact hrow hne

private theorem madDisjointSeq_iUnion (X : Type u) [Infinite X] :
    (⋃ k : ℕ, madDisjointSeq X k) = Set.univ := by
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let φ : ℕ × ℕ ↪ X := ⟨fun p ↦ ι (Nat.pairEquiv p), ι.injective.comp Nat.pairEquiv.injective⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ Set.range φ
  · rcases hx with ⟨⟨k, n⟩, rfl⟩
    cases k with
    | zero => exact ⟨0, Or.inl ⟨n, rfl⟩⟩
    | succ k => exact ⟨k + 1, ⟨n, rfl⟩⟩
  · exact ⟨0, Or.inr hx⟩

private theorem madDisjointSeq_injective (X : Type u) [Infinite X] :
    Function.Injective (madDisjointSeq X) := by
  intro k₁ k₂ h
  by_contra hne
  obtain ⟨x, hx⟩ := (madDisjointSeq_infinite X k₁).nonempty
  have hx₂ : x ∈ madDisjointSeq X k₂ := h ▸ hx
  exact Set.disjoint_left.mp (madDisjointSeq_pairwise_disjoint X hne) hx hx₂

private theorem exists_madFamily (X : Type u) [Infinite X] :
    ∃ 𝒜 : Set (Set X),
      Set.range (madDisjointSeq X) ⊆ 𝒜 ∧
        (∀ A ∈ 𝒜, A.Infinite) ∧
        (𝒜.Pairwise fun A₁ A₂ ↦ (A₁ ∩ A₂).Finite) ∧
        ∀ P : Set X, P.Infinite → ∃ A ∈ 𝒜, (P ∩ A).Infinite := by
  let S : Set (Set (Set X)) :=
    {𝒜 | Set.range (madDisjointSeq X) ⊆ 𝒜 ∧ (∀ A ∈ 𝒜, A.Infinite) ∧
      𝒜.Pairwise fun A₁ A₂ ↦ (A₁ ∩ A₂).Finite}
  have hBase : Set.range (madDisjointSeq X) ∈ S := by
    refine ⟨Set.Subset.rfl, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact madDisjointSeq_infinite X k
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hdisj : Disjoint (madDisjointSeq X k₁) (madDisjointSeq X k₂) :=
        madDisjointSeq_pairwise_disjoint X fun h ↦ hne (congrArg _ h)
      rw [hdisj.inter_eq]
      exact Set.finite_empty
  obtain ⟨𝒜, _, hMax⟩ := zorn_subset_nonempty S (fun c hcS hchain ⟨𝒜₀, h𝒜₀c⟩ ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hsc ↦ Set.subset_sUnion_of_mem hsc⟩
    · exact (hcS h𝒜₀c).1.trans (Set.subset_sUnion_of_mem h𝒜₀c)
    · rintro A ⟨𝒜', h𝒜'c, hAA'⟩
      exact (hcS h𝒜'c).2.1 A hAA'
    · rintro A₁ ⟨𝒜₁, h₁, hA₁⟩ A₂ ⟨𝒜₂, h₂, hA₂⟩ hne
      rcases hchain.total h₁ h₂ with hsub | hsub
      · exact (hcS h₂).2.2 (hsub hA₁) hA₂ hne
      · exact (hcS h₁).2.2 hA₁ (hsub hA₂) hne) _ hBase
  refine ⟨𝒜, hMax.prop.1, hMax.prop.2.1, hMax.prop.2.2, fun P hPinf ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hPnot : P ∉ 𝒜 := fun hPA ↦ hPinf (by simpa using hnone P hPA)
  have hS' : insert P 𝒜 ∈ S := by
    refine ⟨hMax.prop.1.trans (Set.subset_insert P 𝒜), ?_, ?_⟩
    · rintro A (rfl | hA)
      · exact hPinf
      · exact hMax.prop.2.1 A hA
    · rintro A₁ (rfl | hA₁) A₂ (rfl | hA₂) hne
      · exact (hne rfl).elim
      · exact hnone A₂ hA₂
      · rw [Set.inter_comm]; exact hnone A₁ hA₁
      · exact hMax.prop.2.2 hA₁ hA₂ hne
  have hEq : insert P 𝒜 = 𝒜 := (hMax.eq_of_le hS' (Set.subset_insert P 𝒜)).symm
  exact hPnot (hEq ▸ Set.mem_insert P 𝒜)

/-- Maximal almost disjoint family of infinite subsets of an infinite type `X` extending the
partition `madDisjointSeq X` (`arXiv:2302.00050v1`, Example 6.3). -/
noncomputable def madFamily (X : Type u) [Infinite X] : Set (Set X) :=
  (exists_madFamily X).choose

private theorem madDisjointSeq_subset_madFamily (X : Type u) [Infinite X] :
    Set.range (madDisjointSeq X) ⊆ madFamily X :=
  (exists_madFamily X).choose_spec.1

private theorem infinite_of_mem_madFamily (X : Type u) [Infinite X] {A : Set X}
    (hA : A ∈ madFamily X) : A.Infinite :=
  (exists_madFamily X).choose_spec.2.1 A hA

private theorem pairwise_finite_inter_madFamily (X : Type u) [Infinite X] :
    (madFamily X).Pairwise fun A₁ A₂ ↦ (A₁ ∩ A₂).Finite :=
  (exists_madFamily X).choose_spec.2.2.1

private theorem exists_infinite_inter_madFamily (X : Type u) [Infinite X] {P : Set X}
    (hP : P.Infinite) : ∃ A ∈ madFamily X, (P ∩ A).Infinite :=
  (exists_madFamily X).choose_spec.2.2.2 P hP

private theorem sUnion_madFamily (X : Type u) [Infinite X] : ⋃₀ madFamily X = Set.univ := by
  rw [← Set.univ_subset_iff, ← madDisjointSeq_iUnion X]
  exact Set.iUnion_subset fun k ↦
    Set.subset_sUnion_of_mem (madDisjointSeq_subset_madFamily X ⟨k, rfl⟩)

/-- Directed index type of finite subcollections of `madFamily X` (**Example 6.3**). -/
abbrev MadCofiniteIndex (X : Type u) [Infinite X] : Type u :=
  Finset (madFamily X)

/-- Stage subspace `CofiniteTopology.of '' (⋃ A ∈ F, A.1)` of `CofiniteTopology X` associated to
`F : MadCofiniteIndex X` (**Example 6.3**, `main.tex:846-848`). -/
abbrev madCofiniteStageSet (X : Type u) [Infinite X] (F : MadCofiniteIndex X) :
    Set (CofiniteTopology X) :=
  CofiniteTopology.of '' (⋃ A ∈ F, A.1)

/-- Every stage `madCofiniteStageSet X F` in Example 6.3 is a proper subset of
`CofiniteTopology X` (`main.tex:848-850`). -/
theorem madCofiniteStageSet_ne_univ (X : Type u) [Infinite X] (F : MadCofiniteIndex X) :
    madCofiniteStageSet X F ≠ Set.univ := by
  let S : Set (Set X) := Subtype.val '' (F : Set (madFamily X))
  have hSfin : S.Finite := F.finite_toSet.image _
  have hRinf : (Set.range (madDisjointSeq X)).Infinite :=
    Set.infinite_range_of_injective (madDisjointSeq_injective X)
  obtain ⟨_, ⟨k, rfl⟩, hkS⟩ := (hRinf.sdiff hSfin).nonempty
  have hkFam : madDisjointSeq X k ∈ madFamily X := madDisjointSeq_subset_madFamily X ⟨k, rfl⟩
  intro hUniv
  have hcov : (Set.univ : Set X) = ⋃ A ∈ F, A.1 := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    have hx : CofiniteTopology.of x ∈ madCofiniteStageSet X F := hUniv ▸ Set.mem_univ _
    rcases hx with ⟨y, hy, hyx⟩
    have hy' : y = x := CofiniteTopology.of.injective hyx
    exact Set.mem_iUnion₂.mp (hy' ▸ hy)
  have hBk : madDisjointSeq X k = ⋃ A ∈ F, (madDisjointSeq X k ∩ A.1) := by
    rw [← Set.inter_iUnion₂, ← hcov, Set.inter_univ]
  have hfin : (madDisjointSeq X k).Finite := by
    rw [hBk]
    refine F.finite_toSet.biUnion fun A hAF ↦ ?_
    have hne : madDisjointSeq X k ≠ A.1 := fun heq ↦ hkS ⟨A, hAF, heq.symm⟩
    exact pairwise_finite_inter_madFamily X hkFam A.2 hne
  exact (madDisjointSeq_infinite X k) hfin

/-- The directed diagram `madCofiniteDiagram X` of proper subspaces of `CofiniteTopology X`
indexed by `MadCofiniteIndex X` in `Top1Cat.{u}` (**Example 6.3**, `main.tex:846-848`). -/
noncomputable abbrev madCofiniteDiagram (X : Type u) [Infinite X] :
    MadCofiniteIndex X ⥤ Top1Cat.{u} where
  obj F := ⟨TopCat.of (madCofiniteStageSet X F), isTop1_iff.mpr inferInstance⟩
  map {_ _} hF := ObjectProperty.homMk <| TopCat.ofHom
    ⟨Set.inclusion (Set.image_mono (Set.biUnion_mono (Finset.coe_subset.mpr (leOfHom hF))
      fun _ _ ↦ Set.Subset.rfl)), continuous_inclusion _⟩
  map_id _ := isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isTop1.hom_ext <| TopCat.ext fun _ ↦ rfl

/-- All connecting morphisms of `madCofiniteDiagram X` are subspace embeddings in `Top1Cat.{u}`. -/
theorem diagramIn_embeddings_madCofiniteDiagram (X : Type u) [Infinite X] :
    DiagramIn (subcatEmbeddings isTop1.{u}) (madCofiniteDiagram X) :=
  diagramIn_iff.mpr fun _ _ hF ↦ subcatEmbeddings_iff.mpr
    (Topology.IsEmbedding.inclusion (Set.image_mono (Set.biUnion_mono
      (Finset.coe_subset.mpr (leOfHom hF)) fun _ _ ↦ Set.Subset.rfl)))

/-- Canonical cocone on `madCofiniteDiagram X ⋙ isTop1.{u}.ι` with vertex
`CofiniteTopology X` in `TopCat.{u}` (**Example 6.3**, `main.tex:852-860`). -/
noncomputable abbrev madCofiniteCocone (X : Type u) [Infinite X] :
    Cocone (madCofiniteDiagram X ⋙ isTop1.{u}.ι) where
  pt := TopCat.of (CofiniteTopology X)
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

/-- `madCofiniteCocone X` is a colimit cocone in `TopCat.{u}` (**Example 6.3**,
`main.tex:852-860`). -/
noncomputable def isColimitMadCofiniteCocone (X : Type u) [Infinite X] :
    IsColimit (madCofiniteCocone X) := by
  refine topCatIsColimitOfFilteredTop1 (madCofiniteCocone X) ?_ ?_ ?_
  · intro z
    have hz : CofiniteTopology.of.symm z ∈ ⋃₀ madFamily X :=
      (sUnion_madFamily X).symm ▸ Set.mem_univ _
    obtain ⟨A, hAFam, hxA⟩ := hz
    refine ⟨{⟨A, hAFam⟩},
      ⟨z, CofiniteTopology.of.symm z, ?_, CofiniteTopology.of.apply_symm_apply z⟩, rfl⟩
    exact Set.mem_biUnion (Finset.mem_singleton_self _) hxA
  · intro F x y hxy
    exact ⟨F, 𝟙 F, Subtype.ext hxy⟩
  · intro U hU
    rw [← isClosed_compl_iff, CofiniteTopology.isClosed_iff]
    by_contra hbad
    push Not at hbad
    obtain ⟨hPneUniv, hPnotFin⟩ := hbad
    let P : Set (CofiniteTopology X) := Uᶜ
    have hPclosed : ∀ F : MadCofiniteIndex X,
        IsClosed (Subtype.val ⁻¹' P : Set (madCofiniteStageSet X F)) := fun F ↦
      (hU F).isClosed_compl
    let P₀ : Set X := CofiniteTopology.of.symm '' P
    have hP₀inf : P₀.Infinite := hPnotFin.image CofiniteTopology.of.symm.injective.injOn
    obtain ⟨A, hAFam, hPAinf⟩ := exists_infinite_inter_madFamily X hP₀inf
    have hAsub : A ⊆ P₀ := by
      have hclA := hPclosed {⟨A, hAFam⟩}
      rw [isClosed_induced_iff] at hclA
      obtain ⟨K, hKclosed, hKpre⟩ := hclA
      rcases CofiniteTopology.isClosed_iff.mp hKclosed with rfl | hKfin
      · intro a haA
        have haStage : CofiniteTopology.of a ∈ madCofiniteStageSet X {⟨A, hAFam⟩} :=
          ⟨a, Set.mem_biUnion (Finset.mem_singleton_self _) haA, rfl⟩
        have hmem : (⟨CofiniteTopology.of a, haStage⟩ :
            madCofiniteStageSet X {⟨A, hAFam⟩}) ∈ Subtype.val ⁻¹' P := by
          rw [← hKpre]; exact Set.mem_univ _
        exact ⟨CofiniteTopology.of a, hmem, CofiniteTopology.of.symm_apply_apply a⟩
      · have hsubFin : (CofiniteTopology.of '' (P₀ ∩ A)).Finite := by
          refine hKfin.subset fun z ⟨a, ⟨⟨z', hz'P, hz'a⟩, haA⟩, rza⟩ ↦ ?_
          have hz_eq : z = z' := by
            rw [← rza, ← hz'a, CofiniteTopology.of.apply_symm_apply]
          have hzStage : z ∈ madCofiniteStageSet X {⟨A, hAFam⟩} :=
            ⟨a, Set.mem_biUnion (Finset.mem_singleton_self _) haA, rza⟩
          have hzPre : (⟨z, hzStage⟩ : madCofiniteStageSet X {⟨A, hAFam⟩}) ∈ Subtype.val ⁻¹' P :=
            hz_eq ▸ hz'P
          rw [← hKpre] at hzPre
          exact hzPre
        exact False.elim (hPAinf (hsubFin.of_finite_image CofiniteTopology.of.injective.injOn))
    obtain ⟨z₀, hz₀P⟩ := Set.nonempty_compl.mpr hPneUniv
    let x₀ : X := CofiniteTopology.of.symm z₀
    have hx₀P₀ : x₀ ∉ P₀ := fun ⟨z, hzP, hzx⟩ ↦
      hz₀P (CofiniteTopology.of.symm.injective hzx ▸ hzP)
    have hx₀Uni : x₀ ∈ ⋃₀ madFamily X := (sUnion_madFamily X).symm ▸ Set.mem_univ x₀
    obtain ⟨B, hBFam, hx₀B⟩ := hx₀Uni
    let F' : MadCofiniteIndex X := {⟨A, hAFam⟩, ⟨B, hBFam⟩}
    have hclF' := hPclosed F'
    rw [isClosed_induced_iff] at hclF'
    obtain ⟨K', hK'closed, hK'pre⟩ := hclF'
    rcases CofiniteTopology.isClosed_iff.mp hK'closed with rfl | hK'fin
    · have hx₀Stage : z₀ ∈ madCofiniteStageSet X F' :=
        ⟨x₀, Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx₀B,
          CofiniteTopology.of.apply_symm_apply z₀⟩
      have hz₀P' : (⟨z₀, hx₀Stage⟩ : madCofiniteStageSet X F') ∈ Subtype.val ⁻¹' P := by
        rw [← hK'pre]; exact Set.mem_univ _
      exact hz₀P hz₀P'
    · have hsubFin : (CofiniteTopology.of '' A).Finite := by
        refine hK'fin.subset fun z ⟨a, haA, rza⟩ ↦ ?_
        have haP₀ : a ∈ P₀ := hAsub haA
        rcases haP₀ with ⟨z', hz'P, hz'a⟩
        have hz_eq : z = z' := by
          rw [← rza, ← hz'a, CofiniteTopology.of.apply_symm_apply]
        have hzStage : z ∈ madCofiniteStageSet X F' :=
          ⟨a, Set.mem_biUnion (Finset.mem_insert_self _ _) haA, rza⟩
        have hzPre : (⟨z, hzStage⟩ : madCofiniteStageSet X F') ∈ Subtype.val ⁻¹' P :=
          hz_eq ▸ hz'P
        rw [← hK'pre] at hzPre
        exact hzPre
      exact infinite_of_mem_madFamily X hAFam
        (hsubFin.of_finite_image CofiniteTopology.of.injective.injOn)

/-- `madCofiniteCocone X` lifts to a colimit cocone in `Top1Cat.{u}` (**Example 6.3**). -/
noncomputable def isColimitMadCofiniteTop1Cocone (X : Type u) [Infinite X] :
    IsColimit
      ({ pt := ⟨TopCat.of (CofiniteTopology X), isTop1_iff.mpr inferInstance⟩
         ι :=
           { app := fun F ↦ ObjectProperty.homMk ((madCofiniteCocone X).ι.app F)
             naturality := fun _ _ _ ↦ isTop1.hom_ext (TopCat.ext fun _ ↦ rfl) } } :
        Cocone (madCofiniteDiagram X)) :=
  isColimitLiftTop1Cocone (madCofiniteDiagram X) (isColimitMadCofiniteCocone X)
    (isTop1_iff.mpr inferInstance)

end Example63

/-! ### Section 6d: Theorem 6.4 — Embeddings in `Top₁` and the Uncountable Cofinite Erratum -/

section Theorem64

private noncomputable def isColimitMapTop1CoconeOfEmbeddings
    {J : Type u} [PartialOrder J] [IsDirected J (· ≤ ·)]
    {D : J ⥤ Top1Cat.{u}} (hD : DiagramIn (subcatEmbeddings isTop1.{u}) D)
    {c : Cocone D} (hc : IsColimit c) : IsColimit (isTop1.{u}.ι.mapCocone c) :=
  isColimitMapTop1CoconeOfDirectedMonomorphisms J D
    (hD.mono (subcatEmbeddings_le_monomorphisms isTop1.{u})) hc

private theorem isEmbedding_colimit_ι_top1Cat
    {J : Type u} [PartialOrder J] [IsDirected J (· ≤ ·)]
    {D : J ⥤ Top1Cat.{u}} (hD : DiagramIn (subcatEmbeddings isTop1.{u}) D)
    {c : Cocone D} (hc : IsColimit c) (j : J) :
    Topology.IsEmbedding (c.ι.app j).hom := by
  have hD_top : DiagramIn TopCat.isEmbedding (D ⋙ isTop1.{u}.ι) :=
    diagramIn_iff.mpr fun _ _ u ↦ (TopCat.isEmbedding_iff _).mpr <|
      subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u)
  exact isEmbedding_colimit_ι_of_directed hD_top (isColimitMapTop1CoconeOfEmbeddings hD hc) j

/-- **Theorem 6.4(1)** (, `main.tex:876, 883-886`): An object `X : Top1Cat.{u}` is
finitely generated with respect to embeddings if and only if `X.obj` is finite. -/
theorem isFinitelyGeneratedWRT_embeddings_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTop1.{u}) X ↔ Finite X.obj := by
  refine ⟨fun hfg ↦ ?_, fun _ ↦
    (isFinitelyGeneratedObj_iff.mp (isFinitelyGeneratedObj_top1Cat_iff.mpr ‹_›)).antitone
      (subcatEmbeddings_le_monomorphisms isTop1.{u})⟩
  by_contra hnotfin
  have : Infinite X.obj := not_finite_iff_infinite.mp hnotfin
  let f : X ⟶ ⟨TopCat.of (CofiniteTopology X.obj), isTop1_iff.mpr inferInstance⟩ :=
    ObjectProperty.homMk (TopCat.ofHom ⟨CofiniteTopology.of, CofiniteTopology.continuous_of⟩)
  obtain ⟨F, g, hg⟩ := (isFinitelyGeneratedWRT_iff.mp hfg (MadCofiniteIndex X.obj)
    (madCofiniteDiagram X.obj) (diagramIn_embeddings_madCofiniteDiagram X.obj) _
    (isColimitMadCofiniteTop1Cocone X.obj)).exists_hom f
  have huniv : madCofiniteStageSet X.obj F = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    have hzx : (g.hom.hom (CofiniteTopology.of.symm z)).1 = z := by
      have hg' := congr($hg (CofiniteTopology.of.symm z))
      change (g.hom.hom (CofiniteTopology.of.symm z)).1 =
          CofiniteTopology.of (CofiniteTopology.of.symm z) at hg'
      simpa using hg'
    exact hzx ▸ (g.hom.hom (CofiniteTopology.of.symm z)).2
  exact madCofiniteStageSet_ne_univ X.obj F huniv

/-- **Theorem 6.4(2a), sound half** (, `main.tex:890`): Every object
`X : Top1Cat.{u}` that is finitely small with respect to embeddings has a compact underlying space
`X.obj`. -/
theorem compactSpace_of_isFinitelySmallWRT_embeddings_top1Cat {X : Top1Cat.{u}}
    (hSmall : IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X) : CompactSpace X.obj :=
  isFinitelySmallWRT_openEmbeddings_top1Cat_iff.mp
    (hSmall.antitone (subcatOpenEmbeddings_le_subcatEmbeddings isTop1.{u}))

private theorem exists_strictMono_cofinal_of_cof_eq_aleph0 {J : Type u} [LinearOrder J]
    [Nonempty J] [NoMaxOrder J] (hcof : Order.cof J = ℵ₀) :
    ∃ g : ℕ → J, StrictMono g ∧ ∀ j : J, ∃ n : ℕ, j ≤ g n := by
  obtain ⟨s, hsCof, hsCard⟩ := Order.exists_cof_eq J
  have hsCount : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hsCard.trans hcof).le
  have hsNe : s.Nonempty := hsCof.nonempty
  have : Countable s := hsCount.to_subtype
  have : Nonempty s := hsNe.to_subtype
  obtain ⟨f₀, hf₀⟩ := exists_surjective_nat s
  let f : ℕ → J := fun n ↦ (f₀ n).1
  let g : ℕ → J := Nat.rec (f 0) fun n gn ↦ max (f (n + 1)) (exists_gt gn).choose
  refine ⟨g, strictMono_nat_of_lt_succ fun n ↦ ?_, fun j ↦ ?_⟩
  · exact (exists_gt (g n)).choose_spec.trans_le (le_max_right _ _)
  · obtain ⟨y, hys, hjy⟩ := hsCof j
    obtain ⟨n, hn⟩ := hf₀ ⟨y, hys⟩
    have hfn : f n = y := congrArg Subtype.val hn
    refine ⟨n, hjy.trans (hfn ▸ ?_)⟩
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _

private theorem exists_factor_of_compactSpace_of_cof_eq_aleph0
    {X : Top1Cat.{u}} [CompactSpace X.obj]
    {J : Type u} [LinearOrder J] [Nonempty J] [NoMaxOrder J]
    (hcof : Order.cof J = ℵ₀) (D : J ⥤ Top1Cat.{u})
    (hD : DiagramIn (subcatEmbeddings isTop1.{u}) D)
    {c : Cocone D} (hc : IsColimit c) (f : X ⟶ c.pt) :
    ∃ (j : J) (g : X ⟶ D.obj j), g ≫ c.ι.app j = f := by
  classical
  have hc_top : IsColimit (isTop1.{u}.ι.mapCocone c) := isColimitMapTop1CoconeOfEmbeddings hD hc
  have hEmb : ∀ j : J, Topology.IsEmbedding (c.ι.app j).hom := isEmbedding_colimit_ι_top1Cat hD hc
  obtain ⟨g, hgMono, hgCof⟩ := exists_strictMono_cofinal_of_cof_eq_aleph0 hcof
  by_contra hno
  push Not at hno
  have hnotSub : ∀ m : ℕ, ∃ x : X.obj,
      f.hom.hom x ∉ Set.range (c.ι.app (g m)).hom := fun m ↦ by
    by_contra hsub
    push Not at hsub
    let g₀ : X.obj → (D.obj (g m)).obj := fun x ↦ (hsub x).choose
    have hcomp : (c.ι.app (g m)).hom ∘ g₀ = f.hom.hom := funext fun x ↦ (hsub x).choose_spec
    have hg₀_cont : Continuous g₀ :=
      (hEmb (g m)).continuous_iff.mpr (hcomp.symm ▸ f.hom.hom.continuous)
    exact hno (g m) (ObjectProperty.homMk (TopCat.ofHom ⟨g₀, hg₀_cont⟩))
      (isTop1.hom_ext <| TopCat.ext fun x ↦ (hsub x).choose_spec)
  have hstep : ∀ m : ℕ, ∃ (x : X.obj) (m' : ℕ),
      m < m' ∧ f.hom.hom x ∉ Set.range (c.ι.app (g m)).hom ∧
        f.hom.hom x ∈ Set.range (c.ι.app (g m')).hom := by
    intro m
    obtain ⟨x, hx⟩ := hnotSub m
    have hc_type : IsColimit ((forget TopCat).mapCocone (isTop1.{u}.ι.mapCocone c)) :=
      isColimitOfPreserves (forget TopCat) hc_top
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (f.hom.hom x)
    obtain ⟨m₁, hm₁⟩ := hgCof j
    let m' := max m₁ (m + 1)
    have hmm' : m < m' := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
    have hjm' : j ≤ g m' := hm₁.trans (hgMono.monotone (le_max_left _ _))
    refine ⟨x, m', hmm', hx, (D.map (homOfLE hjm')).hom y, ?_⟩
    exact (congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hjm')) y)).trans hy
  let n : ℕ → ℕ := Nat.rec 0 fun _ m ↦ (hstep m).choose_spec.choose
  let x : ℕ → X.obj := fun k ↦ (hstep (n k)).choose
  have hnMono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    (hstep (n k)).choose_spec.choose_spec.1
  have hxNot : ∀ k : ℕ, f.hom.hom (x k) ∉ Set.range (c.ι.app (g (n k))).hom := fun k ↦
    (hstep (n k)).choose_spec.choose_spec.2.1
  have hxMem : ∀ k : ℕ, f.hom.hom (x k) ∈ Set.range (c.ι.app (g (n (k + 1)))).hom := fun k ↦
    (hstep (n k)).choose_spec.choose_spec.2.2
  let a : ℕ → c.pt.obj := fun k ↦ f.hom.hom (x k)
  let A : Set c.pt.obj := Set.range a
  have haInj : Function.Injective a := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨y, hy⟩ := hxMem k₁
      have hle : g (n (k₁ + 1)) ≤ g (n k₂) := hgMono.monotone (hnMono.monotone hlt)
      have hw : (c.ι.app (g (n k₂))).hom ((D.map (homOfLE hle)).hom y) =
          (c.ι.app (g (n (k₁ + 1)))).hom y :=
        congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hle)) y)
      exact hxNot k₂ ⟨(D.map (homOfLE hle)).hom y, hw.trans (hy.trans heq)⟩
    · obtain ⟨y, hy⟩ := hxMem k₂
      have hle : g (n (k₂ + 1)) ≤ g (n k₁) := hgMono.monotone (hnMono.monotone hgt)
      have hw : (c.ι.app (g (n k₁))).hom ((D.map (homOfLE hle)).hom y) =
          (c.ι.app (g (n (k₂ + 1)))).hom y :=
        congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hle)) y)
      exact hxNot k₁ ⟨(D.map (homOfLE hle)).hom y, hw.trans (hy.trans heq.symm)⟩
  have hBclosed : ∀ B ⊆ A, IsClosed B := by
    intro B hBA
    rw [TopCat.isClosed_iff_of_isColimit (isTop1.{u}.ι.mapCocone c) hc_top]
    intro j
    obtain ⟨M, hM⟩ := hgCof j
    have hjM : j ≤ g (n M) := hM.trans (hgMono.monotone (hnMono.id_le M))
    have hsubFin : (c.ι.app j).hom ⁻¹' B ⊆
        (c.ι.app j).hom ⁻¹' (a '' (Finset.range M : Set ℕ)) := by
      intro z hzB
      obtain ⟨k, hk⟩ := hBA hzB
      refine ⟨k, ?_, hk⟩
      by_contra hlt
      rw [Finset.mem_coe, Finset.mem_range] at hlt
      have hMk : M ≤ k := Nat.le_of_not_lt hlt
      have hjk : j ≤ g (n k) := hjM.trans (hgMono.monotone (hnMono.monotone hMk))
      have hw : (c.ι.app (g (n k))).hom ((D.map (homOfLE hjk)).hom z) = (c.ι.app j).hom z :=
        congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hjk)) z)
      exact hxNot k ⟨(D.map (homOfLE hjk)).hom z, hw.trans hk.symm⟩
    have hpreFin : ((c.ι.app j).hom ⁻¹' (a '' (Finset.range M : Set ℕ))).Finite :=
      ((Finset.range M).finite_toSet.image a).preimage (hEmb j).injective.injOn
    have : T1Space ((D ⋙ isTop1.{u}.ι).obj j) := isTop1_iff.mp (D.obj j).property
    exact (hpreFin.subset hsubFin).isClosed
  have hAclosed : IsClosed A := hBclosed A Set.Subset.rfl
  have hDiscA : DiscreteTopology A := by
    rw [discreteTopology_iff_forall_isClosed]
    intro S
    exact isClosed_induced_iff.mpr
      ⟨Subtype.val '' S, hBclosed (Subtype.val '' S) (Subtype.coe_image_subset A S),
        Set.preimage_image_eq S Subtype.val_injective⟩
  have hAcompact : IsCompact A := by
    have himg : f.hom.hom '' (f.hom.hom ⁻¹' A) = A := by
      ext z
      refine ⟨fun ⟨_, hy, hxz⟩ ↦ hxz ▸ hy, fun ⟨k, hk⟩ ↦ ?_⟩
      exact ⟨x k, show f.hom.hom (x k) ∈ A from ⟨k, rfl⟩, hk⟩
    rw [← himg]
    exact (hAclosed.preimage f.hom.hom.continuous).isCompact.image f.hom.hom.continuous
  have : CompactSpace A := isCompact_iff_compactSpace.mp hAcompact
  have : Finite A := finite_of_compact_of_discrete
  have : Finite ℕ := Finite.of_injective (fun k ↦ (⟨a k, Set.mem_range_self k⟩ : A))
    fun k₁ k₂ h ↦ haInj (congrArg Subtype.val h)
  exact not_finite ℕ

/-- **Theorem 6.4(2b), sound direction** (, `main.tex:878, 893-905`): Every
countable compact `T₁` space `X : Top1Cat.{u}` is finitely small with respect to embeddings. -/
theorem isFinitelySmallWRT_embeddings_top1Cat_of_countable_compact {X : Top1Cat.{u}}
    (hCount : Countable X.obj) (hComp : CompactSpace X.obj) :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X := by
  rw [isFinitelySmallWRT_iff]
  intro J _ _ _ _ D _ hD c hc
  by_cases hEmp : IsEmpty X.obj
  · exact isInitial_preservesColimitFactorization D c (isInitialTop1_of_isEmpty hEmp)
  · have hc_top : IsColimit (isTop1.{u}.ι.mapCocone c) := isColimitMapTop1CoconeOfEmbeddings hD hc
    have hEmb : ∀ j : J, Topology.IsEmbedding (c.ι.app j).hom := isEmbedding_colimit_ι_top1Cat hD hc
    rw [preservesColimitFactorization_iff]
    refine ⟨fun f ↦ ?_, fun j g g' hgg' ↦ ⟨j, 𝟙 j, ?_⟩⟩
    · rcases eq_or_lt_of_le (Order.aleph0_le_cof (α := J)) with hcof | hcof
      · exact exists_factor_of_compactSpace_of_cof_eq_aleph0 hcof.symm D hD hc f
      · have hc_type : IsColimit ((forget TopCat).mapCocone (isTop1.{u}.ι.mapCocone c)) :=
          isColimitOfPreserves (forget TopCat) hc_top
        have hex : ∀ x : X.obj, ∃ j : J, f.hom.hom x ∈ Set.range (c.ι.app j).hom := fun x ↦ by
          obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (f.hom.hom x)
          exact ⟨j, y, hy⟩
        let S : Set J := Set.range fun x : X.obj ↦ (hex x).choose
        have hScard : #S < Order.cof J :=
          (Cardinal.mk_range_le.trans (Cardinal.mk_le_aleph0_iff.mpr hCount)).trans_lt hcof
        obtain ⟨j, hj⟩ :=
          (isLambdaDirectedPoset_iff.mp (isLambdaDirectedPoset_of_le_cof le_rfl)) S hScard
        have hmem : ∀ x : X.obj, ∃ y : (D.obj j).obj, (c.ι.app j).hom y = f.hom.hom x :=
          fun x ↦ by
            obtain ⟨y, hy⟩ := (hex x).choose_spec
            have hxle : (hex x).choose ≤ j := hj _ ⟨x, rfl⟩
            have hw : (c.ι.app j).hom ((D.map (homOfLE hxle)).hom y) =
                (c.ι.app (hex x).choose).hom y :=
              congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hxle)) y)
            exact ⟨(D.map (homOfLE hxle)).hom y, hw.trans hy⟩
        let g₀ : X.obj → (D.obj j).obj := fun x ↦ (hmem x).choose
        have hcomp : (c.ι.app j).hom ∘ g₀ = f.hom.hom := funext fun x ↦ (hmem x).choose_spec
        have hg₀_cont : Continuous g₀ :=
          (hEmb j).continuous_iff.mpr (hcomp.symm ▸ f.hom.hom.continuous)
        exact ⟨j, ObjectProperty.homMk (TopCat.ofHom ⟨g₀, hg₀_cont⟩),
          isTop1.hom_ext <| TopCat.ext fun x ↦ (hmem x).choose_spec⟩
    · rw [D.map_id, Category.comp_id]
      exact isTop1.hom_ext <| TopCat.ext fun x ↦ (hEmb j).injective congr($hgg' x)

/-- For every type `α`, `CofiniteTopology α` is compact. -/
theorem compactSpace_cofiniteTopology (α : Type u) : CompactSpace (CofiniteTopology α) := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_⟩
  by_cases hEmp : IsEmpty α
  · refine ⟨∅, fun x _ ↦ hEmp.elim (CofiniteTopology.of.symm x)⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmp
    let z₀ : CofiniteTopology α := CofiniteTopology.of x₀
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ z₀))
    have hfin : (U i₀)ᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hU i₀)) ⟨z₀, hi₀⟩
    classical
    have hpick : ∀ z ∈ (U i₀)ᶜ, ∃ i, z ∈ U i :=
      fun z _ ↦ Set.mem_iUnion.mp (hcov (Set.mem_univ z))
    let t : Finset _ :=
      insert i₀ (hfin.toFinset.attach.image fun z ↦
        (hpick z.1 (hfin.mem_toFinset.mp z.2)).choose)
    refine ⟨t, fun z _ ↦ ?_⟩
    by_cases hz : z ∈ U i₀
    · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hz
    · have hz' : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr hz
      refine Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨z, hz'⟩, Finset.mem_attach _ _, rfl⟩)) ?_
      exact (hpick z (hfin.mem_toFinset.mp hz')).choose_spec

/-- **Counterexample mechanism to Theorem 6.4(2) converse**: For **every** type `α : Type u`
(countable or uncountable), `CofiniteTopology α` is finitely small with respect to embeddings in
`Top1Cat.{u}`. -/
theorem isFinitelySmallWRT_embeddings_cofiniteTopology (α : Type u) :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u})
      ⟨TopCat.of (CofiniteTopology α), isTop1_iff.mpr inferInstance⟩ := by
  classical
  have : CompactSpace (CofiniteTopology α) := compactSpace_cofiniteTopology α
  rw [isFinitelySmallWRT_iff]
  intro J _ _ _ _ D _ hD c hc
  have hc_top : IsColimit (isTop1.{u}.ι.mapCocone c) := isColimitMapTop1CoconeOfEmbeddings hD hc
  have hEmb : ∀ j : J, Topology.IsEmbedding (c.ι.app j).hom := isEmbedding_colimit_ι_top1Cat hD hc
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun j g g' hgg' ↦ ⟨j, 𝟙 j, ?_⟩⟩
  · rcases eq_or_lt_of_le (Order.aleph0_le_cof (α := J)) with hcof | hcof
    · exact exists_factor_of_compactSpace_of_cof_eq_aleph0 hcof.symm D hD hc f
    · by_contra hno
      push Not at hno
      have hnotSub : ∀ j : J, ∃ x : CofiniteTopology α,
          f.hom.hom x ∉ Set.range (c.ι.app j).hom := fun j ↦ by
        by_contra hsub
        push Not at hsub
        let g₀ : CofiniteTopology α → (D.obj j).obj := fun x ↦ (hsub x).choose
        have hcomp : (c.ι.app j).hom ∘ g₀ = f.hom.hom := funext fun x ↦ (hsub x).choose_spec
        have hg₀_cont : Continuous g₀ :=
          (hEmb j).continuous_iff.mpr (hcomp.symm ▸ f.hom.hom.continuous)
        exact hno j (ObjectProperty.homMk (TopCat.ofHom ⟨g₀, hg₀_cont⟩))
          (isTop1.hom_ext <| TopCat.ext fun x ↦ (hsub x).choose_spec)
      have hstep : ∀ j : J, ∃ (x : CofiniteTopology α) (j' : J),
          j < j' ∧ f.hom.hom x ∉ Set.range (c.ι.app j).hom ∧
            f.hom.hom x ∈ Set.range (c.ι.app j').hom := fun j ↦ by
        obtain ⟨x, hx⟩ := hnotSub j
        have hc_type : IsColimit ((forget TopCat).mapCocone (isTop1.{u}.ι.mapCocone c)) :=
          isColimitOfPreserves (forget TopCat) hc_top
        obtain ⟨k, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (f.hom.hom x)
        have hjk : j < k := lt_of_not_ge fun hkj ↦ by
          have hw : (c.ι.app j).hom ((D.map (homOfLE hkj)).hom y) = (c.ι.app k).hom y :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hkj)) y)
          exact hx ⟨(D.map (homOfLE hkj)).hom y, hw.trans hy⟩
        exact ⟨x, k, hjk, hx, y, hy⟩
      let j : ℕ → J := Nat.rec (Classical.arbitrary J) fun _ p ↦ (hstep p).choose_spec.choose
      let x : ℕ → CofiniteTopology α := fun k ↦ (hstep (j k)).choose
      have hjMono : StrictMono j := strictMono_nat_of_lt_succ fun k ↦
        (hstep (j k)).choose_spec.choose_spec.1
      have hxNot : ∀ k : ℕ, f.hom.hom (x k) ∉ Set.range (c.ι.app (j k)).hom := fun k ↦
        (hstep (j k)).choose_spec.choose_spec.2.1
      have hxMem : ∀ k : ℕ, f.hom.hom (x k) ∈ Set.range (c.ι.app (j (k + 1))).hom := fun k ↦
        (hstep (j k)).choose_spec.choose_spec.2.2
      have hfxInj : Function.Injective (fun k ↦ f.hom.hom (x k)) := by
        intro k₁ k₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨y, hy⟩ := hxMem k₁
          have hle : j (k₁ + 1) ≤ j k₂ := hjMono.monotone hlt
          have hw : (c.ι.app (j k₂)).hom ((D.map (homOfLE hle)).hom y) =
              (c.ι.app (j (k₁ + 1))).hom y :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hle)) y)
          exact hxNot k₂ ⟨(D.map (homOfLE hle)).hom y, hw.trans (hy.trans heq)⟩
        · obtain ⟨y, hy⟩ := hxMem k₂
          have hle : j (k₂ + 1) ≤ j k₁ := hjMono.monotone hgt
          have hw : (c.ι.app (j k₁)).hom ((D.map (homOfLE hle)).hom y) =
              (c.ι.app (j (k₂ + 1))).hom y :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hle)) y)
          exact hxNot k₁ ⟨(D.map (homOfLE hle)).hom y, hw.trans (hy.trans heq.symm)⟩
      have hxInj : Function.Injective x := fun k₁ k₂ h ↦ hfxInj (congrArg f.hom.hom h)
      let T : Set J := {u : J | ∀ k : ℕ, j k < u}
      have hTne : T.Nonempty := by
        have hScard : #(Set.range j) < Order.cof J := by
          have hle : #(Set.range j) ≤ (ℵ₀ : Cardinal.{u}) :=
            Cardinal.lift_le_aleph0.mp <| (Cardinal.mk_range_le_lift (f := j)).trans
              (by rw [Cardinal.mk_nat, Cardinal.lift_aleph0])
          exact hle.trans_lt hcof
        have hncof : ¬ IsCofinal (Set.range j) := fun h ↦
          not_le_of_gt hScard (Order.cof_le h)
        rw [not_isCofinal_iff] at hncof
        obtain ⟨u, hu⟩ := hncof
        exact ⟨u, fun k ↦ hu _ ⟨k, rfl⟩⟩
      let m : J := wellFounded_lt.min T hTne
      have hmT : ∀ k : ℕ, j k < m := wellFounded_lt.min_mem T hTne
      have hmLim : Order.IsSuccLimit m := by
        refine Order.IsSuccLimit.mk (not_isMin_of_lt (hmT 0)) ?_
        rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
        intro b hbm
        have hbT : b ∉ T := fun hb ↦ wellFounded_lt.not_lt_min T hb hbm
        simp only [T, Set.mem_ofPred_eq, not_forall, not_lt] at hbT
        obtain ⟨k, hbk⟩ := hbT
        exact ⟨j (k + 1), hbk.trans_lt (hjMono (Nat.lt_succ_self k)), hmT (k + 1)⟩
      let hmColim1 : IsColimit ((Set.principalSegIio m).cocone D) :=
        D.isColimitOfIsWellOrderContinuous m hmLim
      have : IsDirected (Set.Iio m) (· ≤ ·) :=
        ⟨fun a b ↦ ⟨max a b, le_max_left _ _, le_max_right _ _⟩⟩
      let hmColimTop : IsColimit (isTop1.{u}.ι.mapCocone ((Set.principalSegIio m).cocone D)) :=
        isColimitMapTop1CoconeOfEmbeddings
          (hD.whisker (Set.principalSegIio m).monotone.functor) hmColim1
      have hmemM : ∀ k : ℕ, ∃ y : (D.obj m).obj, (c.ι.app m).hom y = f.hom.hom (x k) :=
        fun k ↦ by
          obtain ⟨y, hy⟩ := hxMem k
          have hw : (c.ι.app m).hom ((D.map (homOfLE (hmT (k + 1)).le)).hom y) =
              (c.ι.app (j (k + 1))).hom y :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE (hmT (k + 1)).le)) y)
          exact ⟨(D.map (homOfLE (hmT (k + 1)).le)).hom y, hw.trans hy⟩
      let y : ℕ → (D.obj m).obj := fun k ↦ (hmemM k).choose
      have hySpec : ∀ k : ℕ, (c.ι.app m).hom (y k) = f.hom.hom (x k) :=
        fun k ↦ (hmemM k).choose_spec
      let Atail : Set (D.obj m).obj := Set.range (fun k : ℕ ↦ y (k + 1))
      have hAtailClosed : @IsClosed (D.obj m).obj (D.obj m).obj.str Atail := by
        rw [TopCat.isClosed_iff_of_isColimit _ hmColimTop]
        intro i
        have him : i.1 ≤ m := (Set.mem_Iio.mp i.2).le
        have hiT : i.1 ∉ T := fun hi ↦ wellFounded_lt.not_lt_min T hi i.2
        simp only [T, Set.mem_ofPred_eq, not_forall, not_lt] at hiT
        obtain ⟨N, hiN⟩ := hiT
        have hinjMap : Function.Injective (D.map (homOfLE him)).hom :=
          (subcatEmbeddings_iff.mp (diagramIn_iff.mp hD (homOfLE him))).injective
        have hsub : (D.map (homOfLE him)).hom ⁻¹' Atail ⊆
            (D.map (homOfLE him)).hom ⁻¹' (y '' (Finset.range N : Set ℕ)) := by
          rintro z ⟨k, hk⟩
          change y (k + 1) = (D.map (homOfLE him)).hom z at hk
          refine ⟨k + 1, ?_, hk⟩
          by_contra hlt
          rw [Finset.mem_coe, Finset.mem_range] at hlt
          have hNk : N ≤ k + 1 := Nat.le_of_not_lt hlt
          have hik : i.1 ≤ j (k + 1) := hiN.trans (hjMono.monotone hNk)
          have hw : (c.ι.app m).hom ((D.map (homOfLE him)).hom z) = (c.ι.app i.1).hom z :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE him)) z)
          have hEq : (c.ι.app i.1).hom z = f.hom.hom (x (k + 1)) := by
            calc
              (c.ι.app i.1).hom z = (c.ι.app m).hom ((D.map (homOfLE him)).hom z) := hw.symm
              _ = (c.ι.app m).hom (y (k + 1)) := by rw [hk]
              _ = f.hom.hom (x (k + 1)) := hySpec (k + 1)
          have hw' : (c.ι.app (j (k + 1))).hom ((D.map (homOfLE hik)).hom z) =
              (c.ι.app i.1).hom z :=
            congr($((isTop1.{u}.ι.mapCocone c).w (homOfLE hik)) z)
          exact hxNot (k + 1) ⟨(D.map (homOfLE hik)).hom z, hw'.trans hEq⟩
        have hfin : ((D.map (homOfLE him)).hom ⁻¹'
            (y '' (Finset.range N : Set ℕ))).Finite :=
          ((Finset.range N).finite_toSet.image y).preimage hinjMap.injOn
        have : T1Space ((D.obj i.1).obj) := inferInstance
        exact (hfin.subset hsub).isClosed
      obtain ⟨K, hKclosed, hKpre⟩ := (hEmb m).isInducing.isClosed_iff.mp hAtailClosed
      have hUopen : IsOpen (f.hom.hom ⁻¹' Kᶜ) := hKclosed.isOpen_compl.preimage f.hom.hom.continuous
      have hx0 : x 0 ∈ f.hom.hom ⁻¹' Kᶜ := by
        intro hxK
        have hy0 : y 0 ∈ Atail := by
          rw [← hKpre]
          change (c.ι.app m).hom (y 0) ∈ K
          rwa [hySpec 0]
        rcases hy0 with ⟨k, hk⟩
        have h0k := congrArg (c.ι.app m).hom hk
        rw [hySpec (k + 1), hySpec 0] at h0k
        exact Nat.succ_ne_zero k (hfxInj h0k)
      have hfinCompl : (f.hom.hom ⁻¹' Kᶜ)ᶜ.Finite :=
        (CofiniteTopology.isOpen_iff.mp hUopen) ⟨x 0, hx0⟩
      have htailSub : Set.range (fun k : ℕ ↦ x (k + 1)) ⊆ (f.hom.hom ⁻¹' Kᶜ)ᶜ := by
        rintro _ ⟨k, rfl⟩ hxMemK
        apply hxMemK
        rw [← hySpec (k + 1)]
        change y (k + 1) ∈ (c.ι.app m).hom ⁻¹' K
        rw [hKpre]
        exact ⟨k, rfl⟩
      have htailInf : (Set.range (fun k : ℕ ↦ x (k + 1))).Infinite :=
        Set.infinite_range_of_injective (hxInj.comp Nat.succ_injective)
      exact htailInf (hfinCompl.subset htailSub)
  · rw [D.map_id, Category.comp_id]
    exact isTop1.hom_ext <| TopCat.ext fun x ↦ (hEmb j).injective congr($hgg' x)

/-- **Source erratum counterexample to Theorem 6.4(2)** (, `main.tex:878, 888-891`):
there exists an uncountable `T₁` space (`CofiniteTopology (ℵ₁ : Cardinal.{u}).ord.ToType`) that
is finitely small with respect to embeddings in `Top1Cat.{u}`. -/
theorem exists_uncountable_isFinitelySmallWRT_embeddings_top1Cat :
    ∃ X : Top1Cat.{u}, ¬ Countable X.obj ∧
      IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X := by
  let α : Type u := (ℵ₁ : Cardinal.{u}).ord.ToType
  refine ⟨⟨TopCat.of (CofiniteTopology α), isTop1_iff.mpr inferInstance⟩, ?_,
    isFinitelySmallWRT_embeddings_cofiniteTopology α⟩
  intro hcnt
  have : Countable α := CofiniteTopology.of.injective.countable
  have hle : #α ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr this
  have hcard : #α = ℵ₁ := by simp [α]
  rw [hcard] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle

/-- **Literal disproof of Theorem 6.4(2)** (, `main.tex:878, 888-891`; Section 1
summary, `main.tex:201-202, 230`): it is false that a space `X : Top1Cat.{u}` is finitely small
with respect to embeddings in `Top1Cat.{u}` if and only if `X.obj` is countable and compact. -/
theorem not_forall_isFinitelySmallWRT_embeddings_top1Cat_iff_countable_compact :
    ¬ ∀ X : Top1Cat.{u},
      IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X ↔
        Countable X.obj ∧ CompactSpace X.obj := by
  intro h
  obtain ⟨X, hUncount, hSmall⟩ := exists_uncountable_isFinitelySmallWRT_embeddings_top1Cat.{u}
  exact hUncount ((h X).mp hSmall).1

/-- **Standing-hypothesis non-vacuity witness for Section 6 (`Top1Cat.{u}`)**: `Top1Cat.{u}`
contains nontrivial compact (even finite discrete) `T₁` spaces such as `ULift.{u} Bool`. -/
theorem exists_nontrivial_top1Cat :
    ∃ X : Top1Cat.{u}, Nontrivial X.obj ∧ CompactSpace X.obj :=
  ⟨⟨TopCat.of (ULift.{u} Bool), isTop1_iff.mpr inferInstance⟩, inferInstance, inferInstance⟩

end Theorem64

/-! ### Section 6e: Corollary 3.6 and the Section 1 Four-Category Summary -/

section Corollary36AndSummary

/-- **Theorem 2.5 & Corollary 3.3(1) for `TopCat.{u}`**: A topological space `X : TopCat.{u}` is
finitely small with respect to monomorphisms in `TopCat.{u}` if and only if `X` is finite and
discrete. -/
theorem isFinitelySmallWRT_monomorphisms_topCat_iff {X : TopCat.{u}} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms TopCat.{u}) X ↔
      Finite X ∧ DiscreteTopology X :=
  (isFinitelySmallWRT_iff_isFinitelyGeneratedWRT.{u} (MorphismProperty.monomorphisms TopCat.{u})
    (fun _ _ _ _ _ _ ↦ inferInstance) isClosedUnderDirectedColimits_monomorphisms_topCat).trans
    (isFinitelyGeneratedObj_iff.symm.trans isFinitelyGeneratedObj_topCat_iff)

/-- **Corollary 3.6(1)** (, `main.tex:480`): In `TopCat.{u}`, `HausCat.{u}`,
`Top1Cat.{u}`, and `Top0Cat.{u}`, finite generation is equivalent to finite smallness with respect
to monomorphisms. -/
theorem cor_finiteGeneration_iff_finitelySmall_monomorphisms :
    (∀ X : TopCat.{u}, IsFinitelyGeneratedObj.{u} X ↔
        IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms TopCat.{u}) X) ∧
      (∀ X : HausCat.{u}, IsFinitelyGeneratedObj.{u} X ↔
        IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms HausCat.{u}) X) ∧
      (∀ X : Top1Cat.{u}, IsFinitelyGeneratedObj.{u} X ↔
        IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top1Cat.{u}) X) ∧
      (∀ X : Top0Cat.{u}, IsFinitelyGeneratedObj.{u} X ↔
        IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top0Cat.{u}) X) :=
  ⟨fun _ ↦ isFinitelyGeneratedObj_topCat_iff.trans isFinitelySmallWRT_monomorphisms_topCat_iff.symm,
    fun _ ↦ isFinitelyGeneratedObj_hausCat_iff.trans
      isFinitelySmallWRT_monomorphisms_hausCat_iff.symm,
    fun _ ↦ isFinitelyGeneratedObj_top1Cat_iff.trans
      isFinitelySmallWRT_monomorphisms_top1Cat_iff.symm,
    fun _ ↦ top0Cat_isFinitelyGeneratedObj_iff_isFinitelySmallWRT⟩

/-- **Corollary 3.6(2)** (, `main.tex:481`): In `TopCat.{u}`, `HausCat.{u}`,
`Top1Cat.{u}`, and `Top0Cat.{u}`, finite generation with respect to open embeddings is equivalent
to finite smallness with respect to open embeddings. -/
theorem cor_finiteGeneration_iff_finitelySmall_openEmbeddings :
    (∀ X : TopCat.{u}, IsFinitelyGeneratedWRT.{u} TopCat.isOpenEmbedding X ↔
        IsFinitelySmallWRT.{u} TopCat.isOpenEmbedding X) ∧
      (∀ X : HausCat.{u}, IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X ↔
        IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X) ∧
      (∀ X : Top1Cat.{u}, IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X ↔
        IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X) ∧
      (∀ X : Top0Cat.{u}, IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X ↔
        IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X) :=
  ⟨fun _ ↦ isFinitelyGeneratedWRT_isOpenEmbedding_topCat_iff.trans
      isFinitelySmallWRT_isOpenEmbedding_topCat_iff.symm,
    fun _ ↦ isFinitelyGeneratedWRT_openEmbeddings_hausCat_iff.trans
      isFinitelySmallWRT_openEmbeddings_hausCat_iff.symm,
    fun _ ↦ isFinitelyGeneratedWRT_openEmbeddings_top1Cat_iff.trans
      isFinitelySmallWRT_openEmbeddings_top1Cat_iff.symm,
    fun _ ↦ isFinitelyGeneratedWRT_openEmbeddings_top0Cat_iff.trans
      isFinitelySmallWRT_openEmbeddings_top0Cat_iff.symm⟩

/-- **Section 1 Summary Table, `Top` row** (`main.tex:228`): Complete characterization of all six
smallness notions for `X : TopCat.{u}`. -/
theorem summary_smallness_topCat (X : TopCat.{u}) :
    (IsFinitelyPresentableObj.{u} X ↔ Finite X ∧ DiscreteTopology X) ∧
      (IsFinitelyGeneratedObj.{u} X ↔ Finite X ∧ DiscreteTopology X) ∧
      (IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms TopCat.{u}) X ↔
        Finite X ∧ DiscreteTopology X) ∧
      (IsFinitelyGeneratedWRT.{u} TopCat.isEmbedding X ↔ Finite X) ∧
      (IsFinitelySmallWRT.{u} TopCat.isEmbedding X ↔ Finite X) ∧
      (IsFinitelyGeneratedWRT.{u} TopCat.isOpenEmbedding X ↔ CompactSpace X) ∧
      (IsFinitelySmallWRT.{u} TopCat.isOpenEmbedding X ↔ CompactSpace X) :=
  ⟨isFinitelyPresentableObj_topCat_iff, isFinitelyGeneratedObj_topCat_iff,
    isFinitelySmallWRT_monomorphisms_topCat_iff, isFinitelyGeneratedWRT_isEmbedding_topCat_iff,
    isFinitelySmallWRT_isEmbedding_topCat_iff, isFinitelyGeneratedWRT_isOpenEmbedding_topCat_iff,
    isFinitelySmallWRT_isOpenEmbedding_topCat_iff⟩

/-- **Section 1 Summary Table, `Top₀` row** (`main.tex:229`): Complete characterization of all six
smallness notions for `X : Top0Cat.{u}`. -/
theorem summary_smallness_top0Cat (X : Top0Cat.{u}) :
    (IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj) ∧
      (IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top0Cat.{u}) X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTop0.{u}) X ↔ Finite X.obj) ∧
      (IsFinitelySmallWRT.{u} (subcatEmbeddings isTop0.{u}) X ↔ Finite X.obj) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X ↔ CompactSpace X.obj) ∧
      (IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X ↔ CompactSpace X.obj) :=
  ⟨isFinitelyPresentableObj_top0Cat_iff, isFinitelyGeneratedObj_top0Cat_iff,
    isFinitelySmallWRT_monomorphisms_top0Cat_iff, isFinitelyGeneratedWRT_embeddings_top0Cat_iff,
    isFinitelySmallWRT_embeddings_top0Cat_iff, isFinitelyGeneratedWRT_openEmbeddings_top0Cat_iff,
    isFinitelySmallWRT_openEmbeddings_top0Cat_iff⟩

/-- **Section 1 Summary Table, `Haus` row** (`main.tex:231`): Complete characterization of all six
smallness notions for `X : HausCat.{u}`. -/
theorem summary_smallness_hausCat (X : HausCat.{u}) :
    (IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj) ∧
      (IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms HausCat.{u}) X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj) ∧
      (IsFinitelySmallWRT.{u} (subcatEmbeddings isHaus.{u}) X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X ↔ CompactSpace X.obj) ∧
      (IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X ↔ CompactSpace X.obj) :=
  ⟨isFinitelyPresentableObj_hausCat_iff, isFinitelyGeneratedObj_hausCat_iff,
    isFinitelySmallWRT_monomorphisms_hausCat_iff, isFinitelyGeneratedWRT_embeddings_hausCat_iff,
    isFinitelySmallWRT_embeddings_hausCat_iff, isFinitelyGeneratedWRT_openEmbeddings_hausCat_iff,
    isFinitelySmallWRT_openEmbeddings_hausCat_iff⟩

/-- **Section 1 Summary Table, `Top₁` row** (`main.tex:230`, with Theorem 6.4(2) erratum):
summary characterization of finite presentability, finite generation, monomorphism smallness,
embedding finite generation, open-embedding smallness, together with the valid sufficiency/necessity
halves and uncountable cofinite counterexample for embedding finite smallness in `Top1Cat.{u}`. -/
theorem summary_smallness_top1Cat (X : Top1Cat.{u}) :
    (IsFinitelyPresentableObj.{u} X ↔ IsEmpty X.obj) ∧
      (IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj ∧ DiscreteTopology X.obj) ∧
      (IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top1Cat.{u}) X ↔
        Finite X.obj ∧ DiscreteTopology X.obj) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTop1.{u}) X ↔
        Finite X.obj ∧ DiscreteTopology X.obj) ∧
      ((Countable X.obj ∧ CompactSpace X.obj →
          IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X) ∧
        (IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) X → CompactSpace X.obj) ∧
        (∃ Y : Top1Cat.{u}, ¬ Countable Y.obj ∧
          IsFinitelySmallWRT.{u} (subcatEmbeddings isTop1.{u}) Y)) ∧
      (IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X ↔ CompactSpace X.obj) ∧
      (IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X ↔ CompactSpace X.obj) :=
  ⟨isFinitelyPresentableObj_top1Cat_iff, isFinitelyGeneratedObj_top1Cat_iff_finite_discrete,
    isFinitelySmallWRT_monomorphisms_top1Cat_iff.trans
      ⟨fun _ ↦ ⟨inferInstance, Finite.instDiscreteTopology⟩, fun h ↦ h.1⟩,
    isFinitelyGeneratedWRT_embeddings_top1Cat_iff.trans
      ⟨fun _ ↦ ⟨inferInstance, Finite.instDiscreteTopology⟩, fun h ↦ h.1⟩,
    ⟨fun ⟨hc, hcp⟩ ↦ isFinitelySmallWRT_embeddings_top1Cat_of_countable_compact hc hcp,
      compactSpace_of_isFinitelySmallWRT_embeddings_top1Cat,
      exists_uncountable_isFinitelySmallWRT_embeddings_top1Cat⟩,
    isFinitelyGeneratedWRT_openEmbeddings_top1Cat_iff,
    isFinitelySmallWRT_openEmbeddings_top1Cat_iff⟩

end Corollary36AndSummary

end Papers.arxiv_2302_00050
