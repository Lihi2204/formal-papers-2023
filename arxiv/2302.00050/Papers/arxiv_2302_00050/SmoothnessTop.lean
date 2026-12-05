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

public import PaperLib.Order.Domain.DirectedFiltration
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat

import PaperLib.Order.Domain.ChainComplete
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Category.TopCat.Limits.Basic

/-!
# Directed Colimit Reduction and Smallness in `TopCat`

This module formalizes Section 3.1 of Adámek–Hušek–Rosický–Tholen, *Smallness in Topology*
(`arXiv:2302.00050v1`), under standard Lean axioms:

1. **Categorical smoothness** (Theorem 3.1): in any category with directed colimits, a
   multiplicative isomorphism-closed morphism class `M` is closed under directed colimits iff it is
   closed under colimits of continuous chains; when `M` is closed under directed colimits,
   `IsFinitelySmallWRT M` coincides with `IsFinitelyGeneratedWRT M`.
2. **Directed colimit closure in `TopCat`** (Proposition 3.2, Corollary 3.3, Proposition 3.4,
   Example 3.5): monomorphisms and open embeddings in `TopCat.{u}` are closed under directed
   colimits; directed colimits of embeddings have embedding legs, whereas the mediating map out of
   an `ω`-colimit of embeddings need not be an embedding (`CofiniteTopology` strips in `ℕ × ℕ`).
3. **Smallness characterizations** (Remark 3.7, Theorem 3.8, Corollary 3.9): in `TopCat.{u}`,
   finite generation and finite smallness w.r.t. embeddings coincide with `Finite`, while w.r.t.
   open embeddings in `TopCat.{u}`, `HausCat.{u}`, `Top1Cat.{u}`, and `Top0Cat.{u}` both notions
   coincide with `CompactSpace`.

## Source correspondence

- Theorem 3.1 (, `main.tex:331-376`, `419-423`):
  `isClosedUnderDirectedColimits_of_isClosedUnderContinuousChains`,
  `isClosedUnderDirectedColimits_iff_isClosedUnderContinuousChains`,
  `isFinitelyGeneratedWRT_of_isFinitelySmallWRT`, `isFinitelySmallWRT_iff_isFinitelyGeneratedWRT`.
- Proposition 3.2 (, `main.tex:390-407`):
  `isClosedUnderDirectedColimits_monomorphisms_topCat`,
  `isClosedUnderDirectedColimits_isOpenEmbedding_topCat`.
- Corollary 3.3 (, `main.tex:409-423`):
  `isFinitelySmallWRT_monomorphisms_subcat_iff_isFinitelyGeneratedObj`,
  `isFinitelySmallWRT_subcatOpenEmbeddings_iff_isFinitelyGeneratedWRT`.
- Proposition 3.4 (, `main.tex:425-449`) & Example 3.5 (`main.tex:456-477`):
  `isEmbedding_colimit_ι_of_directed`, `cofiniteStripDiagram`, `cofiniteStripTargetCocone`,
  `example_cofiniteStrip_not_isEmbedding_desc`,
  `not_isClosedUnderContinuousChains_isEmbedding_topCat`,
  `not_isClosedUnderDirectedColimits_isEmbedding_topCat`.
- Remark 3.7 (, `main.tex:487-491`), Theorem 3.8 (, `main.tex:492-518`),
  and Corollary 3.9 (, `main.tex:520-526`):
  `exists_continuous_chain_subsets_card_lt`, `isFinitelyGeneratedWRT_isEmbedding_topCat_iff`,
  `isFinitelySmallWRT_isEmbedding_topCat_iff`, `isFinitelyGeneratedWRT_isOpenEmbedding_topCat_iff`,
  `isFinitelySmallWRT_isOpenEmbedding_topCat_iff`,
  `isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff`, `isFinitelySmallWRT_subcatOpenEmbeddings_iff`,
  `isFinitelyGeneratedWRT_openEmbeddings_hausCat_iff`,
  `isFinitelyGeneratedWRT_openEmbeddings_top1Cat_iff`,
  `isFinitelyGeneratedWRT_openEmbeddings_top0Cat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Cardinal Topology TopologicalSpace
open PaperLib

/-! ### Section 3.1a: Categorical Reduction from Directed Colimits to Continuous Chains -/

section CategoricalSmoothness

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

private noncomputable abbrev greatestCocone {I : Type w} [PartialOrder I] (D : I ⥤ C) {m : I}
    (hm : ∀ i : I, i ≤ m) : Cocone D where
  pt := D.obj m
  ι :=
    { app := fun i ↦ D.map (homOfLE (hm i))
      naturality := fun _ _ _ ↦ by dsimp; rw [Category.comp_id, ← D.map_comp]; congr 1 }

private theorem greatest_ι_retract {I : Type w} [PartialOrder I] {D : I ⥤ C} {c : Cocone D}
    (hc : IsColimit c) {m : I} (hm : ∀ i : I, i ≤ m) :
    c.ι.app m ≫ hc.desc (greatestCocone D hm) = 𝟙 (D.obj m) ∧
      hc.desc (greatestCocone D hm) ≫ c.ι.app m = 𝟙 c.pt := by
  refine ⟨by rw [hc.fac (greatestCocone D hm) m]; exact D.map_id m, hc.hom_ext fun i ↦ ?_⟩
  rw [← Category.assoc, hc.fac (greatestCocone D hm) i, Category.comp_id]
  exact c.w (homOfLE (hm i))

private abbrev subPosetFunctor {I : Type w} [PartialOrder I] (F : Order.DirectedFiltration I)
    (k : F.Idx) : F.carrier k ⥤ I :=
  (Subtype.mono_coe (· ∈ F.carrier k)).functor

private abbrev stageSubdiagram {I : Type w} [PartialOrder I] (D : I ⥤ C)
    (F : Order.DirectedFiltration I) (k : F.Idx) : F.carrier k ⥤ C :=
  subPosetFunctor F k ⋙ D

private noncomputable abbrev stageTransCocone {I : Type w} [PartialOrder I] (D : I ⥤ C)
    (F : Order.DirectedFiltration I) {k l : F.Idx} (hkl : k ≤ l)
    [HasColimit (stageSubdiagram D F l)] : Cocone (stageSubdiagram D F k) where
  pt := colimit (stageSubdiagram D F l)
  ι :=
    { app := fun i ↦ colimit.ι (stageSubdiagram D F l) ⟨i.1, F.mem_of_le hkl i.2⟩
      naturality := fun i j u ↦ by
        dsimp
        rw [Category.comp_id]
        have hij : i.1 ≤ j.1 := leOfHom u
        have hu : (subPosetFunctor F k).map u = (subPosetFunctor F l).map
            (homOfLE hij : (⟨i.1, F.mem_of_le hkl i.2⟩ : F.carrier l) ⟶
              ⟨j.1, F.mem_of_le hkl j.2⟩) := rfl
        rw [hu]
        exact colimit.w (stageSubdiagram D F l) _ }

private noncomputable abbrev filtrationChainFunctor {I : Type w} [PartialOrder I] (D : I ⥤ C)
    (F : Order.DirectedFiltration I) [∀ k : F.Idx, HasColimit (stageSubdiagram D F k)] :
    F.Idx ⥤ C where
  obj k := colimit (stageSubdiagram D F k)
  map u := colimit.desc (stageSubdiagram D F _) (stageTransCocone D F (leOfHom u))
  map_id _ := colimit.hom_ext fun _ ↦ by simp
  map_comp _ _ := colimit.hom_ext fun _ ↦ by simp

private theorem filtrationChainFunctor_ι_map {I : Type w} [PartialOrder I] (D : I ⥤ C)
    (F : Order.DirectedFiltration I) [∀ k : F.Idx, HasColimit (stageSubdiagram D F k)]
    {k l : F.Idx} (hkl : k ≤ l) (i : F.carrier k) :
    colimit.ι (stageSubdiagram D F k) i ≫ (filtrationChainFunctor D F).map (homOfLE hkl) =
      colimit.ι (stageSubdiagram D F l) ⟨i.1, F.mem_of_le hkl i.2⟩ :=
  colimit.ι_desc (stageTransCocone D F hkl) i

private theorem isWellOrderContinuous_filtrationChainFunctor {I : Type w} [PartialOrder I]
    (D : I ⥤ C) (F : Order.DirectedFiltration I)
    [∀ k : F.Idx, HasColimit (stageSubdiagram D F k)] :
    (filtrationChainFunctor D F).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    let Q := filtrationChainFunctor D F
    have hmem : ∀ i : F.carrier m, ∃ j : Set.Iio m, i.1 ∈ F.carrier j.1 := fun i ↦ by
      obtain ⟨j, hjm, hij⟩ := (F.mem_carrier_iff_of_isSuccLimit hm).mp i.2
      exact ⟨⟨j, hjm⟩, hij⟩
    let leg (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ Q)) (i : F.carrier m) :
        D.obj i.1 ⟶ s.pt :=
      colimit.ι (stageSubdiagram D F (hmem i).choose.1) ⟨i.1, (hmem i).choose_spec⟩ ≫
        s.ι.app (hmem i).choose
    have hleg : ∀ (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ Q)) (i : F.carrier m)
        (j : Set.Iio m) (hi : i.1 ∈ F.carrier j.1),
        leg s i = colimit.ι (stageSubdiagram D F j.1) ⟨i.1, hi⟩ ≫ s.ι.app j := by
      intro s i j hi
      let j₀ := (hmem i).choose
      have step : ∀ (a b : Set.Iio m) (hab : a ≤ b) (hia : i.1 ∈ F.carrier a.1),
          colimit.ι (stageSubdiagram D F a.1) ⟨i.1, hia⟩ ≫ s.ι.app a =
            colimit.ι (stageSubdiagram D F b.1) ⟨i.1, F.mem_of_le hab hia⟩ ≫ s.ι.app b := by
        intro a b hab hia
        rw [← s.w (homOfLE hab)]
        dsimp
        rw [← Category.assoc, filtrationChainFunctor_ι_map D F hab]
      exact (step j₀ (max j₀ j) (le_max_left j₀ j) (hmem i).choose_spec).trans
        (step j (max j₀ j) (le_max_right j₀ j) hi).symm
    let mkSubCocone (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ Q)) :
        Cocone (stageSubdiagram D F m) :=
      { pt := s.pt
        ι :=
          { app := leg s
            naturality := fun i₁ i₂ u ↦ by
              dsimp
              obtain ⟨j₁, hi₁⟩ := hmem i₁
              obtain ⟨j₂, hi₂⟩ := hmem i₂
              let j : Set.Iio m := max j₁ j₂
              have h₁ : i₁.1 ∈ F.carrier j.1 := F.mem_of_le (le_max_left j₁ j₂) hi₁
              have h₂ : i₂.1 ∈ F.carrier j.1 := F.mem_of_le (le_max_right j₁ j₂) hi₂
              rw [Category.comp_id, hleg s i₁ j h₁, hleg s i₂ j h₂, ← Category.assoc]
              have hij : i₁.1 ≤ i₂.1 := leOfHom u
              have hw : D.map ((subPosetFunctor F j.1).map
                  (homOfLE hij : (⟨i₁.1, h₁⟩ : F.carrier j.1) ⟶ ⟨i₂.1, h₂⟩)) ≫
                  colimit.ι (stageSubdiagram D F j.1) ⟨i₂.1, h₂⟩ =
                  colimit.ι (stageSubdiagram D F j.1) ⟨i₁.1, h₁⟩ :=
                colimit.w (stageSubdiagram D F j.1) _
              have hu : (subPosetFunctor F m).map u = (subPosetFunctor F j.1).map
                  (homOfLE hij : (⟨i₁.1, h₁⟩ : F.carrier j.1) ⟶ ⟨i₂.1, h₂⟩) := rfl
              rw [hu, hw] } }
    exact
      { desc := fun s ↦ colimit.desc (stageSubdiagram D F m) (mkSubCocone s)
        fac := fun s j ↦ colimit.hom_ext fun i ↦ by
          dsimp [PrincipalSeg.cocone]
          rw [← Category.assoc, filtrationChainFunctor_ι_map D F j.2.le i,
            colimit.ι_desc (mkSubCocone s)]
          exact hleg s ⟨i.1, F.mem_of_le j.2.le i.2⟩ j i.2
        uniq := fun s v hv ↦ colimit.hom_ext fun i ↦ by
          obtain ⟨j, hi⟩ := hmem i
          calc
            colimit.ι (stageSubdiagram D F m) i ≫ v =
                (colimit.ι (stageSubdiagram D F j.1) ⟨i.1, hi⟩ ≫ Q.map (homOfLE j.2.le)) ≫ v := by
              rw [filtrationChainFunctor_ι_map D F j.2.le ⟨i.1, hi⟩]
            _ = colimit.ι (stageSubdiagram D F j.1) ⟨i.1, hi⟩ ≫ s.ι.app j := by
              rw [Category.assoc, ← hv j]; rfl
            _ = (mkSubCocone s).ι.app i := (hleg s i j hi).symm
            _ = colimit.ι (stageSubdiagram D F m) i ≫
                colimit.desc (stageSubdiagram D F m) (mkSubCocone s) :=
              (colimit.ι_desc (mkSubCocone s) i).symm }⟩

private noncomputable abbrev filtrationTargetCocone {I : Type w} [PartialOrder I] (D : I ⥤ C)
    (F : Order.DirectedFiltration I) [∀ k : F.Idx, HasColimit (stageSubdiagram D F k)]
    (c : Cocone D) : Cocone (filtrationChainFunctor D F) where
  pt := c.pt
  ι :=
    { app := fun k ↦ colimit.desc (stageSubdiagram D F k) (c.whisker (subPosetFunctor F k))
      naturality := fun _ _ _ ↦ colimit.hom_ext fun _ ↦ by simp }

private noncomputable def isColimitFiltrationTargetCocone {I : Type w} [PartialOrder I]
    (D : I ⥤ C) (F : Order.DirectedFiltration I)
    [∀ k : F.Idx, HasColimit (stageSubdiagram D F k)] {c : Cocone D} (hc : IsColimit c) :
    IsColimit (filtrationTargetCocone D F c) := by
  let Q := filtrationChainFunctor D F
  let leg (t : Cocone Q) (i : I) : D.obj i ⟶ t.pt :=
    colimit.ι (stageSubdiagram D F (F.exists_mem_carrier i).choose)
      ⟨i, (F.exists_mem_carrier i).choose_spec⟩ ≫ t.ι.app (F.exists_mem_carrier i).choose
  have hleg : ∀ (t : Cocone Q) (i : I) (k : F.Idx) (hi : i ∈ F.carrier k),
      leg t i = colimit.ι (stageSubdiagram D F k) ⟨i, hi⟩ ≫ t.ι.app k := by
    intro t i k hi
    let k₀ := (F.exists_mem_carrier i).choose
    have step : ∀ (a b : F.Idx) (hab : a ≤ b) (hia : i ∈ F.carrier a),
        colimit.ι (stageSubdiagram D F a) ⟨i, hia⟩ ≫ t.ι.app a =
          colimit.ι (stageSubdiagram D F b) ⟨i, F.mem_of_le hab hia⟩ ≫ t.ι.app b := by
      intro a b hab hia
      rw [← t.w (homOfLE hab), ← Category.assoc, filtrationChainFunctor_ι_map D F hab]
    exact (step k₀ (max k₀ k) (le_max_left k₀ k) (F.exists_mem_carrier i).choose_spec).trans
      (step k (max k₀ k) (le_max_right k₀ k) hi).symm
  let mkFullCocone (t : Cocone Q) : Cocone D :=
    { pt := t.pt
      ι :=
        { app := leg t
          naturality := fun i₁ i₂ u ↦ by
            dsimp
            obtain ⟨k₁, hi₁⟩ := F.exists_mem_carrier i₁
            obtain ⟨k₂, hi₂⟩ := F.exists_mem_carrier i₂
            let k := max k₁ k₂
            have h₁ : i₁ ∈ F.carrier k := F.mem_of_le (le_max_left k₁ k₂) hi₁
            have h₂ : i₂ ∈ F.carrier k := F.mem_of_le (le_max_right k₁ k₂) hi₂
            rw [Category.comp_id, hleg t i₁ k h₁, hleg t i₂ k h₂, ← Category.assoc]
            have hij : i₁ ≤ i₂ := leOfHom u
            have hw : D.map ((subPosetFunctor F k).map
                (homOfLE hij : (⟨i₁, h₁⟩ : F.carrier k) ⟶ ⟨i₂, h₂⟩)) ≫
                colimit.ι (stageSubdiagram D F k) ⟨i₂, h₂⟩ =
                colimit.ι (stageSubdiagram D F k) ⟨i₁, h₁⟩ :=
              colimit.w (stageSubdiagram D F k) _
            have hu : u = (subPosetFunctor F k).map
                (homOfLE hij : (⟨i₁, h₁⟩ : F.carrier k) ⟶ ⟨i₂, h₂⟩) := rfl
            rw [hu, hw] } }
  exact
    { desc := fun t ↦ hc.desc (mkFullCocone t)
      fac := fun t k ↦ colimit.hom_ext fun i ↦ by
        dsimp
        rw [← Category.assoc, colimit.ι_desc]
        change c.ι.app i.1 ≫ hc.desc (mkFullCocone t) = _
        rw [hc.fac (mkFullCocone t) i.1]
        exact hleg t i.1 k i.2
      uniq := fun t v hv ↦ hc.hom_ext fun i ↦ by
        obtain ⟨k, hi⟩ := F.exists_mem_carrier i
        rw [hc.fac (mkFullCocone t) i]
        dsimp [mkFullCocone]
        rw [hleg t i k hi, ← hv k, ← Category.assoc, colimit.ι_desc]
        rfl }

/-- Strengthened version of Theorem 3.1 requiring only colimits of directed `M`-diagrams: if `M`
contains identities, is closed under composition, respects isomorphisms, and is closed under
colimits of continuous chains, then `M` is closed under all directed colimits. -/
theorem isClosedUnderDirectedColimits_of_isClosedUnderContinuousChains_of_hasColimit
    (M : MorphismProperty C) [M.IsMultiplicative] [M.RespectsIso]
    (hColimM : ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ C), DiagramIn M D → HasColimit D)
    (hChain : IsClosedUnderContinuousChains.{w} M) :
    IsClosedUnderDirectedColimits.{w} M := by
  rw [isClosedUnderDirectedColimits_iff]
  suffices hCard : ∀ (κ : Cardinal.{w}) (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)]
      [Nonempty I], #I = κ → ∀ (D : I ⥤ C), DiagramIn M D → ∀ (c : Cocone D) (hc : IsColimit c),
      (∀ i : I, M (c.ι.app i)) ∧ ∀ s : Cocone D, (∀ i : I, M (s.ι.app i)) → M (hc.desc s) by
    exact fun I _ _ _ D hD c hc ↦ hCard (#I) I rfl D hD c hc
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro I _ _ _ hcard D hD c hc
    by_cases hfin : Finite I
    · have : Finite I := hfin
      obtain ⟨m, hm⟩ := Order.exists_greatest_of_finite_directed (I := I)
      obtain ⟨hret₁, hret₂⟩ := greatest_ι_retract hc hm
      have : IsIso (c.ι.app m) := ⟨⟨hc.desc (greatestCocone D hm), hret₁, hret₂⟩⟩
      have : IsIso (hc.desc (greatestCocone D hm)) := ⟨⟨c.ι.app m, hret₂, hret₁⟩⟩
      refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
      · rw [← c.w (homOfLE (hm i))]
        exact M.comp_mem _ _ (diagramIn_iff.mp hD (homOfLE (hm i))) (M.of_isIso (c.ι.app m))
      · have hdesc : hc.desc (greatestCocone D hm) ≫ s.ι.app m = hc.desc s :=
          hc.uniq s _ fun i ↦ by
            rw [← Category.assoc, hc.fac (greatestCocone D hm) i]
            exact s.w (homOfLE (hm i))
        rw [← hdesc]
        exact M.comp_mem _ _ (M.of_isIso (hc.desc (greatestCocone D hm))) (hs m)
    · have : Infinite I := not_finite_iff_infinite.mp hfin
      let F := Order.directedFiltration I
      have hHas : ∀ k : F.Idx, HasColimit (stageSubdiagram D F k) := fun k ↦
        hColimM (F.carrier k) (stageSubdiagram D F k) (hD.whisker (subPosetFunctor F k))
      have hSub : ∀ k : F.Idx,
          (∀ i : F.carrier k, M (colimit.ι (stageSubdiagram D F k) i)) ∧
            ∀ s : Cocone (stageSubdiagram D F k),
              (∀ i : F.carrier k, M (s.ι.app i)) → M (colimit.desc (stageSubdiagram D F k) s) :=
        fun k ↦ ih (#(F.carrier k)) (hcard ▸ F.card_lt k) (F.carrier k) rfl
          (stageSubdiagram D F k) (hD.whisker (subPosetFunctor F k))
          (colimit.cocone (stageSubdiagram D F k)) (colimit.isColimit (stageSubdiagram D F k))
      let Q := filtrationChainFunctor D F
      have : Q.IsWellOrderContinuous := isWellOrderContinuous_filtrationChainFunctor D F
      have hQ : DiagramIn M Q := diagramIn_iff.mpr fun k l u ↦
        (hSub k).2 (stageTransCocone D F (leOfHom u)) fun _ ↦ (hSub l).1 _
      let qCoc := filtrationTargetCocone D F c
      let hq : IsColimit qCoc := isColimitFiltrationTargetCocone D F hc
      obtain ⟨hq_legs, hq_desc⟩ := isClosedUnderContinuousChains_iff.mp hChain F.Idx Q hQ qCoc hq
      refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨k, hi⟩ := F.exists_mem_carrier i
        have hfac : c.ι.app i = colimit.ι (stageSubdiagram D F k) ⟨i, hi⟩ ≫ qCoc.ι.app k :=
          (colimit.ι_desc (c.whisker (subPosetFunctor F k)) ⟨i, hi⟩).symm
        rw [hfac]
        exact M.comp_mem _ _ ((hSub k).1 ⟨i, hi⟩) (hq_legs k)
      · let sQ := filtrationTargetCocone D F s
        have hsQ : ∀ k : F.Idx, M (sQ.ι.app k) := fun k ↦
          (hSub k).2 (s.whisker (subPosetFunctor F k)) fun i ↦ hs i.1
        have heq : hq.desc sQ = hc.desc s := hc.uniq s (hq.desc sQ) fun i ↦ by
          obtain ⟨k, hi⟩ := F.exists_mem_carrier i
          have hci : c.ι.app i = colimit.ι (stageSubdiagram D F k) ⟨i, hi⟩ ≫ qCoc.ι.app k :=
            (colimit.ι_desc (c.whisker (subPosetFunctor F k)) ⟨i, hi⟩).symm
          rw [hci, Category.assoc, hq.fac sQ k]
          exact colimit.ι_desc (s.whisker (subPosetFunctor F k)) ⟨i, hi⟩
        rw [← heq]
        exact hq_desc sQ hsQ

/-- **Theorem 3.1**: In any category `C` with directed colimits, a morphism class
`M` closed under composition and containing all isomorphisms is closed under all directed colimits
whenever it is closed under colimits of continuous chains. -/
theorem isClosedUnderDirectedColimits_of_isClosedUnderContinuousChains
    (M : MorphismProperty C) [M.IsMultiplicative] [M.RespectsIso]
    (hColim : ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I],
      HasColimitsOfShape I C)
    (hChain : IsClosedUnderContinuousChains.{w} M) :
    IsClosedUnderDirectedColimits.{w} M :=
  isClosedUnderDirectedColimits_of_isClosedUnderContinuousChains_of_hasColimit M
    (fun I _ _ _ _ _ ↦
      let _ : HasColimitsOfShape I C := hColim I
      inferInstance)
    hChain

/-- Equivalence form of Theorem 3.1: in a category with directed colimits, closure of `M` under
directed colimits is equivalent to closure under colimits of continuous chains. -/
theorem isClosedUnderDirectedColimits_iff_isClosedUnderContinuousChains
    (M : MorphismProperty C) [M.IsMultiplicative] [M.RespectsIso]
    (hColim : ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I],
      HasColimitsOfShape I C) :
    IsClosedUnderDirectedColimits.{w} M ↔ IsClosedUnderContinuousChains.{w} M :=
  ⟨IsClosedUnderDirectedColimits.isClosedUnderContinuousChains,
    isClosedUnderDirectedColimits_of_isClosedUnderContinuousChains M hColim⟩

/-- Categorical smallness reduction accompanying Theorem 3.1: if `M` is closed under directed
colimits and `C` admits colimits of directed `M`-diagrams, then every object `X : C` that is
finitely small with respect to `M` is finitely generated with respect to `M`. -/
theorem isFinitelyGeneratedWRT_of_isFinitelySmallWRT
    (M : MorphismProperty C)
    (hColimM : ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ C), DiagramIn M D → HasColimit D)
    (hClosed : IsClosedUnderDirectedColimits.{w} M) {X : C}
    (hSmall : IsFinitelySmallWRT.{w} M X) :
    IsFinitelyGeneratedWRT.{w} M X := by
  rw [isFinitelyGeneratedWRT_iff]
  suffices hCard : ∀ (κ : Cardinal.{w}) (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)]
      [Nonempty I], #I = κ → ∀ (D : I ⥤ C), DiagramIn M D → ∀ (c : Cocone D) (_hc : IsColimit c),
      PreservesColimitFactorization D c X by
    exact fun I _ _ _ D hD c hc ↦ hCard (#I) I rfl D hD c hc
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro I _ _ _ hcard D hD c hc
    by_cases hfin : Finite I
    · have : Finite I := hfin
      obtain ⟨m, hm⟩ := Order.exists_greatest_of_finite_directed (I := I)
      obtain ⟨hret₁, hret₂⟩ := greatest_ι_retract hc hm
      rw [preservesColimitFactorization_iff]
      refine ⟨fun f ↦ ⟨m, f ≫ hc.desc (greatestCocone D hm), ?_⟩, fun i g g' hgg' ↦ ?_⟩
      · rw [Category.assoc, hret₂, Category.comp_id]
      · refine ⟨m, homOfLE (hm i), ?_⟩
        have heq : (g ≫ D.map (homOfLE (hm i))) ≫ c.ι.app m =
            (g' ≫ D.map (homOfLE (hm i))) ≫ c.ι.app m := by
          simpa only [Category.assoc, c.w] using hgg'
        simpa only [Category.assoc, hret₁, Category.comp_id] using
          heq =≫ hc.desc (greatestCocone D hm)
    · have : Infinite I := not_finite_iff_infinite.mp hfin
      let F := Order.directedFiltration I
      have hHas : ∀ k : F.Idx, HasColimit (stageSubdiagram D F k) := fun k ↦
        hColimM (F.carrier k) (stageSubdiagram D F k) (hD.whisker (subPosetFunctor F k))
      have hSubM : ∀ k : F.Idx,
          (∀ i : F.carrier k, M (colimit.ι (stageSubdiagram D F k) i)) ∧
            ∀ s : Cocone (stageSubdiagram D F k),
              (∀ i : F.carrier k, M (s.ι.app i)) → M (colimit.desc (stageSubdiagram D F k) s) :=
        fun k ↦ isClosedUnderDirectedColimits_iff.mp hClosed (F.carrier k)
          (stageSubdiagram D F k) (hD.whisker (subPosetFunctor F k))
          (colimit.cocone (stageSubdiagram D F k)) (colimit.isColimit (stageSubdiagram D F k))
      have hSubFac : ∀ k : F.Idx,
          PreservesColimitFactorization (stageSubdiagram D F k)
            (colimit.cocone (stageSubdiagram D F k)) X :=
        fun k ↦ ih (#(F.carrier k)) (hcard ▸ F.card_lt k) (F.carrier k) rfl
          (stageSubdiagram D F k) (hD.whisker (subPosetFunctor F k))
          (colimit.cocone (stageSubdiagram D F k)) (colimit.isColimit (stageSubdiagram D F k))
      let Q := filtrationChainFunctor D F
      have : Q.IsWellOrderContinuous := isWellOrderContinuous_filtrationChainFunctor D F
      have hQ : DiagramIn M Q := diagramIn_iff.mpr fun k l u ↦
        (hSubM k).2 (stageTransCocone D F (leOfHom u)) fun _ ↦ (hSubM l).1 _
      let qCoc := filtrationTargetCocone D F c
      let hq : IsColimit qCoc := isColimitFiltrationTargetCocone D F hc
      have hQFac : PreservesColimitFactorization Q qCoc X :=
        isFinitelySmallWRT_iff.mp hSmall F.Idx Q hQ qCoc hq
      rw [preservesColimitFactorization_iff]
      refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
      · obtain ⟨k, gQ, hgQ⟩ := hQFac.exists_hom f
        obtain ⟨i, g₀, hg₀⟩ := (hSubFac k).exists_hom gQ
        have hci : c.ι.app i.1 = colimit.ι (stageSubdiagram D F k) i ≫ qCoc.ι.app k :=
          (colimit.ι_desc (c.whisker (subPosetFunctor F k)) i).symm
        exact ⟨i.1, g₀, by rw [hci, ← Category.assoc]; exact (hg₀ =≫ qCoc.ι.app k).trans hgQ⟩
      · obtain ⟨k₀, hi₀⟩ := F.exists_mem_carrier i
        have hci₀ : c.ι.app i = colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩ ≫ qCoc.ι.app k₀ :=
          (colimit.ι_desc (c.whisker (subPosetFunctor F k₀)) ⟨i, hi₀⟩).symm
        have hggQ : (g ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩) ≫ qCoc.ι.app k₀ =
            (g' ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩) ≫ qCoc.ι.app k₀ := by
          rw [Category.assoc, Category.assoc, ← hci₀, hgg']
        obtain ⟨k₁, hk₀₁, heqQ⟩ := hQFac.exists_eq _ _ hggQ
        have hle₀₁ : k₀ ≤ k₁ := leOfHom hk₀₁
        have hi₁ : i ∈ F.carrier k₁ := F.mem_of_le hle₀₁ hi₀
        have heqSub : g ≫ colimit.ι (stageSubdiagram D F k₁) ⟨i, hi₁⟩ =
            g' ≫ colimit.ι (stageSubdiagram D F k₁) ⟨i, hi₁⟩ := by
          calc
            g ≫ colimit.ι (stageSubdiagram D F k₁) ⟨i, hi₁⟩ =
                g ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩ ≫ Q.map (homOfLE hle₀₁) := by
              rw [filtrationChainFunctor_ι_map D F hle₀₁ ⟨i, hi₀⟩]
            _ = (g ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩) ≫ Q.map hk₀₁ :=
              (Category.assoc _ _ _).symm
            _ = (g' ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩) ≫ Q.map hk₀₁ := heqQ
            _ = g' ≫ colimit.ι (stageSubdiagram D F k₀) ⟨i, hi₀⟩ ≫ Q.map (homOfLE hle₀₁) :=
              Category.assoc _ _ _
            _ = g' ≫ colimit.ι (stageSubdiagram D F k₁) ⟨i, hi₁⟩ := by
              rw [filtrationChainFunctor_ι_map D F hle₀₁ ⟨i, hi₀⟩]
        obtain ⟨j, hij, heqD⟩ := (hSubFac k₁).exists_eq (i := ⟨i, hi₁⟩) g g' heqSub
        have hij_le : i ≤ j.1 := leOfHom hij
        exact ⟨j.1, homOfLE hij_le, heqD⟩

/-- Equivalence between `IsFinitelySmallWRT M X` and `IsFinitelyGeneratedWRT M X` whenever `M` is
closed under directed colimits and `C` admits colimits of directed `M`-diagrams. -/
theorem isFinitelySmallWRT_iff_isFinitelyGeneratedWRT
    (M : MorphismProperty C)
    (hColimM : ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ C), DiagramIn M D → HasColimit D)
    (hClosed : IsClosedUnderDirectedColimits.{w} M) {X : C} :
    IsFinitelySmallWRT.{w} M X ↔ IsFinitelyGeneratedWRT.{w} M X :=
  ⟨isFinitelyGeneratedWRT_of_isFinitelySmallWRT M hColimM hClosed,
    IsFinitelyGeneratedWRT.isFinitelySmallWRT⟩

end CategoricalSmoothness

/-! ### Section 3.1b: Directed Colimit Closure of Monomorphisms and Open Embeddings in `TopCat` -/

section DirectedClosureTop

universe u

private theorem injective_desc_of_directed_topCat {I : Type u} [PartialOrder I]
    [IsDirected I (· ≤ ·)] {D : I ⥤ TopCat.{u}} {c : Cocone D} (hc : IsColimit c)
    {s : Cocone D} (hs : ∀ i : I, Function.Injective (s.ι.app i)) :
    Function.Injective (hc.desc s) := by
  intro z₁ z₂ hz
  have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  obtain ⟨i₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₁
  obtain ⟨i₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₂
  dsimp at x₁ x₂ hz ⊢
  obtain ⟨k, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  let y₁ : D.obj k := D.map (homOfLE hi₁) x₁
  let y₂ : D.obj k := D.map (homOfLE hi₂) x₂
  have hy₁ : c.ι.app k y₁ = c.ι.app i₁ x₁ := congr($(c.w (homOfLE hi₁)) x₁)
  have hy₂ : c.ι.app k y₂ = c.ι.app i₂ x₂ := congr($(c.w (homOfLE hi₂)) x₂)
  have hs_eq : s.ι.app k y₁ = s.ι.app k y₂ := by
    calc
      s.ι.app k y₁ = hc.desc s (c.ι.app k y₁) := congr($(hc.fac s k) y₁).symm
      _ = hc.desc s (c.ι.app i₁ x₁) := by rw [hy₁]
      _ = hc.desc s (c.ι.app i₂ x₂) := hz
      _ = hc.desc s (c.ι.app k y₂) := by rw [hy₂]
      _ = s.ι.app k y₂ := congr($(hc.fac s k) y₂)
  rw [← hy₁, hs k hs_eq, hy₂]

/-- **Proposition 3.2(1)**: The class of monomorphisms in `TopCat.{u}` is
closed under directed colimits. -/
theorem isClosedUnderDirectedColimits_monomorphisms_topCat :
    IsClosedUnderDirectedColimits.{u} (MorphismProperty.monomorphisms TopCat.{u}) := by
  rw [isClosedUnderDirectedColimits_iff]
  intro I _ _ _ D hD c hc
  have hinjD : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Injective (D.map (homOfLE hij)) :=
    fun _ _ hij ↦ (TopCat.mono_iff_injective _).mp (diagramIn_iff.mp hD (homOfLE hij))
  refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
  · exact (MorphismProperty.monomorphisms.iff _).mpr <|
      (TopCat.mono_iff_injective _).mpr (TauCeti.TopCat.injective_ι_of_isColimit hinjD hc i)
  · exact (MorphismProperty.monomorphisms.iff _).mpr <|
      (TopCat.mono_iff_injective _).mpr <|
        injective_desc_of_directed_topCat hc fun i ↦
          (TopCat.mono_iff_injective _).mp ((MorphismProperty.monomorphisms.iff _).mp (hs i))

/-- **Proposition 3.2(2)**: The class `TopCat.isOpenEmbedding` of open
embeddings in `TopCat.{u}` is closed under directed colimits. -/
theorem isClosedUnderDirectedColimits_isOpenEmbedding_topCat :
    IsClosedUnderDirectedColimits.{u} (TopCat.isOpenEmbedding : MorphismProperty TopCat.{u}) := by
  rw [isClosedUnderDirectedColimits_iff]
  intro I _ _ _ D hD c hc
  have hOpenD : ∀ ⦃i j : I⦄ (hij : i ≤ j), Topology.IsOpenEmbedding (D.map (homOfLE hij)) :=
    fun _ _ hij ↦ (TopCat.isOpenEmbedding_iff _).mp (diagramIn_iff.mp hD (homOfLE hij))
  have hinj_ι : ∀ i : I, Function.Injective (c.ι.app i) :=
    TauCeti.TopCat.injective_ι_of_isColimit (fun _ _ hij ↦ (hOpenD hij).injective) hc
  refine ⟨fun i ↦ (TopCat.isOpenEmbedding_iff _).mpr ?_,
    fun s hs ↦ (TopCat.isOpenEmbedding_iff _).mpr ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (c.ι.app i).hom.continuous (hinj_ι i) fun U hU ↦ ?_
    rw [TopCat.isOpen_iff_of_isColimit c hc]
    intro j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hpre : c.ι.app j ⁻¹' (c.ι.app i '' U) =
        D.map (homOfLE hjk) ⁻¹' (D.map (homOfLE hik) '' U) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, hxU, hxy⟩
        refine ⟨x, hxU, hinj_ι k ?_⟩
        calc
          c.ι.app k (D.map (homOfLE hik) x) = c.ι.app i x := congr($(c.w (homOfLE hik)) x)
          _ = c.ι.app j y := hxy
          _ = c.ι.app k (D.map (homOfLE hjk) y) := (congr($(c.w (homOfLE hjk)) y)).symm
      · rintro ⟨x, hxU, hxy⟩
        refine ⟨x, hxU, ?_⟩
        calc
          c.ι.app i x = c.ι.app k (D.map (homOfLE hik) x) := (congr($(c.w (homOfLE hik)) x)).symm
          _ = c.ι.app k (D.map (homOfLE hjk) y) := by rw [hxy]
          _ = c.ι.app j y := congr($(c.w (homOfLE hjk)) y)
    rw [hpre]
    exact ((hOpenD hik).isOpenMap U hU).preimage (D.map (homOfLE hjk)).hom.continuous
  · have hs_open : ∀ i : I, Topology.IsOpenEmbedding (s.ι.app i) :=
      fun i ↦ (TopCat.isOpenEmbedding_iff _).mp (hs i)
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hc.desc s).hom.continuous
      (injective_desc_of_directed_topCat hc fun i ↦ (hs_open i).injective) fun U hU ↦ ?_
    have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
      isColimitOfPreserves (forget TopCat) hc
    have himg : hc.desc s '' U = ⋃ i : I, s.ι.app i '' (c.ι.app i ⁻¹' U) := by
      ext w
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨z, hzU, rfl⟩
        obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z
        exact ⟨i, x, hzU, congr($(hc.fac s i) x).symm⟩
      · rintro ⟨i, x, hxU, rfl⟩
        exact ⟨c.ι.app i x, hxU, congr($(hc.fac s i) x)⟩
    rw [himg]
    exact isOpen_iUnion fun i ↦
      (hs_open i).isOpenMap _ (hU.preimage (c.ι.app i).hom.continuous)

private noncomputable abbrev liftSubcatCocone {P : ObjectProperty TopCat.{u}} {J : Type*}
    [Category* J] (D : J ⥤ P.FullSubcategory) (c : Cocone (D ⋙ P.ι)) (hP : P c.pt) : Cocone D where
  pt := ⟨c.pt, hP⟩
  ι :=
    { app := fun j ↦ ObjectProperty.homMk (c.ι.app j)
      naturality := fun _ _ u ↦ P.hom_ext (c.w u) }

private noncomputable def isColimitLiftSubcatCocone {P : ObjectProperty TopCat.{u}} {J : Type*}
    [Category* J] (D : J ⥤ P.FullSubcategory) {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c)
    (hP : P c.pt) : IsColimit (liftSubcatCocone D c hP) where
  desc s := ObjectProperty.homMk (hc.desc (P.ι.mapCocone s))
  fac s j := P.hom_ext (hc.fac (P.ι.mapCocone s) j)
  uniq s m hm := P.hom_ext <| hc.uniq (P.ι.mapCocone s) m.hom fun j ↦
    congrArg InducedCategory.Hom.hom (hm j)

private noncomputable def isColimitMapCoconeOfSubcatClosed {P : ObjectProperty TopCat.{u}}
    {J : Type u} [Category.{u} J] (D : J ⥤ P.FullSubcategory)
    (hClosedPt : ∀ (c₀ : Cocone (D ⋙ P.ι)), IsColimit c₀ → P c₀.pt)
    {c : Cocone D} (hc : IsColimit c) : IsColimit (P.ι.mapCocone c) := by
  let c₀ := colimit.cocone (D ⋙ P.ι)
  let hc₀ := colimit.isColimit (D ⋙ P.ι)
  let hc₀' := isColimitLiftSubcatCocone D hc₀ (hClosedPt c₀ hc₀)
  let e := hc₀'.coconePointUniqueUpToIso hc
  refine IsColimit.ofIsoColimit hc₀ (Cocone.ext (P.ι.mapIso e) fun j ↦ ?_)
  exact congrArg InducedCategory.Hom.hom (hc₀'.comp_coconePointUniqueUpToIso_hom hc j)

/-- **Corollary 3.3(1)**: Let `P` be a full subcategory of `TopCat.{u}` closed
under monomorphisms and under directed colimits of monomorphisms in `TopCat.{u}`. Then an object
`X : P.FullSubcategory` is finitely small with respect to monomorphisms in `P.FullSubcategory` if
and only if `X` is finitely generated in `P.FullSubcategory`. -/
theorem isFinitelySmallWRT_monomorphisms_subcat_iff_isFinitelyGeneratedObj
    (P : ObjectProperty TopCat.{u})
    (hMono : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y) [Mono f], P Y → P X)
    (hColim : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (MorphismProperty.monomorphisms _) D →
        ∀ (c : Cocone (D ⋙ P.ι)), IsColimit c → P c.pt)
    (X : P.FullSubcategory) :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms P.FullSubcategory) X ↔
      IsFinitelyGeneratedObj.{u} X := by
  rw [isFinitelyGeneratedObj_iff]
  refine ⟨fun hSmall ↦ ?_, IsFinitelyGeneratedWRT.isFinitelySmallWRT⟩
  by_cases hEmp : IsEmpty X.obj
  · have : IsEmpty X.obj := hEmp
    have hInit : IsInitial X := IsInitial.ofUniqueHom
      (fun _ ↦ ObjectProperty.homMk (TopCat.ofHom ⟨IsEmpty.elim ‹_›,
        continuous_of_discreteTopology⟩))
      (fun _ _ ↦ P.hom_ext <| TopCat.ext fun x ↦ IsEmpty.elim ‹_› x)
    exact isFinitelyGeneratedWRT_of_isInitial _ hInit
  · obtain ⟨x₀⟩ : Nonempty X.obj := not_isEmpty_iff.mp hEmp
    let ptMap : TopCat.of PUnit.{u + 1} ⟶ X.obj := TopCat.const x₀
    have : Mono ptMap := (TopCat.mono_iff_injective ptMap).mpr fun a b _ ↦ Subsingleton.elim a b
    let U₁ : P.FullSubcategory := ⟨TopCat.of PUnit.{u + 1}, hMono ptMap X.property⟩
    have hMonoIff : ∀ {A B : P.FullSubcategory} (f : A ⟶ B),
        Mono f ↔ Function.Injective f.hom := fun f ↦
      ⟨fun _ a₁ a₂ h ↦ by
        let g₁ : U₁ ⟶ _ := ObjectProperty.homMk (TopCat.const a₁)
        let g₂ : U₁ ⟶ _ := ObjectProperty.homMk (TopCat.const a₂)
        have hg : g₁ = g₂ := (cancel_mono f).mp (P.hom_ext <| TopCat.ext fun _ ↦ h)
        exact congr(($hg).hom PUnit.unit), mono_of_injective f⟩
    have hColimSub : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ P.FullSubcategory),
        DiagramIn (MorphismProperty.monomorphisms P.FullSubcategory) D → HasColimit D :=
      fun I _ _ _ D hD ↦
        ⟨⟨liftSubcatCocone D _ (hColim I D hD _ (colimit.isColimit (D ⋙ P.ι))),
          isColimitLiftSubcatCocone D (colimit.isColimit (D ⋙ P.ι)) _⟩⟩
    have hClosedSub :
        IsClosedUnderDirectedColimits.{u} (MorphismProperty.monomorphisms P.FullSubcategory) := by
      rw [isClosedUnderDirectedColimits_iff]
      intro I _ _ _ D hD c hc
      have hD_top : DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (D ⋙ P.ι) :=
        diagramIn_iff.mpr fun _ _ u ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
          (TopCat.mono_iff_injective _).mpr <| (hMonoIff (D.map u)).mp
            ((MorphismProperty.monomorphisms.iff _).mp (diagramIn_iff.mp hD u))
      let hc_top := isColimitMapCoconeOfSubcatClosed D (hColim I D hD) hc
      obtain ⟨hlegs_top, hdesc_top⟩ := isClosedUnderDirectedColimits_iff.mp
        isClosedUnderDirectedColimits_monomorphisms_topCat I (D ⋙ P.ι) hD_top
        (P.ι.mapCocone c) hc_top
      refine ⟨fun i ↦ (MorphismProperty.monomorphisms.iff _).mpr <| (hMonoIff _).mpr <|
        (TopCat.mono_iff_injective _).mp ((MorphismProperty.monomorphisms.iff _).mp (hlegs_top i)),
        fun s hs ↦ ?_⟩
      have hs_top : ∀ i : I, MorphismProperty.monomorphisms TopCat.{u}
          ((P.ι.mapCocone s).ι.app i) := fun i ↦
        (MorphismProperty.monomorphisms.iff _).mpr <| (TopCat.mono_iff_injective _).mpr <|
          (hMonoIff _).mp ((MorphismProperty.monomorphisms.iff _).mp (hs i))
      have hdesc_eq : (hc.desc s).hom = hc_top.desc (P.ι.mapCocone s) :=
        hc_top.uniq (P.ι.mapCocone s) (hc.desc s).hom fun i ↦
          congrArg InducedCategory.Hom.hom (hc.fac s i)
      refine (MorphismProperty.monomorphisms.iff _).mpr <| (hMonoIff _).mpr ?_
      rw [hdesc_eq]
      exact (TopCat.mono_iff_injective _).mp
        ((MorphismProperty.monomorphisms.iff _).mp (hdesc_top (P.ι.mapCocone s) hs_top))
    exact isFinitelyGeneratedWRT_of_isFinitelySmallWRT
      (MorphismProperty.monomorphisms P.FullSubcategory) hColimSub hClosedSub hSmall

/-- **Corollary 3.3(2)**: Let `P` be a full subcategory of `TopCat.{u}` closed
under directed colimits of open embeddings in `TopCat.{u}` (open-subspace closure is not needed
here since `subcatOpenEmbeddings P` is already `TopCat.isOpenEmbedding.inverseImage P.ι`). Then an
object `X : P.FullSubcategory` is finitely small with respect to open embeddings if and only if it
is finitely generated with respect to open embeddings. -/
theorem isFinitelySmallWRT_subcatOpenEmbeddings_iff_isFinitelyGeneratedWRT
    (P : ObjectProperty TopCat.{u})
    (hColim : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (subcatOpenEmbeddings P) D →
        ∀ (c : Cocone (D ⋙ P.ι)), IsColimit c → P c.pt)
    (X : P.FullSubcategory) :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings P) X ↔
      IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings P) X := by
  have hColimSub : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (subcatOpenEmbeddings P) D → HasColimit D :=
    fun I _ _ _ D hD ↦
      ⟨⟨liftSubcatCocone D _ (hColim I D hD _ (colimit.isColimit (D ⋙ P.ι))),
        isColimitLiftSubcatCocone D (colimit.isColimit (D ⋙ P.ι)) _⟩⟩
  have hClosedSub : IsClosedUnderDirectedColimits.{u} (subcatOpenEmbeddings P) := by
    rw [isClosedUnderDirectedColimits_iff]
    intro I _ _ _ D hD c hc
    have hD_top : DiagramIn TopCat.isOpenEmbedding (D ⋙ P.ι) :=
      diagramIn_iff.mpr fun _ _ u ↦
        (TopCat.isOpenEmbedding_iff _).mpr (subcatOpenEmbeddings_iff.mp (diagramIn_iff.mp hD u))
    let hc_top := isColimitMapCoconeOfSubcatClosed D (hColim I D hD) hc
    obtain ⟨hlegs_top, hdesc_top⟩ := isClosedUnderDirectedColimits_iff.mp
      isClosedUnderDirectedColimits_isOpenEmbedding_topCat I (D ⋙ P.ι) hD_top
      (P.ι.mapCocone c) hc_top
    refine ⟨fun i ↦ subcatOpenEmbeddings_iff.mpr ((TopCat.isOpenEmbedding_iff _).mp (hlegs_top i)),
      fun s hs ↦ ?_⟩
    have hs_top : ∀ i : I, TopCat.isOpenEmbedding ((P.ι.mapCocone s).ι.app i) := fun i ↦
      (TopCat.isOpenEmbedding_iff _).mpr (subcatOpenEmbeddings_iff.mp (hs i))
    have hdesc_eq : (hc.desc s).hom = hc_top.desc (P.ι.mapCocone s) :=
      hc_top.uniq (P.ι.mapCocone s) (hc.desc s).hom fun i ↦
        congrArg InducedCategory.Hom.hom (hc.fac s i)
    rw [subcatOpenEmbeddings_iff, hdesc_eq]
    exact (TopCat.isOpenEmbedding_iff _).mp (hdesc_top (P.ι.mapCocone s) hs_top)
  exact isFinitelySmallWRT_iff_isFinitelyGeneratedWRT
    (subcatOpenEmbeddings P) hColimSub hClosedSub

end DirectedClosureTop

/-! ### Section 3.1c: Embeddings Under Directed Colimits and the Cofinite Counterexample -/

section EmbeddingsAndCofiniteExample

universe u

private theorem isEmbedding_colimit_ι_of_least {I : Type u} [PartialOrder I]
    [IsDirected I (· ≤ ·)] {D : I ⥤ TopCat.{u}} (hD : DiagramIn TopCat.isEmbedding D)
    {c : Cocone D} (hc : IsColimit c) {i₀ : I} (hi₀ : ∀ j : I, i₀ ≤ j) :
    Topology.IsEmbedding (c.ι.app i₀) := by
  have : Nonempty I := ⟨i₀⟩
  have hEmbD : ∀ ⦃j k : I⦄ (hjk : j ≤ k), Topology.IsEmbedding (D.map (homOfLE hjk)) :=
    fun _ _ hjk ↦ (TopCat.isEmbedding_iff _).mp (diagramIn_iff.mp hD (homOfLE hjk))
  have hinj_ι : ∀ j : I, Function.Injective (c.ι.app j) :=
    TauCeti.TopCat.injective_ι_of_isColimit (fun _ _ hjk ↦ (hEmbD hjk).injective) hc
  refine ⟨⟨?_⟩, hinj_ι i₀⟩
  ext V
  rw [isOpen_induced_iff]
  refine ⟨fun hV ↦ ?_, fun ⟨U, hU, hpre⟩ ↦ hpre ▸ hU.preimage (c.ι.app i₀).hom.continuous⟩
  let USub (j : I) : Set (D.obj j) :=
    ⋃₀ {W : Set (D.obj j) | IsOpen W ∧ D.map (homOfLE (hi₀ j)) ⁻¹' W = V}
  have hUSub_open : ∀ j : I, IsOpen (USub j) := fun _ ↦ isOpen_sUnion fun _ hW ↦ hW.1
  have hUSub_pre : ∀ j : I, D.map (homOfLE (hi₀ j)) ⁻¹' USub j = V := by
    intro j
    obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := (hEmbD (hi₀ j)).isInducing.isOpen_iff.mp hV
    ext x
    simp only [USub, Set.preimage_sUnion, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨_, hW⟩, hxW⟩ ↦ hW ▸ hxW, fun hxV ↦
      ⟨W₀, ⟨hW₀_open, hW₀_pre⟩, by change x ∈ _ ⁻¹' W₀; rwa [hW₀_pre]⟩⟩
  have hUSub_pull : ∀ {j k : I} (hjk : j ≤ k),
      D.map (homOfLE hjk) ⁻¹' USub k ⊆ USub j := by
    intro j k hjk y hy
    refine Set.mem_sUnion.mpr ⟨D.map (homOfLE hjk) ⁻¹' USub k,
      ⟨(hUSub_open k).preimage (D.map (homOfLE hjk)).hom.continuous, ?_⟩, hy⟩
    have hcomp : D.map (homOfLE (hi₀ j)) ≫ D.map (homOfLE hjk) = D.map (homOfLE (hi₀ k)) := by
      rw [← D.map_comp]; rfl
    change (D.map (homOfLE (hi₀ j)) ≫ D.map (homOfLE hjk)) ⁻¹' USub k = V
    rw [hcomp]
    exact hUSub_pre k
  have hUSub_push : ∀ {l k : I} (hlk : l ≤ k),
      D.map (homOfLE hlk) '' USub l ⊆ USub k := by
    intro l k hlk
    obtain ⟨W, hW_open, hW_pre⟩ := (hEmbD hlk).isInducing.isOpen_iff.mp (hUSub_open l)
    rintro _ ⟨y, hy, rfl⟩
    have hyW : D.map (homOfLE hlk) y ∈ W := by change y ∈ _ ⁻¹' W; rwa [hW_pre]
    refine Set.mem_sUnion.mpr ⟨W, ⟨hW_open, ?_⟩, hyW⟩
    have hcomp : D.map (homOfLE (hi₀ l)) ≫ D.map (homOfLE hlk) = D.map (homOfLE (hi₀ k)) := by
      rw [← D.map_comp]; rfl
    calc
      D.map (homOfLE (hi₀ k)) ⁻¹' W =
          D.map (homOfLE (hi₀ l)) ⁻¹' (D.map (homOfLE hlk) ⁻¹' W) := by rw [← hcomp]; rfl
      _ = D.map (homOfLE (hi₀ l)) ⁻¹' USub l := by rw [hW_pre]
      _ = V := hUSub_pre l
  let U : Set c.pt := ⋃ j : I, c.ι.app j '' USub j
  have hU_pre : ∀ j : I, c.ι.app j ⁻¹' U = USub j := fun j ↦ by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨j, ⟨x, hx, rfl⟩⟩)
    obtain ⟨l, y, hy, hxy⟩ := by
      simpa only [U, Set.mem_preimage, Set.mem_iUnion, Set.mem_image] using hx
    obtain ⟨k, hjk, hlk⟩ := exists_ge_ge j l
    have hky : D.map (homOfLE hlk) y ∈ USub k := hUSub_push hlk ⟨y, hy, rfl⟩
    have hkx_eq : D.map (homOfLE hjk) x = D.map (homOfLE hlk) y := hinj_ι k <| by
      calc
        c.ι.app k (D.map (homOfLE hjk) x) = c.ι.app j x := congr($(c.w (homOfLE hjk)) x)
        _ = c.ι.app l y := hxy.symm
        _ = c.ι.app k (D.map (homOfLE hlk) y) := (congr($(c.w (homOfLE hlk)) y)).symm
    exact hUSub_pull hjk (by change D.map (homOfLE hjk) x ∈ USub k; rwa [hkx_eq])
  refine ⟨U, (TopCat.isOpen_iff_of_isColimit c hc U).mpr fun j ↦ ?_, ?_⟩
  · rw [hU_pre j]; exact hUSub_open j
  · rw [hU_pre i₀]; simpa [D.map_id] using hUSub_pre i₀

/-- **Proposition 3.4**: For every directed diagram `D : I ⥤ TopCat.{u}` of
topological embeddings with colimit cocone `(c, hc)`, every colimit leg `c.ι.app i` is a
topological embedding. -/
theorem isEmbedding_colimit_ι_of_directed {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)]
    {D : I ⥤ TopCat.{u}} (hD : DiagramIn TopCat.isEmbedding D) {c : Cocone D}
    (hc : IsColimit c) (i : I) : Topology.IsEmbedding (c.ι.app i) := by
  have : IsDirected (Set.Ici i) (· ≤ ·) := ⟨fun a b ↦
    let ⟨m, ha, hb⟩ := exists_ge_ge a.1 b.1; ⟨⟨m, a.2.trans ha⟩, ha, hb⟩⟩
  let ιi : Set.Ici i ⥤ I := (Subtype.mono_coe (· ∈ Set.Ici i)).functor
  have : ιi.Final := by
    rw [Monotone.final_functor_iff]
    exact fun m ↦ let ⟨k, hik, hmk⟩ := exists_ge_ge i m; ⟨⟨k, hik⟩, hmk⟩
  exact isEmbedding_colimit_ι_of_least (hD.whisker ιi)
    ((Functor.Final.isColimitWhiskerEquiv ιi c).symm hc) (i₀ := ⟨i, le_rfl⟩) fun j ↦ j.2

private theorem isEmbedding_cofiniteTopology_of_injective {α β : Type u} {f₀ : α → β}
    (hf₀ : Function.Injective f₀) :
    Topology.IsEmbedding (CofiniteTopology.of ∘ f₀ ∘ CofiniteTopology.of.symm) := by
  let f : CofiniteTopology α → CofiniteTopology β :=
    CofiniteTopology.of ∘ f₀ ∘ CofiniteTopology.of.symm
  have hf : Function.Injective f :=
    CofiniteTopology.of.injective.comp (hf₀.comp CofiniteTopology.of.symm.injective)
  refine ⟨⟨?_⟩, hf⟩
  ext U
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    rcases CofiniteTopology.isClosed_iff.mp hU.isClosed_compl with hUniv | hFin
    · refine ⟨∅, isOpen_empty, ?_⟩
      ext x
      simp only [Set.preimage_empty, Set.mem_empty_iff_false, false_iff]
      intro hxU
      have hx : x ∈ Uᶜ := hUniv ▸ Set.mem_univ x
      exact hx hxU
    · have hImgClosed : IsClosed (f '' Uᶜ) :=
        CofiniteTopology.isClosed_iff.mpr (Or.inr (hFin.image f))
      refine ⟨(f '' Uᶜ)ᶜ, hImgClosed.isOpen_compl, ?_⟩
      rw [Set.preimage_compl, Set.preimage_image_eq _ hf, compl_compl]
  · rintro ⟨V, hV, rfl⟩
    rw [← isClosed_compl_iff, ← Set.preimage_compl]
    rcases CofiniteTopology.isClosed_iff.mp hV.isClosed_compl with hUniv | hFin
    · simp [hUniv]
    · exact CofiniteTopology.isClosed_iff.mpr (Or.inr (hFin.preimage hf.injOn))

/-- **Example 3.5** (`ω`-chain): The `ℕ`-indexed diagram in `TopCat.{u}` sending `n` to the
cofinite topology on `ULift.{u} ({k : ℕ // k < n} × ℕ)` with strip inclusions. -/
def cofiniteStripDiagram : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (CofiniteTopology (ULift.{u} ({k : ℕ // k < n} × ℕ)))
  map u := TopCat.ofHom
    ⟨CofiniteTopology.of ∘
        (fun p ↦ ULift.up (⟨p.down.1.1, p.down.1.2.trans_le (leOfHom u)⟩, p.down.2)) ∘
        CofiniteTopology.of.symm,
      (isEmbedding_cofiniteTopology_of_injective fun p q h ↦ by
        rcases p with ⟨⟨⟨_, _⟩, _⟩⟩; rcases q with ⟨⟨⟨_, _⟩, _⟩⟩; simpa using h).continuous⟩
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ rfl

/-- **Example 3.5** (target cocone): The cocone of embeddings from `cofiniteStripDiagram` into
`CofiniteTopology (ULift.{u} (ℕ × ℕ))`. -/
def cofiniteStripTargetCocone : Cocone cofiniteStripDiagram.{u} where
  pt := TopCat.of (CofiniteTopology (ULift.{u} (ℕ × ℕ)))
  ι :=
    { app := fun _ ↦ TopCat.ofHom
        ⟨CofiniteTopology.of ∘ (fun p ↦ ULift.up (p.down.1.1, p.down.2)) ∘
            CofiniteTopology.of.symm,
          (isEmbedding_cofiniteTopology_of_injective fun p q h ↦ by
            rcases p with ⟨⟨⟨_, _⟩, _⟩⟩; rcases q with ⟨⟨⟨_, _⟩, _⟩⟩; simpa using h).continuous⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

/-- **Example 3.5**: Every connecting map of `cofiniteStripDiagram` and every leg of
`cofiniteStripTargetCocone` is a topological embedding, yet the mediating map from the colimit to
`CofiniteTopology (ULift.{u} (ℕ × ℕ))` is not a topological embedding. -/
theorem example_cofiniteStrip_not_isEmbedding_desc :
    DiagramIn TopCat.isEmbedding cofiniteStripDiagram.{u} ∧
      (∀ n : ℕ, TopCat.isEmbedding (cofiniteStripTargetCocone.{u}.ι.app n)) ∧
      ∀ (c : Cocone cofiniteStripDiagram.{u}) (hc : IsColimit c),
        ¬ TopCat.isEmbedding (hc.desc cofiniteStripTargetCocone.{u}) := by
  refine ⟨diagramIn_iff.mpr fun _ _ _ ↦ (TopCat.isEmbedding_iff _).mpr ?_,
    fun _ ↦ (TopCat.isEmbedding_iff _).mpr ?_, fun c hc hEmb ↦ ?_⟩
  · exact isEmbedding_cofiniteTopology_of_injective fun p q h ↦ by
      rcases p with ⟨⟨⟨_, _⟩, _⟩⟩; rcases q with ⟨⟨⟨_, _⟩, _⟩⟩; simpa using h
  · exact isEmbedding_cofiniteTopology_of_injective fun p q h ↦ by
      rcases p with ⟨⟨⟨_, _⟩, _⟩⟩; rcases q with ⟨⟨⟨_, _⟩, _⟩⟩; simpa using h
  · have hd_emb : Topology.IsEmbedding (hc.desc cofiniteStripTargetCocone.{u}) :=
      (TopCat.isEmbedding_iff _).mp hEmb
    let d := hc.desc cofiniteStripTargetCocone.{u}
    let Z₀ : Set cofiniteStripTargetCocone.{u}.pt :=
      {p | (CofiniteTopology.of.symm p).down.2 = 0}
    have hClosedPre : IsClosed (d ⁻¹' Z₀) := by
      rw [TopCat.isClosed_iff_of_isColimit c hc]
      intro n
      have hpre_eq : c.ι.app n ⁻¹' (d ⁻¹' Z₀) =
          {q : cofiniteStripDiagram.{u}.obj n |
            (CofiniteTopology.of.symm q).down.2 = 0} := by
        ext q
        change (c.ι.app n ≫ d) q ∈ Z₀ ↔ _
        rw [hc.fac cofiniteStripTargetCocone.{u} n]
        rfl
      rw [hpre_eq]
      refine CofiniteTopology.isClosed_iff.mpr (Or.inr ?_)
      let toFin (q : {q : CofiniteTopology (ULift.{u} ({k : ℕ // k < n} × ℕ)) //
          (CofiniteTopology.of.symm q).down.2 = 0}) : Fin n :=
        ⟨(CofiniteTopology.of.symm q.1).down.1.1, (CofiniteTopology.of.symm q.1).down.1.2⟩
      have htoFin_inj : Function.Injective toFin := fun q₁ q₂ hq ↦
        Subtype.ext <| CofiniteTopology.of.symm.injective <| ULift.down_injective <|
          Prod.ext (Subtype.ext (congrArg Fin.val hq)) (q₁.2.trans q₂.2.symm)
      exact Set.finite_coe_iff.mp (Finite.of_injective toFin htoFin_inj)
    have hd_surj : Function.Surjective d := fun p ↦ by
      let kr := (CofiniteTopology.of.symm p).down
      let q : cofiniteStripDiagram.{u}.obj (kr.1 + 1) :=
        CofiniteTopology.of (ULift.up (⟨kr.1, Nat.lt_succ_self kr.1⟩, kr.2))
      refine ⟨c.ι.app (kr.1 + 1) q, ?_⟩
      change (c.ι.app (kr.1 + 1) ≫ d) q = p
      rw [hc.fac cofiniteStripTargetCocone.{u} (kr.1 + 1)]
      exact CofiniteTopology.of.symm.injective (ULift.down_injective (Prod.ext rfl rfl))
    obtain ⟨U, hU_open, hU_pre⟩ := hd_emb.isInducing.isOpen_iff.mp hClosedPre.isOpen_compl
    have hEqCompl : Uᶜ = Z₀ := hd_surj.preimage_injective <| by
      rw [Set.preimage_compl, hU_pre, compl_compl]
    have hZ₀_closed : IsClosed Z₀ := hEqCompl ▸ hU_open.isClosed_compl
    rcases CofiniteTopology.isClosed_iff.mp hZ₀_closed with hUniv | hFin
    · have hmem : CofiniteTopology.of (ULift.up ((0 : ℕ), (1 : ℕ))) ∈ Z₀ :=
        hUniv ▸ Set.mem_univ _
      exact Nat.one_ne_zero hmem
    · let embNat : ℕ → Z₀ := fun m ↦ ⟨CofiniteTopology.of (ULift.up (m, 0)), rfl⟩
      have hemb_inj : Function.Injective embNat := fun _ _ h ↦
        congrArg (fun z : Z₀ ↦ (CofiniteTopology.of.symm z.1).down.1) h
      have : Finite Z₀ := hFin.to_subtype
      have : Finite ℕ := Finite.of_injective embNat hemb_inj
      exact not_finite ℕ

private noncomputable def omega0ToTypeOrderIsoNat : Ordinal.omega0.{u}.ToType ≃o ℕ := by
  let toNat (x : Ordinal.omega0.{u}.ToType) : ℕ :=
    (Ordinal.lt_omega0.mp ((Ordinal.ToType.mk.symm x).2 :
      (Ordinal.ToType.mk.symm x).1 < Ordinal.omega0.{u})).choose
  have htoNat (x : Ordinal.omega0.{u}.ToType) :
      (toNat x : Ordinal.{u}) = (Ordinal.ToType.mk.symm x).1 :=
    (Ordinal.lt_omega0.mp ((Ordinal.ToType.mk.symm x).2 :
      (Ordinal.ToType.mk.symm x).1 < Ordinal.omega0.{u})).choose_spec.symm
  exact
    { toFun := toNat
      invFun := fun n ↦ Ordinal.ToType.mk ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩
      left_inv := fun x ↦ by
        dsimp
        apply Ordinal.ToType.mk.symm.injective
        apply Subtype.ext
        simpa using htoNat x
      right_inv := fun n ↦ Nat.cast_injective (R := Ordinal.{u}) <| by rw [htoNat]; simp
      map_rel_iff' := fun {x y} ↦ by
        dsimp
        rw [← Nat.cast_le (α := Ordinal.{u}), htoNat x, htoNat y, Subtype.coe_le_coe,
          Ordinal.ToType.mk.symm.le_iff_le] }

/-- **Example 3.5** (chain non-closure): The class `TopCat.isEmbedding` of topological embeddings in
`TopCat.{u}` is not closed under colimits of continuous chains. -/
theorem not_isClosedUnderContinuousChains_isEmbedding_topCat :
    ¬ IsClosedUnderContinuousChains.{u} (TopCat.isEmbedding : MorphismProperty TopCat.{u}) := by
  intro hChain
  let e := omega0ToTypeOrderIsoNat.{u}
  have : Nonempty Ordinal.omega0.{u}.ToType := ⟨e.symm 0⟩
  have : NoMaxOrder Ordinal.omega0.{u}.ToType := ⟨fun x ↦
    ⟨e.symm (e x + 1), by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Nat.lt_succ_self (e x)⟩⟩
  let D : Ordinal.omega0.{u}.ToType ⥤ TopCat.{u} :=
    e.equivalence.functor ⋙ cofiniteStripDiagram.{u}
  obtain ⟨hD_nat, hTarget_nat, hNotEmb⟩ := example_cofiniteStrip_not_isEmbedding_desc.{u}
  let c₀ := colimit.cocone cofiniteStripDiagram.{u}
  let hc₀ := colimit.isColimit cofiniteStripDiagram.{u}
  let c := c₀.whisker e.equivalence.functor
  let hc : IsColimit c :=
    (Functor.Final.isColimitWhiskerEquiv e.equivalence.functor c₀).symm hc₀
  let s := cofiniteStripTargetCocone.{u}.whisker e.equivalence.functor
  have hdesc_emb : TopCat.isEmbedding (hc.desc s) :=
    (isClosedUnderContinuousChains_iff.mp hChain Ordinal.omega0.{u}.ToType D
      (hD_nat.whisker e.equivalence.functor) c hc).2 s fun j ↦ hTarget_nat (e j)
  have hdesc_eq : hc.desc s = hc₀.desc cofiniteStripTargetCocone.{u} :=
    hc₀.uniq cofiniteStripTargetCocone.{u} (hc.desc s) fun n ↦ by
      have h := hc.fac s (e.symm n)
      change c₀.ι.app (e (e.symm n)) ≫ hc.desc s =
        cofiniteStripTargetCocone.{u}.ι.app (e (e.symm n)) at h
      rwa [e.apply_symm_apply n] at h
  exact hNotEmb c₀ hc₀ (hdesc_eq ▸ hdesc_emb)

/-- **Example 3.5** (directed non-closure): The class `TopCat.isEmbedding` of topological embeddings
in `TopCat.{u}` is not closed under directed colimits. -/
theorem not_isClosedUnderDirectedColimits_isEmbedding_topCat :
    ¬ IsClosedUnderDirectedColimits.{u} (TopCat.isEmbedding : MorphismProperty TopCat.{u}) :=
  fun h ↦ not_isClosedUnderContinuousChains_isEmbedding_topCat h.isClosedUnderContinuousChains

end EmbeddingsAndCofiniteExample

/-! ### Section 3.1d: Smallness Relative to Embeddings and Open Embeddings -/

section SmallnessInTopAndSubcategories

universe u

/-- **Remark 3.7**: Every infinite type `X : Type u` is the union of a monotone,
limit-continuous chain of subsets indexed by the initial ordinal `(#X).ord.ToType` (which is
nonempty and has no maximum element), each of cardinality strictly smaller than `#X`. -/
theorem exists_continuous_chain_subsets_card_lt (X : Type u) [Infinite X] :
    Nonempty (#X).ord.ToType ∧
      NoMaxOrder (#X).ord.ToType ∧
      ∃ S : (#X).ord.ToType → Set X,
        Monotone S ∧
        (∀ k, Order.IsSuccLimit k → S k = ⋃ j : {j : (#X).ord.ToType // j < k}, S j.1) ∧
        (⋃ k, S k) = Set.univ ∧
        ∀ k, #(S k) < #X := by
  have heq : #((#X).ord.ToType) = #X := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  let e : (#X).ord.ToType ≃ X := (Cardinal.eq.mp heq).some
  have hne : Nonempty (#X).ord.ToType := ⟨e.symm (Classical.arbitrary X)⟩
  have hnomax : NoMaxOrder (#X).ord.ToType := Cardinal.noMaxOrder (Cardinal.aleph0_le_mk X)
  refine ⟨hne, hnomax, fun k ↦ e '' Set.Iio k,
    fun _ _ hjk ↦ Set.image_mono (Set.Iio_subset_Iio hjk), fun k hk ↦ ?_, ?_, fun k ↦ ?_⟩
  · dsimp
    rw [← Set.image_iUnion]
    congr 1
    refine Set.Subset.antisymm (fun i hik ↦ ?_)
      (Set.iUnion_subset fun j ↦ Set.Iio_subset_Iio j.2.le)
    obtain ⟨j, hij, hjk⟩ := hk.isSuccPrelimit.nonempty_Ioo_of_lt hik
    exact Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, hij⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_gt (e.symm x)
    exact ⟨k, e.symm x, hk, e.apply_symm_apply x⟩
  · exact Cardinal.mk_image_le.trans_lt (Cardinal.card_Iio_ord_toType_lt k)

private def Indiscrete (α : Type u) : Type u := α

private local instance instTopologicalSpaceIndiscrete (α : Type u) :
    TopologicalSpace (Indiscrete α) := ⊤

private abbrev indiscreteObj (α : Type u) : TopCat.{u} := TopCat.of (Indiscrete α)

private abbrev indiscreteHom {α β : Type u} (f : α → β) :
    indiscreteObj α ⟶ indiscreteObj β :=
  TopCat.ofHom ⟨(f : Indiscrete α → Indiscrete β), continuous_top⟩

private theorem isEmbedding_indiscreteHom {α β : Type u} {f : α → β}
    (hf : Function.Injective f) : TopCat.isEmbedding (indiscreteHom f) :=
  (TopCat.isEmbedding_iff _).mpr
    { toIsInducing := ⟨le_antisymm
        (TopologicalSpace.le_def.mpr fun _ ⟨_, hV, hVU⟩ ↦
          hVU ▸ continuous_top.isOpen_preimage _ hV)
        fun U hU ↦ by
          rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
          · exact ⟨∅, isOpen_empty, rfl⟩
          · exact ⟨Set.univ, isOpen_univ, rfl⟩⟩
      injective := hf }

private noncomputable def isColimitOfIndiscrete {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)]
    {F : J ⥤ TopCat.{u}} {c : Cocone F} (hF : ∀ j, (F.obj j).str = ⊤)
    (hc_top : c.pt.str = ⊤) (hsurj : ∀ z : c.pt, ∃ j x, c.ι.app j x = z)
    (hinj : ∀ j, Function.Injective (c.ι.app j)) : IsColimit c := by
  let dFun (s : Cocone F) (z : c.pt) : s.pt :=
    s.ι.app (hsurj z).choose (hsurj z).choose_spec.choose
  have hfac : ∀ (s : Cocone F) (j : J) (x : F.obj j), dFun s (c.ι.app j x) = s.ι.app j x := by
    intro s j x
    let z := c.ι.app j x
    let j₀ := (hsurj z).choose
    let x₀ := (hsurj z).choose_spec.choose
    have hx₀ : c.ι.app j₀ x₀ = c.ι.app j x := (hsurj z).choose_spec.choose_spec
    obtain ⟨k, hj₀, hj⟩ := exists_ge_ge j₀ j
    have heq : F.map (homOfLE hj₀) x₀ = F.map (homOfLE hj) x := hinj k <| by
      have h₁ : c.ι.app k (F.map (homOfLE hj₀) x₀) = c.ι.app j₀ x₀ :=
        congr($(c.w (homOfLE hj₀)) x₀)
      have h₂ : c.ι.app k (F.map (homOfLE hj) x) = c.ι.app j x :=
        congr($(c.w (homOfLE hj)) x)
      exact h₁.trans (hx₀.trans h₂.symm)
    have hs₁ : s.ι.app k (F.map (homOfLE hj₀) x₀) = s.ι.app j₀ x₀ :=
      congr($(s.w (homOfLE hj₀)) x₀)
    have hs₂ : s.ι.app k (F.map (homOfLE hj) x) = s.ι.app j x :=
      congr($(s.w (homOfLE hj)) x)
    exact hs₁.symm.trans ((congrArg (s.ι.app k) heq).trans hs₂)
  have hdCont : ∀ s : Cocone F, Continuous (dFun s) := fun s ↦ by
    rw [continuous_def]
    intro W hW
    rw [show IsOpen (dFun s ⁻¹' W) ↔ dFun s ⁻¹' W = ∅ ∨ dFun s ⁻¹' W = Set.univ by
      rw [hc_top]; exact TopologicalSpace.isOpen_top_iff _]
    by_contra hnot
    push Not at hnot
    obtain ⟨z₁, hz₁⟩ := hnot.1
    obtain ⟨z₂, hz₂⟩ := Set.nonempty_compl.mpr hnot.2
    obtain ⟨j₁, x₁, rfl⟩ := hsurj z₁
    obtain ⟨j₂, x₂, rfl⟩ := hsurj z₂
    obtain ⟨j, hj₁, hj₂⟩ := exists_ge_ge j₁ j₂
    let y₁ : F.obj j := F.map (homOfLE hj₁) x₁
    let y₂ : F.obj j := F.map (homOfLE hj₂) x₂
    have hy₁ : c.ι.app j y₁ = c.ι.app j₁ x₁ := congr($(c.w (homOfLE hj₁)) x₁)
    have hy₂ : c.ι.app j y₂ = c.ι.app j₂ x₂ := congr($(c.w (homOfLE hj₂)) x₂)
    have hOpenJ : @IsOpen (F.obj j) (F.obj j).str (s.ι.app j ⁻¹' W) :=
      hW.preimage (s.ι.app j).hom.continuous
    rw [hF j] at hOpenJ
    rcases (TopologicalSpace.isOpen_top_iff _).mp hOpenJ with hEmpty | hUniv
    · have hmem : y₁ ∈ s.ι.app j ⁻¹' W := by
        change s.ι.app j y₁ ∈ W
        rwa [← hfac s j y₁, hy₁]
      exact Set.notMem_empty y₁ (hEmpty ▸ hmem)
    · have hmem : y₂ ∈ s.ι.app j ⁻¹' W := hUniv ▸ Set.mem_univ y₂
      change s.ι.app j y₂ ∈ W at hmem
      rw [← hfac s j y₂, hy₂] at hmem
      exact hz₂ hmem
  exact
    { desc := fun s ↦ TopCat.ofHom ⟨dFun s, hdCont s⟩
      fac := fun s j ↦ TopCat.ext (hfac s j)
      uniq := fun s m hm ↦ TopCat.ext fun z ↦ by
        obtain ⟨j, x, rfl⟩ := hsurj z
        exact (congr($(hm j) x)).trans (hfac s j x).symm }

private theorem isFinitelyGeneratedWRT_isEmbedding_of_finite {X : TopCat.{u}} [Finite X] :
    IsFinitelyGeneratedWRT.{u} TopCat.isEmbedding X := by
  rw [isFinitelyGeneratedWRT_iff]
  intro I _ _ _ D hD c hc
  have hEmb : ∀ i : I, Topology.IsEmbedding (c.ι.app i) :=
    fun i ↦ isEmbedding_colimit_ι_of_directed hD hc i
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ⟨i, 𝟙 i, ?_⟩⟩
  · cases nonempty_fintype X
    have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
      isColimitOfPreserves (forget TopCat) hc
    have hex : ∀ x : X, ∃ i : I, f x ∈ Set.range (c.ι.app i) := fun x ↦ by
      obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (f x)
      exact ⟨i, y, hy⟩
    obtain ⟨i₀, hi₀⟩ := (Set.range fun x : X ↦ (hex x).choose).toFinite.bddAbove
    have hmem₀ : ∀ x : X, ∃ y : D.obj i₀, c.ι.app i₀ y = f x := fun x ↦ by
      obtain ⟨y, hy⟩ := (hex x).choose_spec
      exact ⟨D.map (homOfLE (hi₀ ⟨x, rfl⟩)) y,
        (congr($(c.w (homOfLE (hi₀ ⟨x, rfl⟩))) y)).trans hy⟩
    let g₀ : X → D.obj i₀ := fun x ↦ (hmem₀ x).choose
    have hg₀_comp : c.ι.app i₀ ∘ g₀ = f := funext fun x ↦ (hmem₀ x).choose_spec
    have hg₀_cont : Continuous g₀ :=
      (hEmb i₀).continuous_iff.mpr (hg₀_comp.symm ▸ f.hom.continuous)
    exact ⟨i₀, TopCat.ofHom ⟨g₀, hg₀_cont⟩, TopCat.ext fun x ↦ (hmem₀ x).choose_spec⟩
  · rw [D.map_id, Category.comp_id]
    exact TopCat.ext fun x ↦ (hEmb i).injective congr($hgg' x)

private theorem finite_of_isFinitelySmallWRT_isEmbedding {X : TopCat.{u}}
    (hSmall : IsFinitelySmallWRT.{u} TopCat.isEmbedding X) : Finite X := by
  by_contra hfin
  have : Infinite X := not_finite_iff_infinite.mp hfin
  obtain ⟨hne, hnomax, S, hmono, hcont, hunion, hcard⟩ :=
    exists_continuous_chain_subsets_card_lt (X : Type u)
  let J := (#(X : Type u)).ord.ToType
  let D : J ⥤ TopCat.{u} :=
    { obj := fun k ↦ indiscreteObj (S k)
      map := fun u ↦ indiscreteHom (Set.inclusion (hmono (leOfHom u)))
      map_id := fun _ ↦ TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ TopCat.ext fun _ ↦ rfl }
  have hD_emb : DiagramIn TopCat.isEmbedding D :=
    diagramIn_iff.mpr fun _ _ _ ↦ isEmbedding_indiscreteHom (Set.inclusion_injective _)
  have : D.IsWellOrderContinuous :=
    { nonempty_isColimit := fun m hm ↦ ⟨by
        refine isColimitOfIndiscrete (fun _ ↦ rfl) rfl (fun p ↦ ?_) (fun j ↦ ?_)
        · let x : X := p.1
          have hx : x ∈ S m := by simpa only [Set.principalSegIio_top] using p.2
          rw [hcont m hm] at hx
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
          exact ⟨j, ⟨x, hj⟩, Subtype.ext rfl⟩
        · exact Set.inclusion_injective
            (hmono (j.2.le.trans_eq (Set.principalSegIio_top m).symm))⟩ }
  let c : Cocone D :=
    { pt := indiscreteObj X
      ι := { app := fun _ ↦ indiscreteHom Subtype.val
             naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  let hc : IsColimit c :=
    isColimitOfIndiscrete (fun _ ↦ rfl) rfl
      (fun x ↦ by
        have hx : x ∈ ⋃ k : J, S k := by rw [hunion]; exact Set.mem_univ x
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        exact ⟨k, ⟨x, hk⟩, rfl⟩)
      (fun _ ↦ Subtype.val_injective)
  let idTop : X ⟶ indiscreteObj X := TopCat.ofHom ⟨(id : X → Indiscrete X), continuous_top⟩
  obtain ⟨k, g, hg⟩ := (isFinitelySmallWRT_iff.mp hSmall J D hD_emb c hc).exists_hom idTop
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ by
    have h₁ : (g x₁).1 = x₁ := congr($hg x₁)
    have h₂ : (g x₂).1 = x₂ := congr($hg x₂)
    exact h₁.symm.trans ((congrArg Subtype.val h).trans h₂)
  exact (hcard k).not_ge (Cardinal.mk_le_of_injective hg_inj)

/-- **Theorem 3.8(1)**: A topological space `X : TopCat.{u}` is finitely generated
with respect to embeddings if and only if `X` is finite. -/
theorem isFinitelyGeneratedWRT_isEmbedding_topCat_iff {X : TopCat.{u}} :
    IsFinitelyGeneratedWRT.{u} TopCat.isEmbedding X ↔ Finite X :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_isEmbedding h.isFinitelySmallWRT,
    fun _ ↦ isFinitelyGeneratedWRT_isEmbedding_of_finite⟩

/-- **Theorem 3.8(1), chain companion** (`main.tex:517`): A topological space `X : TopCat.{u}` is
finitely small with respect to embeddings if and only if `X` is finite. -/
theorem isFinitelySmallWRT_isEmbedding_topCat_iff {X : TopCat.{u}} :
    IsFinitelySmallWRT.{u} TopCat.isEmbedding X ↔ Finite X :=
  ⟨finite_of_isFinitelySmallWRT_isEmbedding,
    fun _ ↦ isFinitelyGeneratedWRT_isEmbedding_of_finite.isFinitelySmallWRT⟩

private noncomputable abbrev openCoverDiagram {X : TopCat.{u}} {ι : Type u} (U : ι → Set X)
    (_hU : ∀ k, IsOpen (U k)) : Finset ι ⥤ TopCat.{u} where
  obj F := TopCat.of (⋃ k ∈ F, U k : Set X)
  map u := TopCat.ofHom
    ⟨Set.inclusion (Set.biUnion_mono (leOfHom u) fun _ _ ↦ Set.Subset.rfl),
      continuous_inclusion _⟩
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ rfl

private theorem diagramIn_openCoverDiagram {X : TopCat.{u}} {ι : Type u} (U : ι → Set X)
    (hU : ∀ k, IsOpen (U k)) :
    DiagramIn TopCat.isOpenEmbedding (openCoverDiagram U hU) :=
  diagramIn_iff.mpr fun F₁ F₂ _ ↦ (TopCat.isOpenEmbedding_iff _).mpr <|
    Topology.IsOpenEmbedding.of_comp _
      (isOpen_biUnion fun k _ ↦ hU k : IsOpen (⋃ k ∈ F₂, U k)).isOpenEmbedding_subtypeVal
      (isOpen_biUnion fun k _ ↦ hU k : IsOpen (⋃ k ∈ F₁, U k)).isOpenEmbedding_subtypeVal

private abbrev openCoverCocone {X : TopCat.{u}} {ι : Type u} (U : ι → Set X)
    (hU : ∀ k, IsOpen (U k)) : Cocone (openCoverDiagram U hU) where
  pt := X
  ι := { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩,
         naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

private noncomputable def isColimitOpenCoverCocone {X : TopCat.{u}} {ι : Type u} (U : ι → Set X)
    (hU : ∀ k, IsOpen (U k)) (hcov : (Set.univ : Set X) ⊆ ⋃ k, U k) :
    IsColimit (openCoverCocone U hU) := by
  classical
  have hex : ∀ x : X, ∃ k : ι, x ∈ U k := fun x ↦ Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  have hmemSing : ∀ x : X, x ∈ (⋃ k ∈ ({(hex x).choose} : Finset ι), U k : Set X) := fun x ↦ by
    simp [(hex x).choose_spec]
  let dFun (s : Cocone (openCoverDiagram U hU)) (x : X) : s.pt :=
    s.ι.app {(hex x).choose} ⟨x, hmemSing x⟩
  have hdFun : ∀ (s : Cocone (openCoverDiagram U hU)) (F : Finset ι) (x : X)
      (hx : x ∈ (⋃ k ∈ F, U k : Set X)), dFun s x = s.ι.app F ⟨x, hx⟩ := by
    intro s F x hx
    let F₀ : Finset ι := {(hex x).choose}
    let G : Finset ι := F₀ ∪ F
    have hxG : x ∈ (⋃ k ∈ G, U k : Set X) :=
      Set.biUnion_mono Finset.subset_union_left (fun _ _ ↦ Set.Subset.rfl) (hmemSing x)
    have h₁ : s.ι.app F₀ ⟨x, hmemSing x⟩ = s.ι.app G ⟨x, hxG⟩ :=
      (congr($(s.w (homOfLE Finset.subset_union_left)) ⟨x, hmemSing x⟩)).symm
    have h₂ : s.ι.app F ⟨x, hx⟩ = s.ι.app G ⟨x, hxG⟩ :=
      (congr($(s.w (homOfLE Finset.subset_union_right)) ⟨x, hx⟩)).symm
    exact h₁.trans h₂.symm
  have hdCont : ∀ s : Cocone (openCoverDiagram U hU), Continuous (dFun s) := fun s ↦ by
    rw [continuous_def]
    intro W hW
    have hpre : dFun s ⁻¹' W = ⋃ F : Finset ι, Subtype.val '' (s.ι.app F ⁻¹' W) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun hxW ↦ ⟨{(hex x).choose}, ⟨x, hmemSing x⟩, hxW, rfl⟩,
        fun ⟨F, p, hpW, hpx⟩ ↦ hpx ▸ (hdFun s F p.1 p.2).symm ▸ hpW⟩
    rw [hpre]
    exact isOpen_iUnion fun F ↦
      (isOpen_biUnion fun k _ ↦ hU k : IsOpen (⋃ k ∈ F, U k)).isOpenEmbedding_subtypeVal.isOpenMap
        _ (hW.preimage (s.ι.app F).hom.continuous)
  exact
    { desc := fun s ↦ TopCat.ofHom ⟨dFun s, hdCont s⟩
      fac := fun s F ↦ TopCat.ext fun p ↦ hdFun s F p.1 p.2
      uniq := fun s m hm ↦ TopCat.ext fun x ↦
        congr($(hm {(hex x).choose}) ⟨x, hmemSing x⟩) }

private theorem isFinitelyGeneratedWRT_isOpenEmbedding_of_compactSpace {X : TopCat.{u}}
    [CompactSpace X] : IsFinitelyGeneratedWRT.{u} TopCat.isOpenEmbedding X := by
  rw [isFinitelyGeneratedWRT_iff]
  intro I _ _ _ D hD c hc
  have hOpen_ι : ∀ i : I, Topology.IsOpenEmbedding (c.ι.app i) := fun i ↦
    (TopCat.isOpenEmbedding_iff _).mp
      ((isClosedUnderDirectedColimits_iff.mp
        isClosedUnderDirectedColimits_isOpenEmbedding_topCat I D hD c hc).1 i)
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ⟨i, 𝟙 i, ?_⟩⟩
  · have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
      isColimitOfPreserves (forget TopCat) hc
    have hcov : (Set.univ : Set X) ⊆ ⋃ i : I, f ⁻¹' Set.range (c.ι.app i) := fun x _ ↦ by
      obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_type (f x)
      exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun i : I ↦ f ⁻¹' Set.range (c.ι.app i))
      (fun i ↦ (hOpen_ι i).isOpen_range.preimage f.hom.continuous) hcov
    obtain ⟨j, hj⟩ := (↑F : Set I).toFinite.bddAbove
    have hmem : ∀ x : X, ∃ y : D.obj j, c.ι.app j y = f x := fun x ↦ by
      obtain ⟨i, hiF, y, hy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      exact ⟨D.map (homOfLE (hj hiF)) y, (congr($(c.w (homOfLE (hj hiF))) y)).trans hy⟩
    let g₀ : X → D.obj j := fun x ↦ (hmem x).choose
    have hg₀_comp : c.ι.app j ∘ g₀ = f := funext fun x ↦ (hmem x).choose_spec
    have hg₀_cont : Continuous g₀ :=
      (hOpen_ι j).isEmbedding.continuous_iff.mpr (hg₀_comp.symm ▸ f.hom.continuous)
    exact ⟨j, TopCat.ofHom ⟨g₀, hg₀_cont⟩, TopCat.ext fun x ↦ (hmem x).choose_spec⟩
  · rw [D.map_id, Category.comp_id]
    exact TopCat.ext fun x ↦ (hOpen_ι i).injective congr($hgg' x)

/-- **Theorem 3.8(2)**: A topological space `X : TopCat.{u}` is finitely generated
with respect to open embeddings if and only if `X` is compact. -/
theorem isFinitelyGeneratedWRT_isOpenEmbedding_topCat_iff {X : TopCat.{u}} :
    IsFinitelyGeneratedWRT.{u} TopCat.isOpenEmbedding X ↔ CompactSpace X := by
  refine ⟨fun hfg ↦ ⟨isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_⟩,
    fun _ ↦ isFinitelyGeneratedWRT_isOpenEmbedding_of_compactSpace⟩
  obtain ⟨F, g, hg⟩ := (isFinitelyGeneratedWRT_iff.mp hfg _ (openCoverDiagram U hU)
    (diagramIn_openCoverDiagram U hU) (openCoverCocone U hU)
    (isColimitOpenCoverCocone U hU hcov)).exists_hom (𝟙 X)
  refine ⟨F, fun x _ ↦ ?_⟩
  have hxg : (g x).1 = x := congr($hg x)
  rw [← hxg]
  exact (g x).2

/-- **Theorem 3.8(2), chain companion**: A topological space `X : TopCat.{u}` is finitely small with
respect to open embeddings if and only if `X` is compact. -/
theorem isFinitelySmallWRT_isOpenEmbedding_topCat_iff {X : TopCat.{u}} :
    IsFinitelySmallWRT.{u} TopCat.isOpenEmbedding X ↔ CompactSpace X :=
  (isFinitelySmallWRT_iff_isFinitelyGeneratedWRT.{u} TopCat.isOpenEmbedding
    (fun _ _ _ _ _ _ ↦ inferInstance) isClosedUnderDirectedColimits_isOpenEmbedding_topCat).trans
    isFinitelyGeneratedWRT_isOpenEmbedding_topCat_iff

/-- **Corollary 3.9** (general characterization): Let `P` be a full subcategory of `TopCat.{u}`
closed under open subspaces (`Topology.IsOpenEmbedding`) and under directed colimits of open
embeddings in `TopCat.{u}`. Then an object `X : P.FullSubcategory` is finitely generated with
respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff
    (P : ObjectProperty TopCat.{u})
    (hOpen : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), Topology.IsOpenEmbedding f → P Y → P X)
    (hColim : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (subcatOpenEmbeddings P) D →
        ∀ (c : Cocone (D ⋙ P.ι)), IsColimit c → P c.pt)
    {X : P.FullSubcategory} :
    IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings P) X ↔ CompactSpace X.obj := by
  constructor
  · intro hfg
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι : Type u} U hU hcov ↦ ?_⟩
    have hPU : ∀ F : Finset ι, P (TopCat.of (⋃ k ∈ F, U k : Set X.obj)) := fun F ↦
      hOpen (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (isOpen_biUnion fun k _ ↦ hU k).isOpenEmbedding_subtypeVal X.property
    let DSub : Finset ι ⥤ P.FullSubcategory :=
      { obj := fun F ↦ ⟨(openCoverDiagram U hU).obj F, hPU F⟩
        map := fun u ↦ ObjectProperty.homMk ((openCoverDiagram U hU).map u)
        map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
        map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
    have hDSub : DiagramIn (subcatOpenEmbeddings P) DSub :=
      diagramIn_iff.mpr fun _ _ u ↦ subcatOpenEmbeddings_iff.mpr <|
        (TopCat.isOpenEmbedding_iff _).mp (diagramIn_iff.mp (diagramIn_openCoverDiagram U hU) u)
    let cSub : Cocone DSub :=
      { pt := X
        ι := { app := fun F ↦ ObjectProperty.homMk ((openCoverCocone U hU).ι.app F),
               naturality := fun _ _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl } }
    let hcTop := isColimitOpenCoverCocone U hU hcov
    let hcSub : IsColimit cSub :=
      { desc := fun s ↦ ObjectProperty.homMk (hcTop.desc (P.ι.mapCocone s))
        fac := fun s F ↦ P.hom_ext (hcTop.fac (P.ι.mapCocone s) F)
        uniq := fun s m hm ↦ P.hom_ext <| hcTop.uniq (P.ι.mapCocone s) m.hom fun F ↦
          congrArg InducedCategory.Hom.hom (hm F) }
    obtain ⟨F, g, hg⟩ :=
      (isFinitelyGeneratedWRT_iff.mp hfg _ DSub hDSub cSub hcSub).exists_hom (𝟙 X)
    refine ⟨F, fun x _ ↦ ?_⟩
    have hxg : (g.hom x).1 = x := congr(($hg).hom x)
    rw [← hxg]
    exact (g.hom x).2
  · intro hComp
    have : CompactSpace X.obj := hComp
    rw [isFinitelyGeneratedWRT_iff]
    intro I _ _ _ D hD c hc
    have hD_top : DiagramIn TopCat.isOpenEmbedding (D ⋙ P.ι) :=
      diagramIn_iff.mpr fun _ _ u ↦
        (TopCat.isOpenEmbedding_iff _).mpr (subcatOpenEmbeddings_iff.mp (diagramIn_iff.mp hD u))
    let hc_top := isColimitMapCoconeOfSubcatClosed D (hColim I D hD) hc
    have hfac_top := isFinitelyGeneratedWRT_iff.mp
      (isFinitelyGeneratedWRT_isOpenEmbedding_of_compactSpace (X := X.obj)) I (D ⋙ P.ι) hD_top
      (P.ι.mapCocone c) hc_top
    rw [preservesColimitFactorization_iff]
    refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
    · obtain ⟨i, g₀, hg₀⟩ := hfac_top.exists_hom f.hom
      exact ⟨i, ObjectProperty.homMk g₀, P.hom_ext hg₀⟩
    · obtain ⟨j, hij, heq⟩ := hfac_top.exists_eq g.hom g'.hom
        (congrArg InducedCategory.Hom.hom hgg')
      exact ⟨j, hij, P.hom_ext heq⟩

/-- **Corollary 3.9** (continuous-chain companion): Under the same hypotheses on `P`, an object
`X : P.FullSubcategory` is finitely small with respect to open embeddings if and only if `X.obj` is
compact. -/
theorem isFinitelySmallWRT_subcatOpenEmbeddings_iff
    (P : ObjectProperty TopCat.{u})
    (hOpen : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), Topology.IsOpenEmbedding f → P Y → P X)
    (hColim : ∀ (I : Type u) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ P.FullSubcategory), DiagramIn (subcatOpenEmbeddings P) D →
        ∀ (c : Cocone (D ⋙ P.ι)), IsColimit c → P c.pt)
    {X : P.FullSubcategory} :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings P) X ↔ CompactSpace X.obj :=
  (isFinitelySmallWRT_subcatOpenEmbeddings_iff_isFinitelyGeneratedWRT P hColim X).trans
    (isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff P hOpen hColim)

private theorem exists_common_stage_pair_of_isColimit {P : ObjectProperty TopCat.{u}}
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)]
    {D : I ⥤ P.FullSubcategory} {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) (z₁ z₂ : c.pt) :
    ∃ (k : I) (x₁ x₂ : (D.obj k).obj), c.ι.app k x₁ = z₁ ∧ c.ι.app k x₂ = z₂ := by
  have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₁
  obtain ⟨i₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₂
  obtain ⟨k, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  exact ⟨k, (D.map (homOfLE hi₁)).hom a₁, (D.map (homOfLE hi₂)).hom a₂,
    congr($(c.w (homOfLE hi₁)) a₁), congr($(c.w (homOfLE hi₂)) a₂)⟩

private theorem isOpenEmbedding_ι_of_subcat {P : ObjectProperty TopCat.{u}}
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} (hD : DiagramIn (subcatOpenEmbeddings P) D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) (k : I) :
    Topology.IsOpenEmbedding (c.ι.app k) :=
  (TopCat.isOpenEmbedding_iff _).mp
    ((isClosedUnderDirectedColimits_iff.mp isClosedUnderDirectedColimits_isOpenEmbedding_topCat I
      (D ⋙ P.ι) (diagramIn_iff.mpr fun _ _ u ↦ (TopCat.isOpenEmbedding_iff _).mpr
        (subcatOpenEmbeddings_iff.mp (diagramIn_iff.mp hD u))) c hc).1 k)

/-- `HausCat` (`isHaus`) is closed under directed colimits of open embeddings in `TopCat.{u}`. -/
theorem isHaus_colimit_of_directed_openEmbeddings (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] (D : I ⥤ HausCat.{u})
    (hD : DiagramIn (subcatOpenEmbeddings isHaus.{u}) D) (c : Cocone (D ⋙ isHaus.{u}.ι))
    (hc : IsColimit c) : isHaus.{u} c.pt := by
  rw [isHaus_iff, t2Space_iff_nhds]
  intro z₁ z₂ hz
  obtain ⟨k, x₁, x₂, rfl, rfl⟩ := exists_common_stage_pair_of_isColimit hc z₁ z₂
  have hOpen_k := isOpenEmbedding_ι_of_subcat hD hc k
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation fun h ↦ hz (congrArg _ h)
  exact ⟨c.ι.app k '' U₁, (hOpen_k.isOpenMap U₁ hU₁).mem_nhds ⟨x₁, hx₁, rfl⟩,
    c.ι.app k '' U₂, (hOpen_k.isOpenMap U₂ hU₂).mem_nhds ⟨x₂, hx₂, rfl⟩,
    Set.disjoint_image_of_injective hOpen_k.injective hdisj⟩

/-- `Top1Cat` (`isTop1`) is closed under directed colimits of open embeddings in `TopCat.{u}`. -/
theorem isTop1_colimit_of_directed_openEmbeddings (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] (D : I ⥤ Top1Cat.{u})
    (hD : DiagramIn (subcatOpenEmbeddings isTop1.{u}) D) (c : Cocone (D ⋙ isTop1.{u}.ι))
    (hc : IsColimit c) : isTop1.{u} c.pt := by
  rw [isTop1_iff, t1Space_iff_exists_open]
  intro z₁ z₂ hz
  obtain ⟨k, x₁, x₂, rfl, rfl⟩ := exists_common_stage_pair_of_isColimit hc z₁ z₂
  have hOpen_k := isOpenEmbedding_ι_of_subcat hD hc k
  obtain ⟨U, hU, hx₁, hx₂⟩ := t1Space_iff_exists_open.mp (inferInstance : T1Space (D.obj k).obj)
    fun h ↦ hz (congrArg _ h)
  refine ⟨c.ι.app k '' U, hOpen_k.isOpenMap U hU, ⟨x₁, hx₁, rfl⟩, ?_⟩
  rintro ⟨y, hyU, hyx₂⟩
  exact hx₂ (hOpen_k.injective hyx₂ ▸ hyU)

/-- `Top0Cat` (`isTop0`) is closed under directed colimits of open embeddings in `TopCat.{u}`. -/
theorem isTop0_colimit_of_directed_openEmbeddings (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] (D : I ⥤ Top0Cat.{u})
    (hD : DiagramIn (subcatOpenEmbeddings isTop0.{u}) D) (c : Cocone (D ⋙ isTop0.{u}.ι))
    (hc : IsColimit c) : isTop0.{u} c.pt := by
  rw [isTop0_iff, t0Space_iff_exists_isOpen_xor_mem]
  intro z₁ z₂ hz
  obtain ⟨k, x₁, x₂, rfl, rfl⟩ := exists_common_stage_pair_of_isColimit hc z₁ z₂
  have hOpen_k := isOpenEmbedding_ι_of_subcat hD hc k
  obtain ⟨U, hU, hxor⟩ :=
    (t0Space_iff_exists_isOpen_xor_mem (D.obj k).obj).mp inferInstance fun h ↦ hz (congrArg _ h)
  refine ⟨c.ι.app k '' U, hOpen_k.isOpenMap U hU, ?_⟩
  rcases hxor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨⟨x₁, h₁, rfl⟩, fun ⟨y, hyU, hy⟩ ↦ h₂ (hOpen_k.injective hy ▸ hyU)⟩
  · exact Or.inr ⟨⟨x₂, h₁, rfl⟩, fun ⟨y, hyU, hy⟩ ↦ h₂ (hOpen_k.injective hy ▸ hyU)⟩

/-- **Corollary 3.9 (`Haus`)**: A Hausdorff space `X : HausCat.{u}` is
finitely generated with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelyGeneratedWRT_openEmbeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X ↔ CompactSpace X.obj :=
  isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff isHaus.{u}
    (fun _ _ _ hf hY ↦ by
      have : T2Space _ := isHaus_iff.mp hY; exact isHaus_iff.mpr hf.isEmbedding.t2Space)
    isHaus_colimit_of_directed_openEmbeddings

/-- **Corollary 3.9 (`Haus`, chain companion)**: A Hausdorff space `X : HausCat.{u}` is finitely
small with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelySmallWRT_openEmbeddings_hausCat_iff {X : HausCat.{u}} :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isHaus.{u}) X ↔ CompactSpace X.obj :=
  isFinitelySmallWRT_subcatOpenEmbeddings_iff isHaus.{u}
    (fun _ _ _ hf hY ↦ by
      have : T2Space _ := isHaus_iff.mp hY; exact isHaus_iff.mpr hf.isEmbedding.t2Space)
    isHaus_colimit_of_directed_openEmbeddings

/-- **Corollary 3.9 (`Top₁`)**: A `T₁` space `X : Top1Cat.{u}` is finitely
generated with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelyGeneratedWRT_openEmbeddings_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X ↔ CompactSpace X.obj :=
  isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff isTop1.{u}
    (fun _ _ _ hf hY ↦ by
      have : T1Space _ := isTop1_iff.mp hY; exact isTop1_iff.mpr hf.isEmbedding.t1Space)
    isTop1_colimit_of_directed_openEmbeddings

/-- **Corollary 3.9 (`Top₁`, chain companion)**: A `T₁` space `X : Top1Cat.{u}` is finitely small
with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelySmallWRT_openEmbeddings_top1Cat_iff {X : Top1Cat.{u}} :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop1.{u}) X ↔ CompactSpace X.obj :=
  isFinitelySmallWRT_subcatOpenEmbeddings_iff isTop1.{u}
    (fun _ _ _ hf hY ↦ by
      have : T1Space _ := isTop1_iff.mp hY; exact isTop1_iff.mpr hf.isEmbedding.t1Space)
    isTop1_colimit_of_directed_openEmbeddings

/-- **Corollary 3.9 (`Top₀`)**: A `T₀` space `X : Top0Cat.{u}` is finitely
generated with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelyGeneratedWRT_openEmbeddings_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X ↔ CompactSpace X.obj :=
  isFinitelyGeneratedWRT_subcatOpenEmbeddings_iff isTop0.{u}
    (fun _ _ _ hf hY ↦ by
      have : T0Space _ := isTop0_iff.mp hY; exact isTop0_iff.mpr hf.isEmbedding.t0Space)
    isTop0_colimit_of_directed_openEmbeddings

/-- **Corollary 3.9 (`Top₀`, chain companion)**: A `T₀` space `X : Top0Cat.{u}` is finitely small
with respect to open embeddings if and only if `X.obj` is compact. -/
theorem isFinitelySmallWRT_openEmbeddings_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelySmallWRT.{u} (subcatOpenEmbeddings isTop0.{u}) X ↔ CompactSpace X.obj :=
  isFinitelySmallWRT_subcatOpenEmbeddings_iff isTop0.{u}
    (fun _ _ _ hf hY ↦ by
      have : T0Space _ := isTop0_iff.mp hY; exact isTop0_iff.mpr hf.isEmbedding.t0Space)
    isTop0_colimit_of_directed_openEmbeddings

end SmallnessInTopAndSubcategories

end Papers.arxiv_2302_00050
