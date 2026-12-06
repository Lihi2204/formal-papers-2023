module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.AdjacencyCounting

import Mathlib.Data.Fintype.Sum
import TauCeti.Order.Chain

/-!
# Splitting Elements, Covering Walks, and No-Splitting Configurations

This module formalizes Section 6 (The Upper Bound) of Todd Bichoupan, *"Minimal Posets with
Prescribed Maximal Chain Cardinalities"* (`arXiv:2305.17541v1`): splitting elements and chain
gluing, interval restrictions and the covering-walk characterization, the no-splitting
theorem under sparsity, and the 13-element witness `FigSplPoset` of Figure 3.

## Main declarations

- Splitting & gluing: `IsSplittingElement`, `glueChainsAt`, `card_glueChainsAt`,
  `glueChainsAt_mem_maximalChains`, `glueChainsAt_injective`
- Intervals & walks: `mem_maximalChains_Iic_of_mem`, `mem_maximalChains_Ici_of_mem`,
  `maximalChainsIicEquivCoveringWalk`, `maximalChainsIciEquivCoveringWalk`,
  `isSplittingElement_iff_nontrivial_coveringWalks`
- Sparsity & Figure 3 witness: `not_isSplittingElement_of_sparse`, `FigSplPoset`,
  `card_figSplPoset`, `figSplPoset_covBy_iff`, `figSplPoset_covering_edges`,
  `not_isSplittingElement_figSplPoset`

## Source correspondence & errata

`arXiv:2305.17541v1`, Section 6 (The Upper Bound); no source discrepancies.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Splitting Elements and Chain Gluing -/

private theorem maximalChains_congr_fintype {Q : Type*} [LE Q] (inst1 inst2 : Fintype Q) :
    @maximalChains Q _ inst1 = @maximalChains Q _ inst2 := by
  ext C; simp

/-- An element `x` of a finite partial order `P` is a *splitting element* if there is more than
one maximal chain in `Set.Iic x` and more than one maximal chain in `Set.Ici x`. -/
@[nolint defsWithUnderscore, expose]
def IsSplittingElement (P : Type*) [PartialOrder P] [Fintype P] (x : P) : Prop :=
  let _ : DecidablePred (· ∈ Set.Iic x) := Classical.decPred _
  let _ : DecidablePred (· ∈ Set.Ici x) := Classical.decPred _
  1 < (maximalChains (Set.Iic x)).card ∧ 1 < (maximalChains (Set.Ici x)).card

/-- Definitional unfolding of `IsSplittingElement`. -/
lemma isSplittingElement_def (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    IsSplittingElement P x =
      (let _ : DecidablePred (· ∈ Set.Iic x) := Classical.decPred _
       let _ : DecidablePred (· ∈ Set.Ici x) := Classical.decPred _
       1 < (maximalChains (Set.Iic x)).card ∧ 1 < (maximalChains (Set.Ici x)).card) := rfl

/-- Characterization of `IsSplittingElement` for arbitrary `Fintype` instances on `Set.Iic x` and
`Set.Ici x`. -/
@[simp, grind =]
theorem isSplittingElement_iff {P : Type*} [PartialOrder P] [Fintype P] (x : P)
    [Fintype (Set.Iic x)] [Fintype (Set.Ici x)] :
    IsSplittingElement P x ↔
      1 < (maximalChains (Set.Iic x)).card ∧ 1 < (maximalChains (Set.Ici x)).card := by
  rw [isSplittingElement_def]; dsimp only
  rw [maximalChains_congr_fintype (Q := Set.Iic x) _ _,
    maximalChains_congr_fintype (Q := Set.Ici x) _ _]

/-- Glue a finset `C` in `Set.Iic x` and a finset `D` in `Set.Ici x` into a finset of `P`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def glueChainsAt {P : Type*} [PartialOrder P] (x : P)
    (C : Finset (Set.Iic x)) (D : Finset (Set.Ici x)) : Finset P := by
  classical
  exact C.map (Function.Embedding.subtype _) ∪ D.map (Function.Embedding.subtype _)

/-- Definitional unfolding of `glueChainsAt`. -/
lemma glueChainsAt_def {P : Type*} [PartialOrder P] (x : P)
    (C : Finset (Set.Iic x)) (D : Finset (Set.Ici x)) :
    glueChainsAt x C D =
      (let _ := Classical.decEq P
       C.map (Function.Embedding.subtype _) ∪ D.map (Function.Embedding.subtype _)) := rfl

/-- Membership characterization for `glueChainsAt x C D`. -/
@[simp, grind =]
theorem mem_glueChainsAt_iff {P : Type*} [PartialOrder P] {x z : P}
    {C : Finset (Set.Iic x)} {D : Finset (Set.Ici x)} :
    z ∈ glueChainsAt x C D ↔
      (∃ hz : z ≤ x, (⟨z, hz⟩ : Set.Iic x) ∈ C) ∨
        (∃ hz : x ≤ z, (⟨z, hz⟩ : Set.Ici x) ∈ D) := by
  classical
  simp [glueChainsAt_def]

private theorem top_mem_of_mem_maximalChains_Iic {P : Type*} [PartialOrder P] {x : P}
    [Fintype (Set.Iic x)] {C : Finset (Set.Iic x)}
    (hC : C ∈ maximalChains (Set.Iic x)) : (⟨x, le_rfl⟩ : Set.Iic x) ∈ C := by
  have hmax := mem_maximalChains_iff.mp hC
  by_contra hx
  have hins : IsChain (· ≤ ·) (insert (⟨x, le_rfl⟩ : Set.Iic x) (C : Set (Set.Iic x))) :=
    hmax.isChain.insert fun w _ _ ↦ .inr w.2
  exact hx (Finset.mem_coe.mp ((hmax.2 hins (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _))

private theorem bot_mem_of_mem_maximalChains_Ici {P : Type*} [PartialOrder P] {x : P}
    [Fintype (Set.Ici x)] {D : Finset (Set.Ici x)}
    (hD : D ∈ maximalChains (Set.Ici x)) : (⟨x, le_rfl⟩ : Set.Ici x) ∈ D := by
  have hmax := mem_maximalChains_iff.mp hD
  by_contra hx
  have hins : IsChain (· ≤ ·) (insert (⟨x, le_rfl⟩ : Set.Ici x) (D : Set (Set.Ici x))) :=
    hmax.isChain.insert fun w _ _ ↦ .inl w.2
  exact hx (Finset.mem_coe.mp ((hmax.2 hins (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _))

/-- The pivot `x` belongs to `glueChainsAt x C D` whenever `C` is a maximal chain in
`Set.Iic x`. -/
theorem mem_glueChainsAt_self {P : Type*} [PartialOrder P] {x : P}
    [Fintype (Set.Iic x)] {C : Finset (Set.Iic x)} {D : Finset (Set.Ici x)}
    (hC : C ∈ maximalChains (Set.Iic x)) : x ∈ glueChainsAt x C D :=
  mem_glueChainsAt_iff.mpr (.inl ⟨le_rfl, top_mem_of_mem_maximalChains_Iic hC⟩)

private theorem inter_map_subtype_Iic_Ici {P : Type*} [PartialOrder P] [DecidableEq P] {x : P}
    [Fintype (Set.Iic x)] [Fintype (Set.Ici x)]
    {C : Finset (Set.Iic x)} {D : Finset (Set.Ici x)}
    (hC : C ∈ maximalChains (Set.Iic x)) (hD : D ∈ maximalChains (Set.Ici x)) :
    C.map (Function.Embedding.subtype _) ∩ D.map (Function.Embedding.subtype _) = {x} := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hzx, _⟩, ⟨hxz, _⟩⟩ ↦ le_antisymm hzx hxz, ?_⟩
  rintro rfl
  exact ⟨⟨le_rfl, top_mem_of_mem_maximalChains_Iic hC⟩,
    ⟨le_rfl, bot_mem_of_mem_maximalChains_Ici hD⟩⟩

/-- Gluing maximal chains `C` below `x` and `D` above `x` produces a chain of cardinality
`C.card + D.card - 1`. -/
theorem card_glueChainsAt {P : Type*} [PartialOrder P] {x : P}
    [Fintype (Set.Iic x)] [Fintype (Set.Ici x)]
    {C : Finset (Set.Iic x)} {D : Finset (Set.Ici x)}
    (hC : C ∈ maximalChains (Set.Iic x)) (hD : D ∈ maximalChains (Set.Ici x)) :
    (glueChainsAt x C D).card = C.card + D.card - 1 := by
  classical
  have hcard := Finset.card_union_add_card_inter
    (C.map (Function.Embedding.subtype _)) (D.map (Function.Embedding.subtype _))
  rw [← glueChainsAt_def, inter_map_subtype_Iic_Ici hC hD, Finset.card_map, Finset.card_map,
    Finset.card_singleton] at hcard
  omega

/-- Gluing a maximal chain of `Set.Iic x` and a maximal chain of `Set.Ici x` yields a maximal
chain of `P`. -/
theorem glueChainsAt_mem_maximalChains {P : Type*} [PartialOrder P] [Fintype P] {x : P}
    [Fintype (Set.Iic x)] [Fintype (Set.Ici x)]
    {C : Finset (Set.Iic x)} {D : Finset (Set.Ici x)}
    (hC : C ∈ maximalChains (Set.Iic x)) (hD : D ∈ maximalChains (Set.Ici x)) :
    glueChainsAt x C D ∈ maximalChains P := by
  have hCmax := mem_maximalChains_iff.mp hC
  have hDmax := mem_maximalChains_iff.mp hD
  have hxG : x ∈ glueChainsAt x C D := mem_glueChainsAt_self hC
  have hchain : IsChain (· ≤ ·) (glueChainsAt x C D : Set P) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_glueChainsAt_iff] at hu hv
    rcases hu with ⟨hux, huC⟩ | ⟨hxu, huD⟩ <;> rcases hv with ⟨hvx, hvC⟩ | ⟨hxv, hvD⟩
    · exact hCmax.isChain huC hvC (fun h ↦ huv (congrArg Subtype.val h))
    · exact .inl (hux.trans hxv)
    · exact .inr (hvx.trans hxu)
    · exact hDmax.isChain huD hvD (fun h ↦ huv (congrArg Subtype.val h))
  refine mem_maximalChains_iff.mpr ⟨hchain, fun S hS hGS ↦ ?_⟩
  ext z
  refine ⟨fun hz ↦ hGS hz, fun hz ↦ ?_⟩
  rw [Finset.mem_coe, mem_glueChainsAt_iff]
  rcases eq_or_ne z x with rfl | hzx
  · exact .inl ⟨le_rfl, top_mem_of_mem_maximalChains_Iic hC⟩
  · rcases hS (hGS hxG) hz (Ne.symm hzx) with hxz | hzx_le
    · refine .inr ⟨hxz, ?_⟩
      have hins : IsChain (· ≤ ·) (insert (⟨z, hxz⟩ : Set.Ici x) (D : Set (Set.Ici x))) :=
        hDmax.isChain.insert fun w hw hne ↦ (hS (hGS (Finset.mem_coe.mpr
          (mem_glueChainsAt_iff.mpr (.inr ⟨w.2, hw⟩)))) hz
            (fun h ↦ hne (Subtype.ext h.symm))).symm
      exact Finset.mem_coe.mp ((hDmax.2 hins (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _)
    · refine .inl ⟨hzx_le, ?_⟩
      have hins : IsChain (· ≤ ·) (insert (⟨z, hzx_le⟩ : Set.Iic x) (C : Set (Set.Iic x))) :=
        hCmax.isChain.insert fun w hw hne ↦ (hS (hGS (Finset.mem_coe.mpr
          (mem_glueChainsAt_iff.mpr (.inl ⟨w.2, hw⟩)))) hz
            (fun h ↦ hne (Subtype.ext h.symm))).symm
      exact Finset.mem_coe.mp ((hCmax.2 hins (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _)

/-- The gluing map `(C, D) ↦ glueChainsAt x C D` is injective on pairs of maximal chains in
`Set.Iic x` and `Set.Ici x`. -/
theorem glueChainsAt_injective {P : Type*} [PartialOrder P] {x : P}
    [Fintype (Set.Iic x)] [Fintype (Set.Ici x)]
    {C₁ C₂ : Finset (Set.Iic x)} {D₁ D₂ : Finset (Set.Ici x)}
    (hC₁ : C₁ ∈ maximalChains (Set.Iic x)) (hC₂ : C₂ ∈ maximalChains (Set.Iic x))
    (hD₁ : D₁ ∈ maximalChains (Set.Ici x)) (hD₂ : D₂ ∈ maximalChains (Set.Ici x))
    (h : glueChainsAt x C₁ D₁ = glueChainsAt x C₂ D₂) : C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨?_, ?_⟩ <;> ext u
  · have hu : u.1 ∈ glueChainsAt x C₁ D₁ ↔ u.1 ∈ glueChainsAt x C₂ D₂ := by rw [h]
    simp only [mem_glueChainsAt_iff] at hu
    exact ⟨fun hu1 ↦ (hu.mp (.inl ⟨u.2, hu1⟩)).elim (·.2) fun ⟨hxu, _⟩ ↦
        (Subtype.ext (le_antisymm u.2 hxu) : u = ⟨x, le_rfl⟩) ▸
          top_mem_of_mem_maximalChains_Iic hC₂,
      fun hu2 ↦ (hu.mpr (.inl ⟨u.2, hu2⟩)).elim (·.2) fun ⟨hxu, _⟩ ↦
        (Subtype.ext (le_antisymm u.2 hxu) : u = ⟨x, le_rfl⟩) ▸
          top_mem_of_mem_maximalChains_Iic hC₁⟩
  · have hu : u.1 ∈ glueChainsAt x C₁ D₁ ↔ u.1 ∈ glueChainsAt x C₂ D₂ := by rw [h]
    simp only [mem_glueChainsAt_iff] at hu
    exact ⟨fun hu1 ↦ (hu.mp (.inr ⟨u.2, hu1⟩)).elim (fun ⟨hux, _⟩ ↦
        (Subtype.ext (le_antisymm hux u.2) : u = ⟨x, le_rfl⟩) ▸
          bot_mem_of_mem_maximalChains_Ici hD₂) (·.2),
      fun hu2 ↦ (hu.mpr (.inr ⟨u.2, hu2⟩)).elim (fun ⟨hux, _⟩ ↦
        (Subtype.ext (le_antisymm hux u.2) : u = ⟨x, le_rfl⟩) ▸
          bot_mem_of_mem_maximalChains_Ici hD₁) (·.2)⟩

/-! ### Interval Restrictions and Covering-Walk Equivalence -/

private theorem mem_maximalChains_subtype_aux {P : Type*} [PartialOrder P] [Fintype P]
    {q : P → Prop} [instQ : Fintype (Subtype q)] [DecidablePred q] {C : Finset P}
    (hC : C ∈ maximalChains P)
    (hdir : ∀ {y : P}, y ∈ (C : Set P) → ¬ q y →
      (∀ v : Subtype q, v.1 ≤ y) ∨ (∀ v : Subtype q, y ≤ v.1)) :
    C.subtype q ∈ maximalChains (Subtype q) := by
  have hmax := mem_maximalChains_iff.mp hC
  refine mem_maximalChains_iff.mpr ⟨fun u hu v hv huv ↦ hmax.isChain
      (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv) (fun h ↦ huv (Subtype.ext h)),
    fun S hS hCS ↦ ?_⟩
  let T : Set P := (Subtype.val '' S) ∪ {y ∈ (C : Set P) | ¬ q y}
  have hCT : (C : Set P) ⊆ T := fun y hy ↦ by_cases
    (fun hqy : q y ↦ .inl ⟨⟨y, hqy⟩, hCS (Finset.mem_subtype.mpr hy), rfl⟩)
    (fun hnq : ¬ q y ↦ .inr ⟨hy, hnq⟩)
  have hTchain : IsChain (· ≤ ·) T := by
    rintro a (⟨u, hu, rfl⟩ | ⟨haC, hna⟩) b (⟨v, hv, rfl⟩ | ⟨hbC, hnb⟩) hab
    · exact hS hu hv (fun h ↦ hab (congrArg Subtype.val h))
    · exact (hdir hbC hnb).imp (fun h ↦ h u) (fun h ↦ h u)
    · exact (hdir haC hna).symm.imp (fun h ↦ h v) (fun h ↦ h v)
    · exact hmax.isChain haC hbC hab
  have hTeq : (C : Set P) = T := hmax.2 hTchain hCT
  ext u
  exact ⟨fun hu ↦ hCS hu, fun hu ↦ Finset.mem_subtype.mpr
    (Finset.mem_coe.mp (hTeq ▸ Set.mem_union_left _ ⟨u, hu, rfl⟩))⟩

/-- Restricting a maximal chain `C` of `P` containing `x` to `Set.Iic x` yields a maximal chain
of `Set.Iic x`. -/
theorem mem_maximalChains_Iic_of_mem {P : Type*} [PartialOrder P] [Fintype P] {x : P}
    [Fintype (Set.Iic x)] [DecidablePred (· ≤ x)] {C : Finset P}
    (hC : C ∈ maximalChains P) (hx : x ∈ C) :
    C.subtype (· ≤ x) ∈ maximalChains (Set.Iic x) := by
  have hch := (mem_maximalChains_iff.mp hC).isChain
  exact mem_maximalChains_subtype_aux (instQ := ‹_›) (q := (· ≤ x)) hC fun {y} hyC hny ↦ .inl
    fun v ↦ v.2.trans ((hch (Finset.mem_coe.mpr hx) hyC (fun h ↦ hny h.ge)).resolve_right hny)

/-- Restricting a maximal chain `C` of `P` containing `x` to `Set.Ici x` yields a maximal chain
of `Set.Ici x`. -/
theorem mem_maximalChains_Ici_of_mem {P : Type*} [PartialOrder P] [Fintype P] {x : P}
    [Fintype (Set.Ici x)] [DecidablePred (x ≤ ·)] {C : Finset P}
    (hC : C ∈ maximalChains P) (hx : x ∈ C) :
    C.subtype (x ≤ ·) ∈ maximalChains (Set.Ici x) := by
  have hch := (mem_maximalChains_iff.mp hC).isChain
  exact mem_maximalChains_subtype_aux (instQ := ‹_›) (q := (x ≤ ·)) hC fun {y} hyC hny ↦ .inr
    fun v ↦ ((hch (Finset.mem_coe.mpr hx) hyC (fun h ↦ hny h.le)).resolve_left hny).trans v.2

private lemma minimal_Iic_iff {P : Type*} [Preorder P] {x : P} {u : Set.Iic x} :
    Minimal ⊤ u ↔ Minimal ⊤ u.1 :=
  ⟨fun h ↦ ⟨trivial, fun z _ hzu ↦ h.le_of_le trivial (show (⟨z, hzu.trans u.2⟩ : Set.Iic x) ≤ u
      from hzu)⟩, fun h ↦ ⟨trivial, fun _ _ hwu ↦ h.le_of_le trivial hwu⟩⟩

private lemma maximal_Ici_iff {P : Type*} [Preorder P] {x : P} {v : Set.Ici x} :
    Maximal ⊤ v ↔ Maximal ⊤ v.1 :=
  ⟨fun h ↦ ⟨trivial, fun z _ hvz ↦ h.le_of_ge trivial (show v ≤ (⟨z, v.2.trans hvz⟩ : Set.Ici x)
      from hvz)⟩, fun h ↦ ⟨trivial, fun _ _ hvw ↦ h.le_of_ge trivial hvw⟩⟩

private lemma covBy_Iic_iff {P : Type*} [Preorder P] {x : P} {a b : Set.Iic x} :
    a ⋖ b ↔ a.1 ⋖ b.1 :=
  ⟨fun h ↦ ⟨h.lt, fun z haz hzb ↦ h.2 (show a < (⟨z, hzb.le.trans b.2⟩ : Set.Iic x) from haz)
      hzb⟩, fun h ↦ ⟨h.lt, fun _ hac hcb ↦ h.2 hac hcb⟩⟩

private lemma covBy_Ici_iff {P : Type*} [Preorder P] {x : P} {a b : Set.Ici x} :
    a ⋖ b ↔ a.1 ⋖ b.1 :=
  ⟨fun h ↦ ⟨h.lt, fun z haz hzb ↦ h.2 haz (show (⟨z, a.2.trans haz.le⟩ : Set.Ici x) < b
      from hzb)⟩, fun h ↦ ⟨h.lt, fun _ hac hcb ↦ h.2 hac hcb⟩⟩

private lemma mem_vertices_le_of_coveringWalk {P : Type*} [Preorder P] :
    ∀ {u v : P} (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) {z : P},
      z ∈ p.vertices → u ≤ z ∧ z ≤ v
  | _, _, .nil _, _, hz => by
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz; exact ⟨le_rfl, le_rfl⟩
  | u, _, .cons (t := w) q e, z, hz => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    have hq : w ∈ q.vertices := @Quiver.Path.end_mem_vertices P ⟨(coveringDigraph P).AdjHom⟩ u w q
    rcases hz with hz | rfl
    · exact ⟨(mem_vertices_le_of_coveringWalk q hz).1,
        (mem_vertices_le_of_coveringWalk q hz).2.trans e.down.le⟩
    · exact ⟨(mem_vertices_le_of_coveringWalk q hq).1.trans e.down.le, le_rfl⟩

private lemma walk_vertices_len {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) : p.vertices.length = p.length + 1 :=
  @Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ u v p

private def walkListSeq {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) : Fin (p.length + 1) → P :=
  fun i ↦ p.vertices[i.1]'(by rw [walk_vertices_len]; exact i.2)

private lemma walkListSeq_covBy {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) (i : Fin p.length) :
    walkListSeq p i.castSucc ⋖ walkListSeq p i.succ :=
  List.isChain_iff_getElem.mp ((coveringDigraph P).isChain_vertices p) i.1
    (by rw [walk_vertices_len]; omega)

private lemma walkListSeq_zero {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) : walkListSeq p 0 = u := by
  have hne : p.vertices ≠ [] := List.ne_nil_of_length_pos (by rw [walk_vertices_len]; omega)
  have hhead := @Quiver.Path.vertices_head? P ⟨(coveringDigraph P).AdjHom⟩ u v p
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hhead; exact hhead

private lemma walkListSeq_last {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) :
    walkListSeq p (Fin.last p.length) = v := by
  have hlen := walk_vertices_len p
  have hne : p.vertices ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast := p.vertices_getLast?
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne] at hlast
  dsimp only [walkListSeq, Fin.last]
  simp_rw [show p.vertices.length - 1 = p.length by omega] at hlast; exact hlast

private lemma range_walkListSeq {P : Type*} [Preorder P] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) :
    Set.range (walkListSeq p) = {z : P | z ∈ p.vertices} := by
  have hlen := walk_vertices_len p
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem, walkListSeq]
  exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i.1, by omega, rfl⟩,
    by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩⟩

private lemma coveringWalk_vertices_eq_of_set_eq {P : Type*} [PartialOrder P] {u₁ v₁ u₂ v₂ : P}
    {p₁ : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u₁ v₁}
    {p₂ : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u₂ v₂}
    (h : {z : P | z ∈ p₁.vertices} = {z : P | z ∈ p₂.vertices}) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ p₁.vertices = p₂.vertices := by
  classical
  have hrange : Set.range (walkListSeq p₁) = Set.range (walkListSeq p₂) := by
    rw [range_walkListSeq, range_walkListSeq, h]
  let e₁ := OrderEmbedding.ofStrictMono (walkListSeq p₁)
    (strictMono_of_covBy_seq (walkListSeq_covBy p₁))
  let e₂ := OrderEmbedding.ofStrictMono (walkListSeq p₂)
    (strictMono_of_covBy_seq (walkListSeq_covBy p₂))
  have hcard_eq : p₁.length + 1 = p₂.length + 1 := by
    have himg : Finset.univ.image e₁ = Finset.univ.image e₂ :=
      Finset.coe_injective (by simpa [e₁, e₂] using hrange)
    simpa [Finset.card_image_of_injective _ e₁.injective,
      Finset.card_image_of_injective _ e₂.injective] using congrArg Finset.card himg
  have hlen_eq : p₁.length = p₂.length := Nat.succ.inj hcard_eq
  let castIso : Fin (p₁.length + 1) ≃o Fin (p₂.length + 1) :=
    ⟨⟨Fin.cast hcard_eq, Fin.cast hcard_eq.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have he₁₂ : e₁ = castIso.toOrderEmbedding.trans e₂ := by
    refine OrderEmbedding.range_eq_iff.mp ?_
    have hcoe : ((castIso.toOrderEmbedding.trans e₂ : Fin (p₁.length + 1) ↪o P) : _ → _) =
        e₂ ∘ castIso := rfl
    have hcr : Set.range castIso = Set.univ := castIso.toEquiv.range_eq_univ
    rw [hcoe, Set.range_comp, hcr, Set.image_univ]; simpa [e₁, e₂] using hrange
  have hu : u₁ = u₂ := by
    simpa [e₁, e₂, castIso, walkListSeq_zero] using DFunLike.congr_fun he₁₂ 0
  have hv : v₁ = v₂ := by
    have hcast : castIso (Fin.last p₁.length) = Fin.last p₂.length :=
      Fin.ext (by simp [castIso, Fin.last, hlen_eq])
    simpa [e₁, e₂, hcast, walkListSeq_last] using DFunLike.congr_fun he₁₂ (Fin.last p₁.length)
  have hvl₁ := walk_vertices_len p₁; have hvl₂ := walk_vertices_len p₂
  refine ⟨hu, hv, List.ext_getElem (by omega) fun i _ _ ↦ DFunLike.congr_fun he₁₂ ⟨i, by omega⟩⟩

private noncomputable def covSeqToCoveringWalkEndpoint {P : Type*} [Preorder P] {n : ℕ}
    (b : Fin (n + 1) → P) (hb : ∀ i : Fin n, b i.castSucc ⋖ b i.succ)
    {s t : P} (hs : b 0 = s) (ht : b (Fin.last n) = t) :
    {p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom s t // p.vertices = List.ofFn b} := by
  subst hs; subst ht
  let l : List P := List.ofFn b
  have hl_len : l.length = n + 1 := List.length_ofFn
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hch : l.IsChain (coveringDigraph P).Adj := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [l, List.getElem_ofFn, coveringDigraph_adj]; exact hb ⟨i, by omega⟩
  have hhead : l.head? = some (b 0) := by
    rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem]; simp [l]
  have hlast : l.getLast? = some (b (Fin.last n)) := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne]
    simp only [l, hl_len, List.getElem_ofFn]; exact congrArg b (Fin.ext (by simp [Fin.last]))
  exact ⟨((coveringDigraph P).arrowWalkEquiv _ _).symm ⟨l, hch, hhead, hlast⟩,
    (coveringDigraph P).vertices_arrowWalkEquiv_symm_apply ⟨l, hch, hhead, hlast⟩⟩

private lemma subtype_vertices_eq_of_finset_eq {P : Type*} {q : P → Prop} [DecidablePred q]
    [DecidableEq P] {l₁ l₂ : List P} (hl₁ : ∀ z ∈ l₁, q z) (hl₂ : ∀ z ∈ l₂, q z)
    (heq : l₁.toFinset.subtype q = l₂.toFinset.subtype q) :
    {z : P | z ∈ l₁} = {z : P | z ∈ l₂} := by
  ext z
  exact ⟨fun hz ↦ List.mem_toFinset.mp (Finset.mem_subtype.mp (heq ▸
      Finset.mem_subtype.mpr (List.mem_toFinset.mpr hz) : (⟨z, hl₁ z hz⟩ : Subtype q) ∈ _)),
    fun hz ↦ List.mem_toFinset.mp (Finset.mem_subtype.mp (heq.symm ▸
      Finset.mem_subtype.mpr (List.mem_toFinset.mpr hz) : (⟨z, hl₂ z hz⟩ : Subtype q) ∈ _))⟩

private lemma range_walk_subtype_eq {P : Type*} [Preorder P] [DecidableEq P]
    {q : P → Prop} [DecidablePred q] {u v : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom u v) (hq : ∀ i, q (walkListSeq p i)) :
    Set.range (fun i : Fin (p.length + 1) ↦ (⟨walkListSeq p i, hq i⟩ : Subtype q)) =
      (p.vertices.toFinset.subtype q : Set (Subtype q)) := by
  ext z
  exact ⟨by rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_subtype.mpr
      (List.mem_toFinset.mpr ((range_walkListSeq p).subset ⟨i, rfl⟩))),
    fun hz ↦ ((range_walkListSeq p).symm.subset (List.mem_toFinset.mp
      (Finset.mem_subtype.mp (Finset.mem_coe.mp hz)))).imp fun _ hi ↦ Subtype.ext hi⟩

private lemma mem_subtype_walk_iff_mem_range {P : Type*} [DecidableEq P] {q : P → Prop}
    [DecidablePred q] {n : ℕ} {a : Fin (n + 1) → Subtype q} {C : Finset (Subtype q)}
    (hr : Set.range a = (C : Set (Subtype q))) {l : List P}
    (hl : l = List.ofFn fun i ↦ (a i).1) : l.toFinset.subtype q = C := by
  ext z
  rw [Finset.mem_subtype, List.mem_toFinset, hl, List.mem_ofFn, ← Finset.mem_coe, ← hr,
    Set.mem_range]
  exact ⟨by rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩, by rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩

/-- Canonical bijection between maximal chains of the lower interval `Set.Iic x` and directed
walks in `coveringDigraph P` from minimal elements of `P` to `x`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalChainsIicEquivCoveringWalk {P : Type*} [PartialOrder P] [Fintype P]
    (x : P) [Fintype (Set.Iic x)] :
    maximalChains (Set.Iic x) ≃
      Σ u : minimalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom u.1 x := by
  classical
  let f : (Σ u : minimalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom u.1 x) →
      maximalChains (Set.Iic x) := fun ⟨u, p⟩ ↦
    let C : Finset (Set.Iic x) := p.vertices.toFinset.subtype (· ∈ Set.Iic x)
    have hCne : C.Nonempty := ⟨⟨x, le_rfl⟩, Finset.mem_subtype.mpr (List.mem_toFinset.mpr
      (@Quiver.Path.end_mem_vertices P ⟨(coveringDigraph P).AdjHom⟩ u.1 x p))⟩
    have hCmem : C ∈ maximalChains (Set.Iic x) := by
      let hq := fun i ↦
        (mem_vertices_le_of_coveringWalk p ((range_walkListSeq p).subset ⟨i, rfl⟩)).2
      let a : Fin (p.length + 1) → Set.Iic x := fun i ↦ ⟨walkListSeq p i, hq i⟩
      refine (mem_maximalChains_iff_exists_covBy_seq hCne).mpr ⟨p.length, a,
        range_walk_subtype_eq p hq, fun i ↦ covBy_Iic_iff.mpr (walkListSeq_covBy p i),
        ?_, ⟨trivial, fun w _ _ ↦
          (Subtype.ext (walkListSeq_last p) : a (Fin.last p.length) = ⟨x, le_rfl⟩) ▸ w.2⟩⟩
      rw [minimal_Iic_iff]; simpa [a, walkListSeq_zero] using mem_minimalElements_iff.mp u.2
    ⟨C, hCmem⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨⟨u₁v, _⟩, p₁⟩ ⟨⟨u₂v, _⟩, p₂⟩ hpq
    obtain ⟨hu, -, hpv⟩ := coveringWalk_vertices_eq_of_set_eq (subtype_vertices_eq_of_finset_eq
      (fun _ h ↦ (mem_vertices_le_of_coveringWalk p₁ h).2)
      (fun _ h ↦ (mem_vertices_le_of_coveringWalk p₂ h).2) (congrArg Subtype.val hpq))
    obtain rfl : u₁v = u₂v := hu
    exact congrArg (Sigma.mk _) (TauCeti.ArrowWalk.vertices_injective hpv)
  · rintro ⟨C, hCmem⟩
    have hCne : C.Nonempty := ⟨⟨x, le_rfl⟩, top_mem_of_mem_maximalChains_Iic hCmem⟩
    obtain ⟨n, a, hrange, ha, hmin, hmax⟩ :=
      (mem_maximalChains_iff_exists_covBy_seq hCne).mp hCmem
    have hlast : (a (Fin.last n)).1 = x := le_antisymm (a (Fin.last n)).2
      (hmax.le_of_ge trivial (show a (Fin.last n) ≤ ⟨x, le_rfl⟩ from (a (Fin.last n)).2))
    let w := covSeqToCoveringWalkEndpoint (fun i ↦ (a i).1)
      (fun i ↦ covBy_Iic_iff.mp (ha i)) rfl hlast
    exact ⟨⟨⟨(a 0).1, mem_minimalElements_iff.mpr (minimal_Iic_iff.mp hmin)⟩, w.1⟩,
      Subtype.ext (mem_subtype_walk_iff_mem_range hrange w.2)⟩

/-- Canonical bijection between maximal chains of the upper interval `Set.Ici x` and directed
walks in `coveringDigraph P` from `x` to maximal elements of `P`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalChainsIciEquivCoveringWalk {P : Type*} [PartialOrder P] [Fintype P]
    (x : P) [Fintype (Set.Ici x)] :
    maximalChains (Set.Ici x) ≃
      Σ v : maximalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom x v.1 := by
  classical
  let f : (Σ v : maximalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom x v.1) →
      maximalChains (Set.Ici x) := fun ⟨v, p⟩ ↦
    let D : Finset (Set.Ici x) := p.vertices.toFinset.subtype (· ∈ Set.Ici x)
    have hDne : D.Nonempty := ⟨⟨x, le_rfl⟩, Finset.mem_subtype.mpr (List.mem_toFinset.mpr
      (@Quiver.Path.start_mem_vertices P ⟨(coveringDigraph P).AdjHom⟩ x v.1 p))⟩
    have hDmem : D ∈ maximalChains (Set.Ici x) := by
      let hq := fun i ↦
        (mem_vertices_le_of_coveringWalk p ((range_walkListSeq p).subset ⟨i, rfl⟩)).1
      let a : Fin (p.length + 1) → Set.Ici x := fun i ↦ ⟨walkListSeq p i, hq i⟩
      refine (mem_maximalChains_iff_exists_covBy_seq hDne).mpr ⟨p.length, a,
        range_walk_subtype_eq p hq, fun i ↦ covBy_Ici_iff.mpr (walkListSeq_covBy p i),
        ⟨trivial, fun w _ _ ↦ (Subtype.ext (walkListSeq_zero p) : a 0 = ⟨x, le_rfl⟩) ▸ w.2⟩,
        ?_⟩
      rw [maximal_Ici_iff]; simpa [a, walkListSeq_last] using mem_maximalElements_iff.mp v.2
    ⟨D, hDmem⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨⟨v₁v, _⟩, p₁⟩ ⟨⟨v₂v, _⟩, p₂⟩ hpq
    obtain ⟨-, hv, hpv⟩ := coveringWalk_vertices_eq_of_set_eq (subtype_vertices_eq_of_finset_eq
      (fun _ h ↦ (mem_vertices_le_of_coveringWalk p₁ h).1)
      (fun _ h ↦ (mem_vertices_le_of_coveringWalk p₂ h).1) (congrArg Subtype.val hpq))
    obtain rfl : v₁v = v₂v := hv
    exact congrArg (Sigma.mk _) (TauCeti.ArrowWalk.vertices_injective hpv)
  · rintro ⟨D, hDmem⟩
    have hDne : D.Nonempty := ⟨⟨x, le_rfl⟩, bot_mem_of_mem_maximalChains_Ici hDmem⟩
    obtain ⟨n, a, hrange, ha, hmin, hmax⟩ :=
      (mem_maximalChains_iff_exists_covBy_seq hDne).mp hDmem
    have hfirst : (a 0).1 = x :=
      le_antisymm (hmin.le_of_le trivial (show ⟨x, le_rfl⟩ ≤ a 0 from (a 0).2)) (a 0).2
    let w := covSeqToCoveringWalkEndpoint (fun i ↦ (a i).1)
      (fun i ↦ covBy_Ici_iff.mp (ha i)) hfirst rfl
    exact ⟨⟨⟨(a (Fin.last n)).1, mem_maximalElements_iff.mpr (maximal_Ici_iff.mp hmax)⟩, w.1⟩,
      Subtype.ext (mem_subtype_walk_iff_mem_range hrange w.2)⟩

private lemma one_lt_card_iff_coe_nontrivial {α : Type*} (S : Finset α) :
    1 < S.card ↔ Nontrivial S := by
  rw [Finset.one_lt_card, nontrivial_iff]
  exact ⟨by rintro ⟨a, ha, b, hb, hab⟩
            exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩,
    by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩; exact ⟨a, ha, b, hb, fun h ↦ hab (Subtype.ext h)⟩⟩

/-- **Covering-walk characterization of splitting elements**: `x` is a splitting element of a
finite partial order `P` if and only if `coveringDigraph P` has more than one directed walk from
minimal elements of `P` to `x` and more than one directed walk from `x` to maximal elements of
`P`. -/
theorem isSplittingElement_iff_nontrivial_coveringWalks
    {P : Type*} [PartialOrder P] [Fintype P] (x : P) :
    IsSplittingElement P x ↔
      Nontrivial
        (Σ u : minimalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom u.1 x) ∧
      Nontrivial
        (Σ v : maximalElements P, TauCeti.ArrowWalk (coveringDigraph P).AdjHom x v.1) := by
  classical
  rw [isSplittingElement_iff, one_lt_card_iff_coe_nontrivial, one_lt_card_iff_coe_nontrivial]
  exact and_congr (maximalChainsIicEquivCoveringWalk x).nontrivial_congr
    (maximalChainsIciEquivCoveringWalk x).nontrivial_congr

/-! ### No-Splitting Theorem under Sparsity -/

private theorem card_ne_of_nodup_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    (hNodup : (maxChainCardMultiset P).Nodup) {G₁ G₂ : Finset P}
    (hG₁ : G₁ ∈ maximalChains P) (hG₂ : G₂ ∈ maximalChains P) (hne : G₁ ≠ G₂) :
    G₁.card ≠ G₂.card := by
  classical
  intro hcard
  have hle1 : Multiset.count G₁.card (maxChainCardMultiset P) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hNodup G₁.card
  rw [count_maxChainCardMultiset] at hle1
  have hsub : ({G₁, G₂} : Finset (Finset P)) ⊆ {C ∈ maximalChains P | C.card = G₁.card} := by
    intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hC ⊢
    rcases hC with rfl | rfl <;> [exact ⟨hG₁, rfl⟩; exact ⟨hG₂, hcard.symm⟩]
  have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at h2; omega

private theorem exists_four_sum_quadruple {s₁₁ s₁₂ s₂₁ s₂₂ : ℕ}
    (h12 : s₁₁ ≠ s₁₂) (h13 : s₁₁ ≠ s₂₁) (h14 : s₁₁ ≠ s₂₂)
    (h23 : s₁₂ ≠ s₂₁) (hsum : s₁₁ + s₂₂ = s₁₂ + s₂₁) :
    ∃ a b c d : ℕ,
      a ∈ ({s₁₁, s₁₂, s₂₁, s₂₂} : Finset ℕ) ∧ b ∈ ({s₁₁, s₁₂, s₂₁, s₂₂} : Finset ℕ) ∧
      c ∈ ({s₁₁, s₁₂, s₂₁, s₂₂} : Finset ℕ) ∧ d ∈ ({s₁₁, s₁₂, s₂₁, s₂₂} : Finset ℕ) ∧
      a < b ∧ b < c ∧ a < d ∧ a + d = b + c := by
  rcases le_total s₁₁ s₂₂ with h14' | h41' <;> rcases le_total s₁₂ s₂₁ with h23' | h32'
  · rcases le_total s₁₁ s₁₂ with h12' | h21'
    · exact ⟨s₁₁, s₁₂, s₂₁, s₂₂, by simp, by simp, by simp, by simp, by omega⟩
    · exact ⟨s₁₂, s₁₁, s₂₂, s₂₁, by simp, by simp, by simp, by simp, by omega⟩
  · rcases le_total s₁₁ s₂₁ with h13' | h31'
    · exact ⟨s₁₁, s₂₁, s₁₂, s₂₂, by simp, by simp, by simp, by simp, by omega⟩
    · exact ⟨s₂₁, s₁₁, s₂₂, s₁₂, by simp, by simp, by simp, by simp, by omega⟩
  · rcases le_total s₂₂ s₁₂ with h42' | h24'
    · exact ⟨s₂₂, s₁₂, s₂₁, s₁₁, by simp, by simp, by simp, by simp, by omega⟩
    · exact ⟨s₁₂, s₂₂, s₁₁, s₂₁, by simp, by simp, by simp, by simp, by omega⟩
  · rcases le_total s₂₂ s₂₁ with h43' | h34'
    · exact ⟨s₂₂, s₂₁, s₁₂, s₁₁, by simp, by simp, by simp, by simp, by omega⟩
    · exact ⟨s₂₁, s₂₂, s₁₁, s₁₂, by simp, by simp, by simp, by simp, by omega⟩

/-- **No-splitting theorem under sparsity**: if `S := maxChainCardMultiset P` has no duplicates,
has cardinality at least `4`, and satisfies the sparsity inequality
`S.sup - a ≥ (S.sup - b) + (S.sup - c) + S.card - 3` for all `a < b < c` in `S`, then `P` has no
splitting elements. -/
theorem not_isSplittingElement_of_sparse {P : Type*} [PartialOrder P] [Fintype P]
    (hNodup : (maxChainCardMultiset P).Nodup)
    (hCard : 4 ≤ (maxChainCardMultiset P).card)
    (hSparse : ∀ a ∈ maxChainCardMultiset P, ∀ b ∈ maxChainCardMultiset P,
      ∀ c ∈ maxChainCardMultiset P, a < b → b < c →
        (maxChainCardMultiset P).sup - a ≥
          ((maxChainCardMultiset P).sup - b) + ((maxChainCardMultiset P).sup - c) +
            (maxChainCardMultiset P).card - 3) :
    ∀ x : P, ¬ IsSplittingElement P x := by
  classical
  intro x hx
  rw [isSplittingElement_iff] at hx
  obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := Finset.one_lt_card.mp hx.1
  obtain ⟨D₁, hD₁, D₂, hD₂, hDne⟩ := Finset.one_lt_card.mp hx.2
  let G₁₁ := glueChainsAt x C₁ D₁; let G₁₂ := glueChainsAt x C₁ D₂
  let G₂₁ := glueChainsAt x C₂ D₁; let G₂₂ := glueChainsAt x C₂ D₂
  have hG₁₁ := glueChainsAt_mem_maximalChains hC₁ hD₁
  have hG₁₂ := glueChainsAt_mem_maximalChains hC₁ hD₂
  have hG₂₁ := glueChainsAt_mem_maximalChains hC₂ hD₁
  have hG₂₂ := glueChainsAt_mem_maximalChains hC₂ hD₂
  have h12 : G₁₁ ≠ G₁₂ := fun h ↦ hDne (glueChainsAt_injective hC₁ hC₁ hD₁ hD₂ h).2
  have h13 : G₁₁ ≠ G₂₁ := fun h ↦ hCne (glueChainsAt_injective hC₁ hC₂ hD₁ hD₁ h).1
  have h14 : G₁₁ ≠ G₂₂ := fun h ↦ hCne (glueChainsAt_injective hC₁ hC₂ hD₁ hD₂ h).1
  have h23 : G₁₂ ≠ G₂₁ := fun h ↦ hCne (glueChainsAt_injective hC₁ hC₂ hD₂ hD₁ h).1
  have he : 1 ≤ C₁.card := Finset.card_pos.mpr ⟨_, top_mem_of_mem_maximalChains_Iic hC₁⟩
  have hf : 1 ≤ C₂.card := Finset.card_pos.mpr ⟨_, top_mem_of_mem_maximalChains_Iic hC₂⟩
  have hg : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨_, bot_mem_of_mem_maximalChains_Ici hD₁⟩
  have hh : 1 ≤ D₂.card := Finset.card_pos.mpr ⟨_, bot_mem_of_mem_maximalChains_Ici hD₂⟩
  have hc₁₁ : G₁₁.card = C₁.card + D₁.card - 1 := card_glueChainsAt hC₁ hD₁
  have hc₁₂ : G₁₂.card = C₁.card + D₂.card - 1 := card_glueChainsAt hC₁ hD₂
  have hc₂₁ : G₂₁.card = C₂.card + D₁.card - 1 := card_glueChainsAt hC₂ hD₁
  have hc₂₂ : G₂₂.card = C₂.card + D₂.card - 1 := card_glueChainsAt hC₂ hD₂
  obtain ⟨a, b, c, d, haT, hbT, hcT, hdT, hab, hbc, had, hsum⟩ :=
    exists_four_sum_quadruple (s₁₁ := G₁₁.card) (s₁₂ := G₁₂.card)
      (s₂₁ := G₂₁.card) (s₂₂ := G₂₂.card)
      (card_ne_of_nodup_maximalChains hNodup hG₁₁ hG₁₂ h12)
      (card_ne_of_nodup_maximalChains hNodup hG₁₁ hG₂₁ h13)
      (card_ne_of_nodup_maximalChains hNodup hG₁₁ hG₂₂ h14)
      (card_ne_of_nodup_maximalChains hNodup hG₁₂ hG₂₁ h23) (by omega)
  have hTsub : ∀ k ∈ ({G₁₁.card, G₁₂.card, G₂₁.card, G₂₂.card} : Finset ℕ),
      k ∈ maxChainCardMultiset P := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [mem_maxChainCardMultiset_iff]
    rcases hk with rfl | rfl | rfl | rfl <;>
      [exact ⟨G₁₁, hG₁₁, rfl⟩; exact ⟨G₁₂, hG₁₂, rfl⟩;
       exact ⟨G₂₁, hG₂₁, rfl⟩; exact ⟨G₂₂, hG₂₂, rfl⟩]
  have haS := hTsub a haT; have hbS := hTsub b hbT
  have hcS := hTsub c hcT; have hdS := hTsub d hdT
  have ham := Multiset.le_sup haS; have hbm := Multiset.le_sup hbS
  have hcm := Multiset.le_sup hcS; have hdm := Multiset.le_sup hdS
  have hsp := hSparse a haS b hbS c hcS hab hbc; omega

/-! ### Concrete 13-Element Poset Without Splitting Elements -/

/-- Carrier for the 13-element finite poset with no splitting elements: nine spine elements
`FigSplPoset.inl i` (`i : Fin 9`) and four off-spine elements `FigSplPoset.inr j`
(`j : Fin 4`). -/
inductive FigSplPoset : Type
  | mk (toSum : Fin 9 ⊕ Fin 4) : FigSplPoset

/-- Underlying disjoint union of spine indices `Fin 9` and off-spine indices `Fin 4`. -/
@[nolint defsWithUnderscore, expose]
def FigSplPoset.toSum : FigSplPoset → Fin 9 ⊕ Fin 4
  | ⟨x⟩ => x

@[nolint defsWithUnderscore]
instance instDecidableEqFigSplPoset : DecidableEq FigSplPoset :=
  fun ⟨a⟩ ⟨b⟩ ↦
    if h : a = b then isTrue (congrArg FigSplPoset.mk h)
    else isFalse fun h' ↦ h (FigSplPoset.mk.inj h')

/-- Spine element `t_i` (`i : Fin 9`) of `FigSplPoset`. -/
@[nolint defsWithUnderscore, expose]
def FigSplPoset.inl (i : Fin 9) : FigSplPoset := ⟨Sum.inl i⟩

/-- Off-spine element `x_j` (`j : Fin 4`) of `FigSplPoset`. -/
@[nolint defsWithUnderscore, expose]
def FigSplPoset.inr (j : Fin 4) : FigSplPoset := ⟨Sum.inr j⟩

/-- Definitional equivalence between `FigSplPoset` and `Fin 9 ⊕ Fin 4`. -/
@[nolint defsWithUnderscore]
def FigSplPoset.equiv : FigSplPoset ≃ Fin 9 ⊕ Fin 4 where
  toFun := FigSplPoset.toSum
  invFun := FigSplPoset.mk
  left_inv | ⟨_⟩ => rfl
  right_inv _ := rfl

@[nolint defsWithUnderscore]
instance : Fintype FigSplPoset := Fintype.ofEquiv _ FigSplPoset.equiv.symm

/-- Partial order relation on `FigSplPoset` generated by the spine `t_0 < ⋯ < t_8` together with
covering attachments `x_0 ⋖ t_3`, `t_1 ⋖ x_1`, `x_1 ⋖ t_4`, `x_1 ⋖ x_2`, `x_2 ⋖ t_7`, and
`x_2 ⋖ x_3`. -/
@[nolint defsWithUnderscore, expose]
def FigSplPoset.le (u v : FigSplPoset) : Prop :=
  match u.toSum, v.toSum with
  | .inl i₁, .inl i₂ => i₁ ≤ i₂
  | .inl i, .inr j => i ≤ 1 ∧ 1 ≤ j
  | .inr j, .inl i => (j = 0 ∧ 3 ≤ i) ∨ (j = 1 ∧ 4 ≤ i) ∨ (j = 2 ∧ 7 ≤ i)
  | .inr j₁, .inr j₂ => (j₁ = 0 ∧ j₂ = 0) ∨ (1 ≤ j₁ ∧ j₁ ≤ j₂)

@[nolint defsWithUnderscore]
instance : DecidableRel FigSplPoset.le := fun u v ↦ by
  dsimp only [FigSplPoset.le, FigSplPoset.toSum]
  rcases u with ⟨i₁ | j₁⟩ <;> rcases v with ⟨i₂ | j₂⟩ <;> exact inferInstance

@[nolint defsWithUnderscore]
instance : PartialOrder FigSplPoset where
  le := FigSplPoset.le
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm u v h₁ h₂ := by
    have : FigSplPoset.le u v → FigSplPoset.le v u → u = v := by revert u v; decide +kernel
    exact this h₁ h₂

@[nolint defsWithUnderscore]
instance : DecidableRel ((· ≤ ·) : FigSplPoset → FigSplPoset → Prop) :=
  inferInstanceAs (DecidableRel FigSplPoset.le)

@[nolint defsWithUnderscore]
instance : DecidableRel ((· < ·) : FigSplPoset → FigSplPoset → Prop) := fun u v ↦
  decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

@[simp] theorem FigSplPoset.inl_le_inl_iff {i₁ i₂ : Fin 9} :
    FigSplPoset.inl i₁ ≤ FigSplPoset.inl i₂ ↔ i₁ ≤ i₂ := .rfl

@[simp] theorem FigSplPoset.inl_le_inr_iff {i : Fin 9} {j : Fin 4} :
    FigSplPoset.inl i ≤ FigSplPoset.inr j ↔ i ≤ 1 ∧ 1 ≤ j := .rfl

@[simp] theorem FigSplPoset.inr_le_inl_iff {j : Fin 4} {i : Fin 9} :
    FigSplPoset.inr j ≤ FigSplPoset.inl i ↔
      (j = 0 ∧ 3 ≤ i) ∨ (j = 1 ∧ 4 ≤ i) ∨ (j = 2 ∧ 7 ≤ i) := .rfl

@[simp] theorem FigSplPoset.inr_le_inr_iff {j₁ j₂ : Fin 4} :
    FigSplPoset.inr j₁ ≤ FigSplPoset.inr j₂ ↔
      (j₁ = 0 ∧ j₂ = 0) ∨ (1 ≤ j₁ ∧ j₁ ≤ j₂) := .rfl

/-- `FigSplPoset` has cardinality `13`. -/
theorem card_figSplPoset : Fintype.card FigSplPoset = 13 := by
  rw [Fintype.card_congr FigSplPoset.equiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Exact characterization of all covering pairs `u ⋖ v` in `FigSplPoset`. -/
theorem figSplPoset_covBy_iff (u v : FigSplPoset) :
    u ⋖ v ↔
      (∃ i₁ i₂ : Fin 9, u = .inl i₁ ∧ v = .inl i₂ ∧ i₁.1 + 1 = i₂.1) ∨
      (u = .inl 1 ∧ v = .inr 1) ∨ (u = .inr 0 ∧ v = .inl 3) ∨
      (u = .inr 1 ∧ v = .inl 4) ∨ (u = .inr 1 ∧ v = .inr 2) ∨
      (u = .inr 2 ∧ v = .inl 7) ∨ (u = .inr 2 ∧ v = .inr 3) := by
  revert u v; decide +kernel

/-- All covering edges and extremal off-spine vertices of `FigSplPoset`. -/
theorem figSplPoset_covering_edges :
    (∀ i : Fin 8, FigSplPoset.inl i.castSucc ⋖ FigSplPoset.inl i.succ) ∧
      FigSplPoset.inr 0 ⋖ FigSplPoset.inl 3 ∧ Minimal ⊤ (FigSplPoset.inr 0) ∧
      FigSplPoset.inl 1 ⋖ FigSplPoset.inr 1 ∧ FigSplPoset.inr 1 ⋖ FigSplPoset.inl 4 ∧
      FigSplPoset.inr 1 ⋖ FigSplPoset.inr 2 ∧ FigSplPoset.inr 2 ⋖ FigSplPoset.inl 7 ∧
      FigSplPoset.inr 2 ⋖ FigSplPoset.inr 3 ∧ Maximal ⊤ (FigSplPoset.inr 3) := by
  refine ⟨fun i ↦ (figSplPoset_covBy_iff _ _).mpr (.inl ⟨i.castSucc, i.succ, rfl, rfl, rfl⟩),
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), ⟨trivial, fun u _ hu ↦ ?_⟩,
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inl ⟨rfl, rfl⟩)),
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))),
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))),
    (figSplPoset_covBy_iff _ _).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))),
    ⟨trivial, fun u _ hu ↦ ?_⟩⟩
  · have : ∀ v : FigSplPoset, v ≤ FigSplPoset.inr 0 → FigSplPoset.inr 0 ≤ v := by decide +kernel
    exact this u hu
  · have : ∀ v : FigSplPoset, FigSplPoset.inr 3 ≤ v → v ≤ FigSplPoset.inr 3 := by decide +kernel
    exact this u hu

private theorem card_maximalChains_eq_one_of_total {Q : Type*} [PartialOrder Q] [Fintype Q]
    (htot : ∀ a b : Q, a ≤ b ∨ b ≤ a) : (maximalChains Q).card = 1 := by
  classical
  let instLO : LinearOrder Q :=
    { ‹PartialOrder Q› with le_total := htot, toDecidableLE := Classical.decRel _ }
  have hmc : @maximalChains Q instLO.toLE ‹Fintype Q› = {Finset.univ} :=
    @maximalChains_eq_singleton_univ Q instLO ‹Fintype Q›
  change (@maximalChains Q instLO.toLE ‹Fintype Q›).card = 1
  rw [hmc, Finset.card_singleton]

private theorem figSplPoset_Iic_or_Ici_total :
    ∀ z : FigSplPoset,
      (∀ a b : FigSplPoset, a ≤ z → b ≤ z → a ≤ b ∨ b ≤ a) ∨
        (∀ a b : FigSplPoset, z ≤ a → z ≤ b → a ≤ b ∨ b ≤ a) := by
  decide +kernel

/-- `FigSplPoset` has no splitting elements. -/
theorem not_isSplittingElement_figSplPoset :
    ∀ z : FigSplPoset, ¬ IsSplittingElement FigSplPoset z := by
  intro z hz
  rw [isSplittingElement_iff] at hz
  rcases figSplPoset_Iic_or_Ici_total z with htot | htot
  · have h1 := card_maximalChains_eq_one_of_total (Q := Set.Iic z) fun a b ↦ htot a.1 b.1 a.2 b.2
    omega
  · have h2 := card_maximalChains_eq_one_of_total (Q := Set.Ici z) fun a b ↦ htot a.1 b.1 a.2 b.2
    omega

end Papers.arxiv_2305_17541
