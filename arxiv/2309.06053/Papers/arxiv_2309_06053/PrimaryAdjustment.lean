module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.AdjustmentSet
public import Papers.arxiv_2309_06053.Preservation

/-!
# Primary Adjustment Sets, Completeness of Graph Expansion, Erratum 1, and Butterfly Bias

This module formalizes Section 5.1, `Theorem 3` (`thm:completeness`), Erratum 1 (counterexamples
to literal `(eqs:completeness-2)` and the literal second part of `Theorem 3`), the sharp
target-admissible repair `thm3_completeness_repaired`, and the Section 2 "butterfly bias" example
(`fig:butterfly`) of `arXiv:2309.06053` (*Confounder selection via iterative graph expansion* by
F. Richard Guo and Qingyuan Zhao) on `Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main results

- **Section 5.1 primary adjustment set structure**:
  `mem_strictAncestors_union_of_mem_confoundingArcs`,
  `IsPrimaryAdjustmentSet.inter_strictAncestors_sdiff`,
  `IsTargetPrimaryAdjustmentSet.inter_strictAncestors_sdiff`,
  `lemma_minimalPrimary_disjoint_and_subset_strictAncestors`,
  `lemma_minimalTargetPrimary_disjoint_and_subset_strictAncestors`, and the `Fin 3` bidirected
  collider observation on `bidirectedColliderADMG`.
- **Theorem 3 first part (`eqs:completeness`)**:
  `thm3_completeness_latentProjection` and `thm3_completeness_confArc_sdiff`.
- **Erratum 1 counterexamples**:
  `erratum1ADMG_H'` (`Fin 4`, refuting literal `(eqs:completeness-2)`), `erratum1ADMG_G`
  (`Fin 4`, refuting `(A, B)`-admissible `IsPrimaryAdjustmentSet` in `S \ S'`), and
  `erratum1DAG_GBar` (`Fin 6` pure DAG, refuting the literal second part of `Theorem 3`).
- **Sharp repair of Theorem 3**:
  `thm3_completeness_repaired` and `thm3_completeness_repaired_of_finite`.
- **Butterfly bias (`fig:butterfly`)**:
  `figButterflyDAG` (`Fin 5`), minimal sufficient adjustment set classification
  `isMinimalSufficientAdjustmentSet_figButterflyDAG_iff`, and step-by-step primary adjustment
  verifications along `{B, D}`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Section 5.1: Primary adjustment sets and ancestral localization -/

section PrimaryAdjustmentLemma
variable {V : Type*}

private lemma mem_strictAncestors_of_isReverseDirected_interior {G : DirectedMixedGraph V}
    {u v z : V} {p : G.Walk u v} (hp : p.IsReverseDirected) (hz : z ∈ p.interiorSupport) :
    z ∈ G.strictAncestors u := by
  induction p with
  | nil => simp at hz
  | @cons _ m _ s q ih =>
    obtain ⟨hs, hq⟩ := Walk.isReverseDirected_cons.mp hp
    cases q with
    | nil => simp at hz
    | cons s₂ r =>
      rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact mem_strictAncestors_iff.mpr (.single hs.adj)
      · exact mem_strictAncestors_iff.mpr ((mem_strictAncestors_iff.mp (ih hq hz')).tail hs.adj)

private lemma mem_strictAncestors_of_isDirected_interior {G : DirectedMixedGraph V}
    {u v z : V} {p : G.Walk u v} (hp : p.IsDirected) (hz : z ∈ p.interiorSupport) :
    z ∈ G.strictAncestors v :=
  mem_strictAncestors_of_isReverseDirected_interior
    (Walk.isReverseDirected_reverse_iff.mpr hp) (by simpa using hz)

/-- Every strict interior vertex `z ∈ p.interiorSupport` of a confounding arc
`p ∈ confoundingArcs G A B` is a strict ancestor of `A` or of `B` in `G`. -/
theorem mem_strictAncestors_union_of_mem_confoundingArcs {G : DirectedMixedGraph V} {A B z : V}
    {p : G.Walk A B} (hp : p ∈ confoundingArcs G A B) (hz : z ∈ p.interiorSupport) :
    z ∈ G.strictAncestors A ∪ G.strictAncestors B := by
  rcases mem_confoundingArcs_trek_decomp hp with
    ⟨u, p₁, p₂, hp₁, hp₂, hp₁_rev, hp₂_dir, rfl⟩ |
    ⟨u₁, u₂, p₁, hbi, p₂, hp₁_rev, hp₂_dir, rfl⟩
  · rw [Walk.interiorSupport_append hp₁ hp₂, List.mem_append, List.mem_cons] at hz
    rcases hz with hz₁ | rfl | hz₂
    · exact .inl (mem_strictAncestors_of_isReverseDirected_interior hp₁_rev hz₁)
    · exact .inl (mem_strictAncestors_iff.mpr
        ((Walk.isDirected_reverse_iff.mpr hp₁_rev).transGen (by simpa using hp₁)))
    · exact .inr (mem_strictAncestors_of_isDirected_interior hp₂_dir hz₂)
  · have hq_tail : ∀ {x : V}, x ∈ (Walk.cons (.bidir hbi) p₂).interiorSupport →
        x ∈ G.strictAncestors B := by
      intro x hx
      cases p₂ with
      | nil => simp at hx
      | cons s r =>
        rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx₂
        · exact mem_strictAncestors_iff.mpr (hp₂_dir.transGen (by simp))
        · exact mem_strictAncestors_of_isDirected_interior hp₂_dir hx₂
    cases p₁ with
    | nil => exact .inr (hq_tail (by simpa using hz))
    | cons s₁ r₁ =>
      rw [Walk.interiorSupport_append (by simp) (by simp), List.mem_append, List.mem_cons] at hz
      rcases hz with hz₁ | rfl | hz₂
      · exact .inl (mem_strictAncestors_of_isReverseDirected_interior hp₁_rev hz₁)
      · exact .inl (mem_strictAncestors_iff.mpr
          ((Walk.isDirected_reverse_iff.mpr hp₁_rev).transGen (by simp)))
      · exact .inr (hq_tail hz₂)

private lemma not_hasConfArcConn_inter_strictAncestors_sdiff {G : DirectedMixedGraph V}
    {A B : V} {S C' : Set V} (h : ¬ HasConfArcConn G A B (S ∪ C')) :
    ¬ HasConfArcConn G A B
      (S ∪ ((C' ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S)) := by
  rw [hasConfArcConn_iff] at h ⊢
  rintro ⟨p, hp⟩
  obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
  refine h ⟨p, mem_unblockedConfoundingArcs_iff.mpr ⟨hp_arc, ?_⟩⟩
  have hcf : p.IsColliderFree := (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
  rw [Walk.isAncestrallyUnblocked_iff] at hp_unb ⊢
  refine ⟨fun z hz hzSC' ↦ ?_, by simp [Walk.isColliderFree_iff.mp hcf]⟩
  have hz_int : z ∈ p.interiorSupport := hcf.nonColliders_eq_interiorSupport ▸ hz
  have hz_anc := mem_strictAncestors_union_of_mem_confoundingArcs hp_arc hz_int
  rcases hzSC' with hzS | hzC'
  · exact hp_unb.1 z hz (.inl hzS)
  · exact hp_unb.1 z hz (.inr ⟨⟨hzC', hz_anc⟩, fun hzS ↦ hp_unb.1 z hz (.inl hzS)⟩)

/-- Any primary adjustment set `C'` for `(A, B)` relative to `S` can be trimmed to
`(C' ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S`. -/
theorem IsPrimaryAdjustmentSet.inter_strictAncestors_sdiff {G : DirectedMixedGraph V}
    {A B : V} {S C' : Set V} (h : IsPrimaryAdjustmentSet G A B S C') :
    IsPrimaryAdjustmentSet G A B S ((C' ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S) := by
  obtain ⟨hadj, hnconf⟩ := isPrimaryAdjustmentSet_iff.mp h
  exact isPrimaryAdjustmentSet_iff.mpr
    ⟨hadj.mono (sdiff_subset.trans inter_subset_left),
      not_hasConfArcConn_inter_strictAncestors_sdiff hnconf⟩

/-- Any target-admissible primary adjustment set `C'` for `(A, B)` relative to `S` with target
`(X, Y)` can be trimmed to `(C' ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S`. -/
theorem IsTargetPrimaryAdjustmentSet.inter_strictAncestors_sdiff {G : DirectedMixedGraph V}
    {X Y A B : V} {S C' : Set V} (h : IsTargetPrimaryAdjustmentSet G X Y A B S C') :
    IsTargetPrimaryAdjustmentSet G X Y A B S
      ((C' ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S) := by
  obtain ⟨hsub, hadj, hnconf⟩ := isTargetPrimaryAdjustmentSet_iff.mp h
  exact isTargetPrimaryAdjustmentSet_iff.mpr
    ⟨(sdiff_subset.trans inter_subset_left).trans hsub,
      hadj.mono (sdiff_subset.trans inter_subset_left),
      not_hasConfArcConn_inter_strictAncestors_sdiff hnconf⟩

/-- **Section 5.1 Lemma**: any minimal primary adjustment set `C` for `(A, B)` relative to `S` is
disjoint from `S` and contained in `G.strictAncestors A ∪ G.strictAncestors B`. -/
theorem lemma_minimalPrimary_disjoint_and_subset_strictAncestors {G : DirectedMixedGraph V}
    {A B : V} {S C : Set V} (h : IsMinimalPrimaryAdjustmentSet G A B S C) :
    Disjoint C S ∧ C ⊆ G.strictAncestors A ∪ G.strictAncestors B := by
  obtain ⟨hprim, hmin⟩ := isMinimalPrimaryAdjustmentSet_iff.mp h
  let C₀ := (C ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S
  have hC₀_sub : C₀ ⊆ C := sdiff_subset.trans inter_subset_left
  have hC_sub_C₀ : C ⊆ C₀ := by
    by_contra hnot
    exact hmin C₀ ⟨hC₀_sub, hnot⟩ hprim.inter_strictAncestors_sdiff
  exact ⟨disjoint_left.mpr fun _ hx ↦ (hC_sub_C₀ hx).2, fun _ hx ↦ (hC_sub_C₀ hx).1.2⟩

/-- Reflexive-ancestor form of the Section 5.1 lemma for minimal primary adjustment sets. -/
theorem lemma_minimalPrimary_disjoint_and_subset_ancestors {G : DirectedMixedGraph V}
    {A B : V} {S C : Set V} (h : IsMinimalPrimaryAdjustmentSet G A B S C) :
    Disjoint C S ∧ C ⊆ G.ancestors A ∪ G.ancestors B := by
  obtain ⟨hd, hsub⟩ := lemma_minimalPrimary_disjoint_and_subset_strictAncestors h
  exact ⟨hd, hsub.trans (union_subset_union
    (fun _ hx ↦ mem_ancestors_iff.mpr (.inl hx))
    (fun _ hx ↦ mem_ancestors_iff.mpr (.inl hx)))⟩

/-- Target-admissible counterpart of the Section 5.1 lemma: any minimal target-admissible primary
adjustment set `C` for `(A, B)` relative to `S` with respect to target `(X, Y)` is disjoint from
`S` and contained in `G.strictAncestors A ∪ G.strictAncestors B`. -/
theorem lemma_minimalTargetPrimary_disjoint_and_subset_strictAncestors {G : DirectedMixedGraph V}
    {X Y A B : V} {S C : Set V} (h : IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C) :
    Disjoint C S ∧ C ⊆ G.strictAncestors A ∪ G.strictAncestors B := by
  obtain ⟨htp, hmin⟩ := isMinimalTargetPrimaryAdjustmentSet_iff.mp h
  let C₀ := (C ∩ (G.strictAncestors A ∪ G.strictAncestors B)) \ S
  have hC₀_sub : C₀ ⊆ C := sdiff_subset.trans inter_subset_left
  have hC_sub_C₀ : C ⊆ C₀ := by
    by_contra hnot
    exact hmin C₀ ⟨hC₀_sub, hnot⟩ htp.inter_strictAncestors_sdiff
  exact ⟨disjoint_left.mpr fun _ hx ↦ (hC_sub_C₀ hx).2, fun _ hx ↦ (hC_sub_C₀ hx).1.2⟩

/-- Reflexive-ancestor counterpart of the Section 5.1 lemma for minimal target-admissible primary
adjustment sets. -/
theorem lemma_minimalTargetPrimary_disjoint_and_subset_ancestors {G : DirectedMixedGraph V}
    {X Y A B : V} {S C : Set V} (h : IsMinimalTargetPrimaryAdjustmentSet G X Y A B S C) :
    Disjoint C S ∧ C ⊆ G.ancestors A ∪ G.ancestors B := by
  obtain ⟨hd, hsub⟩ := lemma_minimalTargetPrimary_disjoint_and_subset_strictAncestors h
  exact ⟨hd, hsub.trans (union_subset_union
    (fun _ hx ↦ mem_ancestors_iff.mpr (.inl hx))
    (fun _ hx ↦ mem_ancestors_iff.mpr (.inl hx)))⟩

/-- Section 5.1 observation on `bidirectedColliderADMG` ($0 \leftrightarrow 2 \leftrightarrow 1$):
`{2}` is a primary adjustment set for `(0, 1)` relative to `∅`. -/
theorem isPrimaryAdjustmentSet_bidirectedColliderADMG_singleton :
    IsPrimaryAdjustmentSet bidirectedColliderADMG 0 1 ∅ {2} := by
  rw [isPrimaryAdjustmentSet_iff, isAdjustmentSet_iff, hasConfArcConn_iff]
  refine ⟨⟨?_, disjoint_left.mpr fun z _ hz ↦ ?_, disjoint_left.mpr fun z _ hz ↦ ?_⟩, ?_⟩
  · intro z hz h01; rw [mem_singleton_iff] at hz; subst hz; simp at h01
  · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hz); simp at hadj
  · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hz); simp at hadj
  · rintro ⟨p, hp⟩
    have hmem := (mem_unblockedConfoundingArcs_iff.mp hp).1
    rw [confoundingArcs_bidirectedColliderADMG_eq_empty] at hmem
    exact hmem

/-- In `bidirectedColliderADMG` ($0 \leftrightarrow 2 \leftrightarrow 1$), `{2}` is not sufficient
for `(0, 1)` because conditioning on the collider `2` activates
$0 \leftrightarrow 2 \leftrightarrow 1$. -/
theorem not_isSufficientAdjustmentSet_bidirectedColliderADMG_singleton :
    ¬ IsSufficientAdjustmentSet bidirectedColliderADMG 0 1 {2} := by
  rw [isSufficientAdjustmentSet_iff, not_and, hasConfPathConn_iff]
  intro _ hn
  let p : bidirectedColliderADMG.Walk 0 1 :=
    .cons (.bidir (v := 2) (by simp)) (.single (.bidir (by simp)))
  refine hn ⟨p, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
    ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
    Walk.isAncestrallyUnblocked_iff.mpr ⟨by simp [p], fun z hz ↦ ?_⟩⟩⟩
  obtain rfl : z = 2 := by simpa [p] using hz
  exact bidirectedColliderADMG.subset_ancestorSet {2} rfl

/-- In `bidirectedColliderADMG` ($0 \leftrightarrow 2 \leftrightarrow 1$), `∅` is the minimal
primary adjustment set for `(0, 1)` relative to `∅`. -/
theorem isMinimalPrimaryAdjustmentSet_bidirectedColliderADMG_empty :
    IsMinimalPrimaryAdjustmentSet bidirectedColliderADMG 0 1 ∅ ∅ := by
  rw [isMinimalPrimaryAdjustmentSet_iff, isPrimaryAdjustmentSet_iff, hasConfArcConn_iff]
  refine ⟨⟨isAdjustmentSet_empty bidirectedColliderADMG 0 1, ?_⟩,
    fun C' hC' _ ↦ hC'.2 (empty_subset C')⟩
  rintro ⟨p, hp⟩
  have hmem := (mem_unblockedConfoundingArcs_iff.mp hp).1
  rw [confoundingArcs_bidirectedColliderADMG_eq_empty] at hmem
  exact hmem

/-- In `bidirectedColliderADMG`, `{2}` is primary (not minimal primary), since `∅ ⊂ {2}` is
already primary. -/
theorem not_isMinimalPrimaryAdjustmentSet_bidirectedColliderADMG_singleton :
    ¬ IsMinimalPrimaryAdjustmentSet bidirectedColliderADMG 0 1 ∅ {2} := by
  intro h
  have hprim := (isMinimalPrimaryAdjustmentSet_iff.mp
    isMinimalPrimaryAdjustmentSet_bidirectedColliderADMG_empty).1
  exact (isMinimalPrimaryAdjustmentSet_iff.mp h).2 ∅
    ⟨empty_subset _, fun hsub ↦ by simpa using hsub (mem_singleton 2)⟩ hprim

end PrimaryAdjustmentLemma

/-! ### Theorem 3 first part (`eqs:completeness`) -/

section CompletenessFirstPart
variable {V : Type*}

private lemma exists_bidirected_edge_diff_of_not_sameDistrict {G : DirectedMixedGraph V}
    {V₁ V₂ : Set V} (h₁₂ : V₁ ⊆ V₂) {a b : V₁} (q : (G.latentProjection V₁).Walk a b)
    (hq_bi : q.IsBidirected)
    (hn : ¬ (G.latentProjection V₂).SameDistrict ⟨a.1, h₁₂ a.2⟩ ⟨b.1, h₁₂ b.2⟩) :
    ∃ u v : V₁, (G.latentProjection V₁).bidirected.Adj u v ∧
      ¬ (G.latentProjection V₂).bidirected.Adj ⟨u.1, h₁₂ u.2⟩ ⟨v.1, h₁₂ v.2⟩ := by
  induction q with
  | nil => exact (hn (SameDistrict.refl _ _)).elim
  | @cons u m _ s r ih =>
    obtain ⟨hs, hr⟩ := Walk.isBidirected_cons.mp hq_bi
    by_cases hadj : (G.latentProjection V₂).bidirected.Adj ⟨u.1, h₁₂ u.2⟩ ⟨m.1, h₁₂ m.2⟩
    · exact ih hr fun hsd ↦ hn ((SameDistrict.of_adj hadj).trans hsd)
    · exact ⟨u, m, hs.adj, hadj⟩

/-- **Theorem 3, First Part (`eqs:completeness`)**: if `S` is a minimal sufficient adjustment set
for distinct `X ≠ Y` in an ADMG `G` and `S' ⊂ S`, then there exist distinct `Z₁, Z₂ ∈ S' ∪ {X, Y}`
connected by a bidirected edge in `G.latentProjection (S' ∪ {X, Y})` that disappears in
`G.latentProjection (S ∪ {X, Y})`. -/
theorem thm3_completeness_latentProjection {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} (hne : X ≠ Y) {S S' : Set V}
    (hS : IsMinimalSufficientAdjustmentSet G X Y S) (hS' : S' ⊂ S) :
    ∃ (Z₁ : V) (h₁ : Z₁ ∈ S' ∪ ({X, Y} : Set V))
      (Z₂ : V) (h₂ : Z₂ ∈ S' ∪ ({X, Y} : Set V)),
      Z₁ ≠ Z₂ ∧
        (G.latentProjection (S' ∪ ({X, Y} : Set V))).bidirected.Adj ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩ ∧
        ¬ (G.latentProjection (S ∪ ({X, Y} : Set V))).bidirected.Adj
          ⟨Z₁, Set.union_subset_union_left _ hS'.subset h₁⟩
          ⟨Z₂, Set.union_subset_union_left _ hS'.subset h₂⟩ := by
  obtain ⟨hS_suff, hS_min⟩ := isMinimalSufficientAdjustmentSet_iff.mp hS
  obtain ⟨hS_adj, _⟩ := isSufficientAdjustmentSet_iff.mp hS_suff
  let V₁ : Set V := S' ∪ ({X, Y} : Set V)
  let V₂ : Set V := S ∪ ({X, Y} : Set V)
  have h₁₂ : V₁ ⊆ V₂ := Set.union_subset_union_left _ hS'.subset
  have hX₁ : X ∈ V₁ := mem_union_right S' (mem_insert X {Y})
  have hY₁ : Y ∈ V₁ := mem_union_right S' (mem_insert_of_mem X rfl)
  have hX₂ : X ∈ V₂ := h₁₂ hX₁
  have hY₂ : Y ∈ V₂ := h₁₂ hY₁
  have hAdjS' : IsAdjustmentSet G X Y S' := hS_adj.mono hS'.subset
  have hConfS' : HasConfPathConn G X Y S' := by
    by_contra hn
    exact hS_min S' hS' (isSufficientAdjustmentSet_iff.mpr ⟨hAdjS', hn⟩)
  have hSD₁ : (G.latentProjection V₁).SameDistrict ⟨X, hX₁⟩ ⟨Y, hY₁⟩ :=
    (cor2_confPath_iff_sameDistrict_of_subset hG hne hX₁ hY₁
      subset_union_left fun _ hx ↦ hx.elim .inr .inl).mp hConfS'
  have hnSD₂ : ¬ (G.latentProjection V₂).SameDistrict ⟨X, hX₂⟩ ⟨Y, hY₂⟩ :=
    (district_criterion_sufficientAdjustmentSet_of_subset hG hne hS_adj hX₂ hY₂
      subset_union_left fun _ hx ↦ hx.elim .inr .inl).mp hS_suff
  obtain ⟨q, _, hq_bi⟩ := Walk.exists_isBidirected_isPath_of_sameDistrict hSD₁
  obtain ⟨u, v, huv₁, huv₂⟩ := exists_bidirected_edge_diff_of_not_sameDistrict h₁₂ q hq_bi hnSD₂
  exact ⟨u.1, u.2, v.1, v.2, fun heq ↦ huv₁.ne (Subtype.ext heq), huv₁, huv₂⟩

/-- Confounding-arc formulation of Theorem 3's first part via `cor2_confArc_sdiff_iff`. -/
theorem thm3_completeness_confArc_sdiff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} (hne : X ≠ Y) {S S' : Set V}
    (hS : IsMinimalSufficientAdjustmentSet G X Y S) (hS' : S' ⊂ S) :
    ∃ Z₁ ∈ S' ∪ ({X, Y} : Set V), ∃ Z₂ ∈ S' ∪ ({X, Y} : Set V),
      Z₁ ≠ Z₂ ∧
        HasConfArcConn G Z₁ Z₂ ((S' ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) ∧
        ¬ HasConfArcConn G Z₁ Z₂ ((S ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) := by
  obtain ⟨Z₁, h₁, Z₂, h₂, hneZ, hadj₁, hnadj₂⟩ :=
    thm3_completeness_latentProjection hG hne hS hS'
  have h₁' : Z₁ ∈ S ∪ ({X, Y} : Set V) := Set.union_subset_union_left _ hS'.subset h₁
  have h₂' : Z₂ ∈ S ∪ ({X, Y} : Set V) := Set.union_subset_union_left _ hS'.subset h₂
  refine ⟨Z₁, h₁, Z₂, h₂, hneZ, (cor2_confArc_sdiff_iff hG h₁ h₂).mpr hadj₁, ?_⟩
  exact fun hc ↦ hnadj₂ ((cor2_confArc_sdiff_iff hG h₁' h₂').mp hc)

end CompletenessFirstPart

/-! ### Erratum 1: Counterexamples to literal `(eqs:completeness-2)` and Theorem 3 part 2 -/

section Erratum1Counterexamples

private lemma isADMG_of_rank_lt {n : ℕ} {G : DirectedMixedGraph (Fin n)} (f : Fin n → ℕ)
    (hstep : ∀ u v : Fin n, G.directed.Adj u v → f u < f v) : G.IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro v hv
  have hlt : ∀ {a b : Fin n}, TransGen G.directed.Adj a b → f a < f b := fun ht ↦ by
    induction ht with
    | single hadj => exact hstep _ _ hadj
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact lt_irrefl (f v) (hlt hv)

private lemma isMinimalSufficientAdjustmentSet_pair {V : Type*} {G : DirectedMixedGraph V}
    {x y a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hx_out : ∀ w, G.directed.Adj x w → w = y) (hy_out : ∀ v, ¬ G.directed.Adj y v)
    (hcp : ∀ p ∈ confoundingPaths G x y,
      a ∈ p.nonColliders ∨ (a ∈ p.colliders ∧ b ∈ p.nonColliders))
    (hfail_a : ∀ S', S' ⊂ ({a, b} : Set V) → a ∈ S' → b ∉ S' → HasConfPathConn G x y S')
    (hfail_na : ∀ S', S' ⊂ ({a, b} : Set V) → a ∉ S' → HasConfPathConn G x y S') :
    IsMinimalSufficientAdjustmentSet G x y {a, b} := by
  rw [isMinimalSufficientAdjustmentSet_iff, isSufficientAdjustmentSet_iff, isAdjustmentSet_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, fun S' hS' hS'_suff ↦ ?_⟩
  · intro z hz hxy
    rcases hz with rfl | rfl <;> rcases hxy with h | h
    · exact hxa h.symm
    · exact hya h.symm
    · exact hxb h.symm
    · exact hyb h.symm
  · refine disjoint_left.mpr fun z hz hdesc ↦ ?_
    obtain ⟨w, hadj, hw⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    have hwy : w = y := hx_out w hadj
    subst hwy
    rcases ReflTransGen.cases_head hw with rfl | ⟨_, h', _⟩
    · rcases hz with h | h <;> [exact hya h; exact hyb h]
    · exact hy_out _ h'
  · refine disjoint_left.mpr fun z _ hdesc ↦ ?_
    obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    exact hy_out w hadj
  · rw [hasConfPathConn_iff]
    rintro ⟨p, hp⟩
    obtain ⟨hp_cp, hunb⟩ := mem_unblockedConfoundingPaths_iff.mp hp
    rcases hcp p hp_cp with ha | ⟨_, hb⟩
    · exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 a ha (by simp)
    · exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 b hb (by simp)
  · have hnc := (isSufficientAdjustmentSet_iff.mp hS'_suff).2
    classical
    by_cases ha : a ∈ S'
    · have hb : b ∉ S' := fun hb ↦ hS'.2 fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption
      exact hnc (hfail_a S' hS' ha hb)
    · exact hnc (hfail_na S' hS' ha)

/-- **Erratum 1a (`erratum1ADMG_H'`)**: 4-vertex ADMG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z₁`,
`3 = C`) with directed edges `0 → 1`, `2 → 1`, `3 → 2`, `3 → 1` and bidirected edge `0 ↔ 2`. -/
def erratum1ADMG_H' : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

lemma erratum1ADMG_H'_def :
    erratum1ADMG_H' =
      ⟨⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)⟩,
        { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
          symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
          loopless := ⟨fun _ h ↦ by
            rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }⟩ := by rfl

@[simp, grind =] theorem erratum1ADMG_H'_directed_adj (u v : Fin 4) :
    erratum1ADMG_H'.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) := by rfl

@[simp, grind =] theorem erratum1ADMG_H'_bidirected_adj (u v : Fin 4) :
    erratum1ADMG_H'.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

/-- `erratum1ADMG_H'` is an ADMG. -/
theorem isADMG_erratum1ADMG_H' : erratum1ADMG_H'.IsADMG :=
  isADMG_of_rank_lt (![1, 2, 1, 0])
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `erratum1ADMG_H'`, `HasDirectedConn erratum1ADMG_H' 0 1 ∅` holds via `0 → 1`. -/
theorem hasDirectedConn_erratum1ADMG_H' : HasDirectedConn erratum1ADMG_H' 0 1 ∅ :=
  (hasDirectedConn_empty_iff_mem_strictDescendants isADMG_erratum1ADMG_H').mpr
    (mem_strictDescendants_iff.mpr (.single (by simp)))

private lemma erratum1H'_confPath_zero_one {p : erratum1ADMG_H'.Walk 0 1}
    (hp : p ∈ confoundingPaths erratum1ADMG_H' 0 1) :
    (2 : Fin 4) ∈ p.nonColliders ∨
      ((2 : Fin 4) ∈ p.colliders ∧ (3 : Fin 4) ∈ p.nonColliders) := by
  obtain ⟨_, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bwd h₁ => simp at h₁
    | bidir h₁ =>
      have hm₁ : m₁ = 2 := by simpa using h₁
      subst hm₁
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have h0q := hp_path.1; have hq_nodup := hp_path.2
      cases q with | @cons _ m₂ _ s₂ r =>
        cases s₂ with
        | fwd h₂ => have hm₂ : m₂ = 1 := by simpa using h₂
                    subst hm₂; exact .inl (by simp)
        | bidir h₂ => have hm₂ : m₂ = 0 := by simpa using h₂
                      subst hm₂; exact (h0q (by simp)).elim
        | bwd h₂ =>
          have hm₂ : m₂ = 3 := by simpa using h₂
          subst hm₂
          rw [Walk.support_cons, List.nodup_cons] at hq_nodup
          have h2r := hq_nodup.1
          cases r with | @cons _ m₃ _ s₃ t =>
            cases s₃ with
            | bwd h₃ => simp at h₃
            | bidir h₃ => simp at h₃
            | fwd h₃ =>
              rcases (by simpa using h₃ : m₃ = 2 ∨ m₃ = 1) with rfl | rfl
              · exact (h2r (by simp)).elim
              · exact .inr ⟨by simp, by simp⟩

/-- In `erratum1ADMG_H'`, `{2, 3}` is a minimal sufficient adjustment set for `(0, 1)`. -/
theorem isMinimalSufficientAdjustmentSet_erratum1ADMG_H' :
    IsMinimalSufficientAdjustmentSet erratum1ADMG_H' 0 1 {2, 3} := by
  refine isMinimalSufficientAdjustmentSet_pair (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by simpa using hw) (fun v hv ↦ by simp at hv)
    (fun p hp ↦ erratum1H'_confPath_zero_one hp) (fun S' _ h2 h3 ↦ ?_) (fun S' _ h2 ↦ ?_)
  · let p : erratum1ADMG_H'.Walk 0 1 :=
      .cons (.bidir (v := 2) (by simp))
        (.cons (.bwd (v := 3) (by simp)) (.single (.fwd (by simp))))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩⟩
    · obtain rfl : z = 3 := by simpa [p] using hz
      exact h3
    · obtain rfl : z = 2 := by simpa [p] using hz
      exact erratum1ADMG_H'.subset_ancestorSet S' h2
  · let p : erratum1ADMG_H'.Walk 0 1 :=
      .cons (.bidir (v := 2) (by simp)) (.single (.fwd (by simp)))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 2 := by simpa [p] using hz
    exact h2

/-- `{2} ⊂ {2, 3}` on `Fin 4`. -/
theorem ssubset_erratum1ADMG_H' : ({2} : Set (Fin 4)) ⊂ {2, 3} :=
  ⟨fun _ hz ↦ by simp only [mem_singleton_iff] at hz; simp [hz],
    fun hsub ↦ by simpa using hsub (by simp : (3 : Fin 4) ∈ ({2, 3} : Set (Fin 4)))⟩

/-- **Erratum 1a refutation**: `erratum1ADMG_H'` refutes literal `(eqs:completeness-2)` for
`S = {2, 3}` and `S' = {2}`. -/
theorem refute_eqs_completeness2_erratum1ADMG_H' :
    ¬ ∃ Z₁ ∈ ({2} : Set (Fin 4)) ∪ {0, 1}, ∃ Z₂ ∈ ({2} : Set (Fin 4)) ∪ {0, 1},
      Z₁ ≠ Z₂ ∧
        HasConfArcConn erratum1ADMG_H' Z₁ Z₂ (({2} : Set (Fin 4)) \ {Z₁, Z₂}) ∧
        ¬ HasConfArcConn erratum1ADMG_H' Z₁ Z₂ (({2, 3} : Set (Fin 4)) \ {Z₁, Z₂}) := by
  rintro ⟨Z₁, hZ₁, Z₂, hZ₂, hne, hconn₁, hnconn₂⟩
  have h01 : ¬ HasConfArcConn erratum1ADMG_H' 0 1 (({2} : Set (Fin 4)) \ {0, 1}) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hcf := (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
    rcases erratum1H'_confPath_zero_one
      (confoundingArcs_subset_confoundingPaths _ 0 1 hp_arc) with h2 | ⟨h2col, _⟩
    · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 2 h2 (by simp)
    · rw [Walk.isColliderFree_iff.mp hcf] at h2col; simp at h2col
  have h02 : HasConfArcConn erratum1ADMG_H' 0 2 (({2, 3} : Set (Fin 4)) \ {0, 2}) :=
    hasConfArcConn_iff.mpr ⟨.single (.bidir (by simp)), mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr (by decide), by simp,
        by simp, Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩
  have h12 : HasConfArcConn erratum1ADMG_H' 1 2 (({2, 3} : Set (Fin 4)) \ {1, 2}) := by
    let p : erratum1ADMG_H'.Walk 1 2 :=
      .cons (.bwd (v := 0) (by simp)) (.single (.bidir (by simp)))
    refine hasConfArcConn_iff.mpr ⟨p, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p],
        by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 0 := by simpa [p] using hz
    decide
  rcases hZ₁ with rfl | rfl | rfl <;> rcases hZ₂ with rfl | rfl | rfl
  · exact hne rfl
  · exact hnconn₂ (by simpa [pair_comm] using h02.symm)
  · exact hnconn₂ (by simpa [pair_comm] using h12.symm)
  · exact hnconn₂ h02
  · exact hne rfl
  · exact h01 hconn₁
  · exact hnconn₂ h12
  · exact h01 (by simpa [pair_comm] using hconn₁.symm)
  · exact hne rfl

/-- **Erratum 1b (`erratum1ADMG_G`)**: 4-vertex ADMG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z₁`,
`3 = C`) with directed edges `0 → 1`, `2 → 1`, `2 → 3`, `3 → 1` and bidirected edges
`0 ↔ 2`, `2 ↔ 3`. -/
def erratum1ADMG_G : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩ }

lemma erratum1ADMG_G_def :
    erratum1ADMG_G =
      ⟨⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩,
        { Adj := fun u v ↦
            (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
          symm := ⟨fun _ _ h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
          loopless := ⟨fun _ h ↦ by
            rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
              exact absurd h' (by decide)⟩ }⟩ := by rfl

@[simp, grind =] theorem erratum1ADMG_G_directed_adj (u v : Fin 4) :
    erratum1ADMG_G.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl

@[simp, grind =] theorem erratum1ADMG_G_bidirected_adj (u v : Fin 4) :
    erratum1ADMG_G.bidirected.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

/-- `erratum1ADMG_G` is an ADMG. -/
theorem isADMG_erratum1ADMG_G : erratum1ADMG_G.IsADMG :=
  isADMG_of_rank_lt (![0, 2, 0, 1])
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `erratum1ADMG_G`, `HasDirectedConn erratum1ADMG_G 0 1 ∅` holds via `0 → 1`. -/
theorem hasDirectedConn_erratum1ADMG_G : HasDirectedConn erratum1ADMG_G 0 1 ∅ :=
  (hasDirectedConn_empty_iff_mem_strictDescendants isADMG_erratum1ADMG_G).mpr
    (mem_strictDescendants_iff.mpr (.single (by simp)))

private lemma erratum1G_confPath_zero_one {p : erratum1ADMG_G.Walk 0 1}
    (hp : p ∈ confoundingPaths erratum1ADMG_G 0 1) :
    (2 : Fin 4) ∈ p.nonColliders ∨
      ((2 : Fin 4) ∈ p.colliders ∧ (3 : Fin 4) ∈ p.nonColliders) := by
  obtain ⟨_, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bwd h₁ => simp at h₁
    | bidir h₁ =>
      have hm₁ : m₁ = 2 := by simpa using h₁
      subst hm₁
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have h0q := hp_path.1; have hq_nodup := hp_path.2
      cases q with | @cons _ m₂ _ s₂ r =>
        cases s₂ with
        | fwd h₂ =>
          rcases (by simpa using h₂ : m₂ = 1 ∨ m₂ = 3) with rfl | rfl <;> exact .inl (by simp)
        | bwd h₂ => simp at h₂
        | bidir h₂ =>
          rcases (by simpa using h₂ : m₂ = 0 ∨ m₂ = 3) with rfl | rfl
          · exact (h0q (by simp)).elim
          · rw [Walk.support_cons, List.nodup_cons] at hq_nodup
            have h2r := hq_nodup.1
            cases r with | @cons _ m₃ _ s₃ t =>
              cases s₃ with
              | fwd h₃ => have hm₃ : m₃ = 1 := by simpa using h₃
                          subst hm₃; exact .inr ⟨by simp, by simp⟩
              | bwd h₃ => have hm₃ : m₃ = 2 := by simpa using h₃
                          subst hm₃; exact (h2r (by simp)).elim
              | bidir h₃ => have hm₃ : m₃ = 2 := by simpa using h₃
                            subst hm₃; exact (h2r (by simp)).elim

/-- In `erratum1ADMG_G`, `{2, 3}` is a minimal sufficient adjustment set for `(0, 1)`. -/
theorem isMinimalSufficientAdjustmentSet_erratum1ADMG_G :
    IsMinimalSufficientAdjustmentSet erratum1ADMG_G 0 1 {2, 3} := by
  refine isMinimalSufficientAdjustmentSet_pair (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by simpa using hw) (fun v hv ↦ by simp at hv)
    (fun p hp ↦ erratum1G_confPath_zero_one hp) (fun S' _ h2 h3 ↦ ?_) (fun S' _ h2 ↦ ?_)
  · let p : erratum1ADMG_G.Walk 0 1 :=
      .cons (.bidir (v := 2) (by simp))
        (.cons (.bidir (v := 3) (by simp)) (.single (.fwd (by simp))))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩⟩
    · obtain rfl : z = 3 := by simpa [p] using hz
      exact h3
    · obtain rfl : z = 2 := by simpa [p] using hz
      exact erratum1ADMG_G.subset_ancestorSet S' h2
  · let p : erratum1ADMG_G.Walk 0 1 :=
      .cons (.bidir (v := 2) (by simp)) (.single (.fwd (by simp)))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 2 := by simpa [p] using hz
    exact h2

/-- `{2} ⊂ {2, 3}` on `Fin 4`. -/
theorem ssubset_erratum1ADMG_G : ({2} : Set (Fin 4)) ⊂ {2, 3} :=
  ssubset_erratum1ADMG_H'

/-- **Erratum 1b refutation**: in `erratum1ADMG_G`, for every distinct `Z₁, Z₂ ∈ {2} ∪ {0, 1}`
satisfying `(eqs:completeness)`, there is no `C ⊆ {2, 3} \ {2}` that is a primary adjustment set
for `(Z₁, Z₂)` relative to `{2} \ {Z₁, Z₂}` (nor relative to `({2} ∪ {0, 1}) \ {Z₁, Z₂}`). -/
theorem no_primaryAdjustmentSet_erratum1ADMG_G
    {Z₁ : Fin 4} (h₁ : Z₁ ∈ ({2} : Set (Fin 4)) ∪ {0, 1})
    {Z₂ : Fin 4} (h₂ : Z₂ ∈ ({2} : Set (Fin 4)) ∪ {0, 1}) (hne : Z₁ ≠ Z₂)
    (hadj₁ : (erratum1ADMG_G.latentProjection (({2} : Set (Fin 4)) ∪ {0, 1})).bidirected.Adj
      ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩)
    (hnadj₂ : ¬ (erratum1ADMG_G.latentProjection (({2, 3} : Set (Fin 4)) ∪ {0, 1})).bidirected.Adj
      ⟨Z₁, Set.union_subset_union_left _ ssubset_erratum1ADMG_G.subset h₁⟩
      ⟨Z₂, Set.union_subset_union_left _ ssubset_erratum1ADMG_G.subset h₂⟩) :
    (¬ ∃ C ⊆ ({2, 3} : Set (Fin 4)) \ {2},
        IsPrimaryAdjustmentSet erratum1ADMG_G Z₁ Z₂ (({2} : Set (Fin 4)) \ {Z₁, Z₂}) C) ∧
      (¬ ∃ C ⊆ ({2, 3} : Set (Fin 4)) \ {2},
        IsPrimaryAdjustmentSet erratum1ADMG_G Z₁ Z₂
          ((({2} : Set (Fin 4)) ∪ {0, 1}) \ {Z₁, Z₂}) C) := by
  have h01 : ¬ (erratum1ADMG_G.latentProjection (({2} : Set (Fin 4)) ∪ {0, 1})).bidirected.Adj
      ⟨0, by simp⟩ ⟨1, by simp⟩ := by
    intro h
    obtain ⟨p, hp⟩ := hasConfArcConn_iff.mp
      ((cor2_confArc_sdiff_iff isADMG_erratum1ADMG_G
        (by simp : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) ∪ {0, 1})
        (by simp : (1 : Fin 4) ∈ ({2} : Set (Fin 4)) ∪ {0, 1})).mpr h)
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hcf := (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
    rcases erratum1G_confPath_zero_one
      (confoundingArcs_subset_confoundingPaths _ 0 1 hp_arc) with h2 | ⟨h2col, _⟩
    · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 2 h2 (by simp)
    · rw [Walk.isColliderFree_iff.mp hcf] at h2col; simp at h2col
  have hZ_pair : (Z₁ = 2 ∧ Z₂ = 1) ∨ (Z₁ = 1 ∧ Z₂ = 2) := by
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact (hnadj₂ (bidirected_adj_latentProjection_of_adj (by simp))).elim
    · exact .inl ⟨rfl, rfl⟩
    · exact (hnadj₂ (bidirected_adj_latentProjection_of_adj (by simp))).elim
    · exact (hne rfl).elim
    · exact (h01 hadj₁).elim
    · exact .inr ⟨rfl, rfl⟩
    · exact (h01 hadj₁.symm).elim
    · exact (hne rfl).elim
  have h21_fail : ∀ (S₀ : Set (Fin 4)), (3 : Fin 4) ∉ S₀ →
      ¬ ∃ C ⊆ ({2, 3} : Set (Fin 4)) \ {2}, IsPrimaryAdjustmentSet erratum1ADMG_G 2 1 S₀ C := by
    intro S₀ h3S₀ ⟨C, hCsub, hC⟩
    obtain ⟨hCadj, hCblk⟩ := isPrimaryAdjustmentSet_iff.mp hC
    rw [isAdjustmentSet_iff] at hCadj; rw [hasConfArcConn_iff] at hCblk
    classical
    by_cases h3C : (3 : Fin 4) ∈ C
    · exact disjoint_left.mp hCadj.2.1 h3C (mem_strictDescendants_iff.mpr (.single (by simp)))
    · have hCempty : C = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
        rcases hCsub hx with ⟨rfl | rfl, hx2⟩ <;> [exact hx2 rfl; exact h3C hx]
      subst hCempty
      let p : erratum1ADMG_G.Walk 2 1 :=
        .cons (.bidir (v := 3) (by simp)) (.single (.fwd (by simp)))
      refine hCblk ⟨p, mem_unblockedConfoundingArcs_iff.mpr
        ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
          by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
      obtain rfl : z = 3 := by simpa [p] using hz
      simp [h3S₀]
  rcases hZ_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by decide) ⟨C, hCsub, hC⟩,
      fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by simp) ⟨C, hCsub, hC⟩⟩
  · exact ⟨fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by decide) ⟨C, hCsub, hC.symm⟩,
      fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by simp) ⟨C, hCsub, hC.symm⟩⟩

/-- In `erratum1ADMG_G`, `{3}` is a minimal target-admissible primary adjustment set for `(2, 1)`
relative to `{0}` with respect to target `(0, 1)`. -/
theorem isMinimalTargetPrimaryAdjustmentSet_erratum1ADMG_G :
    IsMinimalTargetPrimaryAdjustmentSet erratum1ADMG_G 0 1 2 1 {0} {3} := by
  rw [isMinimalTargetPrimaryAdjustmentSet_iff, isTargetPrimaryAdjustmentSet_iff,
    isAdjustmentSet_iff, hasConfArcConn_iff]
  refine ⟨⟨fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; decide, ⟨?_, ?_, ?_⟩, ?_⟩,
    fun C' hC' hC'_tp ↦ ?_⟩
  · intro z hz h01; rw [mem_singleton_iff] at hz; subst hz; simp at h01
  · refine disjoint_left.mpr fun z hz hdesc ↦ ?_
    rw [mem_singleton_iff] at hz; subst hz
    obtain ⟨w, hadj, hw3⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    have hw : w = 1 := by simpa using hadj
    subst hw
    rcases ReflTransGen.cases_head hw3 with h13 | ⟨_, h', _⟩
    · simp at h13
    · simp at h'
  · refine disjoint_left.mpr fun z hz hdesc ↦ ?_
    obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    simp at hadj
  · rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    obtain ⟨hl, _, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
    cases p with
    | @cons _ m _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      have hm : m = 0 ∨ m = 3 := by
        cases s₁ with | fwd _ => simp at hinit | bwd h => simp at h | bidir h => simpa using h
      cases q with
      | nil => rcases hm with h | h <;> simp at h
      | cons s₂ r =>
        have hm_nc : m ∈ (Walk.cons s₁ (Walk.cons s₂ r)).nonColliders := by
          rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]; simp
        rcases hm with rfl | rfl
        · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 0 hm_nc (by simp)
        · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 3 hm_nc (by simp)
  · have hC'_empty : C' = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx3 := hC'.1 hx; rw [mem_singleton_iff] at hx3; subst hx3
      exact hC'.2 fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; exact hx
    subst hC'_empty
    let p : erratum1ADMG_G.Walk 2 1 :=
      .cons (.bidir (v := 3) (by simp)) (.single (.fwd (by simp)))
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'_tp).2.2
    rw [hasConfArcConn_iff] at hfail
    refine hfail ⟨p, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
        by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 3 := by simpa [p] using hz
    decide

/-- **Erratum 1c (`erratum1DAG_GBar`)**: 6-vertex pure DAG on `Fin 6` (`0 = X`, `1 = Y`,
`2 = Z₁`, `3 = C`, `4 = U₁`, `5 = U₂`) with directed edges `0 → 1`, `4 → 0`, `4 → 2`, `5 → 2`,
`5 → 3`, `2 → 1`, `2 → 3`, `3 → 1` and `bidirected = ⊥`. -/
def erratum1DAG_GBar : DirectedMixedGraph (Fin 6) :=
  pureDirected ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 2) ∨
      (u = 5 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩

lemma erratum1DAG_GBar_def :
    erratum1DAG_GBar =
      pureDirected ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 2) ∨
          (u = 5 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩ := by rfl

@[simp, grind =] theorem erratum1DAG_GBar_directed_adj (u v : Fin 6) :
    erratum1DAG_GBar.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 2) ∨
        (u = 5 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  simp [erratum1DAG_GBar]

@[simp, grind =] theorem erratum1DAG_GBar_bidirected :
    erratum1DAG_GBar.bidirected = ⊥ := by simp [erratum1DAG_GBar]

/-- `erratum1DAG_GBar` is a pure DAG. -/
theorem isDAG_erratum1DAG_GBar : erratum1DAG_GBar.IsDAG := by
  rw [isDAG_iff]
  refine ⟨isADMG_of_rank_lt (![1, 3, 1, 2, 0, 0]) ?_, by simp⟩
  intro u v hadj
  rw [erratum1DAG_GBar_directed_adj] at hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- In `erratum1DAG_GBar`, `HasDirectedConn erratum1DAG_GBar 0 1 ∅` holds via `0 → 1`. -/
theorem hasDirectedConn_erratum1DAG_GBar : HasDirectedConn erratum1DAG_GBar 0 1 ∅ :=
  (hasDirectedConn_empty_iff_mem_strictDescendants isDAG_erratum1DAG_GBar.isADMG).mpr
    (mem_strictDescendants_iff.mpr (.single (by simp)))

private lemma erratum1GBar_confPath_zero_one {p : erratum1DAG_GBar.Walk 0 1}
    (hp : p ∈ confoundingPaths erratum1DAG_GBar 0 1) :
    (2 : Fin 6) ∈ p.nonColliders ∨
      ((2 : Fin 6) ∈ p.colliders ∧ (3 : Fin 6) ∈ p.nonColliders) := by
  obtain ⟨_, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => simp at h
    | bwd h₁ =>
      have hm₁ : m₁ = 4 := by simpa using h₁
      subst hm₁
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have h0q := hp_path.1; have hq_nodup := hp_path.2
      cases q with | @cons _ m₂ _ s₂ r =>
        rw [Walk.support_cons, List.nodup_cons] at hq_nodup
        have h4r := hq_nodup.1; have hr_nodup := hq_nodup.2
        cases s₂ with
        | bwd h₂ => simp at h₂
        | bidir h => simp at h
        | fwd h₂ =>
          rcases (by simpa using h₂ : m₂ = 0 ∨ m₂ = 2) with rfl | rfl
          · exact (h0q (by simp)).elim
          · cases r with | @cons _ m₃ _ s₃ t =>
              rw [Walk.support_cons, List.nodup_cons] at hr_nodup
              have h2t := hr_nodup.1
              cases s₃ with
              | fwd h₃ =>
                rcases (by simpa using h₃ : m₃ = 1 ∨ m₃ = 3) with rfl | rfl <;>
                  exact .inl (by simp)
              | bidir h => simp at h
              | bwd h₃ =>
                rcases (by simpa using h₃ : m₃ = 4 ∨ m₃ = 5) with rfl | rfl
                · exact (h4r (by simp)).elim
                · have ht_nodup := hr_nodup.2
                  cases t with | @cons _ m₄ _ s₄ u =>
                    rw [Walk.support_cons, List.nodup_cons] at ht_nodup
                    have h5u := ht_nodup.1
                    cases s₄ with
                    | bwd h₄ => simp at h₄
                    | bidir h => simp at h
                    | fwd h₄ =>
                      rcases (by simpa using h₄ : m₄ = 2 ∨ m₄ = 3) with rfl | rfl
                      · exact (h2t (by simp)).elim
                      · cases u with | @cons _ m₅ _ s₅ v =>
                          cases s₅ with
                          | fwd h₅ => have hm₅ : m₅ = 1 := by simpa using h₅
                                      subst hm₅; exact .inr ⟨by simp, by simp⟩
                          | bidir h => simp at h
                          | bwd h₅ =>
                            rcases (by simpa using h₅ : m₅ = 5 ∨ m₅ = 2) with rfl | rfl
                            · exact (h5u (by simp)).elim
                            · exact (h2t (by simp)).elim

/-- In `erratum1DAG_GBar`, `{2, 3}` is a minimal sufficient adjustment set for `(0, 1)`. -/
theorem isMinimalSufficientAdjustmentSet_erratum1DAG_GBar :
    IsMinimalSufficientAdjustmentSet erratum1DAG_GBar 0 1 {2, 3} := by
  refine isMinimalSufficientAdjustmentSet_pair (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ by simpa using hw) (fun v hv ↦ by simp at hv)
    (fun p hp ↦ erratum1GBar_confPath_zero_one hp) (fun S' hS' h2 h3 ↦ ?_) (fun S' hS' h2 ↦ ?_)
  · let p : erratum1DAG_GBar.Walk 0 1 :=
      .cons (.bwd (v := 4) (by simp)) (.cons (.fwd (v := 2) (by simp))
        (.cons (.bwd (v := 5) (by simp)) (.cons (.fwd (v := 3) (by simp))
          (.single (.fwd (by simp))))))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩⟩
    · rcases (by simpa [p] using hz : z = 4 ∨ z = 5 ∨ z = 3) with rfl | rfl | rfl
      · exact fun h4 ↦ (hS'.subset h4).elim (by decide) (by decide)
      · exact fun h5 ↦ (hS'.subset h5).elim (by decide) (by decide)
      · exact h3
    · obtain rfl : z = 2 := by simpa [p] using hz
      exact erratum1DAG_GBar.subset_ancestorSet S' h2
  · let p : erratum1DAG_GBar.Walk 0 1 :=
      .cons (.bwd (v := 4) (by simp)) (.cons (.fwd (v := 2) (by simp))
        (.single (.fwd (by simp))))
    refine hasConfPathConn_iff.mpr ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    rcases (by simpa [p] using hz : z = 4 ∨ z = 2) with rfl | rfl
    · exact fun h4 ↦ (hS'.subset h4).elim (by decide) (by decide)
    · exact h2

/-- `{2} ⊂ {2, 3}` on `Fin 6`. -/
theorem ssubset_erratum1DAG_GBar : ({2} : Set (Fin 6)) ⊂ {2, 3} :=
  ⟨fun _ hz ↦ by simp only [mem_singleton_iff] at hz; simp [hz],
    fun hsub ↦ by simpa using hsub (by simp : (3 : Fin 6) ∈ ({2, 3} : Set (Fin 6)))⟩

/-- **Erratum 1c refutation**: on the pure DAG `erratum1DAG_GBar`, no distinct pair `Z₁, Z₂`
satisfying `(eqs:completeness)` admits a primary adjustment set `C ⊆ {2, 3} \ {2}` relative to
`{2} \ {Z₁, Z₂}` (nor relative to `({2} ∪ {0, 1}) \ {Z₁, Z₂}`). -/
theorem no_primaryAdjustmentSet_erratum1DAG_GBar
    {Z₁ : Fin 6} (h₁ : Z₁ ∈ ({2} : Set (Fin 6)) ∪ {0, 1})
    {Z₂ : Fin 6} (h₂ : Z₂ ∈ ({2} : Set (Fin 6)) ∪ {0, 1}) (hne : Z₁ ≠ Z₂)
    (hadj₁ : (erratum1DAG_GBar.latentProjection (({2} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
      ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩)
    (hnadj₂ :
      ¬ (erratum1DAG_GBar.latentProjection (({2, 3} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
        ⟨Z₁, Set.union_subset_union_left _ ssubset_erratum1DAG_GBar.subset h₁⟩
        ⟨Z₂, Set.union_subset_union_left _ ssubset_erratum1DAG_GBar.subset h₂⟩) :
    (¬ ∃ C ⊆ ({2, 3} : Set (Fin 6)) \ {2},
        IsPrimaryAdjustmentSet erratum1DAG_GBar Z₁ Z₂ (({2} : Set (Fin 6)) \ {Z₁, Z₂}) C) ∧
      (¬ ∃ C ⊆ ({2, 3} : Set (Fin 6)) \ {2},
        IsPrimaryAdjustmentSet erratum1DAG_GBar Z₁ Z₂
          ((({2} : Set (Fin 6)) ∪ {0, 1}) \ {Z₁, Z₂}) C) := by
  have h01 : ¬ (erratum1DAG_GBar.latentProjection (({2} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
      ⟨0, by simp⟩ ⟨1, by simp⟩ := by
    intro h
    obtain ⟨p, hp⟩ := hasConfArcConn_iff.mp
      ((cor2_confArc_sdiff_iff isDAG_erratum1DAG_GBar.isADMG
        (by simp : (0 : Fin 6) ∈ ({2} : Set (Fin 6)) ∪ {0, 1})
        (by simp : (1 : Fin 6) ∈ ({2} : Set (Fin 6)) ∪ {0, 1})).mpr h)
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hcf := (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
    rcases erratum1GBar_confPath_zero_one
      (confoundingArcs_subset_confoundingPaths _ 0 1 hp_arc) with h2 | ⟨h2col, _⟩
    · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 2 h2 (by simp)
    · rw [Walk.isColliderFree_iff.mp hcf] at h2col; simp at h2col
  have h02 : (erratum1DAG_GBar.latentProjection (({2, 3} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
      ⟨0, by simp⟩ ⟨2, by simp⟩ := by
    let p : erratum1DAG_GBar.Walk 0 2 :=
      .cons (.bwd (v := 4) (by simp)) (.single (.fwd (by simp)))
    rw [latentProjection_bidirected_adj]
    refine ⟨p, by simp [p], Walk.isPath_iff.mpr (by simp [p]),
      Walk.isColliderFree_iff.mpr (by simp [p]), by simp [p], by simp [p], fun z hz ↦ ?_⟩
    obtain rfl : z = 4 := by simpa [p] using hz
    decide
  have hZ_pair : (Z₁ = 2 ∧ Z₂ = 1) ∨ (Z₁ = 1 ∧ Z₂ = 2) := by
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact (hnadj₂ h02.symm).elim
    · exact .inl ⟨rfl, rfl⟩
    · exact (hnadj₂ h02).elim
    · exact (hne rfl).elim
    · exact (h01 hadj₁).elim
    · exact .inr ⟨rfl, rfl⟩
    · exact (h01 hadj₁.symm).elim
    · exact (hne rfl).elim
  have h21_fail : ∀ (S₀ : Set (Fin 6)), (3 : Fin 6) ∉ S₀ → (5 : Fin 6) ∉ S₀ →
      ¬ ∃ C ⊆ ({2, 3} : Set (Fin 6)) \ {2}, IsPrimaryAdjustmentSet erratum1DAG_GBar 2 1 S₀ C := by
    intro S₀ h3S₀ h5S₀ ⟨C, hCsub, hC⟩
    obtain ⟨hCadj, hCblk⟩ := isPrimaryAdjustmentSet_iff.mp hC
    rw [isAdjustmentSet_iff] at hCadj; rw [hasConfArcConn_iff] at hCblk
    classical
    by_cases h3C : (3 : Fin 6) ∈ C
    · exact disjoint_left.mp hCadj.2.1 h3C (mem_strictDescendants_iff.mpr (.single (by simp)))
    · have hCempty : C = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
        rcases hCsub hx with ⟨rfl | rfl, hx2⟩ <;> [exact hx2 rfl; exact h3C hx]
      subst hCempty
      let p : erratum1DAG_GBar.Walk 2 1 :=
        .cons (.bwd (v := 5) (by simp)) (.cons (.fwd (v := 3) (by simp))
          (.single (.fwd (by simp))))
      refine hCblk ⟨p, mem_unblockedConfoundingArcs_iff.mpr
        ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
          by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
      rcases (by simpa [p] using hz : z = 5 ∨ z = 3) with rfl | rfl <;> simp [h3S₀, h5S₀]
  rcases hZ_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by decide) (by decide) ⟨C, hCsub, hC⟩,
      fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by simp) (by simp) ⟨C, hCsub, hC⟩⟩
  · exact ⟨fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by decide) (by decide) ⟨C, hCsub, hC.symm⟩,
      fun ⟨C, hCsub, hC⟩ ↦ h21_fail _ (by simp) (by simp) ⟨C, hCsub, hC.symm⟩⟩

/-- Refutation of the literal second part of Theorem 3 on `erratum1DAG_GBar` (`Fin 6`). -/
theorem refute_literal_thm3_second_part_erratum1DAG_GBar :
    ¬ ∃ (Z₁ : Fin 6) (h₁ : Z₁ ∈ ({2} : Set (Fin 6)) ∪ {0, 1})
        (Z₂ : Fin 6) (h₂ : Z₂ ∈ ({2} : Set (Fin 6)) ∪ {0, 1}),
        Z₁ ≠ Z₂ ∧
          (erratum1DAG_GBar.latentProjection (({2} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
            ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩ ∧
          ¬ (erratum1DAG_GBar.latentProjection (({2, 3} : Set (Fin 6)) ∪ {0, 1})).bidirected.Adj
            ⟨Z₁, Set.union_subset_union_left _ ssubset_erratum1DAG_GBar.subset h₁⟩
            ⟨Z₂, Set.union_subset_union_left _ ssubset_erratum1DAG_GBar.subset h₂⟩ ∧
          ∃ C, C.Nonempty ∧ C ⊆ ({2, 3} : Set (Fin 6)) \ {2} ∧
            IsMinimalPrimaryAdjustmentSet erratum1DAG_GBar Z₁ Z₂ (({2} : Set (Fin 6)) \ {Z₁, Z₂})
              C := by
  rintro ⟨Z₁, h₁, Z₂, h₂, hne, hadj₁, hnadj₂, C, _, hCsub, hCmin⟩
  exact (no_primaryAdjustmentSet_erratum1DAG_GBar h₁ h₂ hne hadj₁ hnadj₂).1
    ⟨C, hCsub, (isMinimalPrimaryAdjustmentSet_iff.mp hCmin).1⟩

/-- Refutation of the universal literal second part of Theorem 3, even when restricted to pure
DAGs. -/
theorem not_literal_thm3_second_part_even_for_DAGs :
    ¬ (∀ (G : DirectedMixedGraph (Fin 6)), G.IsDAG → ∀ (X Y : Fin 6), X ≠ Y →
      ∀ (S S' : Set (Fin 6)), IsMinimalSufficientAdjustmentSet G X Y S → ∀ (hS' : S' ⊂ S),
        ∃ (Z₁ : Fin 6) (h₁ : Z₁ ∈ S' ∪ ({X, Y} : Set (Fin 6)))
          (Z₂ : Fin 6) (h₂ : Z₂ ∈ S' ∪ ({X, Y} : Set (Fin 6))),
          Z₁ ≠ Z₂ ∧
            (G.latentProjection (S' ∪ ({X, Y} : Set (Fin 6)))).bidirected.Adj ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩ ∧
            ¬ (G.latentProjection (S ∪ ({X, Y} : Set (Fin 6)))).bidirected.Adj
              ⟨Z₁, Set.union_subset_union_left _ hS'.subset h₁⟩
              ⟨Z₂, Set.union_subset_union_left _ hS'.subset h₂⟩ ∧
            ∃ C, C.Nonempty ∧ C ⊆ S \ S' ∧
              IsMinimalPrimaryAdjustmentSet G Z₁ Z₂ (S' \ {Z₁, Z₂}) C) := by
  intro h
  exact refute_literal_thm3_second_part_erratum1DAG_GBar
    (h erratum1DAG_GBar isDAG_erratum1DAG_GBar 0 1 (by decide) {2, 3} {2}
      isMinimalSufficientAdjustmentSet_erratum1DAG_GBar ssubset_erratum1DAG_GBar)

end Erratum1Counterexamples

/-! ### Sharp repair of Theorem 3 (`thm3_completeness_repaired`) -/

section RepairedCompleteness
variable {V : Type*}

private lemma exists_minimal_subset_of_finite {P : Set V → Prop} {S₀ : Set V}
    (hfin : S₀.Finite) (hP : P S₀) :
    ∃ C ⊆ S₀, P C ∧ ∀ C', C' ⊂ C → ¬ P C' := by
  classical
  suffices ∀ (n : ℕ) (F : Finset V), F.card = n → P (F : Set V) →
      ∃ C ⊆ (F : Set V), P C ∧ ∀ C', C' ⊂ C → ¬ P C' by
    simpa using this hfin.toFinset.card hfin.toFinset rfl (by simpa using hP)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hPF
    by_cases hmin : ∀ C', C' ⊂ (F : Set V) → ¬ P C'
    · exact ⟨F, Subset.rfl, hPF, hmin⟩
    · push Not at hmin
      obtain ⟨C', hC'sub, hPC'⟩ := hmin
      have hC'fin : C'.Finite := F.finite_toSet.subset hC'sub.subset
      have hlt : hC'fin.toFinset.card < F.card :=
        Finset.card_lt_card (Finset.coe_ssubset.mp (by simpa using hC'sub))
      obtain ⟨C, hCsub, hPC, hCmin⟩ :=
        ih _ (hcard ▸ hlt) hC'fin.toFinset rfl (by simpa using hPC')
      exact ⟨C, hCsub.trans (by simpa using hC'sub.subset), hPC, hCmin⟩

/-- **Sharp Repair of Theorem 3 (`thm3_completeness_repaired`)**: for any ADMG `G`, distinct
`X ≠ Y`, finite minimal sufficient adjustment set `S`, and proper subset `S' ⊂ S`, there exist
distinct `Z₁, Z₂ ∈ S' ∪ {X, Y}` satisfying `(eqs:completeness)` together with a nonempty minimal
target-admissible primary adjustment set `C ⊆ S \ S'` for `(Z₁, Z₂)` relative to
`(S' ∪ {X, Y}) \ {Z₁, Z₂}` with respect to target `(X, Y)`. -/
theorem thm3_completeness_repaired {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} (hne : X ≠ Y) {S S' : Set V}
    (hS : IsMinimalSufficientAdjustmentSet G X Y S) (hS_fin : S.Finite) (hS' : S' ⊂ S) :
    ∃ (Z₁ : V) (h₁ : Z₁ ∈ S' ∪ ({X, Y} : Set V))
      (Z₂ : V) (h₂ : Z₂ ∈ S' ∪ ({X, Y} : Set V)),
      Z₁ ≠ Z₂ ∧
        (G.latentProjection (S' ∪ ({X, Y} : Set V))).bidirected.Adj ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩ ∧
        ¬ (G.latentProjection (S ∪ ({X, Y} : Set V))).bidirected.Adj
          ⟨Z₁, Set.union_subset_union_left _ hS'.subset h₁⟩
          ⟨Z₂, Set.union_subset_union_left _ hS'.subset h₂⟩ ∧
        ∃ C, C.Nonempty ∧ C ⊆ S \ S' ∧
          IsMinimalTargetPrimaryAdjustmentSet G X Y Z₁ Z₂
            ((S' ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) C := by
  obtain ⟨hS_suff, _⟩ := isMinimalSufficientAdjustmentSet_iff.mp hS
  obtain ⟨hS_adj, _⟩ := isSufficientAdjustmentSet_iff.mp hS_suff
  obtain ⟨hS_compl, _, _⟩ := isAdjustmentSet_iff.mp hS_adj
  obtain ⟨Z₁, h₁, Z₂, h₂, hneZ, hadj₁, hnadj₂⟩ :=
    thm3_completeness_latentProjection hG hne hS hS'
  have h₁' : Z₁ ∈ S ∪ ({X, Y} : Set V) := Set.union_subset_union_left _ hS'.subset h₁
  have h₂' : Z₂ ∈ S ∪ ({X, Y} : Set V) := Set.union_subset_union_left _ hS'.subset h₂
  have hconn₁ : HasConfArcConn G Z₁ Z₂ ((S' ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) :=
    (cor2_confArc_sdiff_iff hG h₁ h₂).mpr hadj₁
  have hnconn₂ : ¬ HasConfArcConn G Z₁ Z₂ ((S ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) :=
    fun hc ↦ hnadj₂ ((cor2_confArc_sdiff_iff hG h₁' h₂').mp hc)
  let T : Set V := (S' ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}
  have hUnion : T ∪ (S \ S') = (S ∪ ({X, Y} : Set V)) \ {Z₁, Z₂} := by
    ext x
    simp only [T, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hx, hxn⟩ | ⟨hxS, hxS'⟩)
      · exact ⟨hx.elim (fun h ↦ .inl (hS'.subset h)) .inr, hxn⟩
      · refine ⟨.inl hxS, ?_⟩
        rintro (rfl | rfl)
        · rcases h₁ with hZ | hZ <;> [exact hxS' hZ; exact hS_compl hxS hZ]
        · rcases h₂ with hZ | hZ <;> [exact hxS' hZ; exact hS_compl hxS hZ]
    · rintro ⟨hxS | hxXY, hxn⟩
      · by_cases hxS' : x ∈ S'
        · exact .inl ⟨.inl hxS', hxn⟩
        · exact .inr ⟨hxS, hxS'⟩
      · exact .inl ⟨.inr hxXY, hxn⟩
  have hC₀_tp : IsTargetPrimaryAdjustmentSet G X Y Z₁ Z₂ T (S \ S') := by
    rw [isTargetPrimaryAdjustmentSet_iff]
    refine ⟨?_, hS_adj.mono sdiff_subset, ?_⟩
    · intro x hx hxZ
      rcases hxZ with rfl | rfl
      · rcases h₁ with hZ | hZ <;> [exact hx.2 hZ; exact hS_compl hx.1 hZ]
      · rcases h₂ with hZ | hZ <;> [exact hx.2 hZ; exact hS_compl hx.1 hZ]
    · rwa [hUnion]
  obtain ⟨C, hCsub, hC_tp, hC_min⟩ :=
    exists_minimal_subset_of_finite (hS_fin.sdiff (t := S')) hC₀_tp
  have hC_ne : C.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC_tp).2.2
    rw [union_empty] at hfail
    exact hfail hconn₁
  exact ⟨Z₁, h₁, Z₂, h₂, hneZ, hadj₁, hnadj₂, C, hC_ne, hCsub,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr ⟨hC_tp, hC_min⟩⟩

/-- Finite-vertex-type corollary of `thm3_completeness_repaired`. -/
theorem thm3_completeness_repaired_of_finite [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y) {S S' : Set V}
    (hS : IsMinimalSufficientAdjustmentSet G X Y S) (hS' : S' ⊂ S) :
    ∃ (Z₁ : V) (h₁ : Z₁ ∈ S' ∪ ({X, Y} : Set V))
      (Z₂ : V) (h₂ : Z₂ ∈ S' ∪ ({X, Y} : Set V)),
      Z₁ ≠ Z₂ ∧
        (G.latentProjection (S' ∪ ({X, Y} : Set V))).bidirected.Adj ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩ ∧
        ¬ (G.latentProjection (S ∪ ({X, Y} : Set V))).bidirected.Adj
          ⟨Z₁, Set.union_subset_union_left _ hS'.subset h₁⟩
          ⟨Z₂, Set.union_subset_union_left _ hS'.subset h₂⟩ ∧
        ∃ C, C.Nonempty ∧ C ⊆ S \ S' ∧
          IsMinimalTargetPrimaryAdjustmentSet G X Y Z₁ Z₂
            ((S' ∪ ({X, Y} : Set V)) \ {Z₁, Z₂}) C :=
  thm3_completeness_repaired hG hne hS (Set.toFinite S) hS'

end RepairedCompleteness

/-! ### Section 2: Butterfly bias example (`fig:butterfly`, `main.tex:502–595`) -/

section ButterflyBias

/-- The 5-vertex "butterfly bias" DAG on `Fin 5` (`0 = X`, `1 = Y`, `2 = B`, `3 = C`, `4 = D`)
with directed edges `B → X`, `B → Y`, `C → B`, `C → X`, `D → B`, `D → Y`. -/
def figButterflyDAG : DirectedMixedGraph (Fin 5) :=
  pureDirected ⟨fun u v ↦
    (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1)⟩

lemma figButterflyDAG_def :
    figButterflyDAG =
      pureDirected ⟨fun u v ↦
        (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
          (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1)⟩ := by rfl

@[simp, grind =] theorem figButterflyDAG_directed_adj (u v : Fin 5) :
    figButterflyDAG.directed.Adj u v ↔
      (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
        (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1) := by
  simp [figButterflyDAG]

@[simp, grind =] theorem figButterflyDAG_bidirected :
    figButterflyDAG.bidirected = ⊥ := by simp [figButterflyDAG]

/-- `figButterflyDAG` is a pure DAG. -/
theorem isDAG_figButterflyDAG : figButterflyDAG.IsDAG := by
  rw [isDAG_iff]
  refine ⟨isADMG_of_rank_lt (![2, 2, 1, 0, 0]) ?_, by simp⟩
  intro u v hadj
  rw [figButterflyDAG_directed_adj] at hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma figButterfly_isAdjustmentSet_iff (S : Set (Fin 5)) :
    IsAdjustmentSet figButterflyDAG 0 1 S ↔ (0 : Fin 5) ∉ S ∧ (1 : Fin 5) ∉ S := by
  rw [isAdjustmentSet_iff]
  have hd0 : figButterflyDAG.strictDescendants 0 = ∅ := by
    ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
    intro hz; obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp hz; simp at hadj
  have hd1 : figButterflyDAG.strictDescendants 1 = ∅ := by
    ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
    intro hz; obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp hz; simp at hadj
  rw [hd0, hd1]
  simp [Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right]

private lemma figButterfly_confPath_zero_one {p : figButterflyDAG.Walk 0 1}
    (hp : p ∈ confoundingPaths figButterflyDAG 0 1) :
    (2 : Fin 5) ∈ p.nonColliders ∨
      ((3 : Fin 5) ∈ p.nonColliders ∧ (4 : Fin 5) ∈ p.nonColliders ∧
        (2 : Fin 5) ∈ p.colliders) := by
  obtain ⟨_, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => simp at h
    | bwd h₁ =>
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have h0q := hp_path.1; have hq_nodup := hp_path.2
      rcases (by simpa using h₁ : m₁ = 2 ∨ m₁ = 3) with rfl | rfl
      · cases q with | cons _ _ => exact .inl (by simp)
      · cases q with | @cons _ m₂ _ s₂ r =>
          rw [Walk.support_cons, List.nodup_cons] at hq_nodup
          have h3r := hq_nodup.1; have hr_nodup := hq_nodup.2
          cases s₂ with
          | bwd h₂ => simp at h₂
          | bidir h => simp at h
          | fwd h₂ =>
            rcases (by simpa using h₂ : m₂ = 2 ∨ m₂ = 0) with rfl | rfl
            · cases r with | @cons _ m₃ _ s₃ t =>
                rw [Walk.support_cons, List.nodup_cons] at hr_nodup
                have h2t := hr_nodup.1
                cases s₃ with
                | fwd h₃ =>
                  rcases (by simpa using h₃ : m₃ = 0 ∨ m₃ = 1) with rfl | rfl
                  · exact (h0q (by simp)).elim
                  · exact .inl (by simp)
                | bidir h => simp at h
                | bwd h₃ =>
                  rcases (by simpa using h₃ : m₃ = 3 ∨ m₃ = 4) with rfl | rfl
                  · exact (h3r (by simp)).elim
                  · cases t with | @cons _ m₄ _ s₄ u =>
                      cases s₄ with
                      | bwd h₄ => simp at h₄
                      | bidir h => simp at h
                      | fwd h₄ =>
                        rcases (by simpa using h₄ : m₄ = 2 ∨ m₄ = 1) with rfl | rfl
                        · exact (h2t (by simp)).elim
                        · exact .inr ⟨by simp, by simp, by simp⟩
            · exact (h0q (by simp)).elim

private lemma figButterfly_isSufficient_iff (S : Set (Fin 5)) :
    IsSufficientAdjustmentSet figButterflyDAG 0 1 S ↔
      (0 : Fin 5) ∉ S ∧ (1 : Fin 5) ∉ S ∧ (2 : Fin 5) ∈ S ∧
        ((3 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S) := by
  rw [isSufficientAdjustmentSet_iff, figButterfly_isAdjustmentSet_iff, hasConfPathConn_iff]
  have two_mem : ∀ {T : Set (Fin 5)},
      ¬ (unblockedConfoundingPaths figButterflyDAG 0 1 T).Nonempty → (2 : Fin 5) ∈ T := by
    intro T hnconf
    by_contra h2
    let p : figButterflyDAG.Walk 0 1 :=
      .cons (.bwd (v := 2) (by simp)) (.single (.fwd (by simp)))
    refine hnconf ⟨p, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
      Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 2 := by simpa [p] using hz
    exact h2
  refine ⟨fun ⟨⟨h0, h1⟩, hnconf⟩ ↦ ⟨h0, h1, two_mem hnconf, ?_⟩,
    fun ⟨h0, h1, h2, h34⟩ ↦ ⟨⟨h0, h1⟩, ?_⟩⟩
  · by_contra h34
    push Not at h34
    let p : figButterflyDAG.Walk 0 1 :=
      .cons (.bwd (v := 3) (by simp)) (.cons (.fwd (v := 2) (by simp))
        (.cons (.bwd (v := 4) (by simp)) (.single (.fwd (by simp)))))
    refine hnconf ⟨p, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p], by simp [p]⟩,
      Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩⟩
    · rcases (by simpa [p] using hz : z = 3 ∨ z = 4) with rfl | rfl <;> [exact h34.1; exact h34.2]
    · obtain rfl : z = 2 := by simpa [p] using hz
      exact figButterflyDAG.subset_ancestorSet S (two_mem hnconf)
  · rintro ⟨p, hp⟩
    obtain ⟨hp_cp, hunb⟩ := mem_unblockedConfoundingPaths_iff.mp hp
    rcases figButterfly_confPath_zero_one hp_cp with h2m | ⟨h3m, h4m, _⟩
    · exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 2 h2m h2
    · rcases h34 with h3 | h4
      · exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 3 h3m h3
      · exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 4 h4m h4

/-- In `figButterflyDAG`, `{2, 4}` (`{B, D}`) is a minimal sufficient adjustment set for `(0, 1)`.
-/
theorem isMinimalSufficientAdjustmentSet_figButterflyDAG_bd :
    IsMinimalSufficientAdjustmentSet figButterflyDAG 0 1 {2, 4} := by
  rw [isMinimalSufficientAdjustmentSet_iff]
  refine ⟨(figButterfly_isSufficient_iff {2, 4}).mpr
      ⟨by decide, by decide, by simp, .inr (by simp)⟩,
    fun S' hS' hS'_suff ↦ ?_⟩
  obtain ⟨_, _, h2, h34⟩ := (figButterfly_isSufficient_iff S').mp hS'_suff
  have h3 : (3 : Fin 5) ∉ S' := fun h3 ↦ (hS'.subset h3).elim (by decide) (by decide)
  have h4 : (4 : Fin 5) ∈ S' := h34.resolve_left h3
  exact hS'.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption

/-- In `figButterflyDAG`, `{2, 3}` (`{B, C}`) is a minimal sufficient adjustment set for `(0, 1)`.
-/
theorem isMinimalSufficientAdjustmentSet_figButterflyDAG_bc :
    IsMinimalSufficientAdjustmentSet figButterflyDAG 0 1 {2, 3} := by
  rw [isMinimalSufficientAdjustmentSet_iff]
  refine ⟨(figButterfly_isSufficient_iff {2, 3}).mpr
      ⟨by decide, by decide, by simp, .inl (by simp)⟩,
    fun S' hS' hS'_suff ↦ ?_⟩
  obtain ⟨_, _, h2, h34⟩ := (figButterfly_isSufficient_iff S').mp hS'_suff
  have h4 : (4 : Fin 5) ∉ S' := fun h4 ↦ (hS'.subset h4).elim (by decide) (by decide)
  have h3 : (3 : Fin 5) ∈ S' := h34.resolve_right h4
  exact hS'.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption

/-- Complete classification of minimal sufficient adjustment sets for `(0, 1)` in
`figButterflyDAG`: `{2, 4}` and `{2, 3}` are the unique two minimal sufficient adjustment sets. -/
theorem isMinimalSufficientAdjustmentSet_figButterflyDAG_iff (S : Set (Fin 5)) :
    IsMinimalSufficientAdjustmentSet figButterflyDAG 0 1 S ↔ S = {2, 4} ∨ S = {2, 3} := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨hS_suff, hS_min⟩ := isMinimalSufficientAdjustmentSet_iff.mp hS
    obtain ⟨_, _, h2, h34⟩ := (figButterfly_isSufficient_iff S).mp hS_suff
    rcases h34 with h3 | h4
    · refine .inr ?_
      by_contra hne
      have hss : ({2, 3} : Set (Fin 5)) ⊂ S :=
        ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
          fun hsub ↦ hne (Subset.antisymm hsub
            (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption))⟩
      exact hS_min {2, 3} hss
        (isMinimalSufficientAdjustmentSet_iff.mp
          isMinimalSufficientAdjustmentSet_figButterflyDAG_bc).1
    · refine .inl ?_
      by_contra hne
      have hss : ({2, 4} : Set (Fin 5)) ⊂ S :=
        ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
          fun hsub ↦ hne (Subset.antisymm hsub
            (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption))⟩
      exact hS_min {2, 4} hss
        (isMinimalSufficientAdjustmentSet_iff.mp
          isMinimalSufficientAdjustmentSet_figButterflyDAG_bd).1
  · rintro (rfl | rfl)
    · exact isMinimalSufficientAdjustmentSet_figButterflyDAG_bd
    · exact isMinimalSufficientAdjustmentSet_figButterflyDAG_bc

/-- Step 1 of the butterfly expansion (`main.tex:579`): `{2}` (`{B}`) is a minimal primary (and
minimal target-admissible primary) adjustment set for `(0, 1)` relative to `∅`. -/
theorem isMinimalPrimaryAdjustmentSet_figButterflyDAG_step1 :
    IsMinimalPrimaryAdjustmentSet figButterflyDAG 0 1 ∅ {2} ∧
      IsMinimalTargetPrimaryAdjustmentSet figButterflyDAG 0 1 0 1 ∅ {2} := by
  have hprim : IsMinimalPrimaryAdjustmentSet figButterflyDAG 0 1 ∅ {2} := by
    rw [isMinimalPrimaryAdjustmentSet_iff, isPrimaryAdjustmentSet_iff, hasConfArcConn_iff]
    refine ⟨⟨(figButterfly_isAdjustmentSet_iff {2}).mpr ⟨by decide, by decide⟩, ?_⟩,
      fun C' hC' hC'_prim ↦ ?_⟩
    · rintro ⟨p, hp⟩
      obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
      have hcf := (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
      rcases figButterfly_confPath_zero_one
        (confoundingArcs_subset_confoundingPaths _ 0 1 hp_arc) with h2m | ⟨_, _, h2c⟩
      · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 2 h2m (by simp)
      · rw [Walk.isColliderFree_iff.mp hcf] at h2c; simp at h2c
    · have hC'_empty : C' = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
        have hx2 := hC'.1 hx; rw [mem_singleton_iff] at hx2; subst hx2
        exact hC'.2 fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; exact hx
      subst hC'_empty
      let p : figButterflyDAG.Walk 0 1 :=
        .cons (.bwd (v := 2) (by simp)) (.single (.fwd (by simp)))
      have hfail := (isPrimaryAdjustmentSet_iff.mp hC'_prim).2
      rw [hasConfArcConn_iff] at hfail
      refine hfail ⟨p, mem_unblockedConfoundingArcs_iff.mpr
        ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
          by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨by simp [p], by simp [p]⟩⟩⟩
  exact ⟨hprim, isMinimalTargetPrimaryAdjustmentSet_self_iff.mpr hprim⟩

private lemma figButterfly_confArc_two_one {p : figButterflyDAG.Walk 2 1}
    (hp : p ∈ confoundingArcs figButterflyDAG 2 1) : (4 : Fin 5) ∈ p.nonColliders := by
  obtain ⟨hl, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => simp at h
    | bwd h₁ =>
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have h2q := hp_path.1; have hq_nodup := hp_path.2
      rcases (by simpa using h₁ : m₁ = 3 ∨ m₁ = 4) with rfl | rfl
      · cases q with | @cons _ m₂ _ s₂ r =>
          rw [Walk.support_cons, List.nodup_cons] at hq_nodup
          have h3r := hq_nodup.1
          cases s₂ with
          | bwd h₂ => simp at h₂
          | bidir h => simp at h
          | fwd h₂ =>
            rcases (by simpa using h₂ : m₂ = 2 ∨ m₂ = 0) with rfl | rfl
            · exact (h2q (by simp)).elim
            · cases r with | @cons _ m₃ _ s₃ t =>
                cases s₃ with
                | fwd h₃ => simp at h₃
                | bidir h => simp at h
                | bwd h₃ =>
                  rcases (by simpa using h₃ : m₃ = 2 ∨ m₃ = 3) with rfl | rfl
                  · exact (h2q (by simp)).elim
                  · exact (h3r (by simp)).elim
      · cases q with | cons _ _ =>
          rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]
          exact List.mem_cons_self

/-- Step 2 of the butterfly expansion (`main.tex:582`): `{4}` (`{D}`) is a minimal primary and
minimal target-admissible primary adjustment set for `(2, 1)` (`(B, Y)`) relative to `{0}`
(`{X}`). -/
theorem isMinimalPrimaryAdjustmentSet_figButterflyDAG_step2 :
    IsMinimalPrimaryAdjustmentSet figButterflyDAG 2 1 {0} {4} ∧
      IsMinimalTargetPrimaryAdjustmentSet figButterflyDAG 0 1 2 1 {0} {4} := by
  have hadj₂₁ : IsAdjustmentSet figButterflyDAG 2 1 {4} := by
    rw [isAdjustmentSet_iff]
    refine ⟨fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; decide,
      disjoint_left.mpr fun z hz hdesc ↦ ?_, disjoint_left.mpr fun z hz hdesc ↦ ?_⟩
    · rw [mem_singleton_iff] at hz; subst hz
      obtain ⟨w, hadj, hw4⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
      rcases (by simpa using hadj : w = 0 ∨ w = 1) with rfl | rfl <;>
        rcases ReflTransGen.cases_head hw4 with h_eq | ⟨_, h', _⟩
      · exact absurd h_eq (by decide)
      · simp at h'
      · exact absurd h_eq (by decide)
      · simp at h'
    · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
      simp at hadj
  have hblk : ¬ HasConfArcConn figButterflyDAG 2 1 ({0} ∪ {4}) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 4
      (figButterfly_confArc_two_one hp_arc) (by simp)
  have hmin : ∀ C', C' ⊂ ({4} : Set (Fin 5)) → HasConfArcConn figButterflyDAG 2 1 ({0} ∪ C') := by
    intro C' hC'
    have hC'_empty : C' = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx4 := hC'.1 hx; rw [mem_singleton_iff] at hx4; subst hx4
      exact hC'.2 fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; exact hx
    subst hC'_empty
    let p : figButterflyDAG.Walk 2 1 :=
      .cons (.bwd (v := 4) (by simp)) (.single (.fwd (by simp)))
    refine hasConfArcConn_iff.mpr ⟨p, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
        by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 4 := by simpa [p] using hz
    decide
  refine ⟨isMinimalPrimaryAdjustmentSet_iff.mpr ⟨isPrimaryAdjustmentSet_iff.mpr ⟨hadj₂₁, hblk⟩,
      fun C' hC' hC'_prim ↦ (isPrimaryAdjustmentSet_iff.mp hC'_prim).2 (hmin C' hC')⟩,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr
      ⟨isTargetPrimaryAdjustmentSet_iff.mpr
        ⟨fun z hz ↦ by rw [mem_singleton_iff] at hz; subst hz; decide,
          (figButterfly_isAdjustmentSet_iff {4}).mpr ⟨by decide, by decide⟩, hblk⟩,
        fun C' hC' hC'_tp ↦ (isTargetPrimaryAdjustmentSet_iff.mp hC'_tp).2.2 (hmin C' hC')⟩⟩

/-- Step 3 of the butterfly expansion (`main.tex:585`): `∅` is a minimal primary and minimal
target-admissible primary adjustment set for `(4, 1)` (`(D, Y)`) relative to `{0, 2}`
(`{X, B}`). -/
theorem isMinimalPrimaryAdjustmentSet_figButterflyDAG_step3 :
    IsMinimalPrimaryAdjustmentSet figButterflyDAG 4 1 {0, 2} ∅ ∧
      IsMinimalTargetPrimaryAdjustmentSet figButterflyDAG 0 1 4 1 {0, 2} ∅ := by
  have hblk : ¬ HasConfArcConn figButterflyDAG 4 1 ({0, 2} ∪ ∅) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hl, _, hinit, _, _⟩ :=
      mem_confoundingArcs_iff.mp (mem_unblockedConfoundingArcs_iff.mp hp).1
    cases p with
    | cons s _ =>
      rw [Walk.hasInitHead_cons] at hinit
      cases s with | fwd _ => simp at hinit | bidir h => simp at h | bwd h => simp at h
  exact ⟨isMinimalPrimaryAdjustmentSet_iff.mpr
      ⟨isPrimaryAdjustmentSet_iff.mpr ⟨isAdjustmentSet_empty figButterflyDAG 4 1, hblk⟩,
        fun C' hC' _ ↦ hC'.2 (empty_subset C')⟩,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr
      ⟨isTargetPrimaryAdjustmentSet_iff.mpr
        ⟨empty_subset _, isAdjustmentSet_empty figButterflyDAG 0 1, hblk⟩,
        fun C' hC' _ ↦ hC'.2 (empty_subset C')⟩⟩

end ButterflyBias

end Papers.arxiv_2309_06053
