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

public import Papers.arxiv_2309_06053.Defs

/-!
# Confounding Arcs, Monotonicity, and the Symmetric Back-Door Criterion

This module formalizes Section 3 and Appendix B.1 of `arXiv:2309.06053` (*Confounder selection via
iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main results

- Confounding-arc trek decomposition, partition into confounding arcs and multi-collider
  confounding paths, and empty-conditioning-set identities (`Remark 1`):
  `confoundingPaths_eq_union`, `mem_confoundingArcs_trek_decomp`,
  `unblockedConfoundingArcs_empty_eq`, `unblockedConfoundingPaths_empty_eq`,
  `unblockedMConnArcs_empty_eq`, `unblockedAllPaths_empty_eq`,
  `hasConfPathConn_empty_iff_hasConfArcConn_empty`, together with non-equality witnesses
  `colliderDAG` and `bidirectedColliderADMG` on `Fin 3`.
- Monotonicity of unblocked directed paths and confounding arcs (`Lemma 1`) and the M-bias DAG
  counterexample to confounding-path monotonicity on `Fin 5`:
  `HasDirectedConn.mono_compl`, `lemma1_directed_monotone`, `HasConfArcConn.mono_compl`,
  `lemma1_confArc_monotone`, `SetConfArcSep.mono_right`, and `mBiasDAG`.
- Structural characterization of collider-free walks without a terminal arrowhead, the symmetric
  back-door criterion (`Theorem 1` and `Appendix B.1`), symmetry under reversed causal orientation
  (`Remark 2`), and sharpness of the causal-direction hypothesis on `Fin 2`:
  `isReverseDirected_of_isColliderFree_of_hasTermHead_eq_false`,
  `thm1_symmetric_backDoor_iff_isPairBackDoorSet`, `thm1_symmetric_backDoor_iff_isBackDoorSet`,
  `thm1_symmetric_backDoor_iff_isPairBackDoorSet_reverse`, and `reverseEdgeDAG`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section RemarkPathAndArcStructure
variable {V : Type*}

private lemma isDirected_of_isColliderFree_cons_of_hasTermHead {G : DirectedMixedGraph V}
    {u v w : V} {s : G.Step u v} {q : G.Walk v w} (hcf : (Walk.cons s q).IsColliderFree)
    (hs : s.hasTermHead = true) : q.IsDirected := by
  induction q generalizing u with
  | nil => exact Walk.isDirected_nil
  | cons s₂ r ih =>
    rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, hs, Bool.true_and] at hcf
    have hs₂_init : s₂.hasInitHead = false := by
      cases h : s₂.hasInitHead
      · rfl
      · simp [h] at hcf
    have hs₂_fwd : s₂.IsFwd := Step.hasInitHead_eq_false_iff.mp hs₂_init
    simp only [hs₂_init, Bool.false_eq_true, ↓reduceIte] at hcf
    exact Walk.isDirected_cons.mpr
      ⟨hs₂_fwd, ih (Walk.isColliderFree_iff.mpr hcf) hs₂_fwd.hasTermHead⟩

private lemma hasTermHead_of_isDirected {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hl : 0 < p.length) (hp : p.IsDirected) : p.hasTermHead = true := by
  induction p with
  | nil => simp at hl
  | cons s q ih =>
    obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hp
    cases q with
    | nil => rw [Walk.hasTermHead_cons_nil]; exact hs.hasTermHead
    | cons s₂ r => rw [Walk.hasTermHead_cons_cons]; exact ih (by simp) hq

private lemma hasTermHead_cons_of_isColliderFree_of_hasTermHead {G : DirectedMixedGraph V}
    {u v w : V} {s : G.Step u v} {q : G.Walk v w} (hcf : (Walk.cons s q).IsColliderFree)
    (hs : s.hasTermHead = true) : (Walk.cons s q).hasTermHead = true := by
  have hdir : q.IsDirected := isDirected_of_isColliderFree_cons_of_hasTermHead hcf hs
  cases q with
  | nil => rw [Walk.hasTermHead_cons_nil]; exact hs
  | cons s₂ r =>
    rw [Walk.hasTermHead_cons_cons]
    exact hasTermHead_of_isDirected (by simp) hdir

/-- Every confounding path between `A` and `B` is either a collider-free confounding arc or a
confounding path with at least one interior collider. -/
theorem confoundingPaths_eq_union (G : DirectedMixedGraph V) (A B : V) :
    confoundingPaths G A B = confoundingArcs G A B ∪ multiArcConfoundingPaths G A B := by
  ext p
  simp only [mem_union, mem_confoundingPaths_iff, mem_confoundingArcs_iff,
    mem_multiArcConfoundingPaths_iff, Walk.isColliderFree_iff]
  by_cases hc : p.colliders = [] <;> simp [hc]

/-- `confoundingArcs G A B` and `multiArcConfoundingPaths G A B` are disjoint. -/
theorem disjoint_confoundingArcs_multiArcConfoundingPaths (G : DirectedMixedGraph V) (A B : V) :
    Disjoint (confoundingArcs G A B) (multiArcConfoundingPaths G A B) := by
  rw [disjoint_left]
  intro p hp₁ hp₂
  rw [mem_confoundingArcs_iff] at hp₁
  rw [mem_multiArcConfoundingPaths_iff] at hp₂
  exact hp₂.2 (Walk.isColliderFree_iff.mp hp₁.2.2.2.2)

/-- Every ancestrally unblocked confounding path given `C` is either an ancestrally unblocked
confounding arc or an ancestrally unblocked multi-collider confounding path. -/
theorem unblockedConfoundingPaths_eq_union (G : DirectedMixedGraph V) (A B : V) (C : Set V) :
    unblockedConfoundingPaths G A B C =
      unblockedConfoundingArcs G A B C ∪ unblockedMultiArcConfoundingPaths G A B C := by
  ext p
  rw [mem_unblockedConfoundingPaths_iff, mem_union, mem_unblockedConfoundingArcs_iff,
    mem_unblockedMultiArcConfoundingPaths_iff, ← or_and_right, ← mem_union,
    ← confoundingPaths_eq_union]

private lemma trek_decomp_of_isColliderFree {G : DirectedMixedGraph V} {A B : V}
    {p : G.Walk A B} (hcf : p.IsColliderFree) (hi : p.hasInitHead = true)
    (ht : p.hasTermHead = true) :
    (∃ u : V, ∃ (p₁ : G.Walk A u) (p₂ : G.Walk u B),
        0 < p₁.length ∧ 0 < p₂.length ∧ p₁.IsReverseDirected ∧ p₂.IsDirected ∧
          p = p₁.append p₂) ∨
      (∃ (u₁ u₂ : V) (p₁ : G.Walk A u₁) (hbi : G.bidirected.Adj u₁ u₂) (p₂ : G.Walk u₂ B),
        p₁.IsReverseDirected ∧ p₂.IsDirected ∧ p = p₁.append (.cons (.bidir hbi) p₂)) := by
  induction p with
  | nil => simp at hi
  | @cons _ m _ s q ih =>
    rw [Walk.hasInitHead_cons] at hi
    cases s with
    | fwd h => simp at hi
    | bidir h =>
      have hq_dir : q.IsDirected :=
        isDirected_of_isColliderFree_cons_of_hasTermHead hcf (Step.hasTermHead_bidir h)
      exact Or.inr ⟨_, m, .nil, h, q, Walk.isReverseDirected_nil, hq_dir, by simp⟩
    | bwd h =>
      cases q with
      | nil => simp at ht
      | @cons _ w _ s₂ r =>
        rw [Walk.hasTermHead_cons_cons] at ht
        have hq_cf : (Walk.cons s₂ r).IsColliderFree := by
          simp only [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_bwd,
            Bool.false_and] at hcf
          exact Walk.isColliderFree_iff.mpr hcf
        cases hs₂ : s₂.hasInitHead
        · have hs₂_fwd : s₂.IsFwd := Step.hasInitHead_eq_false_iff.mp hs₂
          have hr_dir : r.IsDirected :=
            isDirected_of_isColliderFree_cons_of_hasTermHead hq_cf hs₂_fwd.hasTermHead
          exact Or.inl ⟨m, Walk.single (.bwd h), Walk.cons s₂ r, by simp, by simp,
            by simp, Walk.isDirected_cons.mpr ⟨hs₂_fwd, hr_dir⟩, by simp⟩
        · have hq_init : (Walk.cons s₂ r).hasInitHead = true := by simp [hs₂]
          rcases ih hq_cf hq_init ht with
            ⟨u, p₁, p₂, hp₁, hp₂, hp₁_rev, hp₂_dir, hq_eq⟩ |
            ⟨u₁, u₂, p₁, hbi, p₂, hp₁_rev, hp₂_dir, hq_eq⟩
          · exact Or.inl ⟨u, .cons (.bwd h) p₁, p₂, by simp, hp₂,
              by simp [hp₁_rev], hp₂_dir, by simp [hq_eq]⟩
          · exact Or.inr ⟨u₁, u₂, .cons (.bwd h) p₁, hbi, p₂,
              by simp [hp₁_rev], hp₂_dir, by simp [hq_eq]⟩

/-- Trek decomposition of confounding arcs: every `p ∈ confoundingArcs G A B` either splits at a
common ancestor `u` into `A ←⁺ u →⁺ B` or splits across a bidirected edge `u₁ ↔ u₂` into
`A ←* u₁ ↔ u₂ →* B`. -/
theorem mem_confoundingArcs_trek_decomp {G : DirectedMixedGraph V} {A B : V} {p : G.Walk A B}
    (hp : p ∈ confoundingArcs G A B) :
    (∃ u : V, ∃ (p₁ : G.Walk A u) (p₂ : G.Walk u B),
        0 < p₁.length ∧ 0 < p₂.length ∧ p₁.IsReverseDirected ∧ p₂.IsDirected ∧
          p = p₁.append p₂) ∨
      (∃ (u₁ u₂ : V) (p₁ : G.Walk A u₁) (hbi : G.bidirected.Adj u₁ u₂) (p₂ : G.Walk u₂ B),
        p₁.IsReverseDirected ∧ p₂.IsDirected ∧ p = p₁.append (.cons (.bidir hbi) p₂)) := by
  rw [mem_confoundingArcs_iff] at hp
  exact trek_decomp_of_isColliderFree hp.2.2.2.2 hp.2.2.1 hp.2.2.2.1

private lemma isAncestrallyUnblocked_empty_iff_isColliderFree {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} : p.IsAncestrallyUnblocked ∅ ↔ p.IsColliderFree := by
  rw [Walk.isAncestrallyUnblocked_iff, Walk.isColliderFree_iff, ancestorSet_empty,
    List.eq_nil_iff_forall_not_mem]
  simp

/-- Conditioning on `∅` leaves every confounding arc ancestrally unblocked. -/
theorem unblockedConfoundingArcs_empty_eq (G : DirectedMixedGraph V) (A B : V) :
    unblockedConfoundingArcs G A B ∅ = confoundingArcs G A B := by
  ext p
  simp only [mem_unblockedConfoundingArcs_iff, isAncestrallyUnblocked_empty_iff_isColliderFree,
    mem_confoundingArcs_iff, and_iff_left_iff_imp]
  exact fun h ↦ h.2.2.2.2

/-- When conditioning on `∅`, an ancestrally unblocked confounding path cannot contain colliders,
so `unblockedConfoundingPaths G A B ∅` coincides with `unblockedConfoundingArcs G A B ∅`. -/
theorem unblockedConfoundingPaths_empty_eq (G : DirectedMixedGraph V) (A B : V) :
    unblockedConfoundingPaths G A B ∅ = unblockedConfoundingArcs G A B ∅ := by
  ext p
  simp only [mem_unblockedConfoundingPaths_iff, mem_unblockedConfoundingArcs_iff,
    isAncestrallyUnblocked_empty_iff_isColliderFree, mem_confoundingPaths_iff,
    mem_confoundingArcs_iff]
  tauto

/-- `unblockedConfoundingPaths G A B ∅` equals `confoundingArcs G A B`. -/
theorem unblockedConfoundingPaths_empty_eq_confoundingArcs (G : DirectedMixedGraph V) (A B : V) :
    unblockedConfoundingPaths G A B ∅ = confoundingArcs G A B := by
  rw [unblockedConfoundingPaths_empty_eq, unblockedConfoundingArcs_empty_eq]

/-- Conditioning on `∅` leaves every collider-free path in `mConnArcs G A B` ancestrally unblocked.
-/
theorem unblockedMConnArcs_empty_eq (G : DirectedMixedGraph V) (A B : V) :
    unblockedMConnArcs G A B ∅ = mConnArcs G A B := by
  ext p
  simp only [mem_unblockedMConnArcs_iff, isAncestrallyUnblocked_empty_iff_isColliderFree,
    mem_mConnArcs_iff, and_iff_left_iff_imp]
  exact fun h ↦ h.2.2

/-- When conditioning on `∅`, an ancestrally unblocked path cannot contain colliders, so
`unblockedAllPaths G A B ∅` coincides with `unblockedMConnArcs G A B ∅`. -/
theorem unblockedAllPaths_empty_eq (G : DirectedMixedGraph V) (A B : V) :
    unblockedAllPaths G A B ∅ = unblockedMConnArcs G A B ∅ := by
  ext p
  simp only [mem_unblockedAllPaths_iff, mem_unblockedMConnArcs_iff,
    isAncestrallyUnblocked_empty_iff_isColliderFree, mem_allPaths_iff, mem_mConnArcs_iff]
  tauto

/-- `unblockedAllPaths G A B ∅` equals `mConnArcs G A B`. -/
theorem unblockedAllPaths_empty_eq_mConnArcs (G : DirectedMixedGraph V) (A B : V) :
    unblockedAllPaths G A B ∅ = mConnArcs G A B := by
  rw [unblockedAllPaths_empty_eq, unblockedMConnArcs_empty_eq]

/-- Conditioning on `∅` leaves every directed path ancestrally unblocked. -/
theorem unblockedDirectedPaths_empty_eq (G : DirectedMixedGraph V) (A B : V) :
    unblockedDirectedPaths G A B ∅ = directedPaths G A B := by
  ext p
  simp only [mem_unblockedDirectedPaths_iff, isAncestrallyUnblocked_empty_iff_isColliderFree,
    mem_directedPaths_iff, and_iff_left_iff_imp]
  exact fun h ↦ h.2.2.isColliderFree

/-- Under empty conditioning, confounding-path connection coincides with confounding-arc
connection. -/
theorem hasConfPathConn_empty_iff_hasConfArcConn_empty {G : DirectedMixedGraph V} {A B : V} :
    HasConfPathConn G A B ∅ ↔ HasConfArcConn G A B ∅ := by
  rw [hasConfPathConn_iff, hasConfArcConn_iff, unblockedConfoundingPaths_empty_eq]

/-- `HasConfArcConn G A B ∅` holds iff `confoundingArcs G A B` is nonempty. -/
theorem hasConfArcConn_empty_iff {G : DirectedMixedGraph V} {A B : V} :
    HasConfArcConn G A B ∅ ↔ (confoundingArcs G A B).Nonempty := by
  rw [hasConfArcConn_iff, unblockedConfoundingArcs_empty_eq]

/-- `HasConfPathConn G A B ∅` holds iff `confoundingArcs G A B` is nonempty. -/
theorem hasConfPathConn_empty_iff {G : DirectedMixedGraph V} {A B : V} :
    HasConfPathConn G A B ∅ ↔ (confoundingArcs G A B).Nonempty := by
  rw [hasConfPathConn_iff, unblockedConfoundingPaths_empty_eq_confoundingArcs]

/-- `HasMConn G A B ∅` holds iff `mConnArcs G A B` is nonempty. -/
theorem hasMConn_empty_iff {G : DirectedMixedGraph V} {A B : V} :
    HasMConn G A B ∅ ↔ (mConnArcs G A B).Nonempty := by
  rw [hasMConn_iff, unblockedAllPaths_empty_eq_mConnArcs]

/-- `HasDirectedConn G A B ∅` holds iff `directedPaths G A B` is nonempty. -/
theorem hasDirectedConn_empty_iff {G : DirectedMixedGraph V} {A B : V} :
    HasDirectedConn G A B ∅ ↔ (directedPaths G A B).Nonempty := by
  rw [hasDirectedConn_iff, unblockedDirectedPaths_empty_eq]

/-- The three-vertex v-structure collider DAG $0 \to 2 \leftarrow 1$ on `Fin 3`. -/
def colliderDAG : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩
  bidirected := ⊥

lemma colliderDAG_def :
    colliderDAG = ⟨⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩, ⊥⟩ := by rfl

@[simp, grind =] theorem colliderDAG_directed_adj (u v : Fin 3) :
    colliderDAG.directed.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by rfl

@[simp, grind =] theorem colliderDAG_bidirected : colliderDAG.bidirected = ⊥ := by rfl

/-- `colliderDAG` is a DAG. -/
theorem isDAG_colliderDAG : colliderDAG.IsDAG := by
  rw [isDAG_iff]
  refine ⟨isADMG_iff_forall_not_transGen.mpr fun v hv ↦ ?_, by rfl⟩
  have hlt : ∀ {a b : Fin 3}, TransGen colliderDAG.directed.Adj a b → a < b := by
    intro a b ht
    induction ht with
    | single hadj => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
  exact lt_irrefl v (hlt hv)

/-- `colliderDAG` is an ADMG. -/
theorem isADMG_colliderDAG : colliderDAG.IsADMG := isDAG_colliderDAG.isADMG

/-- In `colliderDAG` ($0 \to 2 \leftarrow 1$), there are no collider-free paths between `0` and
`1`. -/
theorem mConnArcs_colliderDAG_eq_empty : mConnArcs colliderDAG 0 1 = ∅ := by
  ext p
  simp only [mem_mConnArcs_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hcf
  cases p with
  | @cons _ m _ s₁ q =>
    cases s₁ with
    | fwd h₁ =>
      have hm : m = 2 := by
        rcases (colliderDAG_directed_adj 0 m).mp h₁ with ⟨_, rfl⟩ | ⟨h, _⟩
        · rfl
        · exact absurd h (by decide)
      subst hm
      cases q with
      | cons s₂ r =>
        cases s₂ with
        | fwd h₂ =>
          rcases (colliderDAG_directed_adj 2 _).mp h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact absurd h (by decide)
        | bwd h₂ =>
          rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_fwd,
            Step.hasInitHead_bwd] at hcf
          simp at hcf
        | bidir h₂ => simp at h₂
    | bwd h₁ =>
      rcases (colliderDAG_directed_adj m 0).mp h₁ with ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact absurd h (by decide)
    | bidir h₁ => simp at h₁

/-- In `colliderDAG`, `allPaths colliderDAG 0 1` is nonempty via $0 \to 2 \leftarrow 1$. -/
theorem nonempty_allPaths_colliderDAG : (allPaths colliderDAG 0 1).Nonempty := by
  let s₁ : colliderDAG.Step 0 2 := .fwd ((colliderDAG_directed_adj 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
  let s₂ : colliderDAG.Step 2 1 := .bwd ((colliderDAG_directed_adj 1 2).mpr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨.cons s₁ (.single s₂), ?_⟩
  rw [mem_allPaths_iff, Walk.isPath_iff]
  simp

/-- In `colliderDAG`, `mConnArcs colliderDAG 0 1 ≠ allPaths colliderDAG 0 1`. -/
theorem mConnArcs_colliderDAG_ne_allPaths :
    mConnArcs colliderDAG 0 1 ≠ allPaths colliderDAG 0 1 := by
  rw [mConnArcs_colliderDAG_eq_empty]
  exact nonempty_allPaths_colliderDAG.ne_empty.symm

/-- The three-vertex bidirected collider ADMG $0 \leftrightarrow 2 \leftrightarrow 1$ on `Fin 3`. -/
def bidirectedColliderADMG : DirectedMixedGraph (Fin 3) where
  directed := ⊥
  bidirected :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem bidirectedColliderADMG_directed :
    bidirectedColliderADMG.directed = ⊥ := by rfl

@[simp, grind =] theorem bidirectedColliderADMG_bidirected_adj (u v : Fin 3) :
    bidirectedColliderADMG.bidirected.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- `bidirectedColliderADMG` is an ADMG. -/
theorem isADMG_bidirectedColliderADMG : bidirectedColliderADMG.IsADMG := by
  rw [isADMG_iff]
  exact Digraph.isAcyclic_bot

/-- In `bidirectedColliderADMG` ($0 \leftrightarrow 2 \leftrightarrow 1$), there are no
collider-free paths between `0` and `1`. -/
theorem mConnArcs_bidirectedColliderADMG_eq_empty :
    mConnArcs bidirectedColliderADMG 0 1 = ∅ := by
  ext p
  simp only [mem_mConnArcs_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hcf
  cases p with
  | @cons _ m _ s₁ q =>
    cases s₁ with
    | fwd h₁ => simp at h₁
    | bwd h₁ => simp at h₁
    | bidir h₁ =>
      have hm : m = 2 := by
        rcases (bidirectedColliderADMG_bidirected_adj 0 m).mp h₁ with
          ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hm
      cases q with
      | cons s₂ r =>
        cases s₂ with
        | fwd h₂ => simp at h₂
        | bwd h₂ => simp at h₂
        | bidir h₂ =>
          rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_bidir,
            Step.hasInitHead_bidir] at hcf
          simp at hcf

/-- In `bidirectedColliderADMG`, `confoundingArcs bidirectedColliderADMG 0 1 = ∅`. -/
theorem confoundingArcs_bidirectedColliderADMG_eq_empty :
    confoundingArcs bidirectedColliderADMG 0 1 = ∅ := by
  rw [← subset_empty_iff, ← mConnArcs_bidirectedColliderADMG_eq_empty]
  exact confoundingArcs_subset_mConnArcs bidirectedColliderADMG 0 1

/-- In `bidirectedColliderADMG`, `confoundingPaths bidirectedColliderADMG 0 1` is nonempty via
$0 \leftrightarrow 2 \leftrightarrow 1$. -/
theorem nonempty_confoundingPaths_bidirectedColliderADMG :
    (confoundingPaths bidirectedColliderADMG 0 1).Nonempty := by
  let s₁ : bidirectedColliderADMG.Step 0 2 :=
    .bidir ((bidirectedColliderADMG_bidirected_adj 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
  let s₂ : bidirectedColliderADMG.Step 2 1 :=
    .bidir ((bidirectedColliderADMG_bidirected_adj 2 1).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  refine ⟨.cons s₁ (.single s₂), ?_⟩
  rw [mem_confoundingPaths_iff, Walk.isPath_iff]
  simp [s₁, s₂]

/-- Witness on `Fin 3` that `confoundingArcs` can be strictly smaller than `confoundingPaths`
(hence conditioning on `∅` strictly shrinks `confoundingPaths`). -/
theorem confoundingArcs_bidirectedColliderADMG_ne_confoundingPaths :
    confoundingArcs bidirectedColliderADMG 0 1 ≠
      confoundingPaths bidirectedColliderADMG 0 1 := by
  rw [confoundingArcs_bidirectedColliderADMG_eq_empty]
  exact nonempty_confoundingPaths_bidirectedColliderADMG.ne_empty.symm

/-- Witness on `Fin 3` that `mConnArcs` can be strictly smaller than `allPaths` on
`bidirectedColliderADMG`. -/
theorem mConnArcs_bidirectedColliderADMG_ne_allPaths :
    mConnArcs bidirectedColliderADMG 0 1 ≠ allPaths bidirectedColliderADMG 0 1 := by
  rw [mConnArcs_bidirectedColliderADMG_eq_empty]
  exact (nonempty_confoundingPaths_bidirectedColliderADMG.mono
    (confoundingPaths_subset_allPaths _ 0 1)).ne_empty.symm

end RemarkPathAndArcStructure

section MonotonicityAndMBias
variable {V : Type*}

private lemma isAncestrallyUnblocked_anti_of_isColliderFree {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hcf : p.IsColliderFree) {C' C : Set V} (hsub : C' ⊆ C)
    (hp : p.IsAncestrallyUnblocked C) : p.IsAncestrallyUnblocked C' := by
  rw [Walk.isAncestrallyUnblocked_iff] at hp ⊢
  rw [Walk.isColliderFree_iff.mp hcf]
  exact ⟨fun x hx hxC' ↦ hp.1 x hx (hsub hxC'), by simp⟩

/-- Shrinking the conditioning set from `C` to `C' ⊆ C` preserves ancestrally unblocked directed
paths. -/
theorem unblockedDirectedPaths_anti {G : DirectedMixedGraph V} {A B : V} {C' C : Set V}
    (hsub : C' ⊆ C) :
    unblockedDirectedPaths G A B C ⊆ unblockedDirectedPaths G A B C' := by
  intro p hp
  rw [mem_unblockedDirectedPaths_iff] at hp ⊢
  exact ⟨hp.1, isAncestrallyUnblocked_anti_of_isColliderFree
    (mem_directedPaths_iff.mp hp.1).2.2.isColliderFree hsub hp.2⟩

/-- Shrinking the conditioning set from `C` to `C' ⊆ C` preserves ancestrally unblocked confounding
arcs. -/
theorem unblockedConfoundingArcs_anti {G : DirectedMixedGraph V} {A B : V} {C' C : Set V}
    (hsub : C' ⊆ C) :
    unblockedConfoundingArcs G A B C ⊆ unblockedConfoundingArcs G A B C' := by
  intro p hp
  rw [mem_unblockedConfoundingArcs_iff] at hp ⊢
  exact ⟨hp.1, isAncestrallyUnblocked_anti_of_isColliderFree
    (mem_confoundingArcs_iff.mp hp.1).2.2.2.2 hsub hp.2⟩

/-- Shrinking the conditioning set from `C` to `C' ⊆ C` preserves ancestrally unblocked
collider-free paths. -/
theorem unblockedMConnArcs_anti {G : DirectedMixedGraph V} {A B : V} {C' C : Set V}
    (hsub : C' ⊆ C) :
    unblockedMConnArcs G A B C ⊆ unblockedMConnArcs G A B C' := by
  intro p hp
  rw [mem_unblockedMConnArcs_iff] at hp ⊢
  exact ⟨hp.1, isAncestrallyUnblocked_anti_of_isColliderFree
    (mem_mConnArcs_iff.mp hp.1).2.2 hsub hp.2⟩

/-- Directed connection $A \rightsquigarrow B \mid C$ is downward monotone in the conditioning set:
if `C' ⊆ C` and `HasDirectedConn G A B C`, then `HasDirectedConn G A B C'`. -/
theorem HasDirectedConn.mono_compl {G : DirectedMixedGraph V} {A B : V} {C C' : Set V}
    (h : HasDirectedConn G A B C) (hsub : C' ⊆ C) : HasDirectedConn G A B C' := by
  rw [hasDirectedConn_iff] at h ⊢
  exact h.mono (unblockedDirectedPaths_anti hsub)

/-- Monotonicity of unblocked directed paths under shrinking the conditioning set `C' ⊆ C`. -/
theorem lemma1_directed_monotone {G : DirectedMixedGraph V} {A B : V} {C' C : Set V}
    (hsub : C' ⊆ C) (h : HasDirectedConn G A B C) : HasDirectedConn G A B C' :=
  h.mono_compl hsub

/-- Confounding-arc connection is downward monotone in the conditioning set: if `C' ⊆ C` and
`HasConfArcConn G A B C`, then `HasConfArcConn G A B C'`. -/
theorem HasConfArcConn.mono_compl {G : DirectedMixedGraph V} {A B : V} {C C' : Set V}
    (h : HasConfArcConn G A B C) (hsub : C' ⊆ C) : HasConfArcConn G A B C' := by
  rw [hasConfArcConn_iff] at h ⊢
  exact h.mono (unblockedConfoundingArcs_anti hsub)

/-- Monotonicity of unblocked confounding arcs under shrinking the conditioning set `C' ⊆ C`. -/
theorem lemma1_confArc_monotone {G : DirectedMixedGraph V} {A B : V} {C' C : Set V}
    (hsub : C' ⊆ C) (h : HasConfArcConn G A B C) : HasConfArcConn G A B C' :=
  h.mono_compl hsub

/-- Blocking confounding arcs is upward monotone in the conditioning set: if `SetConfArcSep G A B
C'` holds and `C' ⊆ C`, then `SetConfArcSep G A B C` holds. -/
theorem SetConfArcSep.mono_right {G : DirectedMixedGraph V} {A B C' C : Set V}
    (h : SetConfArcSep G A B C') (hsub : C' ⊆ C) : SetConfArcSep G A B C := by
  rw [setConfArcSep_iff] at h ⊢
  intro a ha b hb hconn
  exact h a ha b hb (hconn.mono_compl hsub)

/-- The five-vertex M-bias DAG on `Fin 5` (`0 = X`, `1 = Y`, `2 = M`, `3 = U₁`, `4 = U₂`) with
directed edges $3 \to 0$, $3 \to 2$, $4 \to 2$, and $4 \to 1$. -/
def mBiasDAG : DirectedMixedGraph (Fin 5) where
  directed := ⟨fun u v ↦
    (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1)⟩
  bidirected := ⊥

lemma mBiasDAG_def :
    mBiasDAG = ⟨⟨fun u v ↦
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1)⟩, ⊥⟩ := by rfl

@[simp, grind =] theorem mBiasDAG_directed_adj (u v : Fin 5) :
    mBiasDAG.directed.Adj u v ↔
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 1) := by rfl

@[simp, grind =] theorem mBiasDAG_bidirected : mBiasDAG.bidirected = ⊥ := by rfl

/-- `mBiasDAG` is a DAG. -/
theorem isDAG_mBiasDAG : mBiasDAG.IsDAG := by
  rw [isDAG_iff]
  refine ⟨isADMG_iff_forall_not_transGen.mpr fun v hv ↦ ?_, by rfl⟩
  have hgt : ∀ {a b : Fin 5}, TransGen mBiasDAG.directed.Adj a b → b < a := by
    intro a b ht
    induction ht with
    | single hadj =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact (by decide : _ < _).trans ih
  exact lt_irrefl v (hgt hv)

/-- `mBiasDAG` is an ADMG. -/
theorem isADMG_mBiasDAG : mBiasDAG.IsADMG := isDAG_mBiasDAG.isADMG

private def mBiasConfPath : mBiasDAG.Walk 0 1 :=
  .cons (.bwd ((mBiasDAG_directed_adj 3 0).mpr (Or.inl ⟨rfl, rfl⟩)))
    (.cons (.fwd ((mBiasDAG_directed_adj 3 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      (.cons (.bwd ((mBiasDAG_directed_adj 4 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        (.single (.fwd ((mBiasDAG_directed_adj 4 1).mpr
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))

private lemma mBiasConfPath_mem_confoundingPaths :
    mBiasConfPath ∈ confoundingPaths mBiasDAG 0 1 := by
  rw [mem_confoundingPaths_iff, Walk.isPath_iff]
  simp [mBiasConfPath]

private lemma two_mem_colliders_of_mem_allPaths_mBiasDAG {p : mBiasDAG.Walk 0 1}
    (hp : p ∈ allPaths mBiasDAG 0 1) : (2 : Fin 5) ∈ p.colliders := by
  obtain ⟨_, hp_path⟩ := mem_allPaths_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q₁ =>
    cases s₁ with
    | fwd h₁ =>
      rcases (mBiasDAG_directed_adj 0 m₁).mp h₁ with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    | bidir h₁ => simp at h₁
    | bwd h₁ =>
      have hm₁ : m₁ = 3 := by
        rcases (mBiasDAG_directed_adj m₁ 0).mp h₁ with
          ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hm₁
      cases q₁ with
      | @cons _ m₂ _ s₂ q₂ =>
        cases s₂ with
        | bwd h₂ =>
          rcases (mBiasDAG_directed_adj m₂ 3).mp h₂ with
            ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        | bidir h₂ => simp at h₂
        | fwd h₂ =>
          have hm₂ : m₂ = 2 := by
            rcases (mBiasDAG_directed_adj 3 m₂).mp h₂ with
              ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
                List.nodup_cons] at hp_path
              exact (hp_path.1 (List.mem_cons_of_mem _ q₂.start_mem_support)).elim
            · rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
          subst hm₂
          cases q₂ with
          | cons s₃ q₃ =>
            cases s₃ with
            | fwd h₃ =>
              rcases (mBiasDAG_directed_adj 2 _).mp h₃ with
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
            | bidir h₃ => simp at h₃
            | bwd h₃ => simp

/-- In `mBiasDAG`, there are no collider-free paths between `0` and `1`. -/
theorem mConnArcs_mBiasDAG_eq_empty : mConnArcs mBiasDAG 0 1 = ∅ := by
  ext p
  simp only [mem_mConnArcs_iff, mem_empty_iff_false, iff_false, not_and]
  intro hl hp hcf
  have h2 := two_mem_colliders_of_mem_allPaths_mBiasDAG (mem_allPaths_iff.mpr ⟨hl, hp⟩)
  rw [Walk.isColliderFree_iff.mp hcf] at h2
  simp at h2

/-- In `mBiasDAG`, `confoundingArcs mBiasDAG 0 1 = ∅`. -/
theorem confoundingArcs_mBiasDAG_eq_empty : confoundingArcs mBiasDAG 0 1 = ∅ := by
  rw [← subset_empty_iff, ← mConnArcs_mBiasDAG_eq_empty]
  exact confoundingArcs_subset_mConnArcs mBiasDAG 0 1

/-- In `mBiasDAG`, `confoundingPaths mBiasDAG 0 1` is nonempty via $0 \leftarrow 3 \to 2 \leftarrow
4 \to 1$. -/
theorem nonempty_confoundingPaths_mBiasDAG : (confoundingPaths mBiasDAG 0 1).Nonempty :=
  ⟨mBiasConfPath, mBiasConfPath_mem_confoundingPaths⟩

/-- Pure-DAG witness that `confoundingArcs` can be strictly smaller than `confoundingPaths`. -/
theorem confoundingArcs_mBiasDAG_ne_confoundingPaths :
    confoundingArcs mBiasDAG 0 1 ≠ confoundingPaths mBiasDAG 0 1 := by
  rw [confoundingArcs_mBiasDAG_eq_empty]
  exact nonempty_confoundingPaths_mBiasDAG.ne_empty.symm

/-- Pure-DAG witness that `mConnArcs` can be strictly smaller than `allPaths` on `mBiasDAG`. -/
theorem mConnArcs_mBiasDAG_ne_allPaths :
    mConnArcs mBiasDAG 0 1 ≠ allPaths mBiasDAG 0 1 := by
  rw [mConnArcs_mBiasDAG_eq_empty]
  exact (nonempty_confoundingPaths_mBiasDAG.mono
    (confoundingPaths_subset_allPaths _ 0 1)).ne_empty.symm

/-- In `mBiasDAG`, `0` and `1` have no ancestrally unblocked confounding path given `∅`. -/
theorem not_hasConfPathConn_mBiasDAG_empty : ¬ HasConfPathConn mBiasDAG 0 1 ∅ := by
  rw [hasConfPathConn_empty_iff, confoundingArcs_mBiasDAG_eq_empty]
  exact not_nonempty_empty

/-- In `mBiasDAG`, `∅` is a sufficient adjustment set for `0` and `1`. -/
theorem isSufficientAdjustmentSet_mBiasDAG_empty : IsSufficientAdjustmentSet mBiasDAG 0 1 ∅ := by
  rw [isSufficientAdjustmentSet_iff]
  exact ⟨isAdjustmentSet_empty mBiasDAG 0 1, not_hasConfPathConn_mBiasDAG_empty⟩

/-- In `mBiasDAG`, `{2}` is a valid adjustment set for `0` and `1` (containing neither `{0, 1}` nor
strict descendants of `0` or `1`). -/
theorem isAdjustmentSet_mBiasDAG_singleton : IsAdjustmentSet mBiasDAG 0 1 {2} := by
  rw [isAdjustmentSet_iff]
  refine ⟨?_, disjoint_left.mpr fun z _ hdesc ↦ ?_, disjoint_left.mpr fun z _ hdesc ↦ ?_⟩
  · intro z hz h01
    rw [mem_singleton_iff] at hz
    subst hz
    simp at h01
  · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    rcases (mBiasDAG_directed_adj 0 w).mp hadj with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp (mem_strictDescendants_iff.mp hdesc)
    rcases (mBiasDAG_directed_adj 1 w).mp hadj with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Conditioning on the collider `{2}` in `mBiasDAG` opens the M-bias confounding path
$0 \leftarrow 3 \to 2 \leftarrow 4 \to 1$. -/
theorem hasConfPathConn_mBiasDAG_singleton : HasConfPathConn mBiasDAG 0 1 {2} := by
  rw [hasConfPathConn_iff]
  refine ⟨mBiasConfPath, mem_unblockedConfoundingPaths_iff.mpr
    ⟨mBiasConfPath_mem_confoundingPaths, ?_⟩⟩
  rw [Walk.isAncestrallyUnblocked_iff]
  refine ⟨fun z hz hz2 ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_singleton_iff] at hz2
    subst hz2
    have hnc : (2 : Fin 5) ∉ mBiasConfPath.nonColliders := by
      simp [mBiasConfPath]
    exact hnc hz
  · have hc : mBiasConfPath.colliders = [2] := by
      simp [mBiasConfPath]
    rw [hc, List.mem_singleton] at hz
    subst hz
    exact mBiasDAG.subset_ancestorSet {2} rfl

/-- In `mBiasDAG`, `{2}` is an adjustment set that is not sufficient for `0` and `1`, witnessing
that confounding-path blocking and sufficient adjustment sets are not monotone under expanding the
conditioning set (`∅ ⊆ {2}`). -/
theorem not_isSufficientAdjustmentSet_mBiasDAG_singleton :
    ¬ IsSufficientAdjustmentSet mBiasDAG 0 1 {2} := by
  rw [isSufficientAdjustmentSet_iff, not_and]
  exact fun _ ↦ not_not.mpr hasConfPathConn_mBiasDAG_singleton

end MonotonicityAndMBias

section SymmetricBackDoorCriterion
variable {V : Type*}

/-- Every collider-free walk `w : G.Walk u v` without a terminal arrowhead (`w.hasTermHead = false`)
is reverse-directed (`w.IsReverseDirected`). -/
theorem isReverseDirected_of_isColliderFree_of_hasTermHead_eq_false {G : DirectedMixedGraph V}
    {u v : V} {w : G.Walk u v} (hcf : w.IsColliderFree) (hterm : w.hasTermHead = false) :
    w.IsReverseDirected := by
  induction w with
  | nil => exact Walk.isReverseDirected_nil
  | cons s q ih =>
    have hs_term : s.hasTermHead = false := by
      cases hs : s.hasTermHead
      · rfl
      · have htrue := hasTermHead_cons_of_isColliderFree_of_hasTermHead hcf hs
        rw [hterm] at htrue
        exact Bool.noConfusion htrue
    have hs_bwd : s.IsBwd := Step.hasTermHead_eq_false_iff.mp hs_term
    refine Walk.isReverseDirected_cons.mpr ⟨hs_bwd, ?_⟩
    cases q with
    | nil => exact Walk.isReverseDirected_nil
    | cons s₂ r =>
      rw [Walk.hasTermHead_cons_cons] at hterm
      simp only [Walk.isColliderFree_iff, Walk.colliders_cons_cons, hs_term, Bool.false_and] at hcf
      exact ih (Walk.isColliderFree_iff.mpr hcf) hterm

/-- A positive-length collider-free walk `w : G.Walk u v` with `w.hasTermHead = false` witnesses
that `u` is a strict descendant of `v` (`u ∈ G.strictDescendants v`). -/
theorem mem_strictDescendants_of_isColliderFree_of_hasTermHead_eq_false {G : DirectedMixedGraph V}
    {u v : V} {w : G.Walk u v} (hl : 0 < w.length) (hcf : w.IsColliderFree)
    (hterm : w.hasTermHead = false) : u ∈ G.strictDescendants v := by
  have hrev : w.IsReverseDirected :=
    isReverseDirected_of_isColliderFree_of_hasTermHead_eq_false hcf hterm
  have hdir : w.reverse.IsDirected := Walk.isDirected_reverse_iff.mpr hrev
  exact mem_strictDescendants_iff.mpr (hdir.transGen (by simpa using hl))

private lemma exists_last_collider_split {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hne : p.colliders ≠ []) :
    ∃ (c : V) (p₁ : G.Walk u c) (p₂ : G.Walk c v),
      c ∈ p.colliders ∧ 0 < p₁.length ∧ 0 < p₂.length ∧ p = p₁.append p₂ ∧ p₂.IsColliderFree := by
  induction p with
  | nil => simp at hne
  | @cons _ m _ s₁ q ih =>
    cases q with
    | nil => simp at hne
    | cons s₂ r =>
      by_cases hq_col : (Walk.cons s₂ r).colliders = []
      · have hcol : (s₁.hasTermHead && s₂.hasInitHead) = true := by
          rw [Walk.colliders_cons_cons, hq_col] at hne
          cases h : s₁.hasTermHead && s₂.hasInitHead
          · simp [h] at hne
          · rfl
        refine ⟨m, Walk.single s₁, Walk.cons s₂ r, ?_, by simp, by simp, by simp,
          Walk.isColliderFree_iff.mpr hq_col⟩
        rw [Walk.colliders_cons_cons, hcol]
        simp
      · obtain ⟨c, q₁, p₂, hc_mem, _, hp₂_pos, hq_eq, hp₂_cf⟩ := ih hq_col
        refine ⟨c, Walk.cons s₁ q₁, p₂, ?_, by simp, hp₂_pos, by simp [hq_eq], hp₂_cf⟩
        rw [Walk.colliders_cons_cons]
        split_ifs
        · exact List.mem_cons_of_mem _ hc_mem
        · exact hc_mem

private lemma strictDescendants_subset_of_mem_strictDescendants {G : DirectedMixedGraph V}
    {X Y : V} (hXY : Y ∈ G.strictDescendants X) :
    G.strictDescendants Y ⊆ G.strictDescendants X := by
  intro z hz
  exact mem_strictDescendants_iff.mpr
    ((mem_strictDescendants_iff.mp hXY).trans (mem_strictDescendants_iff.mp hz))

/-- When `Y ∈ G.strictDescendants X`, `G.strictDescendants Y ⊆ G.strictDescendants X`, so the
symmetric adjustment-set descendant condition reduces to `Disjoint S (G.strictDescendants X)`. -/
theorem isAdjustmentSet_iff_of_mem_strictDescendants {G : DirectedMixedGraph V} {X Y : V}
    (hXY : Y ∈ G.strictDescendants X) {S : Set V} :
    IsAdjustmentSet G X Y S ↔ S ⊆ ({X, Y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants X) := by
  rw [isAdjustmentSet_iff]
  refine ⟨fun ⟨hsub, hdX, _⟩ ↦ ⟨hsub, hdX⟩, fun ⟨hsub, hdX⟩ ↦ ⟨hsub, hdX, ?_⟩⟩
  exact hdX.mono_right (strictDescendants_subset_of_mem_strictDescendants hXY)

/-- When `HasDirectedConn G X Y ∅` holds, `IsAdjustmentSet G X Y S` reduces to avoiding `{X, Y}`
and `G.strictDescendants X`. -/
theorem isAdjustmentSet_iff_of_hasDirectedConn {G : DirectedMixedGraph V} {X Y : V}
    (hXY : HasDirectedConn G X Y ∅) {S : Set V} :
    IsAdjustmentSet G X Y S ↔ S ⊆ ({X, Y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants X) :=
  isAdjustmentSet_iff_of_mem_strictDescendants hXY.mem_strictDescendants

/-- Symmetric back-door criterion in pathwise form under `Y ∈ G.strictDescendants X`: on an ADMG
`G`, `S` is a sufficient adjustment set for `X` and `Y` if and only if `S` satisfies the pairwise
back-door criterion `G.IsPairBackDoorSet X Y S`. -/
theorem thm1_symmetric_backDoor_iff_isPairBackDoorSet_of_mem_strictDescendants
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hXY : Y ∈ G.strictDescendants X)
    {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ G.IsPairBackDoorSet X Y S := by
  rw [isSufficientAdjustmentSet_iff, isAdjustmentSet_iff_of_mem_strictDescendants hXY,
    isPairBackDoorSet_iff]
  refine ⟨fun ⟨⟨hsub, hdX⟩, hnconf⟩ ↦ ⟨hsub, hdX, ?_⟩,
    fun ⟨hsub, hdX, hnobd⟩ ↦ ⟨⟨hsub, hdX⟩, ?_⟩⟩
  · rintro ⟨p, hl, hp, hinit, hunb⟩
    have hdY : Disjoint S (G.strictDescendants Y) :=
      hdX.mono_right (strictDescendants_subset_of_mem_strictDescendants hXY)
    have hterm : p.hasTermHead = false := by
      cases ht : p.hasTermHead
      · rfl
      · refine (hnconf (hasConfPathConn_iff.mpr ⟨p, ?_⟩)).elim
        exact mem_unblockedConfoundingPaths_iff.mpr
          ⟨mem_confoundingPaths_iff.mpr ⟨hl, hp, hinit, ht⟩, hunb⟩
    by_cases hp_col : p.colliders = []
    · have hYX : X ∈ G.strictDescendants Y :=
        mem_strictDescendants_of_isColliderFree_of_hasTermHead_eq_false hl
          (Walk.isColliderFree_iff.mpr hp_col) hterm
      exact isADMG_iff_forall_not_transGen.mp hG X
        ((mem_strictDescendants_iff.mp hXY).trans (mem_strictDescendants_iff.mp hYX))
    · obtain ⟨c, p₁, p₂, hc_col, _, hp₂_pos, hp_eq, hp₂_cf⟩ := exists_last_collider_split hp_col
      have hp₂_term : p₂.hasTermHead = false := by
        rw [← Walk.hasTermHead_append_of_length_pos p₁ hp₂_pos, ← hp_eq]
        exact hterm
      have hc_descY : c ∈ G.strictDescendants Y :=
        mem_strictDescendants_of_isColliderFree_of_hasTermHead_eq_false hp₂_pos hp₂_cf hp₂_term
      have hc_ancS : c ∈ G.ancestorSet S := (Walk.isAncestrallyUnblocked_iff.mp hunb).2 c hc_col
      obtain ⟨s, hs, hcs⟩ := mem_ancestorSet_iff_reflTransGen.mp hc_ancS
      have hs_descY : s ∈ G.strictDescendants Y := by
        rcases reflTransGen_iff_eq_or_transGen.mp hcs with rfl | hcs'
        · exact hc_descY
        · exact mem_strictDescendants_iff.mpr ((mem_strictDescendants_iff.mp hc_descY).trans hcs')
      exact disjoint_left.mp hdY hs hs_descY
  · rw [hasConfPathConn_iff]
    rintro ⟨p, hp_mem⟩
    rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hp_mem
    obtain ⟨⟨hl, hp, hinit, _⟩, hunb⟩ := hp_mem
    exact hnobd ⟨p, hl, hp, hinit, hunb⟩

/-- Symmetric back-door criterion in pathwise form: on an ADMG `G`, if there is a directed path
from `X` to `Y` (`HasDirectedConn G X Y ∅`), then `S` is a sufficient adjustment set for `X` and
`Y` if and only if `S` satisfies `G.IsPairBackDoorSet X Y S`. -/
theorem thm1_symmetric_backDoor_iff_isPairBackDoorSet {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} (hXY : HasDirectedConn G X Y ∅) {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ G.IsPairBackDoorSet X Y S :=
  thm1_symmetric_backDoor_iff_isPairBackDoorSet_of_mem_strictDescendants hG
    hXY.mem_strictDescendants

/-- Symmetric back-door criterion in surgical $m$-separation form under `Y ∈ G.strictDescendants X`:
on an ADMG `G`, `IsSufficientAdjustmentSet G X Y S` holds iff `Y ∉ S` and `G.IsBackDoorSet {X} {Y}
S` holds. -/
theorem thm1_symmetric_backDoor_iff_isBackDoorSet_of_mem_strictDescendants
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hXY : Y ∈ G.strictDescendants X)
    {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ Y ∉ S ∧ G.IsBackDoorSet {X} {Y} S := by
  have hne : X ≠ Y := by
    rintro rfl
    exact isADMG_iff_forall_not_transGen.mp hG X (mem_strictDescendants_iff.mp hXY)
  rw [thm1_symmetric_backDoor_iff_isPairBackDoorSet_of_mem_strictDescendants hG hXY,
    hG.isPairBackDoorSet_iff_isBackDoorSet hne]

/-- Symmetric back-door criterion in surgical $m$-separation form: on an ADMG `G`, if
`HasDirectedConn G X Y ∅` holds, then `IsSufficientAdjustmentSet G X Y S` holds iff `Y ∉ S` and
`G.IsBackDoorSet {X} {Y} S` holds. -/
theorem thm1_symmetric_backDoor_iff_isBackDoorSet {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} (hXY : HasDirectedConn G X Y ∅) {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ Y ∉ S ∧ G.IsBackDoorSet {X} {Y} S :=
  thm1_symmetric_backDoor_iff_isBackDoorSet_of_mem_strictDescendants hG hXY.mem_strictDescendants

/-- Because `IsSufficientAdjustmentSet G X Y S` is symmetric in `X` and `Y`, when the causal
direction is reversed (`HasDirectedConn G Y X ∅` on an ADMG `G`), `IsSufficientAdjustmentSet G X Y
S` coincides with the back-door criterion `G.IsPairBackDoorSet Y X S` from `Y` to `X`. -/
theorem thm1_symmetric_backDoor_iff_isPairBackDoorSet_reverse {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {X Y : V} (hYX : HasDirectedConn G Y X ∅) {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ G.IsPairBackDoorSet Y X S := by
  rw [isSufficientAdjustmentSet_comm, thm1_symmetric_backDoor_iff_isPairBackDoorSet hG hYX]

/-- Reversed-orientation surgical back-door equivalence: when `HasDirectedConn G Y X ∅` holds on an
ADMG `G`, `IsSufficientAdjustmentSet G X Y S` holds iff `X ∉ S` and `G.IsBackDoorSet {Y} {X} S`
holds. -/
theorem thm1_symmetric_backDoor_iff_isBackDoorSet_reverse {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {X Y : V} (hYX : HasDirectedConn G Y X ∅) {S : Set V} :
    IsSufficientAdjustmentSet G X Y S ↔ X ∉ S ∧ G.IsBackDoorSet {Y} {X} S := by
  rw [isSufficientAdjustmentSet_comm, thm1_symmetric_backDoor_iff_isBackDoorSet hG hYX]

/-- The two-vertex reverse-edge DAG $1 \to 0$ (`Y \to X`) on `Fin 2`, witnessing sharpness of the
directed-path hypothesis `HasDirectedConn G X Y ∅` in the symmetric back-door equivalence and
asymmetry of `IsPairBackDoorSet`. -/
def reverseEdgeDAG : DirectedMixedGraph (Fin 2) where
  directed := ⟨fun u v ↦ u = 1 ∧ v = 0⟩
  bidirected := ⊥

lemma reverseEdgeDAG_def : reverseEdgeDAG = ⟨⟨fun u v ↦ u = 1 ∧ v = 0⟩, ⊥⟩ := by rfl

@[simp, grind =] theorem reverseEdgeDAG_directed_adj (u v : Fin 2) :
    reverseEdgeDAG.directed.Adj u v ↔ u = 1 ∧ v = 0 := by rfl

@[simp, grind =] theorem reverseEdgeDAG_bidirected : reverseEdgeDAG.bidirected = ⊥ := by rfl

/-- `reverseEdgeDAG` is a DAG. -/
theorem isDAG_reverseEdgeDAG : reverseEdgeDAG.IsDAG := by
  rw [isDAG_iff]
  refine ⟨isADMG_iff_forall_not_transGen.mpr fun v hv ↦ ?_, by rfl⟩
  have hgt : ∀ {a b : Fin 2}, TransGen reverseEdgeDAG.directed.Adj a b → b < a := by
    intro a b ht
    induction ht with
    | single hadj => rcases hadj with ⟨rfl, rfl⟩; decide
    | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩; exact (by decide : (0 : Fin 2) < 1).trans ih
  exact lt_irrefl v (hgt hv)

/-- `reverseEdgeDAG` is an ADMG. -/
theorem isADMG_reverseEdgeDAG : reverseEdgeDAG.IsADMG := isDAG_reverseEdgeDAG.isADMG

/-- In `reverseEdgeDAG` ($1 \to 0$), there is no directed path from `0` to `1`. -/
theorem not_hasDirectedConn_reverseEdgeDAG : ¬ HasDirectedConn reverseEdgeDAG 0 1 ∅ := by
  intro h
  have hdesc := mem_strictDescendants_iff.mp h.mem_strictDescendants
  obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp hdesc
  rcases (reverseEdgeDAG_directed_adj 0 w).mp hadj with ⟨h0, _⟩
  exact absurd h0 (by decide)

private lemma hasTermHead_eq_false_reverseEdgeDAG_of_eq_one {u w : Fin 2}
    (p : reverseEdgeDAG.Walk u w) (hw : w = 1) : p.hasTermHead = false := by
  induction p with
  | nil => simp
  | cons s q ih =>
    cases q with
    | nil =>
      subst hw
      rw [Walk.hasTermHead_cons_nil]
      cases s with
      | fwd h =>
        rcases (reverseEdgeDAG_directed_adj _ 1).mp h with ⟨_, h1⟩
        exact absurd h1 (by decide)
      | bwd _ => simp
      | bidir h => simp at h
    | cons s₂ r =>
      rw [Walk.hasTermHead_cons_cons]
      exact ih hw

/-- In `reverseEdgeDAG` ($1 \to 0$), `∅` is a sufficient adjustment set for `0` and `1` because no
path carries an arrowhead into `1`. -/
theorem isSufficientAdjustmentSet_reverseEdgeDAG_empty :
    IsSufficientAdjustmentSet reverseEdgeDAG 0 1 ∅ := by
  rw [isSufficientAdjustmentSet_iff]
  refine ⟨isAdjustmentSet_empty reverseEdgeDAG 0 1, ?_⟩
  rw [hasConfPathConn_iff]
  rintro ⟨p, hp⟩
  rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hp
  have hfalse := hasTermHead_eq_false_reverseEdgeDAG_of_eq_one p rfl
  rw [hp.1.2.2.2] at hfalse
  exact Bool.noConfusion hfalse

/-- In `reverseEdgeDAG` ($1 \to 0$), `∅` fails `IsPairBackDoorSet 0 1 ∅` because $0 \leftarrow 1$
is an ancestrally unblocked back-door path starting with an arrowhead into `0`. -/
theorem not_isPairBackDoorSet_reverseEdgeDAG_empty :
    ¬ reverseEdgeDAG.IsPairBackDoorSet 0 1 ∅ := by
  rw [isPairBackDoorSet_iff]
  rintro ⟨_, _, hnobd⟩
  let p : reverseEdgeDAG.Walk 0 1 :=
    .single (.bwd ((reverseEdgeDAG_directed_adj 1 0).mpr ⟨rfl, rfl⟩))
  exact hnobd ⟨p, by simp [p], by simp [p], by simp [p], Walk.isAncestrallyUnblocked_cons_nil _⟩

/-- In `reverseEdgeDAG` ($1 \to 0$), `∅` also fails the surgical back-door criterion
`IsBackDoorSet {0} {1} ∅`. -/
theorem not_isBackDoorSet_reverseEdgeDAG_empty :
    ¬ reverseEdgeDAG.IsBackDoorSet {0} {1} ∅ := by
  intro hbd
  exact not_isPairBackDoorSet_reverseEdgeDAG_empty
    ((isADMG_reverseEdgeDAG.isPairBackDoorSet_iff_isBackDoorSet (by decide)).mpr ⟨by simp, hbd⟩)

/-- In the causal direction $1 \to 0$ (`HasDirectedConn reverseEdgeDAG 1 0 ∅`), `∅` satisfies
`IsPairBackDoorSet 1 0 ∅`, illustrating both the asymmetry of `IsPairBackDoorSet` and the
reversed-orientation symmetric back-door equivalence. -/
theorem isPairBackDoorSet_reverseEdgeDAG_symm_empty :
    reverseEdgeDAG.IsPairBackDoorSet 1 0 ∅ := by
  have h10 : HasDirectedConn reverseEdgeDAG 1 0 ∅ :=
    (hasDirectedConn_empty_iff_mem_strictDescendants isADMG_reverseEdgeDAG).mpr
      (mem_strictDescendants_iff.mpr (.single ((reverseEdgeDAG_directed_adj 1 0).mpr ⟨rfl, rfl⟩)))
  exact (thm1_symmetric_backDoor_iff_isPairBackDoorSet_reverse isADMG_reverseEdgeDAG h10).mp
    isSufficientAdjustmentSet_reverseEdgeDAG_empty

end SymmetricBackDoorCriterion

end Papers.arxiv_2309_06053
