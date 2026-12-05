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
public import Papers.arxiv_2309_06053.GraphExpansion

/-!
# Erratum 2, Repaired Theorem 4, and Section 5.3 Min-Cut Priority

This module formalizes **Erratum 2** (`erratum2ADMG_H` and `erratum2ADMG_K''`), the repaired
soundness and completeness theorems (`thm4_soundness_repaired`, `thm4_completeness_repaired`,
`Theorem 4` `thm:alg`), and the Section 5.3 `minCut` priority analysis for `arXiv:2309.06053`
(*Confounder selection via iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- `allMinimalPrimarySets`, `allMinimalTargetPrimarySets`, `prioritySelectEdge`,
- `erratum2ADMG_H`, `erratum2_refute_H`, `erratum2ADMG_K''`, `erratum2_refute_K''`,
- `thm4_soundness_repaired_rec`, `thm4_soundness_repaired`, `thm4_completeness_repaired_rec`,
  `thm4_completeness_repaired`, `thm4_allMinimalTargetPrimarySets`,
- `minCut`, `minCut_eq_top_iff`, `minCut_eq_zero_iff`, `minCut_eq_zero_iff_of_disjoint`,
  `minCut_pos_and_lt_top_iff`, `exists_edge_on_minCut`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Explicit `FindPrimary` enumerations and Erratum 2 refutations -/

section Erratum2Disproofs

/-- Explicit enumeration of all minimal primary adjustment sets for `(A, B)` relative to `S'` in
`G`. -/
noncomputable def allMinimalPrimarySets {V : Type*} [Fintype V]
    (G : DirectedMixedGraph V) (A B : V) (S' : Finset V) : List (Finset V) :=
  (@Finset.filter (Finset V) (fun C : Finset V ↦ IsMinimalPrimaryAdjustmentSet G A B (S' : Set V)
    (C : Set V)) (Classical.decPred _) Finset.univ).toList
lemma allMinimalPrimarySets_def {V : Type*} [Fintype V]
    (G : DirectedMixedGraph V) (A B : V) (S' : Finset V) : allMinimalPrimarySets G A B S' =
      (@Finset.filter (Finset V) (fun C : Finset V ↦ IsMinimalPrimaryAdjustmentSet G A B
        (S' : Set V) (C : Set V)) (Classical.decPred _) Finset.univ).toList := by rfl
@[simp, grind =] theorem mem_allMinimalPrimarySets_iff {V : Type*} [Fintype V]
    {G : DirectedMixedGraph V} {A B : V} {S' C : Finset V} :
    C ∈ allMinimalPrimarySets G A B S' ↔
      IsMinimalPrimaryAdjustmentSet G A B (S' : Set V) (C : Set V) := by
  classical
  simp [allMinimalPrimarySets]

/-- Explicit enumeration of all minimal target-admissible primary adjustment sets for `(A, B)`
relative to `S'` with respect to target `(X, Y)` in `G`. -/
noncomputable def allMinimalTargetPrimarySets {V : Type*} [Fintype V]
    (G : DirectedMixedGraph V) (X Y A B : V) (S' : Finset V) : List (Finset V) :=
  (@Finset.filter (Finset V) (fun C : Finset V ↦
    IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
    (Classical.decPred _) Finset.univ).toList
lemma allMinimalTargetPrimarySets_def {V : Type*} [Fintype V]
    (G : DirectedMixedGraph V) (X Y A B : V) (S' : Finset V) :
    allMinimalTargetPrimarySets G X Y A B S' = (@Finset.filter (Finset V) (fun C : Finset V ↦
      IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
      (Classical.decPred _) Finset.univ).toList := by rfl
@[simp, grind =] theorem mem_allMinimalTargetPrimarySets_iff {V : Type*} [Fintype V]
    {G : DirectedMixedGraph V} {X Y A B : V} {S' C : Finset V} :
    C ∈ allMinimalTargetPrimarySets G X Y A B S' ↔
      IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V) := by
  classical
  simp [allMinimalTargetPrimarySets]

/-- Priority-ordered computable `selectEdge` on `Fin n` trying pairs in `prefs` before falling
back to all ordered pairs in `Fin n × Fin n`. -/
def prioritySelectEdge {n : ℕ} (prefs : List (Fin n × Fin n)) (X Y : Fin n)
    (st : ExpansionState (Fin n)) (_ : (uncertainEdges X Y st).Nonempty) : Fin n × Fin n :=
  let allPairs :=
    prefs ++ (List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)
  (allPairs.find? fun p ↦ decide (s(p.1, p.2) ∈ uncertainEdges X Y st)).getD (X, Y)

theorem prioritySelectEdge_spec {n : ℕ} (prefs : List (Fin n × Fin n)) (X Y : Fin n)
    (st : ExpansionState (Fin n)) (h : (uncertainEdges X Y st).Nonempty) :
    s((prioritySelectEdge prefs X Y st h).1, (prioritySelectEdge prefs X Y st h).2) ∈
      uncertainEdges X Y st := by
  let allPairs :=
    prefs ++ (List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)
  obtain ⟨e, he⟩ := h; rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
  dsimp only [prioritySelectEdge]
  cases hres : allPairs.find? fun p ↦ decide (s(p.1, p.2) ∈ uncertainEdges X Y st) with
  | none =>
    exact absurd (decide_eq_true he) (List.find?_eq_none.mp hres (u, v) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr
        ⟨v, List.mem_finRange v, rfl⟩⟩)))
  | some q =>
    have hq : decide (s(q.1, q.2) ∈ uncertainEdges X Y st) = true :=
      List.find?_some (p := fun p : Fin n × Fin n ↦ decide (s(p.1, p.2) ∈ uncertainEdges X Y st))
        hres
    simpa using of_decide_eq_true hq

private lemma prioritySelectEdge_eq_of_mem_head {n : ℕ} {a : Fin n × Fin n}
    {prefs : List (Fin n × Fin n)} {X Y : Fin n} {st : ExpansionState (Fin n)}
    {h : (uncertainEdges X Y st).Nonempty} (ha : s(a.1, a.2) ∈ uncertainEdges X Y st) :
    prioritySelectEdge (a :: prefs) X Y st h = a := by
  dsimp only [prioritySelectEdge]
  rw [List.cons_append, List.find?_cons_of_pos (p := fun p : Fin n × Fin n ↦
    decide (s(p.1, p.2) ∈ uncertainEdges X Y st)) (decide_eq_true ha)]; rfl

private lemma prioritySelectEdge_cons_of_notMem {n : ℕ} {a : Fin n × Fin n}
    {prefs : List (Fin n × Fin n)} {X Y : Fin n} {st : ExpansionState (Fin n)}
    {h : (uncertainEdges X Y st).Nonempty} (ha : s(a.1, a.2) ∉ uncertainEdges X Y st) :
    prioritySelectEdge (a :: prefs) X Y st h = prioritySelectEdge prefs X Y st h := by
  dsimp only [prioritySelectEdge]
  rw [List.cons_append, List.find?_cons_of_neg (p := fun p : Fin n × Fin n ↦
    decide (s(p.1, p.2) ∈ uncertainEdges X Y st)) (by simp [ha])]

private lemma rank_lt_of_transGen {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) {a b : V}
    (ht : TransGen G.directed.Adj a b) : r a < r b := by
  induction ht with | single h => exact hstep _ _ h | tail _ h ih => exact ih.trans (hstep _ _ h)

private lemma isADMG_of_rank_lt {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) : G.IsADMG :=
  isADMG_iff_forall_not_transGen.mpr fun v hv ↦ lt_irrefl (r v) (rank_lt_of_transGen r hstep hv)

private lemma not_mem_strictDescendants_of_rank {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) {u v : V} (hle : r v ≤ r u) :
    v ∉ G.strictDescendants u := fun hv ↦
  absurd (rank_lt_of_transGen r hstep (mem_strictDescendants_iff.mp hv)) (not_lt.mpr hle)

private lemma hasConfArcConn_bidir_fwd {V : Type*} {G : DirectedMixedGraph V} (u m v : V)
    {C : Set V} (h1 : G.bidirected.Adj u m) (h2 : G.directed.Adj m v) (hum : u ≠ m) (hmv : m ≠ v)
    (huv : u ≠ v) (hmC : m ∉ C) : HasConfArcConn G u v C := by
  let p : G.Walk u v := .cons (.bidir h1) (.single (.fwd h2))
  exact hasConfArcConn_iff.mpr ⟨p, mem_unblockedConfoundingArcs_iff.mpr
    ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p, hum, hmv, huv]),
      by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
      Walk.isAncestrallyUnblocked_iff.mpr ⟨by simp [p, hmC], by simp [p]⟩⟩⟩

private lemma minPrim_eq_singleton_of_sub {V : Type*} {G : DirectedMixedGraph V} {A B z : V}
    {C : Finset V} (hmin : IsMinimalPrimaryAdjustmentSet G A B (∅ : Set V) (C : Set V))
    (hsub : C ⊆ {z}) (hconn : HasConfArcConn G A B ∅) : C = {z} := by
  classical
  by_contra hne
  have hCe : (C : Set V) = ∅ := Set.ssubset_singleton_iff.mp ⟨fun _ hx ↦ by simpa using hsub hx,
    fun h ↦ hne (Finset.Subset.antisymm hsub fun x hx ↦ by simpa using h (by simpa using hx))⟩
  have hfail := (isPrimaryAdjustmentSet_iff.mp (isMinimalPrimaryAdjustmentSet_iff.mp hmin).1).2
  rw [empty_union, hCe] at hfail; exact hfail hconn

private lemma not_byGraph_reachable_of_B_y_empty {V : Type*} [DecidableEq V] {X Y : V}
    (hne : X ≠ Y) {st : ExpansionState V} (hby : st.B_y = ∅) :
    ¬ (byGraph X Y st).Reachable X Y := by
  rintro ⟨w⟩; cases w with | nil => exact hne rfl | @cons _ _ _ h _ => simp [hby] at h

private lemma not_unblockedPairGraph_reachable_of_Y_blocked {V : Type*} [DecidableEq V] {X Y : V}
    (hne : X ≠ Y) {st : ExpansionState V}
    (hblk : ∀ u ∈ SBar X Y st, u ≠ Y → s(u, Y) ∈ st.B_n) :
    ¬ (unblockedPairGraph X Y st).Reachable X Y := by
  rintro ⟨w⟩; cases w.reverse with
  | nil => exact hne rfl
  | @cons _ u _ hadj _ =>
    obtain ⟨hnu, _, hu, hbn⟩ := unblockedPairGraph_adj.mp hadj
    exact hbn (by simpa [Sym2.eq_swap] using hblk u hu hnu.symm)

private lemma mem_graphExpandRecLiteral_of_Y_blocked {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : V} {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (findPrimary : V → V → Finset V → List (Finset V)) {S : Finset V} {B_n : Finset (Sym2 V)}
    (hne : X ≠ Y) (hblk : ∀ u ∈ SBar X Y ⟨S, ∅, B_n⟩, u ≠ Y → s(u, Y) ∈ B_n) :
    S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary ⟨S, ∅, B_n⟩ :=
  (mem_graphExpandRecLiteral_iff hSelect).mpr ⟨not_byGraph_reachable_of_B_y_empty hne rfl,
    .inl ⟨not_unblockedPairGraph_reachable_of_Y_blocked hne hblk, rfl⟩⟩

private lemma mem_graphExpandRecLiteral_step {V : Type*} [Fintype V] [DecidableEq V] {X Y : V}
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)} {st : ExpansionState V} {S : Finset V}
    {A B : V} (hnby : ¬ (byGraph X Y st).Reachable X Y)
    (hunb : (unblockedPairGraph X Y st).Reachable X Y) (he : ∀ h, selectEdge st h = (A, B)) :
    S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary st ↔
      let L := findPrimary A B ((st.S.erase A).erase B)
      if (∅ : Finset V) ∈ L then S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
        ⟨st.S, st.B_y, insert s(A, B) st.B_n⟩
      else (∃ C ∈ L, S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
          ⟨st.S ∪ C, st.B_y, insert s(A, B) st.B_n⟩) ∨
        S ∈ graphExpandRecLiteral X Y selectEdge hSelect findPrimary
          ⟨st.S, insert s(A, B) st.B_y, st.B_n⟩ := by
  rw [mem_graphExpandRecLiteral_iff hSelect]
  have hne := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
    hnby hunb
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hnby, .inr ⟨hne, hunb, ?_⟩⟩⟩
  · rcases h with ⟨h', _⟩ | ⟨h₀, _, hrec⟩
    · exact (h' hunb).elim
    · dsimp only at hrec ⊢; rwa [he h₀] at hrec
  · dsimp only at h ⊢; rwa [he hne]

private lemma not_minPrim_of_bidir {V : Type*} {G : DirectedMixedGraph V} {A B : V}
    (hbi : G.bidirected.Adj A B) (S' C : Set V) :
    ¬ IsMinimalPrimaryAdjustmentSet G A B S' C := fun hmin ↦
  (isPrimaryAdjustmentSet_iff.mp (isMinimalPrimaryAdjustmentSet_iff.mp hmin).1).2
    (hasConfArcConn_iff.mpr ⟨.single (.bidir hbi), mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr hbi.ne, by simp, by simp,
        Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩)

private lemma erratum2_confPath_zero_one {V : Type*} {G : DirectedMixedGraph V} {v₀ v₁ v₂ : V}
    (h12 : v₁ ≠ v₂) (h_in0 : ∀ m, ¬ G.directed.Adj m v₀)
    (h_bi0 : ∀ m, G.bidirected.Adj v₀ m ↔ m = v₂) (h_dir2 : ∀ m, G.directed.Adj v₂ m ↔ m = v₁)
    (h_in2 : ∀ m, ¬ G.directed.Adj m v₂) (h_bi2 : ∀ m, G.bidirected.Adj v₂ m ↔ m = v₀)
    {p : G.Walk v₀ v₁} (hp : p ∈ confoundingPaths G v₀ v₁) : v₂ ∈ p.nonColliders := by
  obtain ⟨hlen, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | nil => simp at hlen | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with | fwd _ => simp at hinit | bwd h₁ => exact (h_in0 _ h₁).elim | bidir h₁ =>
      obtain rfl : m₁ = v₂ := (h_bi0 _).mp h₁
      cases q with | nil => exact (h12 rfl).elim | @cons _ m₂ _ s₂ r =>
        cases s₂ with
        | fwd h₂ => obtain rfl : m₂ = v₁ := (h_dir2 _).mp h₂; simp
        | bwd h₂ => exact (h_in2 _ h₂).elim
        | bidir h₂ =>
          obtain rfl : m₂ = v₀ := (h_bi2 _).mp h₂
          rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
          exact (hp_path.1 (by simp)).elim

private lemma erratum2_minSuff_and_minPrim {V : Type*} {G : DirectedMixedGraph V} {v₀ v₁ v₂ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hbi : G.bidirected.Adj v₀ v₂) (hdir : G.directed.Adj v₂ v₁)
    (h_nd0 : v₂ ∉ G.strictDescendants v₀) (h_sd1 : ∀ z, z ∉ G.strictDescendants v₁)
    (hcp : ∀ p ∈ confoundingPaths G v₀ v₁, v₂ ∈ p.nonColliders)
    (h_only : ∀ x : V, x ≠ v₀ → x ≠ v₁ → x ∉ G.strictDescendants v₀ → x = v₂) :
    IsMinimalSufficientAdjustmentSet G v₀ v₁ {v₂} ∧ ∀ C : Finset V,
      IsMinimalPrimaryAdjustmentSet G v₀ v₁ (∅ : Set V) (C : Set V) ↔ C = {v₂} := by
  have hconn := hasConfArcConn_bidir_fwd v₀ v₂ v₁ hbi hdir h02 h12.symm h01 (Set.notMem_empty v₂)
  have hsuff : IsMinimalSufficientAdjustmentSet G v₀ v₁ {v₂} := by
    rw [isMinimalSufficientAdjustmentSet_iff, isSufficientAdjustmentSet_iff, isAdjustmentSet_iff,
      hasConfPathConn_iff]
    refine ⟨⟨⟨fun z hz h01' ↦ by
        rcases mem_singleton_iff.mp hz with rfl
        rcases h01' with h0 | h1 <;> [exact h02 h0.symm; exact h12 (mem_singleton_iff.mp h1).symm],
        disjoint_left.mpr fun z hz ↦ (mem_singleton_iff.mp hz) ▸ h_nd0,
        disjoint_left.mpr fun z _ ↦ h_sd1 z⟩, ?_⟩, fun S' hS' hS'_suff ↦ ?_⟩
    · rintro ⟨p, hp⟩; obtain ⟨hp_cp, hunb⟩ := mem_unblockedConfoundingPaths_iff.mp hp
      exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 v₂ (hcp p hp_cp) rfl
    · obtain rfl := Set.ssubset_singleton_iff.mp hS'
      exact (isSufficientAdjustmentSet_iff.mp hS'_suff).2 hconn.to_hasConfPathConn
  refine ⟨hsuff, fun C ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have hadj := (isPrimaryAdjustmentSet_iff.mp (isMinimalPrimaryAdjustmentSet_iff.mp hmin).1).1
    refine minPrim_eq_singleton_of_sub hmin (fun x hx ↦ Finset.mem_singleton.mpr ?_) hconn
    have hx01 : x ≠ v₀ ∧ x ≠ v₁ := by
      simpa [Set.mem_compl_iff] using (isAdjustmentSet_iff.mp hadj).1 hx
    exact h_only x hx01.1 hx01.2 (disjoint_left.mp (isAdjustmentSet_iff.mp hadj).2.1 hx)
  · rintro rfl; refine isMinimalPrimaryAdjustmentSet_iff.mpr ⟨by simpa using
      (isMinimalSufficientAdjustmentSet_iff.mp hsuff).1.isPrimaryAdjustmentSet_empty,
      fun C' hC' hprim ↦ ?_⟩
    rw [Finset.coe_singleton, Set.ssubset_singleton_iff] at hC'; subst hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hprim).2; rw [empty_union] at hfail
    exact hfail hconn

private lemma erratum2_hL1_of_hasConfArcConn {V : Type*} [Fintype V]
    {G : DirectedMixedGraph V} {v₁ v₂ : V} (hconn : HasConfArcConn G v₂ v₁ ∅) :
    ∀ C ∈ allMinimalPrimarySets G v₂ v₁ ∅, ∃ x ∈ C, x ≠ v₂ := by
  intro C hC; rw [mem_allMinimalPrimarySets_iff] at hC
  have hprim := (isMinimalPrimaryAdjustmentSet_iff.mp hC).1
  obtain ⟨x, hx⟩ : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    have hfail := (isPrimaryAdjustmentSet_iff.mp hprim).2
    rw [h0, Finset.coe_empty, empty_union] at hfail; exact hfail hconn
  exact ⟨x, hx, fun h2 ↦ (isAdjustmentSet_iff.mp (isPrimaryAdjustmentSet_iff.mp hprim).1).1
    (h2 ▸ hx) (by simp)⟩

private lemma graphExpandRecLiteral_st4_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedMixedGraph V) (v₀ v₁ v₂ : V)
    (sel : (st : ExpansionState V) → (uncertainEdges v₀ v₁ st).Nonempty → V × V)
    (hSel : ∀ st h, s((sel st h).1, (sel st h).2) ∈ uncertainEdges v₀ v₁ st)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) (hbi : G.bidirected.Adj v₀ v₂) :
    ∀ S, S ∉ graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G)
      ⟨{v₂}, {s(v₂, v₁)}, {s(v₀, v₁)}⟩ := by
  intro S hS; let st₄ : ExpansionState V := ⟨{v₂}, {s(v₂, v₁)}, {s(v₀, v₁)}⟩
  rw [mem_graphExpandRecLiteral_iff hSel] at hS
  rcases hS with ⟨_, ⟨hn_unb4, _⟩ | ⟨h4, _, hrec⟩⟩
  · exact hn_unb4 ((SimpleGraph.Adj.reachable (unblockedPairGraph_adj.mpr ⟨h02, by simp,
      by simp, by simp [h12.symm, h01]⟩)).trans (SimpleGraph.Adj.reachable
      (unblockedPairGraph_adj.mpr ⟨h12.symm, by simp, by simp, by simp [h02.symm, h01.symm]⟩)))
  · obtain ⟨hne, hu, hv, hy, hn⟩ := mem_uncertainEdges_mk_iff.mp (hSel st₄ h4)
    have hs02 : s((sel st₄ h4).1, (sel st₄ h4).2) = s(v₀, v₂) := by
      simp only [st₄, mem_SBar_iff, Finset.mem_singleton] at hu hv
      rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2 <;>
        simp_all [st₄]
    have hnone : ∀ C : Finset V, C ∉ allMinimalPrimarySets G (sel st₄ h4).1 (sel st₄ h4).2
        ((st₄.S.erase (sel st₄ h4).1).erase (sel st₄ h4).2) := fun C hC ↦ by
      rw [mem_allMinimalPrimarySets_iff] at hC
      rcases Sym2.eq_iff.mp hs02 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb] at hC; rw [ha, hb] at hC]
      · exact not_minPrim_of_bidir hbi _ _ hC
      · exact not_minPrim_of_bidir hbi.symm _ _ hC
    dsimp only at hrec; rw [ite_eq_right_iff.mpr fun h ↦ (hnone ∅ h).elim] at hrec
    rcases hrec with ⟨C, hC, _⟩ | hby_mem
    · exact hnone C hC
    · rw [mem_graphExpandRecLiteral_iff hSel] at hby_mem; apply hby_mem.1
      let B' := insert s((sel st₄ h4).1, (sel st₄ h4).2) st₄.B_y
      exact (SimpleGraph.Adj.reachable (by simp [st₄, B', hs02, h02] :
        (byGraph v₀ v₁ ⟨st₄.S, B', st₄.B_n⟩).Adj v₀ v₂)).trans (SimpleGraph.Adj.reachable
        (by simp [st₄, B', h12.symm] : (byGraph v₀ v₁ ⟨st₄.S, B', st₄.B_n⟩).Adj v₂ v₁))

private lemma erratum2_refute_common {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedMixedGraph V) (v₀ v₁ v₂ : V)
    (sel : (st : ExpansionState V) → (uncertainEdges v₀ v₁ st).Nonempty → V × V)
    (hSel : ∀ st h, s((sel st h).1, (sel st h).2) ∈ uncertainEdges v₀ v₁ st)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) (hbi : G.bidirected.Adj v₀ v₂)
    (h_sel0 : ∀ h, sel ⟨∅, ∅, ∅⟩ h = (v₀, v₁))
    (h_sel1 : ∀ h, sel ⟨{v₂}, ∅, {s(v₀, v₁)}⟩ h = (v₂, v₁))
    (hL0 : ∀ C : Finset V, C ∈ allMinimalPrimarySets G v₀ v₁ ∅ ↔ C = {v₂})
    (hL1 : ∀ C ∈ allMinimalPrimarySets G v₂ v₁ ∅, ∃ x ∈ C, x ≠ v₂) :
    (∀ C ∈ allMinimalPrimarySets G v₂ v₁ ∅, ∀ S,
      S ∈ graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G)
        ⟨insert v₂ C, ∅, {s(v₀, v₁), s(v₂, v₁)}⟩ →
      S ∈ graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G) ⟨∅, ∅, ∅⟩) ∧
    ({v₂} : Finset V) ∉
      graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G) ⟨∅, ∅, ∅⟩ := by
  let recFn := graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G)
  let st₀ : ExpansionState V := ⟨∅, ∅, ∅⟩; let st₁ : ExpansionState V := ⟨{v₂}, ∅, {s(v₀, v₁)}⟩
  let st₂ : ExpansionState V := ⟨∅, {s(v₀, v₁)}, ∅⟩
  have h_unb0 : (unblockedPairGraph v₀ v₁ st₀).Reachable v₀ v₁ :=
    SimpleGraph.Adj.reachable (by simp [st₀, h01])
  have h_unb1 : (unblockedPairGraph v₀ v₁ st₁).Reachable v₀ v₁ :=
    (SimpleGraph.Adj.reachable (unblockedPairGraph_adj.mpr ⟨h02, by simp [st₁], by simp [st₁], by
      simp [st₁, h12.symm, h01]⟩)).trans (SimpleGraph.Adj.reachable (unblockedPairGraph_adj.mpr
        ⟨h12.symm, by simp [st₁], by simp [st₁], by simp [st₁, h02.symm, h01.symm]⟩))
  have h0n0 : (∅ : Finset V) ∉ allMinimalPrimarySets G v₀ v₁ ∅ :=
    fun h ↦ Finset.empty_ne_singleton v₂ ((hL0 ∅).mp h)
  have h0n1 : (∅ : Finset V) ∉ allMinimalPrimarySets G v₂ v₁ ∅ :=
    fun h ↦ let ⟨x, hx, _⟩ := hL1 ∅ h; Finset.notMem_empty x hx
  have hst0_step : ∀ S, S ∈ recFn st₀ ↔ S ∈ recFn st₁ := fun S ↦ by
    change S ∈ graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G) st₀ ↔ _
    rw [mem_graphExpandRecLiteral_step hSel (not_byGraph_reachable_of_B_y_empty h01 rfl)
      h_unb0 h_sel0, (by ext z; simp [st₀] : (st₀.S.erase v₀).erase v₁ = ∅)]
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (h0n0 h).elim]; simp only [hL0, exists_eq_left]
    have hst2 : S ∉ recFn st₂ := fun hS ↦
      ((mem_graphExpandRecLiteral_iff hSel).mp hS).1
        (SimpleGraph.Adj.reachable (by simp [st₂, h01]))
    have hs1 : (⟨st₀.S ∪ {v₂}, st₀.B_y, insert s(v₀, v₁) st₀.B_n⟩ : ExpansionState V) = st₁ := by
      ext x <;> simp [st₀, st₁]
    have hs2 : (⟨st₀.S, insert s(v₀, v₁) st₀.B_y, st₀.B_n⟩ : ExpansionState V) = st₂ := by
      ext x <;> simp [st₀, st₂]
    change S ∈ recFn _ ∨ S ∈ recFn _ ↔ S ∈ recFn st₁; rw [hs1, hs2]; exact or_iff_left hst2
  have hst1_step : ∀ S, S ∈ recFn st₁ ↔
      (∃ C ∈ allMinimalPrimarySets G v₂ v₁ ∅, S ∈ recFn ⟨insert v₂ C, ∅, {s(v₀, v₁), s(v₂, v₁)}⟩) ∨
      S ∈ recFn ⟨{v₂}, {s(v₂, v₁)}, {s(v₀, v₁)}⟩ := fun S ↦ by
    change S ∈ graphExpandRecLiteral v₀ v₁ sel hSel (allMinimalPrimarySets G) st₁ ↔ _
    rw [mem_graphExpandRecLiteral_step hSel (not_byGraph_reachable_of_B_y_empty h01 rfl)
      h_unb1 h_sel1, (by ext z; simp [st₁] : (st₁.S.erase v₂).erase v₁ = ∅)]
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (h0n1 h).elim]
    simp only [(fun C ↦ by ext x <;> simp [st₁]; tauto : ∀ C : Finset V,
      (⟨st₁.S ∪ C, st₁.B_y, insert s(v₂, v₁) st₁.B_n⟩ : ExpansionState V) =
        ⟨insert v₂ C, ∅, {s(v₀, v₁), s(v₂, v₁)}⟩), st₁]; rfl
  refine ⟨fun C hC S hS ↦ (hst0_step S).mpr ((hst1_step S).mpr (.inl ⟨C, hC, hS⟩)), fun h2 ↦ ?_⟩
  rcases (hst1_step {v₂}).mp ((hst0_step {v₂}).mp h2) with ⟨C, hC, h2_C⟩ | h2_4
  · obtain ⟨x, hxC, hx2⟩ := hL1 C hC
    exact hx2 (Finset.mem_singleton.mp
      (subset_of_mem_graphExpandRecLiteral hSel h2_C (Finset.mem_insert_of_mem hxC)))
  · exact graphExpandRecLiteral_st4_empty G v₀ v₁ v₂ sel hSel h01 h02 h12 hbi _ h2_4

/-- **Erratum 2a (`erratum2ADMG_H`)**: 3-vertex ADMG on `Fin 3` (`0 = X`, `1 = Y`, `2 = Z₁`) with
directed edges `0 → 1`, `2 → 1` and bidirected edge `0 ↔ 2`. -/
def erratum2ADMG_H : DirectedMixedGraph (Fin 3) :=
  ⟨⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩,
    ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0), ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩,
      ⟨fun _ h ↦ by rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> exact absurd h' (by decide)⟩⟩⟩
lemma erratum2ADMG_H_def : erratum2ADMG_H =
    ⟨⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩,
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0), ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩,
        ⟨fun _ h ↦ by rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩⟩⟩ := by rfl
@[simp, grind =] theorem erratum2ADMG_H_directed_adj (u v : Fin 3) :
    erratum2ADMG_H.directed.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := by rfl
@[simp, grind =] theorem erratum2ADMG_H_bidirected_adj (u v : Fin 3) :
    erratum2ADMG_H.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

private lemma erratum2H_rank {u v : Fin 3} (h : erratum2ADMG_H.directed.Adj u v) :
    (![0, 1, 0] : Fin 3 → ℕ) u < (![0, 1, 0] : Fin 3 → ℕ) v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `erratum2ADMG_H` is an ADMG. -/
theorem isADMG_erratum2ADMG_H : erratum2ADMG_H.IsADMG :=
  isADMG_of_rank_lt ![0, 1, 0] (fun _ _ h ↦ erratum2H_rank h)

private lemma erratum2H_struct :
    IsMinimalSufficientAdjustmentSet erratum2ADMG_H 0 1 {2} ∧ ∀ C : Finset (Fin 3),
      IsMinimalPrimaryAdjustmentSet erratum2ADMG_H 0 1 (∅ : Set (Fin 3)) (C : Set (Fin 3)) ↔
        C = {2} :=
  erratum2_minSuff_and_minPrim (by decide) (by decide) (by decide) (by simp) (by simp)
    (not_mem_strictDescendants_of_rank ![0, 1, 0] (fun _ _ h ↦ erratum2H_rank h) (by decide))
    (fun z ↦ not_mem_strictDescendants_of_rank ![0, 1, 0] (fun _ _ h ↦ erratum2H_rank h)
      (by fin_cases z <;> decide))
    (fun _ hp ↦ erratum2_confPath_zero_one (by decide) (fun _ h ↦ by simp at h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ h ↦ by simp at h) (fun _ ↦ by simp) hp)
    (fun x hx0 hx1 _ ↦ by fin_cases x <;> simp_all)

/-- In `erratum2ADMG_H`, `{2}` is a minimal sufficient adjustment set for `(0, 1)`. -/
theorem isMinimalSufficientAdjustmentSet_erratum2ADMG_H :
    IsMinimalSufficientAdjustmentSet erratum2ADMG_H 0 1 {2} := erratum2H_struct.1

/-- **Erratum 2a disproof**: on `erratum2ADMG_H` (`0 = X`, `1 = Y`, `2 = Z₁`) with
`allMinimalPrimarySets` and `selectEdge` choosing `(0, 1)` then `(2, 1)`, literal
`graphExpandRecLiteral` returns `{2, 0}` (not an adjustment set, violating soundness) and omits
the minimal sufficient adjustment set `{2}` (violating completeness). -/
theorem erratum2_refute_H :
    let sel := prioritySelectEdge ([(0, 1), (2, 1)] : List (Fin 3 × Fin 3)) 0 1
    let hSel := prioritySelectEdge_spec ([(0, 1), (2, 1)] : List (Fin 3 × Fin 3)) 0 1
    let res := graphExpandRecLiteral 0 1 sel hSel (allMinimalPrimarySets erratum2ADMG_H)
      ⟨∅, ∅, ∅⟩
    ({2, 0} : Finset (Fin 3)) ∈ res ∧
      ¬ IsAdjustmentSet erratum2ADMG_H 0 1 ({2, 0} : Set (Fin 3)) ∧
      ({2} : Finset (Fin 3)) ∉ res := by
  intro sel hSel res; dsimp only [res]
  have h0_adj : IsAdjustmentSet erratum2ADMG_H 2 1 (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine isAdjustmentSet_iff.mpr ⟨fun z hz ↦ ?_, disjoint_left.mpr fun z hz ↦ ?_,
      disjoint_left.mpr fun z _ ↦ ?_⟩
    · obtain rfl : z = 0 := by simpa using hz
      decide
    · obtain rfl : z = 0 := by simpa using hz
      exact not_mem_strictDescendants_of_rank ![0, 1, 0] (fun _ _ h ↦ erratum2H_rank h)
        (by decide)
    · exact not_mem_strictDescendants_of_rank ![0, 1, 0] (fun _ _ h ↦ erratum2H_rank h)
        (by fin_cases z <;> decide)
  have h0_mem : ({0} : Finset (Fin 3)) ∈ allMinimalPrimarySets erratum2ADMG_H 2 1 ∅ := by
    rw [mem_allMinimalPrimarySets_iff, isMinimalPrimaryAdjustmentSet_iff,
      isPrimaryAdjustmentSet_iff]
    refine ⟨⟨h0_adj, ?_⟩, fun C' hC' hprim ↦ ?_⟩
    · rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
      obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
      obtain ⟨_, _, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
      cases p with | @cons _ m₁ _ s₁ q =>
        rw [Walk.hasInitHead_cons] at hinit
        cases s₁ with | fwd _ => simp at hinit | bwd h₁ => simp at h₁ | bidir h₁ =>
          obtain rfl : m₁ = 0 := by simpa using h₁
          cases q with
          | cons _ _ =>
            exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 0
              (by rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]; simp)
              (by simp)
    · rw [Finset.coe_singleton, Set.ssubset_singleton_iff] at hC'; subst hC'
      have hfail := (isPrimaryAdjustmentSet_iff.mp hprim).2
      rw [Finset.coe_empty, empty_union] at hfail
      exact hfail (hasConfArcConn_bidir_fwd 2 0 1 (by simp) (by simp) (by decide) (by decide)
        (by decide) (by simp))
  have hL1 := erratum2_hL1_of_hasConfArcConn (hasConfArcConn_bidir_fwd (G := erratum2ADMG_H) 2 0 1
    (by simp) (by simp) (by decide) (by decide) (by decide) (by simp))
  obtain ⟨hstep, hno2⟩ := erratum2_refute_common erratum2ADMG_H 0 1 2 sel hSel (by decide)
    (by decide) (by decide) (by simp)
    (fun _ ↦ by dsimp only [sel]; exact prioritySelectEdge_eq_of_mem_head (by simp))
    (fun _ ↦ by
      dsimp only [sel]
      rw [prioritySelectEdge_cons_of_notMem (by simp), prioritySelectEdge_eq_of_mem_head (by simp)])
    (fun C ↦ by simpa [mem_allMinimalPrimarySets_iff] using erratum2H_struct.2 C) hL1
  have hst3 := mem_graphExpandRecLiteral_of_Y_blocked hSel (allMinimalPrimarySets erratum2ADMG_H)
    (S := {2, 0}) (B_n := {s(0, 1), s(2, 1)}) (by decide) fun u _ hu1 ↦ by
      fin_cases u <;> simp_all [Sym2.eq_swap]
  exact ⟨hstep {0} h0_mem {2, 0} hst3,
    fun hadj ↦ (isAdjustmentSet_iff.mp hadj).1 (by simp : (0 : Fin 3) ∈ ({2, 0} : Set (Fin 3)))
      (by simp), hno2⟩

/-- **Erratum 2b (`erratum2ADMG_K''`)**: 4-vertex ADMG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z₁`,
`3 = M`) with directed edges `0 → 3`, `3 → 1`, `2 → 1` and bidirected edge `0 ↔ 2`. -/
def erratum2ADMG_K'' : DirectedMixedGraph (Fin 4) :=
  ⟨⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩,
    ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0), ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩,
      ⟨fun _ h ↦ by rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> exact absurd h' (by decide)⟩⟩⟩
lemma erratum2ADMG_K''_def : erratum2ADMG_K'' =
    ⟨⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩,
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0), ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩,
        ⟨fun _ h ↦ by rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩⟩⟩ := by rfl
@[simp, grind =] theorem erratum2ADMG_K''_directed_adj (u v : Fin 4) :
    erratum2ADMG_K''.directed.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := by rfl
@[simp, grind =] theorem erratum2ADMG_K''_bidirected_adj (u v : Fin 4) :
    erratum2ADMG_K''.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

private lemma erratum2K''_rank {u v : Fin 4} (h : erratum2ADMG_K''.directed.Adj u v) :
    (![0, 2, 0, 1] : Fin 4 → ℕ) u < (![0, 2, 0, 1] : Fin 4 → ℕ) v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
private lemma erratum2K''_rank2 {u v : Fin 4} (h : erratum2ADMG_K''.directed.Adj u v) :
    (![0, 2, 1, 1] : Fin 4 → ℕ) u < (![0, 2, 1, 1] : Fin 4 → ℕ) v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `erratum2ADMG_K''` is an ADMG. -/
theorem isADMG_erratum2ADMG_K'' : erratum2ADMG_K''.IsADMG :=
  isADMG_of_rank_lt ![0, 2, 0, 1] (fun _ _ h ↦ erratum2K''_rank h)

private lemma erratum2K''_struct :
    IsMinimalSufficientAdjustmentSet erratum2ADMG_K'' 0 1 {2} ∧ ∀ C : Finset (Fin 4),
      IsMinimalPrimaryAdjustmentSet erratum2ADMG_K'' 0 1 (∅ : Set (Fin 4)) (C : Set (Fin 4)) ↔
        C = {2} :=
  erratum2_minSuff_and_minPrim (by decide) (by decide) (by decide) (by simp) (by simp)
    (not_mem_strictDescendants_of_rank ![0, 2, 0, 1] (fun _ _ h ↦ erratum2K''_rank h) (by decide))
    (fun z ↦ not_mem_strictDescendants_of_rank ![0, 2, 0, 1] (fun _ _ h ↦ erratum2K''_rank h)
      (by fin_cases z <;> decide))
    (fun _ hp ↦ erratum2_confPath_zero_one (by decide) (fun _ h ↦ by simp at h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ h ↦ by simp at h) (fun _ ↦ by simp) hp)
    (fun x hx0 hx1 hx3 ↦ by
      have h3d : (3 : Fin 4) ∈ erratum2ADMG_K''.strictDescendants 0 :=
        mem_strictDescendants_iff.mpr (.single (by simp))
      fin_cases x <;> simp_all)

/-- In `erratum2ADMG_K''`, `{2}` is a minimal sufficient adjustment set for `(0, 1)`. -/
theorem isMinimalSufficientAdjustmentSet_erratum2ADMG_K'' :
    IsMinimalSufficientAdjustmentSet erratum2ADMG_K'' 0 1 {2} := erratum2K''_struct.1

private lemma erratum2K''_hasConfArc_2_1 : HasConfArcConn erratum2ADMG_K'' 2 1 ∅ := by
  let p : erratum2ADMG_K''.Walk 2 1 :=
    .cons (.bidir (v := 0) (by simp)) (.cons (.fwd (v := 3) (by simp)) (.single (.fwd (by simp))))
  exact hasConfArcConn_iff.mpr ⟨p, mem_unblockedConfoundingArcs_iff.mpr
    ⟨mem_confoundingArcs_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]),
      by simp [p], by simp [p], Walk.isColliderFree_iff.mpr (by simp [p])⟩,
      Walk.isAncestrallyUnblocked_iff.mpr ⟨by simp [p], by simp [p]⟩⟩⟩

private lemma erratum2K''_minPrim_2_1_three :
    IsMinimalPrimaryAdjustmentSet erratum2ADMG_K'' 2 1 (∅ : Set (Fin 4)) ({3} : Set (Fin 4)) := by
  refine isMinimalPrimaryAdjustmentSet_iff.mpr ⟨isPrimaryAdjustmentSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact isAdjustmentSet_iff.mpr ⟨fun z hz ↦ by rcases hz with rfl; decide,
      disjoint_left.mpr fun z hz ↦ by
        rcases hz with rfl
        exact not_mem_strictDescendants_of_rank ![0, 2, 1, 1] (fun _ _ h ↦ erratum2K''_rank2 h)
          (by decide),
      disjoint_left.mpr fun z _ ↦ not_mem_strictDescendants_of_rank ![0, 2, 0, 1]
        (fun _ _ h ↦ erratum2K''_rank h) (by fin_cases z <;> decide)⟩
  · rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    obtain ⟨_, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
    cases p with | @cons _ m₁ _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      cases s₁ with | fwd _ => simp at hinit | bwd h₁ => simp at h₁ | bidir h₁ =>
        obtain rfl : m₁ = 0 := by simpa using h₁
        rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
        cases q with | @cons _ m₂ _ s₂ r =>
          cases s₂ with
          | bidir h₂ =>
            obtain rfl : m₂ = 2 := by simpa using h₂
            exact (hp_path.1 (by simp)).elim
          | bwd h₂ => simp at h₂
          | fwd h₂ =>
            obtain rfl : m₂ = 3 := by simpa using h₂
            cases r with
            | cons _ _ =>
              exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 3
                (by rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons,
                  Walk.interiorSupport_cons_cons]; simp) (by simp)
  · intro C' hC' hprim; obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hprim).2; rw [empty_union] at hfail
    exact hfail erratum2K''_hasConfArc_2_1

private lemma erratum2K''_minPrim_3_1_empty :
    IsMinimalPrimaryAdjustmentSet erratum2ADMG_K'' 3 1 ({2} : Set (Fin 4)) ∅ := by
  rw [isMinimalPrimaryAdjustmentSet_iff, isPrimaryAdjustmentSet_iff, hasConfArcConn_iff]
  refine ⟨⟨isAdjustmentSet_empty erratum2ADMG_K'' 3 1, ?_⟩, fun C' hC' _ ↦ hC'.2 (empty_subset C')⟩
  rintro ⟨p, hp⟩
  obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
  obtain ⟨_, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with | fwd _ => simp at hinit | bidir h₁ => simp at h₁ | bwd h₁ =>
      obtain rfl : m₁ = 0 := by simpa using h₁
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      cases q with | @cons _ m₂ _ s₂ r =>
        cases s₂ with
        | fwd h₂ =>
          obtain rfl : m₂ = 3 := by simpa using h₂
          exact (hp_path.1 (by simp)).elim
        | bwd h₂ => simp at h₂
        | bidir h₂ =>
          obtain rfl : m₂ = 2 := by simpa using h₂
          cases r with
          | cons _ _ =>
            exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 2
              (by rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons,
                Walk.interiorSupport_cons_cons]; simp) (by simp)

/-- **Erratum 2b disproof**: on `erratum2ADMG_K''` (`0 = X`, `1 = Y`, `2 = Z₁`, `3 = M`) with
`allMinimalPrimarySets` and `selectEdge` choosing `(0, 1)`, then `(2, 1)`, then `(3, 1)`, literal
`graphExpandRecLiteral` returns `{2, 3}` (disjoint from `{0, 1}` yet containing the mediator
`3 ∈ strictDescendants 0`, violating soundness) and omits `{2}` (violating completeness). -/
theorem erratum2_refute_K'' :
    let sel := prioritySelectEdge ([(0, 1), (2, 1), (3, 1)] : List (Fin 4 × Fin 4)) 0 1
    let hSel := prioritySelectEdge_spec ([(0, 1), (2, 1), (3, 1)] : List (Fin 4 × Fin 4)) 0 1
    let res := graphExpandRecLiteral 0 1 sel hSel (allMinimalPrimarySets erratum2ADMG_K'')
      ⟨∅, ∅, ∅⟩
    ({2, 3} : Finset (Fin 4)) ∈ res ∧
      ({2, 3} : Set (Fin 4)) ⊆ ({0, 1} : Set (Fin 4))ᶜ ∧
      (3 : Fin 4) ∈ erratum2ADMG_K''.strictDescendants 0 ∧
      ¬ IsAdjustmentSet erratum2ADMG_K'' 0 1 ({2, 3} : Set (Fin 4)) ∧
      ({2} : Finset (Fin 4)) ∉ res := by
  intro sel hSel res; dsimp only [res]
  have h3_mem : ({3} : Finset (Fin 4)) ∈ allMinimalPrimarySets erratum2ADMG_K'' 2 1 ∅ := by
    rw [mem_allMinimalPrimarySets_iff]; simpa using erratum2K''_minPrim_2_1_three
  have hL1 := erratum2_hL1_of_hasConfArcConn erratum2K''_hasConfArc_2_1
  obtain ⟨hstep, hno2⟩ := erratum2_refute_common erratum2ADMG_K'' 0 1 2 sel hSel (by decide)
    (by decide) (by decide) (by simp)
    (fun _ ↦ by dsimp only [sel]; exact prioritySelectEdge_eq_of_mem_head (by simp))
    (fun _ ↦ by
      dsimp only [sel]
      rw [prioritySelectEdge_cons_of_notMem (by simp), prioritySelectEdge_eq_of_mem_head (by simp)])
    (fun C ↦ by simpa [mem_allMinimalPrimarySets_iff] using erratum2K''_struct.2 C) hL1
  let st₃' : ExpansionState (Fin 4) := ⟨{2, 3}, ∅, {s(0, 1), s(2, 1)}⟩
  let st₃'' : ExpansionState (Fin 4) := ⟨{2, 3}, ∅, {s(0, 1), s(2, 1), s(3, 1)}⟩
  have hst3'' := mem_graphExpandRecLiteral_of_Y_blocked hSel
    (allMinimalPrimarySets erratum2ADMG_K'') (S := {2, 3}) (B_n := {s(0, 1), s(2, 1), s(3, 1)})
    (by decide) fun u _ hu1 ↦ by fin_cases u <;> simp_all [Sym2.eq_swap]
  have hst3' : ({2, 3} : Finset (Fin 4)) ∈
      graphExpandRecLiteral 0 1 sel hSel (allMinimalPrimarySets erratum2ADMG_K'') st₃' := by
    have h_unb3' : (unblockedPairGraph 0 1 st₃').Reachable 0 1 :=
      (SimpleGraph.Adj.reachable (by simp [st₃'] : (unblockedPairGraph 0 1 st₃').Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by simp [st₃'] : (unblockedPairGraph 0 1 st₃').Adj 3 1))
    have h_sel3' : ∀ h, sel st₃' h = (3, 1) := fun _ ↦ by
      dsimp only [sel]
      rw [prioritySelectEdge_cons_of_notMem (by simp [st₃']),
        prioritySelectEdge_cons_of_notMem (by simp [st₃']),
        prioritySelectEdge_eq_of_mem_head (by simp [st₃'])]
    rw [mem_graphExpandRecLiteral_step hSel (not_byGraph_reachable_of_B_y_empty (by decide) rfl)
      h_unb3' h_sel3']
    have hS3' : (st₃'.S.erase 3).erase 1 = ({2} : Finset (Fin 4)) := by
      ext z; simp only [st₃', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      fin_cases z <;> decide
    have h0_mem : (∅ : Finset (Fin 4)) ∈ allMinimalPrimarySets erratum2ADMG_K'' 3 1 {2} := by
      rw [mem_allMinimalPrimarySets_iff]; simpa using erratum2K''_minPrim_3_1_empty
    dsimp only; rw [hS3', ite_eq_left_iff.mpr fun h ↦ (h h0_mem).elim]
    rwa [(by ext x <;> simp [st₃', st₃'']; tauto :
      (⟨st₃'.S, st₃'.B_y, insert s(3, 1) st₃'.B_n⟩ : ExpansionState (Fin 4)) = st₃'')]
  have h3_desc : (3 : Fin 4) ∈ erratum2ADMG_K''.strictDescendants 0 :=
    mem_strictDescendants_iff.mpr (.single (by simp))
  exact ⟨hstep {3} h3_mem {2, 3} hst3', fun z hz ↦ by rcases hz with rfl | rfl <;> decide,
    h3_desc, fun hadj ↦ disjoint_left.mp (isAdjustmentSet_iff.mp hadj).2.1 (by simp) h3_desc, hno2⟩

end Erratum2Disproofs

/-! ### Repaired Theorem 4: Soundness and Completeness of Iterative Graph Expansion -/

section RepairedTheorem4

private lemma coe_SBar_insert_union {V : Type*} [DecidableEq V] (X Y A B : V)
    {st : ExpansionState V} {C : Finset V} (hCAB : (C : Set V) ⊆ ({A, B} : Set V)ᶜ) :
    ((SBar X Y ⟨st.S ∪ C, st.B_y, insert s(A, B) st.B_n⟩ : Set V) \ {A, B}) =
      ((((SBar X Y st).erase A).erase B : Finset V) : Set V) ∪ (C : Set V) := by
  ext z; simp only [mem_sdiff, Finset.mem_coe, mem_SBar_iff, Finset.mem_union, mem_insert_iff,
    mem_singleton_iff, mem_union, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨hz | hz | hz | hzC, hzne⟩ <;> [exact .inl ⟨by tauto, by tauto, .inl hz⟩;
      exact .inl ⟨by tauto, by tauto, .inr (.inl hz)⟩;
      exact .inl ⟨by tauto, by tauto, .inr (.inr hz)⟩; exact .inr hzC]
  · rintro (⟨_, _, hz⟩ | hzC)
    · exact ⟨by rcases hz with rfl | rfl | hz <;> tauto, by rintro (rfl | rfl) <;> tauto⟩
    · exact ⟨.inr (.inr (.inr hzC)), fun h ↦ hCAB hzC (by simpa using h)⟩

private lemma bn_blocked_insert_union {V : Type*} [DecidableEq V] {G : DirectedMixedGraph V}
    {X Y A B : V} {st : ExpansionState V} {C : Finset V}
    (hbnS : ∀ u v : V, s(u, v) ∈ st.B_n → ¬ HasConfArcConn G u v ((SBar X Y st : Set V) \ {u, v}))
    (hCAB : (C : Set V) ⊆ ({A, B} : Set V)ᶜ) (hnconf : ¬ HasConfArcConn G A B
      (((((SBar X Y st).erase A).erase B : Finset V) : Set V) ∪ (C : Set V))) :
    ∀ u v : V, s(u, v) ∈ insert s(A, B) st.B_n → ¬ HasConfArcConn G u v
      ((SBar X Y ⟨st.S ∪ C, st.B_y, insert s(A, B) st.B_n⟩ : Set V) \ {u, v}) := by
  have hSBar_sub : (SBar X Y st : Set V) ⊆
      (SBar X Y ⟨st.S ∪ C, st.B_y, insert s(A, B) st.B_n⟩ : Set V) := by
    simpa only [Finset.coe_subset] using SBar_mono X Y (Finset.subset_union_left : st.S ⊆ st.S ∪ C)
  have hEq := coe_SBar_insert_union X Y A B (st := st) hCAB
  intro u v huv hconn; simp only [Finset.mem_insert, Sym2.eq_iff] at huv
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | huv_old
  · rw [hEq] at hconn; exact hnconf hconn
  · rw [Set.pair_comm u v, hEq] at hconn; exact hnconf hconn.symm
  · exact hbnS u v huv_old (hconn.mono_compl (Set.sdiff_subset_sdiff_left hSBar_sub))

private def ExpansionSoundInvariant {V : Type*} [DecidableEq V] (G : DirectedMixedGraph V)
    (X Y : V) (st : ExpansionState V) : Prop :=
  IsAdjustmentSet G X Y (st.S : Set V) ∧
    ∀ u v : V, s(u, v) ∈ st.B_n → ¬ HasConfArcConn G u v ((SBar X Y st : Set V) \ {u, v})

private lemma expansionSoundInvariant_insert_bn_union {V : Type*} [DecidableEq V]
    {G : DirectedMixedGraph V} {X Y A B : V} {st : ExpansionState V} {C : Finset V}
    (hinv : ExpansionSoundInvariant G X Y st) (hC : IsTargetPrimaryAdjustmentSet G X Y A B
      ((((SBar X Y st).erase A).erase B : Finset V) : Set V) (C : Set V)) :
    ExpansionSoundInvariant G X Y ⟨st.S ∪ C, st.B_y, insert s(A, B) st.B_n⟩ := by
  obtain ⟨hCAB, hadjC, hnconf⟩ := isTargetPrimaryAdjustmentSet_iff.mp hC
  have hadjS := hinv.1; rw [isAdjustmentSet_iff] at hadjS hadjC
  exact ⟨isAdjustmentSet_iff.mpr (by rw [Finset.coe_union]; exact ⟨Set.union_subset hadjS.1 hadjC.1,
      disjoint_union_left.mpr ⟨hadjS.2.1, hadjC.2.1⟩,
      disjoint_union_left.mpr ⟨hadjS.2.2, hadjC.2.2⟩⟩),
    bn_blocked_insert_union hinv.2 hCAB hnconf⟩

/-- **Repaired Theorem 4, Soundness (recursive version)**: if every `C ∈ findPrimary A B S'`
for `A ≠ B` is a target-admissible primary adjustment set for `(A, B)` relative to `S'` with
respect to `(X, Y)`, then every `S` output by `graphExpandRec` is a sufficient adjustment set for
`(X, Y)`. -/
theorem thm4_soundness_repaired_rec {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y)
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)}
    (hSound : ∀ {A B : V} {S' C : Finset V}, A ≠ B → C ∈ findPrimary A B S' →
      IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
    {S : Finset V} (hS : S ∈ graphExpandRec X Y selectEdge hSelect findPrimary ⟨∅, ∅, ∅⟩) :
    IsSufficientAdjustmentSet G X Y (S : Set V) := by
  suffices ∀ (n : ℕ) (st : ExpansionState V), edgeSlack st ≤ n → ExpansionSoundInvariant G X Y st →
      S ∈ graphExpandRec X Y selectEdge hSelect findPrimary st →
      IsSufficientAdjustmentSet G X Y (S : Set V) from
    this (edgeSlack ⟨∅, ∅, ∅⟩) ⟨∅, ∅, ∅⟩ le_rfl ⟨by simp, fun _ _ h ↦ by simp at h⟩ hS
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro st hle hinv hmem; rw [mem_graphExpandRec_iff hSelect] at hmem
    rcases hmem with ⟨_, ⟨hunb, rfl⟩ | ⟨h, _, hrec⟩⟩
    · exact (district_criterion_sufficientAdjustmentSet_of_subset hG hne hinv.1
        (Finset.mem_coe.mpr (left_mem_SBar X Y st)) (Finset.mem_coe.mpr (right_mem_SBar X Y st))
        (Finset.coe_subset.mpr (subset_SBar X Y st)) (by rw [coe_SBar, Set.union_comm])).mpr
        fun hsd ↦ hunb (unblockedPairGraph_reachable_of_sameDistrict_of_bn_blocked hG hinv.2 hsd)
    · dsimp only at hrec; have he_mem := hSelect st h; have hne_e := ne_of_mem_uncertainEdges he_mem
      split_ifs at hrec with h0
      · exact ih _ ((edgeSlack_insert_bn_lt he_mem st.S).trans_le hle) _ le_rfl
          (by simpa using expansionSoundInvariant_insert_bn_union hinv (hSound hne_e h0)) hrec
      · rcases hrec with ⟨C, hC, hrec'⟩ | hrec'
        · exact ih _ ((edgeSlack_insert_bn_lt he_mem (st.S ∪ C)).trans_le hle) _ le_rfl
            (expansionSoundInvariant_insert_bn_union hinv (hSound hne_e hC)) hrec'
        · exact ih _ ((edgeSlack_insert_by_lt he_mem st.S).trans_le hle) _ le_rfl
            ⟨hinv.1, fun u v huv ↦ by simpa [SBar_def] using hinv.2 u v huv⟩ hrec'

/-- **Repaired Theorem 4, Soundness (priority-queue version)**: every `S` output by
`confounderSelectQueue` is a sufficient adjustment set for `(X, Y)` for every `priority`. -/
theorem thm4_soundness_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y)
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)}
    (hSound : ∀ {A B : V} {S' C : Finset V}, A ≠ B → C ∈ findPrimary A B S' →
      IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
    {priority : ExpansionState V → ℕ∞} {S : Finset V}
    (hS : S ∈ confounderSelectQueue X Y selectEdge hSelect findPrimary priority) :
    IsSufficientAdjustmentSet G X Y (S : Set V) :=
  thm4_soundness_repaired_rec hG hne hSelect hSound
    (confounderSelectQueue_eq_graphExpandRec X Y selectEdge hSelect findPrimary priority ▸ hS)

private def TracksTarget {V : Type*} [DecidableEq V] (G : DirectedMixedGraph V) (X Y : V)
    (Sstar : Finset V) (st : ExpansionState V) : Prop :=
  st.S ⊆ Sstar ∧ (∀ u v : V, s(u, v) ∈ st.B_y →
      ∃ (hu : u ∈ (Sstar : Set V) ∪ {X, Y}) (hv : v ∈ (Sstar : Set V) ∪ {X, Y}),
        (G.latentProjection ((Sstar : Set V) ∪ {X, Y})).bidirected.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (∀ u v : V, s(u, v) ∈ st.B_n → ¬ HasConfArcConn G u v ((SBar X Y st : Set V) \ {u, v}))

private lemma not_byGraph_reachable_of_tracksTarget {V : Type*} [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y) {Sstar : Finset V}
    (hSstar : IsSufficientAdjustmentSet G X Y (Sstar : Set V)) {st : ExpansionState V}
    (htr : TracksTarget G X Y Sstar st) : ¬ (byGraph X Y st).Reachable X Y := by
  intro ⟨w⟩; let Vstar : Set V := (Sstar : Set V) ∪ ({X, Y} : Set V)
  have hX : X ∈ Vstar := Set.mem_union_right _ (by simp)
  have hY : Y ∈ Vstar := Set.mem_union_right _ (by simp)
  have hsd : ∀ {a b : V} (p : (byGraph X Y st).Walk a b) (ha : a ∈ Vstar) (hb : b ∈ Vstar),
      (G.latentProjection Vstar).SameDistrict ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => exact fun _ _ ↦ .refl _ _
    | @cons a m b hadj q ih =>
      intro ha hb; obtain ⟨_, hm', hadj'⟩ := htr.2.1 a m (byGraph_adj.mp hadj).2.2.2
      exact (SameDistrict.of_adj hadj').trans (ih hm' hb)
  exact ((district_criterion_sufficientAdjustmentSet_of_subset hG hne
    (isSufficientAdjustmentSet_iff.mp hSstar).1 hX hY Set.subset_union_left
    (by rw [Set.union_comm])).mp hSstar) (hsd w hX hY)

private lemma exists_minimal_target_primary_finset {V : Type*}
    {G : DirectedMixedGraph V} {X Y A B : V} {S' C₀ : Finset V}
    (hC₀ : IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C₀ : Set V)) :
    ∃ C ⊆ C₀, IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V) := by
  classical
  let Pset : Finset (Finset V) := C₀.powerset.filter fun C : Finset V ↦
    IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V)
  obtain ⟨C, hCP, hCmin⟩ := Pset.exists_min_image Finset.card
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self C₀, hC₀⟩⟩
  obtain ⟨hCsub, hCtp⟩ := Finset.mem_filter.mp hCP
  refine ⟨C, Finset.mem_powerset.mp hCsub, isMinimalTargetPrimaryAdjustmentSet_iff.mpr
    ⟨hCtp, fun C' hC' hC'tp ↦ ?_⟩⟩
  have hC'fin : C'.Finite := C.finite_toSet.subset hC'.subset
  exact absurd (Finset.card_lt_card (Finset.coe_ssubset.mp (by simpa using hC')))
    (not_lt_of_ge (hCmin hC'fin.toFinset (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.coe_subset.mp (by simpa using hC'.subset)).trans (Finset.mem_powerset.mp hCsub)),
      by simpa using hC'tp⟩)))

private lemma tracksTarget_exists_minimal_primary {V : Type*} [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y A B : V} {S : Finset V}
    (hSadj : IsAdjustmentSet G X Y (S : Set V)) {st : ExpansionState V} (hsub : st.S ⊆ S)
    (hA_bar : A ∈ SBar X Y st) (hB_bar : B ∈ SBar X Y st)
    (hnadj : ¬ (G.latentProjection ((S : Set V) ∪ {X, Y})).bidirected.Adj
      ⟨A, (coe_SBar X Y st ▸ Set.union_subset_union_left _ (Finset.coe_subset.mpr hsub))
        (Finset.mem_coe.mpr hA_bar)⟩
      ⟨B, (coe_SBar X Y st ▸ Set.union_subset_union_left _ (Finset.coe_subset.mpr hsub))
        (Finset.mem_coe.mpr hB_bar)⟩) :
    ∃ C ⊆ S \ st.S, IsMinimalTargetPrimaryAdjustmentSet G X Y A B
      ((((SBar X Y st).erase A).erase B : Finset V) : Set V) (C : Set V) := by
  let Vstar : Set V := (S : Set V) ∪ ({X, Y} : Set V)
  have hSBar_sub : (SBar X Y st : Set V) ⊆ Vstar := by
    rw [coe_SBar]; exact Set.union_subset_union_left _ (Finset.coe_subset.mpr hsub)
  have hnconn : ¬ HasConfArcConn G A B (Vstar \ {A, B}) := fun hc ↦
    hnadj ((cor2_confArc_sdiff_iff hG (hSBar_sub hA_bar) (hSBar_sub hB_bar)).mp hc)
  let S' : Finset V := ((SBar X Y st).erase A).erase B; let C₀ : Finset V := S \ st.S
  have hC₀_AB : (C₀ : Set V) ⊆ ({A, B} : Set V)ᶜ := fun z hz hAB ↦ by
    obtain ⟨hzS, hzst⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)
    have hnb : z ∉ SBar X Y st := fun hbar ↦ match mem_SBar_iff.mp hbar with
      | .inl h => (isAdjustmentSet_iff.mp hSadj).1 hzS (by simp [h])
      | .inr (.inl h) => (isAdjustmentSet_iff.mp hSadj).1 hzS (by simp [h])
      | .inr (.inr h) => hzst h
    rcases hAB with rfl | rfl <;> [exact hnb hA_bar; exact hnb hB_bar]
  have hEq : (S' : Set V) ∪ (C₀ : Set V) = Vstar \ {A, B} := by
    ext z; simp only [S', C₀, Vstar, Finset.coe_erase, Finset.coe_sdiff, Finset.mem_coe,
      mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨hz_bar, hzA⟩, hzB⟩ | ⟨hzS, hzst⟩)
      · exact ⟨hSBar_sub hz_bar, by rintro (rfl | rfl) <;> tauto⟩
      · exact ⟨.inl hzS, hC₀_AB (Finset.mem_sdiff.mpr ⟨hzS, hzst⟩)⟩
    · rintro ⟨hzS | hzXY, hzAB⟩
      · by_cases hzbar : z ∈ SBar X Y st
        · exact .inl ⟨⟨hzbar, fun h ↦ hzAB (.inl h)⟩, fun h ↦ hzAB (.inr h)⟩
        · exact .inr ⟨hzS, fun h ↦ hzbar (subset_SBar X Y st h)⟩
      · exact .inl ⟨⟨by rcases hzXY with rfl | rfl <;> simp, fun h ↦ hzAB (.inl h)⟩,
          fun h ↦ hzAB (.inr h)⟩
  refine exists_minimal_target_primary_finset (isTargetPrimaryAdjustmentSet_iff.mpr
    ⟨hC₀_AB, hSadj.mono (Finset.coe_subset.mpr Finset.sdiff_subset), ?_⟩)
  rwa [hEq]

/-- **Repaired Theorem 4, Completeness (recursive version)**: if `findPrimary` is sound and
returns every minimal target-admissible primary adjustment set for `(A, B)` relative to `S'`
(whenever `A ≠ B` and `S' ⊆ {A, B}ᶜ`), then `graphExpandRec` outputs every minimal sufficient
adjustment set `S` for `(X, Y)`. -/
theorem thm4_completeness_repaired_rec {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y)
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)}
    (hSound : ∀ {A B : V} {S' C : Finset V}, A ≠ B → C ∈ findPrimary A B S' →
      IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
    (hComp : ∀ {A B : V} {S' C : Finset V}, A ≠ B → (S' : Set V) ⊆ ({A, B} : Set V)ᶜ →
      IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V) →
      C ∈ findPrimary A B S')
    {S : Finset V} (hS : IsMinimalSufficientAdjustmentSet G X Y (S : Set V)) :
    S ∈ graphExpandRec X Y selectEdge hSelect findPrimary ⟨∅, ∅, ∅⟩ := by
  classical
  obtain ⟨hSsuff, hSmin⟩ := isMinimalSufficientAdjustmentSet_iff.mp hS
  obtain ⟨hSadj, _⟩ := isSufficientAdjustmentSet_iff.mp hSsuff
  let Vstar : Set V := (S : Set V) ∪ ({X, Y} : Set V)
  suffices ∀ (n : ℕ) (st : ExpansionState V), edgeSlack st ≤ n → TracksTarget G X Y S st →
      S ∈ graphExpandRec X Y selectEdge hSelect findPrimary st from
    this (edgeSlack ⟨∅, ∅, ∅⟩) ⟨∅, ∅, ∅⟩ le_rfl ⟨Finset.empty_subset S, fun _ _ h ↦ by simp at h,
      fun _ _ h ↦ by simp at h⟩
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro st hle htr; have hn_by := not_byGraph_reachable_of_tracksTarget hG hne hSsuff htr
    rw [mem_graphExpandRec_iff hSelect]; refine ⟨hn_by, ?_⟩
    by_cases hunb : ¬ (unblockedPairGraph X Y st).Reachable X Y
    · refine .inl ⟨hunb, by_contra fun hneS ↦ ?_⟩
      have hss : (st.S : Set V) ⊂ (S : Set V) := Finset.coe_ssubset.mpr
        (Finset.ssubset_iff_subset_ne.mpr ⟨htr.1, fun heq ↦ hneS heq.symm⟩)
      have hsd := (district_criterion_sufficientAdjustmentSet_of_subset hG hne
        (hSadj.mono hss.subset) (Finset.mem_coe.mpr (left_mem_SBar X Y st))
        (Finset.mem_coe.mpr (right_mem_SBar X Y st)) (Finset.coe_subset.mpr (subset_SBar X Y st))
        (by rw [coe_SBar, Set.union_comm])).not.mp (hSmin (st.S : Set V) hss)
      exact hunb (unblockedPairGraph_reachable_of_sameDistrict_of_bn_blocked hG htr.2.2
        (not_not.mp hsd))
    · have hunb' := not_not.mp hunb
      have hne_u := nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
        hn_by hunb'
      right; refine ⟨hne_u, hunb', ?_⟩; dsimp only
      let e := selectEdge st hne_u; let A := e.1; let B := e.2
      have he_mem := hSelect st hne_u
      obtain ⟨hne_e, hA_bar, hB_bar, _, _⟩ := mem_uncertainEdges_mk_iff.mp he_mem
      have hSBar_sub : (SBar X Y st : Set V) ⊆ Vstar := by
        rw [coe_SBar]; exact Set.union_subset_union_left _ (Finset.coe_subset.mpr htr.1)
      have hA : A ∈ Vstar := hSBar_sub (Finset.mem_coe.mpr hA_bar)
      have hB : B ∈ Vstar := hSBar_sub (Finset.mem_coe.mpr hB_bar)
      let S' : Finset V := ((SBar X Y st).erase A).erase B
      have hS'_sub : (S' : Set V) ⊆ ({A, B} : Set V)ᶜ := fun z hz ↦ by
        simp only [S', Finset.coe_erase, Finset.mem_coe, mem_sdiff, mem_singleton_iff] at hz
        rintro (rfl | rfl) <;> [exact hz.1.2 rfl; exact hz.2 rfl]
      by_cases hbi : (G.latentProjection Vstar).bidirected.Adj ⟨A, hA⟩ ⟨B, hB⟩
      · have h0n : (∅ : Finset V) ∉ findPrimary A B S' := fun h0 ↦ by
          have hsub_sdiff : (S' : Set V) ∪ ((∅ : Finset V) : Set V) ⊆ Vstar \ {A, B} := by
            rw [Finset.coe_empty, union_empty]; intro z hz
            have hzS' := hz; simp only [S', Finset.mem_coe, Finset.mem_erase] at hz
            exact ⟨hSBar_sub (Finset.mem_coe.mpr hz.2.2), hS'_sub hzS'⟩
          exact (isTargetPrimaryAdjustmentSet_iff.mp (hSound hne_e h0)).2.2
            (((cor2_confArc_sdiff_iff hG hA hB).mpr hbi).mono_compl hsub_sdiff)
        split_ifs with h0
        · exact (h0n h0).elim
        · right; refine ih _ ((edgeSlack_insert_by_lt he_mem st.S).trans_le hle) _ le_rfl
            ⟨htr.1, fun u v huv ↦ ?_, fun u v huv ↦ by simpa [SBar_def] using htr.2.2 u v huv⟩
          simp only [Finset.mem_insert, Sym2.eq_iff] at huv
          rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | huv_old <;>
            [exact ⟨hA, hB, hbi⟩; exact ⟨hB, hA, hbi.symm⟩; exact htr.2.1 u v huv_old]
      · obtain ⟨C, hC_sub, hC_min⟩ :=
          tracksTarget_exists_minimal_primary hG hSadj htr.1 hA_bar hB_bar hbi
        have hC_in : C ∈ findPrimary A B S' := hComp hne_e hS'_sub hC_min
        split_ifs with h0
        · have htp0 := isTargetPrimaryAdjustmentSet_iff.mp (hSound hne_e h0)
          have hbn' := bn_blocked_insert_union htr.2.2 htp0.1 (by simpa [S'] using htp0.2.2)
          exact ih _ ((edgeSlack_insert_bn_lt he_mem st.S).trans_le hle) _ le_rfl
            ⟨htr.1, htr.2.1, fun u v huv ↦ by simpa using hbn' u v huv⟩
        · have htpC := isTargetPrimaryAdjustmentSet_iff.mp
            (isMinimalTargetPrimaryAdjustmentSet_iff.mp hC_min).1
          exact .inl ⟨C, hC_in, ih _ ((edgeSlack_insert_bn_lt he_mem (st.S ∪ C)).trans_le hle) _
            le_rfl ⟨Finset.union_subset htr.1 (hC_sub.trans Finset.sdiff_subset), htr.2.1,
              bn_blocked_insert_union htr.2.2 htpC.1 htpC.2.2⟩⟩

/-- **Repaired Theorem 4, Completeness (priority-queue version)**: `confounderSelectQueue` outputs
every minimal sufficient adjustment set `S` for `(X, Y)` for every `priority`. -/
theorem thm4_completeness_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y)
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    {findPrimary : V → V → Finset V → List (Finset V)}
    (hSound : ∀ {A B : V} {S' C : Finset V}, A ≠ B → C ∈ findPrimary A B S' →
      IsTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V))
    (hComp : ∀ {A B : V} {S' C : Finset V}, A ≠ B → (S' : Set V) ⊆ ({A, B} : Set V)ᶜ →
      IsMinimalTargetPrimaryAdjustmentSet G X Y A B (S' : Set V) (C : Set V) →
      C ∈ findPrimary A B S')
    {priority : ExpansionState V → ℕ∞} {S : Finset V}
    (hS : IsMinimalSufficientAdjustmentSet G X Y (S : Set V)) :
    S ∈ confounderSelectQueue X Y selectEdge hSelect findPrimary priority :=
  (confounderSelectQueue_eq_graphExpandRec X Y selectEdge hSelect findPrimary priority) ▸
    thm4_completeness_repaired_rec hG hne hSelect hSound hComp hS

/-- Soundness and completeness instantiation of Theorem 4 using `allMinimalTargetPrimarySets`. -/
theorem thm4_allMinimalTargetPrimarySets {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMixedGraph V} (hG : G.IsADMG) {X Y : V} (hne : X ≠ Y)
    {selectEdge : (st : ExpansionState V) → (uncertainEdges X Y st).Nonempty → V × V}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges X Y st)
    (priority : ExpansionState V → ℕ∞) :
    (∀ S ∈ confounderSelectQueue X Y selectEdge hSelect
        (allMinimalTargetPrimarySets G X Y) priority,
      IsSufficientAdjustmentSet G X Y (S : Set V)) ∧
    (∀ S : Finset V, IsMinimalSufficientAdjustmentSet G X Y (S : Set V) →
      S ∈ confounderSelectQueue X Y selectEdge hSelect
        (allMinimalTargetPrimarySets G X Y) priority) :=
  ⟨fun _ hS ↦ thm4_soundness_repaired hG hne hSelect (fun _ hC ↦
      (isMinimalTargetPrimaryAdjustmentSet_iff.mp
        (mem_allMinimalTargetPrimarySets_iff.mp hC)).1) hS,
    fun _ hS ↦ thm4_completeness_repaired hG hne hSelect (fun _ hC ↦
      (isMinimalTargetPrimaryAdjustmentSet_iff.mp
        (mem_allMinimalTargetPrimarySets_iff.mp hC)).1)
      (fun _ _ hC ↦ mem_allMinimalTargetPrimarySets_iff.mpr hC) hS⟩

end RepairedTheorem4

/-! ### Section 5.3: Min-cut priority and edge selection -/

section MinCut

/-- Min-cut priority index `\mathrm{min\text{-}cut}(S, \mathcal{B}_y, \mathcal{B}_n)`: `⊤` if
`X` and `Y` are already connected in `byGraph X Y st`, and otherwise the minimum cardinality of a
subset `K ⊆ uncertainEdges X Y st` whose addition to `st.B_n` disconnects `X` and `Y` in
`unblockedPairGraph`. -/
noncomputable def minCut {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) : ℕ∞ :=
  @ite ℕ∞ ((byGraph X Y st).Reachable X Y) (Classical.propDecidable _) ⊤
    (⨅ K : {K : Finset (Sym2 V) // K ⊆ uncertainEdges X Y st ∧
        ¬ (unblockedPairGraph X Y ⟨st.S, st.B_y, st.B_n ∪ K⟩).Reachable X Y}, (K.1.card : ℕ∞))

lemma minCut_def {V : Type*} [DecidableEq V] (X Y : V) (st : ExpansionState V) :
    minCut X Y st = @ite ℕ∞ ((byGraph X Y st).Reachable X Y) (Classical.propDecidable _) ⊤
      (⨅ K : {K : Finset (Sym2 V) // K ⊆ uncertainEdges X Y st ∧
          ¬ (unblockedPairGraph X Y ⟨st.S, st.B_y, st.B_n ∪ K⟩).Reachable X Y},
        (K.1.card : ℕ∞)) := by rfl

private lemma minCut_of_reachable {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V}
    (h : (byGraph X Y st).Reachable X Y) : minCut X Y st = ⊤ :=
  (@ite_eq_left_iff ℕ∞ ((byGraph X Y st).Reachable X Y) (Classical.propDecidable _) ⊤ _).mpr
    fun hn ↦ (hn h).elim

private lemma minCut_of_not_reachable {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} (h : ¬ (byGraph X Y st).Reachable X Y) :
    minCut X Y st = ⨅ K : {K : Finset (Sym2 V) // K ⊆ uncertainEdges X Y st ∧
        ¬ (unblockedPairGraph X Y ⟨st.S, st.B_y, st.B_n ∪ K⟩).Reachable X Y}, (K.1.card : ℕ∞) :=
  (@ite_eq_right_iff ℕ∞ ((byGraph X Y st).Reachable X Y) (Classical.propDecidable _) ⊤ _).mpr
    fun hr ↦ (h hr).elim

/-- `minCut X Y st = ⊤` if and only if `X` and `Y` are connected in `byGraph X Y st`. -/
theorem minCut_eq_top_iff {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V} :
    minCut X Y st = ⊤ ↔ (byGraph X Y st).Reachable X Y := by
  classical
  by_cases hby : (byGraph X Y st).Reachable X Y
  · simp [minCut_of_reachable hby, hby]
  · refine ⟨fun htop ↦ ?_, fun h ↦ (hby h).elim⟩
    rw [minCut_of_not_reachable hby] at htop
    exact False.elim ((ENat.iInf_natCast_ne_top.mpr ⟨⟨uncertainEdges X Y st, Subset.rfl,
      fun hr ↦ hby (hr.mono' fun u v hadj ↦ by
        obtain ⟨hne, hu, hv, hn⟩ := unblockedPairGraph_adj.mp hadj
        have hu' : u ∈ SBar X Y st := by simpa [SBar_def] using hu
        have hv' : v ∈ SBar X Y st := by simpa [SBar_def] using hv
        exact byGraph_adj.mpr ⟨hne, hu', hv', by_contra fun hy ↦
          hn (Finset.mem_union_right _ (mem_uncertainEdges_mk_iff.mpr ⟨hne, hu', hv', hy,
            fun hbn ↦ hn (Finset.mem_union_left _ hbn)⟩))⟩)⟩⟩) htop)

/-- `minCut X Y st = 0` holds if and only if `X` and `Y` are disconnected in both `byGraph X Y st`
and `unblockedPairGraph X Y st`. -/
theorem minCut_eq_zero_iff {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V} :
    minCut X Y st = 0 ↔
      ¬ (byGraph X Y st).Reachable X Y ∧ ¬ (unblockedPairGraph X Y st).Reachable X Y := by
  classical
  by_cases hby : (byGraph X Y st).Reachable X Y
  · simp [minCut_of_reachable hby, hby]
  · rw [minCut_of_not_reachable hby]
    simp only [hby, not_false_eq_true, true_and, ENat.iInf_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero, Subtype.exists]
    exact ⟨fun ⟨K, ⟨_, hdisc⟩, heq⟩ ↦ by subst heq; simpa using hdisc,
      fun hdisc ↦ ⟨∅, ⟨Finset.empty_subset _, by simpa using hdisc⟩, rfl⟩⟩

/-- When `st.B_y` and `st.B_n` are disjoint (the partition invariant of Algorithm 1),
`minCut X Y st = 0` holds if and only if `X` and `Y` are disconnected in `unblockedPairGraph`. -/
theorem minCut_eq_zero_iff_of_disjoint {V : Type*} [DecidableEq V] {X Y : V}
    {st : ExpansionState V} (hdisj : Disjoint st.B_y st.B_n) :
    minCut X Y st = 0 ↔ ¬ (unblockedPairGraph X Y st).Reachable X Y := by
  rw [minCut_eq_zero_iff]
  exact ⟨And.right,
    fun hn ↦ ⟨fun hby ↦ hn (hby.mono' (byGraph_le_unblockedPairGraph_of_disjoint hdisj)), hn⟩⟩

/-- Intermediate regime `0 < minCut X Y st ∧ minCut X Y st < ⊤` coincides with
`¬ (byGraph X Y st).Reachable X Y ∧ (unblockedPairGraph X Y st).Reachable X Y`. -/
theorem minCut_pos_and_lt_top_iff {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V} :
    0 < minCut X Y st ∧ minCut X Y st < ⊤ ↔
      ¬ (byGraph X Y st).Reachable X Y ∧ (unblockedPairGraph X Y st).Reachable X Y := by
  rw [pos_iff_ne_zero, lt_top_iff_ne_top, Ne, minCut_eq_zero_iff, Ne, minCut_eq_top_iff]; tauto

/-- **Section 5.3 min-cut edge existence**: whenever `0 < minCut X Y st` and
`minCut X Y st < ⊤`, `uncertainEdges X Y st` is nonempty and there exists a minimum cut
`K ⊆ uncertainEdges X Y st` realizing `minCut X Y st` with `K.Nonempty` (so at least one edge of
`uncertainEdges X Y st` lies on a min-cut). -/
theorem exists_edge_on_minCut {V : Type*} [DecidableEq V] {X Y : V} {st : ExpansionState V}
    (hpos : 0 < minCut X Y st) (hlt : minCut X Y st < ⊤) :
    (uncertainEdges X Y st).Nonempty ∧ ∃ K ⊆ uncertainEdges X Y st,
      ¬ (unblockedPairGraph X Y ⟨st.S, st.B_y, st.B_n ∪ K⟩).Reachable X Y ∧
        (K.card : ℕ∞) = minCut X Y st ∧ K.Nonempty := by
  obtain ⟨hnby, hunb⟩ := minCut_pos_and_lt_top_iff.mp ⟨hpos, hlt⟩
  refine ⟨nonempty_uncertainEdges_of_not_byGraph_reachable_of_unblockedPairGraph_reachable
    hnby hunb, ?_⟩
  have hmc_eq : minCut X Y st = ((minCut X Y st).toNat : ℕ∞) := (ENat.natCast_toNat hlt.ne).symm
  conv_lhs at hmc_eq => rw [minCut_of_not_reachable hnby]
  obtain ⟨⟨K, hKsub, hKdisc⟩, hKcard⟩ := (ENat.iInf_eq_natCast_iff.mp hmc_eq).1
  refine ⟨K, hKsub, hKdisc, by rw [hKcard, ENat.natCast_toNat hlt.ne],
    Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ ?_⟩
  simp only [h0, Finset.card_empty, Nat.cast_zero, ENat.natCast_toNat hlt.ne] at hKcard
  exact hpos.ne' hKcard.symm

end MinCut

end Papers.arxiv_2309_06053
