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
public import Papers.arxiv_2309_06053.CommonCauses
public import Papers.arxiv_2309_06053.GraphExpansion
public import Papers.arxiv_2309_06053.GraphExpansionTheorems

/-!
# Worked Example: Section 6 (`fig:warmup`)

This module formalizes the 13-vertex warm-up exercise vs. injury DAG example from Section 6 of
`arXiv:2309.06053v2` (*Confounder selection via iterative graph expansion* by F. Richard Guo and
Qingyuan Zhao) on `Statistics.DirectedMixedGraph` under standard Lean axioms (see
`Papers.arxiv_2309_06053.UnobservedExample` for Appendix D, `fig:unobserved`):

- **Section 6 (`fig:warmup`, `main.tex:1888–2634`)**: the 13-vertex DAG `figWarmupDAG` on `Fin 13`
  (`0 = X, 1 = I, 2 = Y, 3 = T, 4 = C, 5 = P, 6 = N, 7 = G, 8 = O, 9 = F, 10 = E, 11 = W,
  12 = D`) from Shrier and Platt (2008), complete classification of all seven minimal sufficient
  adjustment sets (`{9,10}, {3,9}, {7,8}, {8,9}, {6,12}, {6,11}, {3,7}`), complete classification
  of all seven initial minimal primary adjustment sets at Step 2 (`{9}, {3,7}, {6,7}, {7,8}, {6,12},
  {6,11}, {6,10}`), key expansion trace milestones including Step 3 (`{10}` valid as
  target-admissible primary relative to `{0}` yet invalid as `(9, 2)`-primary relative to `∅`), and
  `thm4_allMinimalTargetPrimarySets` output guarantees for `confounderSelectQueue`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section RankAndMinCutHelpers

private lemma rank_lt_of_transGen' {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) {a b : V}
    (ht : TransGen G.directed.Adj a b) : r a < r b := by
  induction ht with | single h => exact hstep _ _ h | tail _ h ih => exact ih.trans (hstep _ _ h)

private lemma isADMG_of_rank_lt' {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) : G.IsADMG :=
  isADMG_iff_forall_not_transGen.mpr fun v hv ↦ lt_irrefl (r v) (rank_lt_of_transGen' r hstep hv)

private lemma not_mem_strictDescendants_of_rank' {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) {u v : V} (hle : r v ≤ r u) :
    v ∉ G.strictDescendants u := fun hv ↦
  absurd (rank_lt_of_transGen' r hstep (mem_strictDescendants_iff.mp hv)) (not_lt.mpr hle)

private lemma minCut_empty_eq_one {V : Type*} [DecidableEq V] {X Y : V} (hne : X ≠ Y) :
    minCut X Y ⟨∅, ∅, ∅⟩ = 1 := by
  classical
  have hnby : ¬ (byGraph X Y ⟨∅, ∅, ∅⟩).Reachable X Y := by
    rintro ⟨w⟩; cases w with | nil => exact hne rfl | @cons _ _ _ h _ => simp at h
  rw [minCut_def, (@ite_eq_right_iff ℕ∞ _ (Classical.propDecidable _) ⊤ _).mpr
    fun hr ↦ (hnby hr).elim]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le ⟨{s(X, Y)}, ?_, ?_⟩ (by simp)
    · intro e he; obtain rfl := Finset.mem_singleton.mp he
      exact mem_uncertainEdges_mk_iff.mpr ⟨hne, by simp, by simp, by simp, by simp⟩
    · rintro ⟨w⟩; cases w with | nil => exact hne rfl | @cons _ m _ hadj _ =>
        obtain ⟨hXm, -, hm, hbn⟩ := unblockedPairGraph_adj.mp hadj
        rcases mem_SBar_iff.mp hm with rfl | rfl | h0
        · exact hXm rfl
        · exact hbn (by simp)
        · simp at h0
  · refine le_iInf ?_; rintro ⟨K, hKsub, hKdisc⟩
    have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hKdisc (SimpleGraph.Adj.reachable (by simp [h0, hne] :
        (unblockedPairGraph X Y ⟨∅, ∅, ∅ ∪ K⟩).Adj X Y))
    exact Nat.one_le_cast.mpr (Finset.one_le_card.mpr hKne)

end RankAndMinCutHelpers

/-! ### Section 6: Warm-up exercise vs. injury DAG (`fig:warmup`, `main.tex:1888–2634`) -/

section Section6WarmupDAG

/-- The 13-vertex DAG `fig:warmup` on `Fin 13` (`0 = X, 1 = I, 2 = Y, 3 = T, 4 = C, 5 = P,
6 = N, 7 = G, 8 = O, 9 = F, 10 = E, 11 = W, 12 = D`). -/
def figWarmupDAG : DirectedMixedGraph (Fin 13) :=
  pureDirected ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 5) ∨
    (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 1) ∨ (u = 6 ∧ v = 1) ∨ (u = 6 ∧ v = 2) ∨
    (u = 8 ∧ v = 3) ∨ (u = 8 ∧ v = 9) ∨ (u = 10 ∧ v = 9) ∨ (u = 10 ∧ v = 12) ∨
    (u = 10 ∧ v = 6) ∨ (u = 12 ∧ v = 11) ∨ (u = 12 ∧ v = 6) ∨ (u = 11 ∧ v = 2) ∨
    (u = 9 ∧ v = 6) ∨ (u = 9 ∧ v = 7) ∨ (u = 7 ∧ v = 0)⟩

lemma figWarmupDAG_def : figWarmupDAG =
    pureDirected ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 1) ∨ (u = 6 ∧ v = 1) ∨ (u = 6 ∧ v = 2) ∨
      (u = 8 ∧ v = 3) ∨ (u = 8 ∧ v = 9) ∨ (u = 10 ∧ v = 9) ∨ (u = 10 ∧ v = 12) ∨
      (u = 10 ∧ v = 6) ∨ (u = 12 ∧ v = 11) ∨ (u = 12 ∧ v = 6) ∨ (u = 11 ∧ v = 2) ∨
      (u = 9 ∧ v = 6) ∨ (u = 9 ∧ v = 7) ∨ (u = 7 ∧ v = 0)⟩ := by rfl

@[simp, grind =] theorem figWarmupDAG_directed_adj (u v : Fin 13) :
    figWarmupDAG.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 1) ∨ (u = 6 ∧ v = 1) ∨ (u = 6 ∧ v = 2) ∨
      (u = 8 ∧ v = 3) ∨ (u = 8 ∧ v = 9) ∨ (u = 10 ∧ v = 9) ∨ (u = 10 ∧ v = 12) ∨
      (u = 10 ∧ v = 6) ∨ (u = 12 ∧ v = 11) ∨ (u = 12 ∧ v = 6) ∨ (u = 11 ∧ v = 2) ∨
      (u = 9 ∧ v = 6) ∨ (u = 9 ∧ v = 7) ∨ (u = 7 ∧ v = 0) := by
  simp [figWarmupDAG]

@[simp, grind =] theorem figWarmupDAG_bidirected :
    figWarmupDAG.bidirected = ⊥ := by simp [figWarmupDAG]

private def warmupRank : Fin 13 → ℕ := ![3, 4, 5, 1, 0, 4, 2, 2, 0, 1, 0, 2, 1]

private lemma warmup_rank_lt {u v : Fin 13} (h : figWarmupDAG.directed.Adj u v) :
    warmupRank u < warmupRank v := by
  rcases (figWarmupDAG_directed_adj u v).mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- `figWarmupDAG` is a pure DAG (`IsDAG`). -/
theorem isDAG_figWarmupDAG : figWarmupDAG.IsDAG :=
  isDAG_iff.mpr ⟨isADMG_of_rank_lt' warmupRank (fun _ _ h ↦ warmup_rank_lt h), by simp⟩

private lemma warmup_adj_to_0 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 0) :
    u = 3 ∨ u = 7 := by fin_cases u <;> simp_all
private lemma warmup_adj_from_2 {v : Fin 13} (h : figWarmupDAG.directed.Adj 2 v) : False := by
  fin_cases v <;> simp_all
private lemma warmup_adj_from_3 {v : Fin 13} (h : figWarmupDAG.directed.Adj 3 v) :
    v = 0 ∨ v = 5 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_3 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 3) : u = 8 := by
  fin_cases u <;> simp_all
private lemma warmup_adj_from_5 {v : Fin 13} (h : figWarmupDAG.directed.Adj 5 v) : False := by
  fin_cases v <;> simp_all
private lemma warmup_adj_from_6 {v : Fin 13} (h : figWarmupDAG.directed.Adj 6 v) :
    v = 1 ∨ v = 2 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_6 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 6) :
    u = 9 ∨ u = 10 ∨ u = 12 := by fin_cases u <;> simp_all
private lemma warmup_adj_from_7 {v : Fin 13} (h : figWarmupDAG.directed.Adj 7 v) : v = 0 := by
  fin_cases v <;> simp_all
private lemma warmup_adj_to_7 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 7) : u = 9 := by
  fin_cases u <;> simp_all
private lemma warmup_adj_from_8 {v : Fin 13} (h : figWarmupDAG.directed.Adj 8 v) :
    v = 3 ∨ v = 9 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_8 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 8) : False := by
  fin_cases u <;> simp_all
private lemma warmup_adj_from_9 {v : Fin 13} (h : figWarmupDAG.directed.Adj 9 v) :
    v = 6 ∨ v = 7 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_9 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 9) :
    u = 8 ∨ u = 10 := by fin_cases u <;> simp_all
private lemma warmup_adj_from_10 {v : Fin 13} (h : figWarmupDAG.directed.Adj 10 v) :
    v = 9 ∨ v = 12 ∨ v = 6 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_10 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 10) : False := by
  fin_cases u <;> simp_all
private lemma warmup_adj_from_11 {v : Fin 13} (h : figWarmupDAG.directed.Adj 11 v) : v = 2 := by
  fin_cases v <;> simp_all
private lemma warmup_adj_to_11 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 11) : u = 12 := by
  fin_cases u <;> simp_all
private lemma warmup_adj_from_12 {v : Fin 13} (h : figWarmupDAG.directed.Adj 12 v) :
    v = 11 ∨ v = 6 := by fin_cases v <;> simp_all
private lemma warmup_adj_to_12 {u : Fin 13} (h : figWarmupDAG.directed.Adj u 12) : u = 10 := by
  fin_cases u <;> simp_all

private lemma warmup_isAdjustmentSet_iff (S : Set (Fin 13)) :
    IsAdjustmentSet figWarmupDAG 0 2 S ↔
      (0 : Fin 13) ∉ S ∧ (1 : Fin 13) ∉ S ∧ (2 : Fin 13) ∉ S := by
  have hd0 : figWarmupDAG.strictDescendants 0 = {1, 2} := by
    ext z; simp only [mem_strictDescendants_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨w, h0w, hwz⟩ := TransGen.head'_iff.mp hz
      have hw1 : w = 1 := by fin_cases w <;> simp_all
      subst hw1; rcases ReflTransGen.cases_head hwz with rfl | ⟨y, h1y, hyz⟩
      · exact .inl rfl
      · have hy2 : y = 2 := by fin_cases y <;> simp_all
        subst hy2; rcases ReflTransGen.cases_head hyz with rfl | ⟨t, h2t, _⟩
        · exact .inr rfl
        · exact (warmup_adj_from_2 h2t).elim
    · rcases hz with rfl | rfl
      · exact .single (by simp)
      · exact .head (b := 1) (by simp) (.single (by simp))
  have hd2 : figWarmupDAG.strictDescendants 2 = ∅ := by
    ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
    intro hz; obtain ⟨w, h2w, _⟩ := TransGen.head'_iff.mp hz; exact warmup_adj_from_2 h2w
  rw [isAdjustmentSet_iff, hd0, hd2]
  simp [Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right,
    Set.disjoint_singleton_right]
  tauto

private lemma isPath_tail {u v w : Fin 13} {s : figWarmupDAG.Step u v}
    {q : figWarmupDAG.Walk v w} (h : (Walk.cons s q).IsPath) : u ∉ q.support ∧ q.IsPath := by
  rwa [Walk.isPath_iff, Walk.support_cons, List.nodup_cons, ← Walk.isPath_iff] at h

private lemma mem_nc_cons {u v w : Fin 13} {s : figWarmupDAG.Step u v}
    {q : figWarmupDAG.Walk v w} {z : Fin 13} (hz : z ∈ q.nonColliders) :
    z ∈ (Walk.cons s q).nonColliders := by
  cases q with
  | nil => simp at hz
  | cons _ _ =>
    rw [Walk.nonColliders_cons_cons]
    split_ifs
    · exact hz
    · exact List.mem_cons_of_mem _ hz

private lemma mem_col_cons {u v w : Fin 13} {s : figWarmupDAG.Step u v}
    {q : figWarmupDAG.Walk v w} {z : Fin 13} (hz : z ∈ q.colliders) :
    z ∈ (Walk.cons s q).colliders := by
  cases q with
  | nil => simp at hz
  | cons _ _ =>
    rw [Walk.colliders_cons_cons]
    split_ifs
    · exact List.mem_cons_of_mem _ hz
    · exact hz

private lemma warmup_walk_from_6 {u : Fin 13} {h₀ : figWarmupDAG.directed.Adj u 6}
    {q : figWarmupDAG.Walk 6 2} (hpath : (Walk.cons (.fwd h₀) q).IsPath)
    (h9 : (9 : Fin 13) ∉ q.support) :
    (6 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders ∨
      ((6 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).colliders ∧
        (12 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders ∧
        (11 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders) := by
  obtain ⟨_, hq_path⟩ := isPath_tail hpath
  cases q with | @cons _ m₁ _ s₁ r =>
    obtain ⟨h6r, hr_path⟩ := isPath_tail hq_path
    cases s₁ with
    | bidir h => simp at h
    | fwd h₁ =>
      exact .inl (by rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)
    | bwd h₁ =>
      have h6col : (6 : Fin 13) ∈ (Walk.cons (.fwd h₀) (Walk.cons (.bwd h₁) r)).colliders := by
        rw [Walk.colliders_cons_cons, Step.hasTermHead_fwd, Step.hasInitHead_bwd]; simp
      rcases warmup_adj_to_6 h₁ with rfl | rfl | rfl
      · exact (h9 (by simp)).elim
      · cases r with | @cons _ m₂ _ s₂ t =>
          obtain ⟨h10t, ht_path⟩ := isPath_tail hr_path
          cases s₂ with
          | bidir h => simp at h
          | bwd h₂ => exact (warmup_adj_to_10 h₂).elim
          | fwd h₂ =>
            rcases warmup_adj_from_10 h₂ with rfl | rfl | rfl
            · exact (h9 (by simp)).elim
            · cases t with | @cons _ m₃ _ s₃ u' =>
                obtain ⟨h12u', _⟩ := isPath_tail ht_path
                cases s₃ with
                | bidir h => simp at h
                | bwd h₃ =>
                  obtain rfl : m₃ = 10 := warmup_adj_to_12 h₃
                  exact (h10t (by simp)).elim
                | fwd h₃ =>
                  rcases warmup_adj_from_12 h₃ with rfl | rfl
                  · cases u' with | @cons _ m₄ _ s₄ v' =>
                      cases s₄ with
                      | bidir h => simp at h
                      | bwd h₄ =>
                        obtain rfl : m₄ = 12 := warmup_adj_to_11 h₄
                        exact (h12u' (by simp)).elim
                      | fwd h₄ =>
                        exact .inr ⟨h6col, mem_nc_cons (mem_nc_cons (by
                            rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)),
                          mem_nc_cons (mem_nc_cons (mem_nc_cons (by
                            rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)))⟩
                  · exact (h6r (by simp)).elim
            · exact (h6r (by simp)).elim
      · cases r with | @cons _ m₂ _ s₂ t =>
          obtain ⟨h12t, _⟩ := isPath_tail hr_path
          cases s₂ with
          | bidir h => simp at h
          | bwd h₂ =>
            obtain rfl : m₂ = 10 := warmup_adj_to_12 h₂
            cases t with | @cons _ m₃ _ s₃ u' =>
              cases s₃ with
              | bidir h => simp at h
              | bwd h₃ => exact (warmup_adj_to_10 h₃).elim
              | fwd h₃ =>
                rcases warmup_adj_from_10 h₃ with rfl | rfl | rfl
                · exact (h9 (by simp)).elim
                · exact (h12t (by simp)).elim
                · exact (h6r (by simp)).elim
          | fwd h₂ =>
            rcases warmup_adj_from_12 h₂ with rfl | rfl
            · cases t with | @cons _ m₃ _ s₃ u' =>
                cases s₃ with
                | bidir h => simp at h
                | bwd h₃ =>
                  obtain rfl : m₃ = 12 := warmup_adj_to_11 h₃
                  exact (h12t (by simp)).elim
                | fwd h₃ =>
                  exact .inr ⟨h6col, mem_nc_cons (by
                      rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp),
                    mem_nc_cons (mem_nc_cons (by
                      rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp))⟩
            · exact (h6r (by simp)).elim

private lemma warmup_walk_from_12 {u : Fin 13} {h₀ : figWarmupDAG.directed.Adj u 12}
    {q : figWarmupDAG.Walk 12 2} (hpath : (Walk.cons (.fwd h₀) q).IsPath) (hu : u = 10)
    (h9 : (9 : Fin 13) ∉ q.support) :
    (6 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders ∨
      ((12 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders ∧
        (11 : Fin 13) ∈ (Walk.cons (.fwd h₀) q).nonColliders) := by
  subst hu
  obtain ⟨h10q, hq_path⟩ := isPath_tail hpath
  cases q with | @cons _ m₁ _ s₁ r =>
    obtain ⟨h12r, _⟩ := isPath_tail hq_path
    cases s₁ with
    | bidir h => simp at h
    | bwd h₁ =>
      obtain rfl : m₁ = 10 := warmup_adj_to_12 h₁
      exact (h10q (by simp)).elim
    | fwd h₁ =>
      rcases warmup_adj_from_12 h₁ with rfl | rfl
      · cases r with | @cons _ m₂ _ s₂ t =>
          cases s₂ with
          | bidir h => simp at h
          | bwd h₂ =>
            obtain rfl : m₂ = 12 := warmup_adj_to_11 h₂
            exact (h12r (by simp)).elim
          | fwd h₂ =>
            exact .inr ⟨by rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp,
              mem_nc_cons (by rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)⟩
      · rcases warmup_walk_from_6 hq_path (fun h ↦ h9 (by simp [h])) with h6 | ⟨_, h12, h11⟩
        · exact .inl (mem_nc_cons h6)
        · exact .inr ⟨mem_nc_cons h12, mem_nc_cons h11⟩

private lemma warmup_walk_from_9_10 {u : Fin 13} {s₀ : figWarmupDAG.Step u 9}
    {h₁ : figWarmupDAG.directed.Adj 10 9} {r : figWarmupDAG.Walk 10 2}
    (hpath : (Walk.cons s₀ (Walk.cons (.bwd h₁) r)).IsPath) :
    (10 : Fin 13) ∈ (Walk.cons s₀ (Walk.cons (.bwd h₁) r)).nonColliders ∧
      ((6 : Fin 13) ∈ (Walk.cons s₀ (Walk.cons (.bwd h₁) r)).nonColliders ∨
        ((12 : Fin 13) ∈ (Walk.cons s₀ (Walk.cons (.bwd h₁) r)).nonColliders ∧
          (11 : Fin 13) ∈ (Walk.cons s₀ (Walk.cons (.bwd h₁) r)).nonColliders)) := by
  obtain ⟨_, h_r⟩ := isPath_tail hpath
  obtain ⟨h9r, hr_path⟩ := isPath_tail h_r
  cases r with | @cons _ m₂ _ s₂ t =>
    have h10m :
        (10 : Fin 13) ∈ (Walk.cons s₀ (Walk.cons (.bwd h₁) (Walk.cons s₂ t))).nonColliders :=
      mem_nc_cons (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
    cases s₂ with
    | bidir h => simp at h
    | bwd h₂ => exact (warmup_adj_to_10 h₂).elim
    | fwd h₂ =>
      rcases warmup_adj_from_10 h₂ with rfl | rfl | rfl
      · exact (h9r (by simp)).elim
      · rcases warmup_walk_from_12 hr_path rfl (fun h ↦ h9r (by simp [h])) with
          h6 | ⟨h12, h11⟩
        · exact ⟨h10m, .inl (mem_nc_cons (mem_nc_cons h6))⟩
        · exact ⟨h10m, .inr ⟨mem_nc_cons (mem_nc_cons h12), mem_nc_cons (mem_nc_cons h11)⟩⟩
      · rcases warmup_walk_from_6 hr_path (fun h ↦ h9r (by simp [h])) with
          h6 | ⟨_, h12, h11⟩
        · exact ⟨h10m, .inl (mem_nc_cons (mem_nc_cons h6))⟩
        · exact ⟨h10m, .inr ⟨mem_nc_cons (mem_nc_cons h12), mem_nc_cons (mem_nc_cons h11)⟩⟩

private def HitsSixWarmup (S : Set (Fin 13)) : Prop :=
  ((7 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S) ∧
  ((3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S) ∧
  ((3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (10 : Fin 13) ∈ S ∨
    (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S) ∧
  ((3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (10 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S) ∧
  ((7 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S) ∧
  ((3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨
    (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S)

private lemma warmup_confPath_clauses {p : figWarmupDAG.Walk 0 2}
    (hp : p ∈ confoundingPaths figWarmupDAG 0 2) (h5 : (5 : Fin 13) ∉ p.colliders) :
    ((7 : Fin 13) ∈ p.nonColliders ∧ (9 : Fin 13) ∈ p.nonColliders ∧
      (((6 : Fin 13) ∈ p.nonColliders ∨
          ((6 : Fin 13) ∈ p.colliders ∧
            (12 : Fin 13) ∈ p.nonColliders ∧ (11 : Fin 13) ∈ p.nonColliders)) ∨
        ((10 : Fin 13) ∈ p.nonColliders ∧ ((6 : Fin 13) ∈ p.nonColliders ∨
          ((12 : Fin 13) ∈ p.nonColliders ∧ (11 : Fin 13) ∈ p.nonColliders))))) ∨
    ((3 : Fin 13) ∈ p.nonColliders ∧ (8 : Fin 13) ∈ p.nonColliders ∧
      (((9 : Fin 13) ∈ p.nonColliders ∧ ((6 : Fin 13) ∈ p.nonColliders ∨
          ((6 : Fin 13) ∈ p.colliders ∧
            (12 : Fin 13) ∈ p.nonColliders ∧ (11 : Fin 13) ∈ p.nonColliders))) ∨
        ((10 : Fin 13) ∈ p.nonColliders ∧ (9 : Fin 13) ∈ p.colliders ∧
          ((6 : Fin 13) ∈ p.nonColliders ∨
            ((12 : Fin 13) ∈ p.nonColliders ∧ (11 : Fin 13) ∈ p.nonColliders))))) := by
  obtain ⟨_, hp_path, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    obtain ⟨h0q, hq_path⟩ := isPath_tail hp_path
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => simp at h
    | bwd h₁ =>
      rcases warmup_adj_to_0 h₁ with rfl | rfl
      · cases q with | @cons _ m₂ _ s₂ r =>
          obtain ⟨h3r, hr_path⟩ := isPath_tail hq_path
          cases s₂ with
          | bidir h => simp at h
          | fwd h₂ =>
            rcases warmup_adj_from_3 h₂ with rfl | rfl
            · exact (h0q (by simp)).elim
            · cases r with | @cons _ m₃ _ s₃ t =>
                cases s₃ with
                | bidir h => simp at h
                | fwd h₃ => exact (warmup_adj_from_5 h₃).elim
                | bwd h₃ =>
                  exact (h5 (mem_col_cons (by
                    rw [Walk.colliders_cons_cons, Step.hasTermHead_fwd, Step.hasInitHead_bwd]
                    simp))).elim
          | bwd h₂ =>
            obtain rfl : m₂ = 8 := warmup_adj_to_3 h₂
            cases r with | @cons _ m₃ _ s₃ t =>
              obtain ⟨h8t, ht_path⟩ := isPath_tail hr_path
              cases s₃ with
              | bidir h => simp at h
              | bwd h₃ => exact (warmup_adj_to_8 h₃).elim
              | fwd h₃ =>
                rcases warmup_adj_from_8 h₃ with rfl | rfl
                · exact (h3r (by simp)).elim
                · have h3m : (3 : Fin 13) ∈ (Walk.cons (.bwd h₁) (.cons (.bwd h₂)
                      (.cons (.fwd h₃) t))).nonColliders := by
                    rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp
                  have h8m : (8 : Fin 13) ∈ (Walk.cons (.bwd h₁) (.cons (.bwd h₂)
                      (.cons (.fwd h₃) t))).nonColliders :=
                    mem_nc_cons (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
                  cases t with | @cons _ m₄ _ s₄ u' =>
                    obtain ⟨h9u', _⟩ := isPath_tail ht_path
                    cases s₄ with
                    | bidir h => simp at h
                    | fwd h₄ =>
                      rcases warmup_adj_from_9 h₄ with rfl | rfl
                      · refine .inr ⟨h3m, h8m, .inl ⟨mem_nc_cons (mem_nc_cons (by
                            rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)), ?_⟩⟩
                        rcases warmup_walk_from_6 ht_path h9u' with h6 | ⟨h6c, h12, h11⟩
                        · exact .inl (mem_nc_cons (mem_nc_cons (mem_nc_cons h6)))
                        · exact .inr ⟨mem_col_cons (mem_col_cons (mem_col_cons h6c)),
                            mem_nc_cons (mem_nc_cons (mem_nc_cons h12)),
                            mem_nc_cons (mem_nc_cons (mem_nc_cons h11))⟩
                      · cases u' with | @cons _ m₅ _ s₅ v' =>
                          cases s₅ with
                          | bidir h => simp at h
                          | bwd h₅ =>
                            obtain rfl : m₅ = 9 := warmup_adj_to_7 h₅
                            exact (h9u' (by simp)).elim
                          | fwd h₅ =>
                            obtain rfl : m₅ = 0 := warmup_adj_from_7 h₅
                            exact (h0q (by simp)).elim
                    | bwd h₄ =>
                      rcases warmup_adj_to_9 h₄ with rfl | rfl
                      · exact (h8t (by simp)).elim
                      · have h9c : (9 : Fin 13) ∈ (Walk.cons (.bwd h₁) (.cons (.bwd h₂)
                            (.cons (.fwd h₃) (.cons (.bwd h₄) u')))).colliders :=
                          mem_col_cons (mem_col_cons (by
                            rw [Walk.colliders_cons_cons, Step.hasTermHead_fwd,
                              Step.hasInitHead_bwd]
                            simp))
                        obtain ⟨h10m, hrest⟩ := warmup_walk_from_9_10 hr_path
                        rcases hrest with h6 | ⟨h12, h11⟩
                        · exact .inr ⟨h3m, h8m, .inr ⟨mem_nc_cons (mem_nc_cons h10m), h9c,
                            .inl (mem_nc_cons (mem_nc_cons h6))⟩⟩
                        · exact .inr ⟨h3m, h8m, .inr ⟨mem_nc_cons (mem_nc_cons h10m), h9c, .inr
                            ⟨mem_nc_cons (mem_nc_cons h12), mem_nc_cons (mem_nc_cons h11)⟩⟩⟩
      · cases q with | @cons _ m₂ _ s₂ r =>
          obtain ⟨h7r, hr_path⟩ := isPath_tail hq_path
          cases s₂ with
          | bidir h => simp at h
          | fwd h₂ =>
            obtain rfl : m₂ = 0 := warmup_adj_from_7 h₂
            exact (h0q (by simp)).elim
          | bwd h₂ =>
            obtain rfl : m₂ = 9 := warmup_adj_to_7 h₂
            have h7m : (7 : Fin 13) ∈ (Walk.cons (.bwd h₁) (.cons (.bwd h₂) r)).nonColliders := by
              rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp
            cases r with | @cons _ m₃ _ s₃ t =>
              obtain ⟨h9t, ht_path⟩ := isPath_tail hr_path
              have h9m : (9 : Fin 13) ∈ (Walk.cons (.bwd h₁) (.cons (.bwd h₂)
                  (.cons s₃ t))).nonColliders :=
                mem_nc_cons (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
              cases s₃ with
              | bidir h => simp at h
              | fwd h₃ =>
                rcases warmup_adj_from_9 h₃ with rfl | rfl
                · rcases warmup_walk_from_6 hr_path h9t with h6 | ⟨h6c, h12, h11⟩
                  · exact .inl ⟨h7m, h9m, .inl (.inl (mem_nc_cons (mem_nc_cons h6)))⟩
                  · exact .inl ⟨h7m, h9m, .inl (.inr ⟨mem_col_cons (mem_col_cons h6c),
                      mem_nc_cons (mem_nc_cons h12), mem_nc_cons (mem_nc_cons h11)⟩)⟩
                · exact (h7r (by simp)).elim
              | bwd h₃ =>
                rcases warmup_adj_to_9 h₃ with rfl | rfl
                · cases t with | @cons _ m₄ _ s₄ u' =>
                    obtain ⟨h8u', hu'_path⟩ := isPath_tail ht_path
                    cases s₄ with
                    | bidir h => simp at h
                    | bwd h₄ => exact (warmup_adj_to_8 h₄).elim
                    | fwd h₄ =>
                      rcases warmup_adj_from_8 h₄ with rfl | rfl
                      · cases u' with | @cons _ m₅ _ s₅ v' =>
                          cases s₅ with
                          | bidir h => simp at h
                          | bwd h₅ =>
                            obtain rfl : m₅ = 8 := warmup_adj_to_3 h₅
                            exact (h8u' (by simp)).elim
                          | fwd h₅ =>
                            rcases warmup_adj_from_3 h₅ with rfl | rfl
                            · exact (h0q (by simp)).elim
                            · cases v' with | @cons _ m₆ _ s₆ w' =>
                                cases s₆ with
                                | bidir h => simp at h
                                | fwd h₆ => exact (warmup_adj_from_5 h₆).elim
                                | bwd h₆ =>
                                  exact (h5 (mem_col_cons (mem_col_cons (mem_col_cons
                                    (mem_col_cons (by
                                      rw [Walk.colliders_cons_cons, Step.hasTermHead_fwd,
                                        Step.hasInitHead_bwd]
                                      simp)))))).elim
                      · exact (h9t (by simp)).elim
                · obtain ⟨h10m, h6 | ⟨h12, h11⟩⟩ := warmup_walk_from_9_10 hq_path
                  · exact .inl ⟨h7m, h9m, .inr ⟨mem_nc_cons h10m, .inl (mem_nc_cons h6)⟩⟩
                  · exact .inl ⟨h7m, h9m, .inr ⟨mem_nc_cons h10m,
                      .inr ⟨mem_nc_cons h12, mem_nc_cons h11⟩⟩⟩

private lemma warmup_hitsSix_of_sufficient {S : Set (Fin 13)}
    (hS : IsSufficientAdjustmentSet figWarmupDAG 0 2 S) : HitsSixWarmup S := by
  have hnc := (isSufficientAdjustmentSet_iff.mp hS).2
  rw [hasConfPathConn_iff] at hnc
  have chk : ∀ (p : figWarmupDAG.Walk 0 2), p ∈ confoundingPaths figWarmupDAG 0 2 →
      (∀ c ∈ p.colliders, c ∈ figWarmupDAG.ancestorSet S) →
      ∃ z ∈ p.nonColliders, z ∈ S := by
    intro p hp hcol
    by_contra hno
    push Not at hno
    exact hnc ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨hp, Walk.isAncestrallyUnblocked_iff.mpr ⟨hno, hcol⟩⟩⟩
  let p1 : figWarmupDAG.Walk 0 2 :=
    .cons (.bwd (v := 7) (by simp)) (.cons (.bwd (v := 9) (by simp))
      (.cons (.fwd (v := 6) (by simp)) (.single (.fwd (by simp)))))
  have hp1_res := chk p1 (mem_confoundingPaths_iff.mpr ⟨by simp [p1],
    Walk.isPath_iff.mpr (by simp [p1]), by simp [p1], by simp [p1]⟩) (by simp [p1])
  have hc1 : (7 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S := by
    simpa [p1, or_assoc] using hp1_res
  let p2 : figWarmupDAG.Walk 0 2 :=
    .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp))
      (.cons (.fwd (v := 9) (by simp)) (.cons (.fwd (v := 6) (by simp))
        (.single (.fwd (by simp))))))
  have hp2_res := chk p2 (mem_confoundingPaths_iff.mpr ⟨by simp [p2],
    Walk.isPath_iff.mpr (by simp [p2]), by simp [p2], by simp [p2]⟩) (by simp [p2])
  have hc2 : (3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S := by
    simpa [p2, or_assoc] using hp2_res
  have h9_anc : (9 : Fin 13) ∈ figWarmupDAG.ancestorSet S := by
    rcases hc1 with h7 | h9 | h6
    · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨7, h7, .single (by simp)⟩
    · exact figWarmupDAG.subset_ancestorSet S h9
    · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨6, h6, .single (by simp)⟩
  let p3 : figWarmupDAG.Walk 0 2 :=
    .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp))
      (.cons (.fwd (v := 9) (by simp)) (.cons (.bwd (v := 10) (by simp))
        (.cons (.fwd (v := 12) (by simp)) (.cons (.fwd (v := 11) (by simp))
          (.single (.fwd (by simp))))))))
  have hp3_res := chk p3 (mem_confoundingPaths_iff.mpr ⟨by simp [p3],
    Walk.isPath_iff.mpr (by simp [p3]), by simp [p3], by simp [p3]⟩)
    (fun c hc ↦ by obtain rfl : c = 9 := (by simpa [p3] using hc); exact h9_anc)
  have hc3 : (3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (10 : Fin 13) ∈ S ∨
      (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S := by simpa [p3, or_assoc] using hp3_res
  let p4 : figWarmupDAG.Walk 0 2 :=
    .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp))
      (.cons (.fwd (v := 9) (by simp)) (.cons (.bwd (v := 10) (by simp))
        (.cons (.fwd (v := 6) (by simp)) (.single (.fwd (by simp)))))))
  have hp4_res := chk p4 (mem_confoundingPaths_iff.mpr ⟨by simp [p4],
    Walk.isPath_iff.mpr (by simp [p4]), by simp [p4], by simp [p4]⟩)
    (fun c hc ↦ by obtain rfl : c = 9 := (by simpa [p4] using hc); exact h9_anc)
  have hc4 : (3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (10 : Fin 13) ∈ S ∨ (6 : Fin 13) ∈ S := by
    simpa [p4, or_assoc] using hp4_res
  have hc5 : (7 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S := by
    by_contra h5; push Not at h5
    have h6 : (6 : Fin 13) ∈ S :=
      hc1.elim (fun h ↦ (h5.1 h).elim) fun h ↦ h.elim (fun h ↦ (h5.2.1 h).elim) id
    let p5 : figWarmupDAG.Walk 0 2 :=
      .cons (.bwd (v := 7) (by simp)) (.cons (.bwd (v := 9) (by simp))
        (.cons (.fwd (v := 6) (by simp)) (.cons (.bwd (v := 12) (by simp))
          (.cons (.fwd (v := 11) (by simp)) (.single (.fwd (by simp)))))))
    have hp5_res := chk p5 (mem_confoundingPaths_iff.mpr ⟨by simp [p5],
      Walk.isPath_iff.mpr (by simp [p5]), by simp [p5], by simp [p5]⟩)
      (fun c hc ↦ by
        obtain rfl : c = 6 := by simpa [p5] using hc
        exact figWarmupDAG.subset_ancestorSet S h6)
    rcases (by simpa [p5, or_assoc] using hp5_res :
        (7 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨ (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S) with
      h | h | h | h
    · exact h5.1 h
    · exact h5.2.1 h
    · exact h5.2.2.1 h
    · exact h5.2.2.2 h
  have hc6 : (3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨
      (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S := by
    by_contra h6; push Not at h6
    have h6_mem : (6 : Fin 13) ∈ S :=
      hc2.elim (fun h ↦ (h6.1 h).elim) fun h ↦ h.elim (fun h ↦ (h6.2.1 h).elim)
        fun h ↦ h.elim (fun h ↦ (h6.2.2.1 h).elim) id
    let p6 : figWarmupDAG.Walk 0 2 :=
      .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp))
        (.cons (.fwd (v := 9) (by simp)) (.cons (.fwd (v := 6) (by simp))
          (.cons (.bwd (v := 12) (by simp)) (.cons (.fwd (v := 11) (by simp))
            (.single (.fwd (by simp))))))))
    have hp6_res := chk p6 (mem_confoundingPaths_iff.mpr ⟨by simp [p6],
      Walk.isPath_iff.mpr (by simp [p6]), by simp [p6], by simp [p6]⟩)
      (fun c hc ↦ by
        obtain rfl : c = 6 := by simpa [p6] using hc
        exact figWarmupDAG.subset_ancestorSet S h6_mem)
    rcases (by simpa [p6, or_assoc] using hp6_res :
        (3 : Fin 13) ∈ S ∨ (8 : Fin 13) ∈ S ∨ (9 : Fin 13) ∈ S ∨
          (12 : Fin 13) ∈ S ∨ (11 : Fin 13) ∈ S) with h | h | h | h | h
    · exact h6.1 h
    · exact h6.2.1 h
    · exact h6.2.2.1 h
    · exact h6.2.2.2.1 h
    · exact h6.2.2.2.2 h
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩

private lemma warmup_sufficient_of_not_five_of_hitsSix {S : Set (Fin 13)}
    (h0 : (0 : Fin 13) ∉ S) (h1 : (1 : Fin 13) ∉ S) (h2 : (2 : Fin 13) ∉ S)
    (h5 : (5 : Fin 13) ∉ S) (hhits : HitsSixWarmup S) :
    IsSufficientAdjustmentSet figWarmupDAG 0 2 S := by
  rw [isSufficientAdjustmentSet_iff, warmup_isAdjustmentSet_iff, hasConfPathConn_iff]
  refine ⟨⟨h0, h1, h2⟩, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨hp_cp, hp_unb⟩ := mem_unblockedConfoundingPaths_iff.mp hp
  obtain ⟨hnc, hcol⟩ := Walk.isAncestrallyUnblocked_iff.mp hp_unb
  have h5_ncol : (5 : Fin 13) ∉ p.colliders := by
    intro h5c
    obtain ⟨z, hzS, h5z⟩ := mem_ancestorSet_iff_reflTransGen.mp (hcol 5 h5c)
    rcases ReflTransGen.cases_head h5z with rfl | ⟨w, hw, _⟩
    · exact h5 hzS
    · exact warmup_adj_from_5 hw
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hhits
  rcases warmup_confPath_clauses hp_cp h5_ncol with
    ⟨h7m, h9m, ⟨h6m | ⟨_, h12m, h11m⟩⟩ | ⟨_, h6m | ⟨h12m, h11m⟩⟩⟩ |
    ⟨h3m, h8m, ⟨h9m, h6m | ⟨_, h12m, h11m⟩⟩ | ⟨h10m, _, h6m | ⟨h12m, h11m⟩⟩⟩
  · rcases hc1 with h | h | h <;> [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
  · rcases hc5 with h | h | h | h <;>
      [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 12 h12m h; exact hnc 11 h11m h]
  · rcases hc1 with h | h | h <;> [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
  · rcases hc5 with h | h | h | h <;>
      [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 12 h12m h; exact hnc 11 h11m h]
  · rcases hc2 with h | h | h | h <;>
      [exact hnc 3 h3m h; exact hnc 8 h8m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
  · rcases hc6 with h | h | h | h | h <;>
      [exact hnc 3 h3m h; exact hnc 8 h8m h; exact hnc 9 h9m h;
        exact hnc 12 h12m h; exact hnc 11 h11m h]
  · rcases hc4 with h | h | h | h <;>
      [exact hnc 3 h3m h; exact hnc 8 h8m h; exact hnc 10 h10m h; exact hnc 6 h6m h]
  · rcases hc3 with h | h | h | h | h <;>
      [exact hnc 3 h3m h; exact hnc 8 h8m h; exact hnc 10 h10m h;
        exact hnc 12 h12m h; exact hnc 11 h11m h]

private lemma warmup_hitsSix_iff_seven_pairs (S : Set (Fin 13)) :
    HitsSixWarmup S ↔
      ({9, 10} : Set (Fin 13)) ⊆ S ∨ ({3, 9} : Set (Fin 13)) ⊆ S ∨
        ({7, 8} : Set (Fin 13)) ⊆ S ∨ ({8, 9} : Set (Fin 13)) ⊆ S ∨
        ({6, 12} : Set (Fin 13)) ⊆ S ∨ ({6, 11} : Set (Fin 13)) ⊆ S ∨
        ({3, 7} : Set (Fin 13)) ⊆ S := by
  have sub_pair : ∀ {a b : Fin 13}, a ∈ S → b ∈ S → ({a, b} : Set (Fin 13)) ⊆ S := by
    intro a b ha hb z hz; rcases hz with rfl | rfl <;> assumption
  refine ⟨fun ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h9 : (9 : Fin 13) ∈ S
    · by_cases h10 : (10 : Fin 13) ∈ S
      · exact .inl (sub_pair h9 h10)
      · by_cases h3 : (3 : Fin 13) ∈ S
        · exact .inr (.inl (sub_pair h3 h9))
        · by_cases h8 : (8 : Fin 13) ∈ S
          · exact .inr (.inr (.inr (.inl (sub_pair h8 h9))))
          · have h6 : (6 : Fin 13) ∈ S := by
              rcases hc4 with h | h | h | h <;> [exact (h3 h).elim; exact (h8 h).elim;
                exact (h10 h).elim; exact h]
            rcases hc3 with h | h | h | h | h
            · exact (h3 h).elim
            · exact (h8 h).elim
            · exact (h10 h).elim
            · exact .inr (.inr (.inr (.inr (.inl (sub_pair h6 h)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl (sub_pair h6 h))))))
    · by_cases h7 : (7 : Fin 13) ∈ S
      · by_cases h8 : (8 : Fin 13) ∈ S
        · exact .inr (.inr (.inl (sub_pair h7 h8)))
        · by_cases h3 : (3 : Fin 13) ∈ S
          · exact .inr (.inr (.inr (.inr (.inr (.inr (sub_pair h3 h7))))))
          · have h6 : (6 : Fin 13) ∈ S := by
              rcases hc2 with h | h | h | h <;> [exact (h3 h).elim; exact (h8 h).elim;
                exact (h9 h).elim; exact h]
            rcases hc6 with h | h | h | h | h
            · exact (h3 h).elim
            · exact (h8 h).elim
            · exact (h9 h).elim
            · exact .inr (.inr (.inr (.inr (.inl (sub_pair h6 h)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl (sub_pair h6 h))))))
      · have h6 : (6 : Fin 13) ∈ S := by
          rcases hc1 with h | h | h <;> [exact (h7 h).elim; exact (h9 h).elim; exact h]
        rcases hc5 with h | h | h | h
        · exact (h7 h).elim
        · exact (h9 h).elim
        · exact .inr (.inr (.inr (.inr (.inl (sub_pair h6 h)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl (sub_pair h6 h))))))
  · rcases h with hsub | hsub | hsub | hsub | hsub | hsub | hsub
    · exact ⟨.inr (.inl (hsub (by simp))), .inr (.inr (.inl (hsub (by simp)))),
        .inr (.inr (.inl (hsub (by simp)))), .inr (.inr (.inl (hsub (by simp)))),
        .inr (.inl (hsub (by simp))), .inr (.inr (.inl (hsub (by simp))))⟩
    · exact ⟨.inr (.inl (hsub (by simp))), .inl (hsub (by simp)), .inl (hsub (by simp)),
        .inl (hsub (by simp)), .inr (.inl (hsub (by simp))), .inl (hsub (by simp))⟩
    · exact ⟨.inl (hsub (by simp)), .inr (.inl (hsub (by simp))), .inr (.inl (hsub (by simp))),
        .inr (.inl (hsub (by simp))), .inl (hsub (by simp)), .inr (.inl (hsub (by simp)))⟩
    · exact ⟨.inr (.inl (hsub (by simp))), .inr (.inl (hsub (by simp))),
        .inr (.inl (hsub (by simp))), .inr (.inl (hsub (by simp))),
        .inr (.inl (hsub (by simp))), .inr (.inl (hsub (by simp)))⟩
    · exact ⟨.inr (.inr (hsub (by simp))), .inr (.inr (.inr (hsub (by simp)))),
        .inr (.inr (.inr (.inl (hsub (by simp))))), .inr (.inr (.inr (hsub (by simp)))),
        .inr (.inr (.inl (hsub (by simp)))), .inr (.inr (.inr (.inl (hsub (by simp)))))⟩
    · exact ⟨.inr (.inr (hsub (by simp))), .inr (.inr (.inr (hsub (by simp)))),
        .inr (.inr (.inr (.inr (hsub (by simp))))), .inr (.inr (.inr (hsub (by simp)))),
        .inr (.inr (.inr (hsub (by simp)))), .inr (.inr (.inr (.inr (hsub (by simp)))))⟩
    · exact ⟨.inl (hsub (by simp)), .inl (hsub (by simp)), .inl (hsub (by simp)),
        .inl (hsub (by simp)), .inl (hsub (by simp)), .inl (hsub (by simp))⟩

private lemma ssubset_pair_subsingleton {α : Type*} {a b : α} {S' : Set α}
    (h : S' ⊂ ({a, b} : Set α)) : S'.Subsingleton := by
  obtain ⟨hsub, hnsub⟩ := h
  by_cases ha : a ∈ S'
  · have hb : b ∉ S' := fun hb ↦ hnsub fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
    intro x hx y hy
    rcases hsub hx with rfl | rfl
    · rcases hsub hy with rfl | rfl
      · rfl
      · exact (hb hy).elim
    · exact (hb hx).elim
  · intro x hx y hy
    rcases hsub hx with rfl | rfl
    · exact (ha hx).elim
    · rcases hsub hy with rfl | rfl
      · exact (ha hy).elim
      · rfl

private lemma warmup_pair_suff {a b : Fin 13} (h0a : a ≠ 0) (h0b : b ≠ 0)
    (h1a : a ≠ 1) (h1b : b ≠ 1) (h2a : a ≠ 2) (h2b : b ≠ 2) (h5a : a ≠ 5) (h5b : b ≠ 5)
    (hhits : HitsSixWarmup {a, b}) : IsSufficientAdjustmentSet figWarmupDAG 0 2 {a, b} :=
  warmup_sufficient_of_not_five_of_hitsSix
    (by rintro (rfl | rfl) <;> [exact h0a rfl; exact h0b rfl])
    (by rintro (rfl | rfl) <;> [exact h1a rfl; exact h1b rfl])
    (by rintro (rfl | rfl) <;> [exact h2a rfl; exact h2b rfl])
    (by rintro (rfl | rfl) <;> [exact h5a rfl; exact h5b rfl]) hhits

private lemma warmup_pair_minSuff {a b : Fin 13} (h0a : a ≠ 0) (h0b : b ≠ 0)
    (h1a : a ≠ 1) (h1b : b ≠ 1) (h2a : a ≠ 2) (h2b : b ≠ 2) (h5a : a ≠ 5) (h5b : b ≠ 5)
    (hhits : HitsSixWarmup {a, b}) : IsMinimalSufficientAdjustmentSet figWarmupDAG 0 2 {a, b} := by
  refine isMinimalSufficientAdjustmentSet_iff.mpr
    ⟨warmup_pair_suff h0a h0b h1a h1b h2a h2b h5a h5b hhits, fun S' hS' hS'_suff ↦ ?_⟩
  have hsub := ssubset_pair_subsingleton hS'
  rcases (warmup_hitsSix_iff_seven_pairs S').mp (warmup_hitsSix_of_sufficient hS'_suff) with
    h | h | h | h | h | h | h
  · exact absurd (hsub (h (a := 9) (by simp)) (h (a := 10) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 3) (by simp)) (h (a := 9) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 7) (by simp)) (h (a := 8) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 8) (by simp)) (h (a := 9) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 12) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 11) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 3) (by simp)) (h (a := 7) (by simp))) (by decide)

/-- Complete classification of minimal sufficient adjustment sets for `(0, 2)` (`(X, Y)`) in
`figWarmupDAG`: the unique seven minimal sufficient adjustment sets are `{9, 10}` (`{F, E}`),
`{3, 9}` (`{T, F}`), `{7, 8}` (`{G, O}`), `{8, 9}` (`{O, F}`), `{6, 12}` (`{N, D}`), `{6, 11}`
(`{N, W}`), and `{3, 7}` (`{T, G}`). -/
theorem isMinimalSufficientAdjustmentSet_figWarmupDAG_iff (S : Set (Fin 13)) :
    IsMinimalSufficientAdjustmentSet figWarmupDAG 0 2 S ↔
      S = {9, 10} ∨ S = {3, 9} ∨ S = {7, 8} ∨ S = {8, 9} ∨
        S = {6, 12} ∨ S = {6, 11} ∨ S = {3, 7} := by
  have mp_pair : ∀ {a b : Fin 13}, ({a, b} : Set (Fin 13)) ⊆ S →
      IsSufficientAdjustmentSet figWarmupDAG 0 2 {a, b} →
      (∀ S', S' ⊂ S → ¬ IsSufficientAdjustmentSet figWarmupDAG 0 2 S') → S = {a, b} := by
    intro a b hsub hsuff hmin
    by_contra hne
    exact hmin {a, b} ⟨hsub, fun h ↦ hne (Subset.antisymm h hsub)⟩ hsuff
  refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hS_suff, hS_min⟩ := isMinimalSufficientAdjustmentSet_iff.mp hS
    rcases (warmup_hitsSix_iff_seven_pairs S).mp (warmup_hitsSix_of_sufficient hS_suff) with
      h | h | h | h | h | h | h
    · exact .inl <| mp_pair h (warmup_pair_suff (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inl Subset.rfl))) hS_min
    · exact .inr <| .inl <| mp_pair h (warmup_pair_suff (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inl Subset.rfl)))) hS_min
    · exact .inr <| .inr <| .inl <| mp_pair h (warmup_pair_suff (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inr (.inl Subset.rfl))))) hS_min
    · exact .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_suff (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inl Subset.rfl)))))) hS_min
    · exact .inr <| .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_suff (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inr (.inl Subset.rfl))))))) hS_min
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_suff
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inl Subset.rfl)))))))) hS_min
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| mp_pair h (warmup_pair_suff
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inr Subset.rfl)))))))) hS_min
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inl Subset.rfl))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inl Subset.rfl)))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inr (.inl Subset.rfl))))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inr (.inr (.inl Subset.rfl)))))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr (.inr (.inr (.inr (.inr (.inl Subset.rfl))))))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inl Subset.rfl)))))))
    · exact warmup_pair_minSuff (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsSix_iff_seven_pairs _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inr Subset.rfl)))))))

private def HitsWarmupArcs (C : Set (Fin 13)) : Prop :=
  ((7 : Fin 13) ∈ C ∨ (9 : Fin 13) ∈ C ∨ (6 : Fin 13) ∈ C) ∧
  ((7 : Fin 13) ∈ C ∨ (9 : Fin 13) ∈ C ∨ (10 : Fin 13) ∈ C ∨
    (12 : Fin 13) ∈ C ∨ (11 : Fin 13) ∈ C) ∧
  ((3 : Fin 13) ∈ C ∨ (8 : Fin 13) ∈ C ∨ (9 : Fin 13) ∈ C ∨ (6 : Fin 13) ∈ C)

private lemma warmup_hitsArcs_iff_seven_sets (C : Set (Fin 13)) :
    HitsWarmupArcs C ↔
      ({9} : Set (Fin 13)) ⊆ C ∨ ({3, 7} : Set (Fin 13)) ⊆ C ∨
        ({6, 7} : Set (Fin 13)) ⊆ C ∨ ({7, 8} : Set (Fin 13)) ⊆ C ∨
        ({6, 12} : Set (Fin 13)) ⊆ C ∨ ({6, 11} : Set (Fin 13)) ⊆ C ∨
        ({6, 10} : Set (Fin 13)) ⊆ C := by
  have sub_pair : ∀ {a b : Fin 13}, a ∈ C → b ∈ C → ({a, b} : Set (Fin 13)) ⊆ C := by
    intro a b ha hb z hz; rcases hz with rfl | rfl <;> assumption
  refine ⟨fun ⟨hc1, hc2, hc3⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h9 : (9 : Fin 13) ∈ C
    · exact .inl (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact h9)
    · by_cases h6 : (6 : Fin 13) ∈ C
      · rcases hc2 with h | h | h | h | h
        · exact .inr (.inr (.inl (sub_pair h6 h)))
        · exact (h9 h).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (sub_pair h6 h))))))
        · exact .inr (.inr (.inr (.inr (.inl (sub_pair h6 h)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl (sub_pair h6 h))))))
      · have h7 : (7 : Fin 13) ∈ C := by
          rcases hc1 with h | h | h <;> [exact h; exact (h9 h).elim; exact (h6 h).elim]
        rcases hc3 with h | h | h | h
        · exact .inr (.inl (sub_pair h h7))
        · exact .inr (.inr (.inr (.inl (sub_pair h7 h))))
        · exact (h9 h).elim
        · exact (h6 h).elim
  · rcases h with h | h | h | h | h | h | h
    · have h9 : (9 : Fin 13) ∈ C := h (by simp)
      exact ⟨.inr (.inl h9), .inr (.inl h9), .inr (.inr (.inl h9))⟩
    · exact ⟨.inl (h (by simp)), .inl (h (by simp)), .inl (h (by simp))⟩
    · exact ⟨.inl (h (by simp)), .inl (h (by simp)), .inr (.inr (.inr (h (by simp))))⟩
    · exact ⟨.inl (h (by simp)), .inl (h (by simp)), .inr (.inl (h (by simp)))⟩
    · exact ⟨.inr (.inr (h (by simp))), .inr (.inr (.inr (.inl (h (by simp))))),
        .inr (.inr (.inr (h (by simp))))⟩
    · exact ⟨.inr (.inr (h (by simp))), .inr (.inr (.inr (.inr (h (by simp))))),
        .inr (.inr (.inr (h (by simp))))⟩
    · exact ⟨.inr (.inr (h (by simp))), .inr (.inr (.inl (h (by simp)))),
        .inr (.inr (.inr (h (by simp))))⟩

private lemma warmup_isPrimary_0_2_iff (C : Set (Fin 13)) :
    IsPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ C ↔
      (0 : Fin 13) ∉ C ∧ (1 : Fin 13) ∉ C ∧ (2 : Fin 13) ∉ C ∧ HitsWarmupArcs C := by
  rw [isPrimaryAdjustmentSet_iff, warmup_isAdjustmentSet_iff, empty_union, hasConfArcConn_iff]
  refine ⟨fun ⟨hadj, hn⟩ ↦ ⟨hadj.1, hadj.2.1, hadj.2.2, ?_⟩,
    fun ⟨h0, h1, h2, hhits⟩ ↦ ⟨⟨h0, h1, h2⟩, ?_⟩⟩
  · have chk : ∀ (p : figWarmupDAG.Walk 0 2), p ∈ confoundingArcs figWarmupDAG 0 2 →
        ∃ z ∈ p.nonColliders, z ∈ C := fun p hp ↦ by
      by_contra hno; push Not at hno
      exact hn ⟨p, mem_unblockedConfoundingArcs_iff.mpr
        ⟨hp, Walk.isAncestrallyUnblocked_iff.mpr ⟨hno, fun c hc ↦ by
          have hcf := Walk.isColliderFree_iff.mp (mem_confoundingArcs_iff.mp hp).2.2.2.2
          rw [hcf] at hc; simp at hc⟩⟩⟩
    let w1 : figWarmupDAG.Walk 0 2 :=
      .cons (.bwd (v := 7) (by simp)) (.cons (.bwd (v := 9) (by simp))
        (.cons (.fwd (v := 6) (by simp)) (.single (.fwd (by simp)))))
    have ha1 := chk w1 (mem_confoundingArcs_iff.mpr
      ⟨by simp [w1], Walk.isPath_iff.mpr (by simp [w1]),
       by simp [w1], by simp [w1], Walk.isColliderFree_iff.mpr (by simp [w1])⟩)
    let w2 : figWarmupDAG.Walk 0 2 :=
      .cons (.bwd (v := 7) (by simp)) (.cons (.bwd (v := 9) (by simp))
        (.cons (.bwd (v := 10) (by simp)) (.cons (.fwd (v := 12) (by simp))
          (.cons (.fwd (v := 11) (by simp)) (.single (.fwd (by simp)))))))
    have ha2 := chk w2 (mem_confoundingArcs_iff.mpr
      ⟨by simp [w2], Walk.isPath_iff.mpr (by simp [w2]),
       by simp [w2], by simp [w2], Walk.isColliderFree_iff.mpr (by simp [w2])⟩)
    let w3 : figWarmupDAG.Walk 0 2 :=
      .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp))
        (.cons (.fwd (v := 9) (by simp)) (.cons (.fwd (v := 6) (by simp))
          (.single (.fwd (by simp))))))
    have ha3 := chk w3 (mem_confoundingArcs_iff.mpr
      ⟨by simp [w3], Walk.isPath_iff.mpr (by simp [w3]),
       by simp [w3], by simp [w3], Walk.isColliderFree_iff.mpr (by simp [w3])⟩)
    exact ⟨by simpa [w1, or_assoc] using ha1, by simpa [w2, or_assoc] using ha2,
      by simpa [w3, or_assoc] using ha3⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hcf := Walk.isColliderFree_iff.mp (mem_confoundingArcs_iff.mp hp_arc).2.2.2.2
    have h5n : (5 : Fin 13) ∉ p.colliders := by rw [hcf]; simp
    have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
    obtain ⟨hc1, hc2, hc3⟩ := hhits
    rcases warmup_confPath_clauses (confoundingArcs_subset_confoundingPaths _ 0 2 hp_arc) h5n with
      ⟨h7m, h9m, ⟨h6m | ⟨h6c, _⟩⟩ | ⟨h10m, h6m | ⟨h12m, h11m⟩⟩⟩ |
      ⟨h3m, h8m, ⟨h9m, h6m | ⟨h6c, _⟩⟩ | ⟨_, h9c, _⟩⟩
    · rcases hc1 with h | h | h <;> [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
    · rw [hcf] at h6c; simp at h6c
    · rcases hc1 with h | h | h <;> [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
    · rcases hc2 with h | h | h | h | h <;>
        [exact hnc 7 h7m h; exact hnc 9 h9m h; exact hnc 10 h10m h;
          exact hnc 12 h12m h; exact hnc 11 h11m h]
    · rcases hc3 with h | h | h | h <;>
        [exact hnc 3 h3m h; exact hnc 8 h8m h; exact hnc 9 h9m h; exact hnc 6 h6m h]
    · rw [hcf] at h6c; simp at h6c
    · rw [hcf] at h9c; simp at h9c

private lemma warmup_pair_prim {a b : Fin 13} (h0a : a ≠ 0) (h0b : b ≠ 0)
    (h1a : a ≠ 1) (h1b : b ≠ 1) (h2a : a ≠ 2) (h2b : b ≠ 2) (hhits : HitsWarmupArcs {a, b}) :
    IsPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ {a, b} :=
  (warmup_isPrimary_0_2_iff {a, b}).mpr
    ⟨by rintro (rfl | rfl) <;> [exact h0a rfl; exact h0b rfl],
     by rintro (rfl | rfl) <;> [exact h1a rfl; exact h1b rfl],
     by rintro (rfl | rfl) <;> [exact h2a rfl; exact h2b rfl], hhits⟩

private lemma warmup_pair_minPrim {a b : Fin 13} (ha9 : a ≠ 9) (hb9 : b ≠ 9)
    (h0a : a ≠ 0) (h0b : b ≠ 0) (h1a : a ≠ 1) (h1b : b ≠ 1) (h2a : a ≠ 2) (h2b : b ≠ 2)
    (hhits : HitsWarmupArcs {a, b}) :
    IsMinimalPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ {a, b} := by
  refine isMinimalPrimaryAdjustmentSet_iff.mpr
    ⟨warmup_pair_prim h0a h0b h1a h1b h2a h2b hhits, fun C' hC' hC'p ↦ ?_⟩
  have hsub := ssubset_pair_subsingleton hC'
  have h9n : (9 : Fin 13) ∉ C' := fun h9 ↦
    (hC'.subset h9).elim (fun h ↦ ha9 h.symm) (fun h ↦ hb9 h.symm)
  rcases (warmup_hitsArcs_iff_seven_sets C').mp
      ((warmup_isPrimary_0_2_iff C').mp hC'p).2.2.2 with h | h | h | h | h | h | h
  · exact h9n (h (a := 9) (by simp))
  · exact absurd (hsub (h (a := 3) (by simp)) (h (a := 7) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 7) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 7) (by simp)) (h (a := 8) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 12) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 11) (by simp))) (by decide)
  · exact absurd (hsub (h (a := 6) (by simp)) (h (a := 10) (by simp))) (by decide)

/-- Step 2 of `fig:warmup` (`main.tex:1968–1971`): complete classification of the seven minimal
primary (and target-admissible primary) adjustment sets for `(0, 2)` (`(X, Y)`) relative to `∅`:
`{9}`, `{3, 7}`, `{6, 7}`, `{7, 8}`, `{6, 12}`, `{6, 11}`, and `{6, 10}`. -/
theorem isMinimalPrimaryAdjustmentSet_figWarmupDAG_0_2_iff (C : Set (Fin 13)) :
    IsMinimalPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ C ↔
      C = {9} ∨ C = {3, 7} ∨ C = {6, 7} ∨ C = {7, 8} ∨
        C = {6, 12} ∨ C = {6, 11} ∨ C = {6, 10} := by
  have h9_min : IsMinimalPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ {9} := by
    refine isMinimalPrimaryAdjustmentSet_iff.mpr ⟨(warmup_isPrimary_0_2_iff {9}).mpr
      ⟨by decide, by decide, by decide, (warmup_hitsArcs_iff_seven_sets _).mpr (.inl Subset.rfl)⟩,
      fun C' hC' hC'p ↦ ?_⟩
    obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hh := ((warmup_isPrimary_0_2_iff ∅).mp hC'p).2.2.2
    simp [HitsWarmupArcs] at hh
  have mp_pair : ∀ {a b : Fin 13}, ({a, b} : Set (Fin 13)) ⊆ C →
      IsPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ {a, b} →
      (∀ C', C' ⊂ C → ¬ IsPrimaryAdjustmentSet figWarmupDAG 0 2 ∅ C') → C = {a, b} := by
    intro a b hsub hp hmin
    by_contra hne
    exact hmin {a, b} ⟨hsub, fun h ↦ hne (Subset.antisymm h hsub)⟩ hp
  refine ⟨fun hC ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hCp, hCmin⟩ := isMinimalPrimaryAdjustmentSet_iff.mp hC
    rcases (warmup_hitsArcs_iff_seven_sets C).mp
        ((warmup_isPrimary_0_2_iff C).mp hCp).2.2.2 with h | h | h | h | h | h | h
    · exact .inl (by
        by_contra hne
        exact hCmin {9} ⟨h, fun h' ↦ hne (Subset.antisymm h' h)⟩
          (isMinimalPrimaryAdjustmentSet_iff.mp h9_min).1)
    · exact .inr <| .inl <| mp_pair h (warmup_pair_prim (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inl Subset.rfl)))) hCmin
    · exact .inr <| .inr <| .inl <| mp_pair h (warmup_pair_prim (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inr (.inl Subset.rfl))))) hCmin
    · exact .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_prim (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inl Subset.rfl)))))) hCmin
    · exact .inr <| .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_prim (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inr (.inl Subset.rfl))))))) hCmin
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl <| mp_pair h (warmup_pair_prim
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inl Subset.rfl)))))))) hCmin
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| mp_pair h (warmup_pair_prim
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inr Subset.rfl)))))))) hCmin
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h9_min
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inl Subset.rfl)))
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inr (.inl Subset.rfl))))
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inr (.inr (.inl Subset.rfl)))))
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr (.inr (.inr (.inr (.inr (.inl Subset.rfl))))))
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inl Subset.rfl)))))))
    · exact warmup_pair_minPrim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((warmup_hitsArcs_iff_seven_sets _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inr Subset.rfl)))))))

/-- Step 2 target-admissible primary sets for `figWarmupDAG` coincide with the minimal primary
adjustment sets `isMinimalPrimaryAdjustmentSet_figWarmupDAG_0_2_iff`. -/
theorem isMinimalTargetPrimaryAdjustmentSet_figWarmupDAG_0_2_iff (C : Set (Fin 13)) :
    IsMinimalTargetPrimaryAdjustmentSet figWarmupDAG 0 2 0 2 ∅ C ↔
      C = {9} ∨ C = {3, 7} ∨ C = {6, 7} ∨ C = {7, 8} ∨
        C = {6, 12} ∨ C = {6, 11} ∨ C = {6, 10} := by
  rw [isMinimalTargetPrimaryAdjustmentSet_self_iff,
    isMinimalPrimaryAdjustmentSet_figWarmupDAG_0_2_iff]

/-- Step 1 of `fig:warmup` (`main.tex:1958–1965`): initial min-cut equals `1`. -/
theorem figWarmupDAG_step1_minCut : minCut (0 : Fin 13) 2 ⟨∅, ∅, ∅⟩ = 1 :=
  minCut_empty_eq_one (by decide)

/-- Step 3 of `fig:warmup` (`main.tex:2058`):
- Literal `FindPrimary((F, Y); ∅)` fails because `{10}` (`{E}`) is not primary for `(9, 2)`
  relative to `∅` (leaving `9 ← 8 → 3 → 0 → 1 → 2` unblocked);
- Under the repaired conditioning set `S̄ \ {9, 2} = {0}` (`{X}`), `{10}` is a minimal primary and
  minimal target-admissible primary adjustment set for `(9, 2)` relative to `{0}`. -/
theorem figWarmupDAG_step3 :
    ¬ IsPrimaryAdjustmentSet figWarmupDAG 9 2 ∅ {10} ∧
      IsMinimalPrimaryAdjustmentSet figWarmupDAG 9 2 {0} {10} ∧
      IsMinimalTargetPrimaryAdjustmentSet figWarmupDAG 0 2 9 2 {0} {10} := by
  have hnot : ¬ IsPrimaryAdjustmentSet figWarmupDAG 9 2 ∅ {10} := by
    intro hp
    let w : figWarmupDAG.Walk 9 2 :=
      .cons (.bwd (v := 8) (by simp)) (.cons (.fwd (v := 3) (by simp))
        (.cons (.fwd (v := 0) (by simp)) (.cons (.fwd (v := 1) (by simp))
          (.single (.fwd (by simp))))))
    refine (isPrimaryAdjustmentSet_iff.mp hp).2 (hasConfArcConn_iff.mpr ⟨w,
      mem_unblockedConfoundingArcs_iff.mpr ⟨mem_confoundingArcs_iff.mpr ⟨by simp [w],
        Walk.isPath_iff.mpr (by simp [w]), by simp [w], by simp [w],
        Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩)
    rcases (by simpa [w] using hz : z = 8 ∨ z = 3 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl | rfl <;>
      decide
  have hconn : HasConfArcConn figWarmupDAG 9 2 {0} := by
    let w : figWarmupDAG.Walk 9 2 :=
      .cons (.bwd (v := 10) (by simp)) (.cons (.fwd (v := 6) (by simp)) (.single (.fwd (by simp))))
    refine hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w]),
        by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
    rcases (by simpa [w] using hz : z = 10 ∨ z = 6) with rfl | rfl <;> decide
  have hadj92 : IsAdjustmentSet figWarmupDAG 9 2 {10} := by
    rw [isAdjustmentSet_iff]
    refine ⟨fun z hz ↦ ?_, disjoint_left.mpr fun z hz ↦ ?_, disjoint_left.mpr fun z hz ↦ ?_⟩
    · obtain rfl : z = 10 := by simpa using hz
      decide
    · obtain rfl : z = 10 := by simpa using hz
      exact not_mem_strictDescendants_of_rank' warmupRank (fun _ _ h ↦ warmup_rank_lt h)
        (by decide)
    · obtain rfl : z = 10 := by simpa using hz
      exact not_mem_strictDescendants_of_rank' warmupRank (fun _ _ h ↦ warmup_rank_lt h)
        (by decide)
  have hblk : ¬ HasConfArcConn figWarmupDAG 9 2 ({0} ∪ {10}) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    obtain ⟨_, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
    have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
    cases p with
    | @cons _ m₁ _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      obtain ⟨h9q, hq_path⟩ := isPath_tail hp_path
      cases s₁ with
      | fwd _ => simp at hinit
      | bidir h => simp at h
      | bwd h₁ =>
        rcases warmup_adj_to_9 h₁ with rfl | rfl
        · cases q with
          | @cons _ m₂ _ s₂ r =>
            obtain ⟨h8r, hr_path⟩ := isPath_tail hq_path
            cases s₂ with
            | bidir h => simp at h
            | bwd h₂ => exact (warmup_adj_to_8 h₂).elim
            | fwd h₂ =>
              rcases warmup_adj_from_8 h₂ with rfl | rfl
              · cases r with
                | @cons _ m₃ _ s₃ t =>
                  cases s₃ with
                  | bidir h => simp at h
                  | bwd h₃ =>
                    obtain rfl : m₃ = 8 := warmup_adj_to_3 h₃; exact h8r (by simp)
                  | fwd h₃ =>
                    rcases warmup_adj_from_3 h₃ with rfl | rfl
                    · cases t with
                      | cons _ _ =>
                        exact hnc 0 (by rw [hcf.nonColliders_eq_interiorSupport,
                          Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_cons,
                          Walk.interiorSupport_cons_cons]; simp) (by simp)
                    · cases t with
                      | @cons _ m₄ _ s₄ u' =>
                        cases s₄ with
                        | bidir h => simp at h
                        | fwd h₄ => exact (warmup_adj_from_5 h₄).elim
                        | bwd h₄ =>
                          rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons,
                            Walk.colliders_cons_cons, Walk.colliders_cons_cons] at hcf
                          simp [Step.hasTermHead_fwd, Step.hasInitHead_bwd] at hcf
              · exact h9q (by simp)
        · cases q with
          | cons _ _ =>
            exact hnc 10 (by rw [hcf.nonColliders_eq_interiorSupport,
              Walk.interiorSupport_cons_cons]; simp) (by simp)
  have hadj02 : IsAdjustmentSet figWarmupDAG 0 2 {10} :=
    (warmup_isAdjustmentSet_iff {10}).mpr ⟨by decide, by decide, by decide⟩
  refine ⟨hnot, isMinimalPrimaryAdjustmentSet_iff.mpr
    ⟨isPrimaryAdjustmentSet_iff.mpr ⟨hadj92, hblk⟩, fun C' hC' hC'p ↦ ?_⟩,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr ⟨isTargetPrimaryAdjustmentSet_iff.mpr
      ⟨(fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide), hadj02, hblk⟩,
      fun C' hC' hC'tp ↦ ?_⟩⟩
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hC'p).2; rw [union_empty] at hfail
    exact hfail hconn
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'tp).2.2; rw [union_empty] at hfail
    exact hfail hconn

/-- Step 4 of `fig:warmup` (`main.tex:2152`): `E` (`10`) has no incoming edges, so
`¬ HasConfArcConn figWarmupDAG 10 2 {9}` (and `{0, 9}`), making `∅` a minimal target-admissible
primary adjustment set for `(10, 2)` relative to `{0, 9}`. -/
theorem figWarmupDAG_step4 :
    ¬ HasConfArcConn figWarmupDAG 10 2 {9} ∧
      ¬ HasConfArcConn figWarmupDAG 10 2 {0, 9} ∧
      IsMinimalTargetPrimaryAdjustmentSet figWarmupDAG 0 2 10 2 {0, 9} ∅ := by
  have hno : ∀ T : Set (Fin 13), ¬ HasConfArcConn figWarmupDAG 10 2 T := by
    intro T; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨_, _, hinit, _, _⟩ :=
      mem_confoundingArcs_iff.mp (mem_unblockedConfoundingArcs_iff.mp hp).1
    cases p with
    | cons s _ =>
      rw [Walk.hasInitHead_cons] at hinit
      cases s with
      | fwd _ => simp at hinit
      | bidir h => simp at h
      | bwd h => exact warmup_adj_to_10 h
  exact ⟨hno {9}, hno {0, 9}, isMinimalTargetPrimaryAdjustmentSet_iff.mpr
    ⟨isTargetPrimaryAdjustmentSet_iff.mpr ⟨empty_subset _, isAdjustmentSet_empty figWarmupDAG 0 2,
      by simpa using hno {0, 9}⟩, fun C' hC' _ ↦ hC'.2 (empty_subset C')⟩⟩

/-- Step 6 of `fig:warmup` (`main.tex:2334`): `{3}` (`{T}`) and `{8}` (`{O}`) are minimal primary
and minimal target-admissible primary adjustment sets for `(0, 9)` (`(X, F)`) relative to `{2}`
(`{Y}`). -/
theorem figWarmupDAG_step6 :
    IsMinimalPrimaryAdjustmentSet figWarmupDAG 0 9 {2} {3} ∧
      IsMinimalPrimaryAdjustmentSet figWarmupDAG 0 9 {2} {8} ∧
      IsMinimalTargetPrimaryAdjustmentSet figWarmupDAG 0 2 0 9 {2} {3} ∧
      IsMinimalTargetPrimaryAdjustmentSet figWarmupDAG 0 2 0 9 {2} {8} := by
  have hconn : HasConfArcConn figWarmupDAG 0 9 {2} := by
    let w : figWarmupDAG.Walk 0 9 :=
      .cons (.bwd (v := 3) (by simp)) (.cons (.bwd (v := 8) (by simp)) (.single (.fwd (by simp))))
    refine hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w]),
        by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
    rcases (by simpa [w] using hz : z = 3 ∨ z = 8) with rfl | rfl <;> decide
  have h09_arc : ∀ p ∈ confoundingArcs figWarmupDAG 0 9,
      (3 : Fin 13) ∈ p.nonColliders ∧ (8 : Fin 13) ∈ p.nonColliders := by
    intro p hp
    obtain ⟨_, hp_path, hinit, hterm, hcf⟩ := mem_confoundingArcs_iff.mp hp
    cases p with
    | @cons _ m₁ _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      obtain ⟨h0q, hq_path⟩ := isPath_tail hp_path
      cases s₁ with
      | fwd _ => simp at hinit
      | bidir h => simp at h
      | bwd h₁ =>
        rcases warmup_adj_to_0 h₁ with rfl | rfl
        · cases q with
          | @cons _ m₂ _ s₂ r =>
            cases s₂ with
            | bidir h => simp at h
            | fwd h₂ =>
              rcases warmup_adj_from_3 h₂ with rfl | rfl
              · exact (h0q (by simp)).elim
              · cases r with
                | @cons _ m₃ _ s₃ t =>
                  cases s₃ with
                  | bidir h => simp at h
                  | fwd h₃ => exact (warmup_adj_from_5 h₃).elim
                  | bwd _ =>
                    rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons,
                      Walk.colliders_cons_cons] at hcf
                    simp [Step.hasTermHead_fwd, Step.hasInitHead_bwd] at hcf
            | bwd h₂ =>
              obtain rfl : m₂ = 8 := warmup_adj_to_3 h₂
              exact ⟨by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp,
                mem_nc_cons (by
                  cases r with
                  | @cons _ m₃ _ s₃ t =>
                    cases s₃ with
                    | bidir h => simp at h
                    | bwd h₃ => exact (warmup_adj_to_8 h₃).elim
                    | fwd _ => rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)⟩
        · cases q with
          | @cons _ m₂ _ s₂ r =>
            cases s₂ with
            | bidir h => simp at h
            | fwd h₂ => obtain rfl : m₂ = 0 := warmup_adj_from_7 h₂; exact (h0q (by simp)).elim
            | bwd h₂ =>
              obtain rfl : m₂ = 9 := warmup_adj_to_7 h₂
              have hr_path := (isPath_tail hq_path).2
              cases r with
              | nil => simp [Walk.hasTermHead_cons_nil] at hterm
              | cons _ t => exact ((isPath_tail hr_path).1 t.end_mem_support).elim
  have hblk3 : ¬ HasConfArcConn figWarmupDAG 0 9 ({2} ∪ {3}) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 3 (h09_arc p hp_arc).1 (by simp)
  have hblk8 : ¬ HasConfArcConn figWarmupDAG 0 9 ({2} ∪ {8}) := by
    rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 8 (h09_arc p hp_arc).2 (by simp)
  have hadj09_3 : IsAdjustmentSet figWarmupDAG 0 9 {3} := by
    rw [isAdjustmentSet_iff]
    refine ⟨(fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide),
      disjoint_left.mpr fun z hz ↦ ?_, disjoint_left.mpr fun z hz ↦ ?_⟩ <;>
      · obtain rfl : z = 3 := by simpa using hz
        exact not_mem_strictDescendants_of_rank' warmupRank (fun _ _ h ↦ warmup_rank_lt h)
          (by decide)
  have hadj09_8 : IsAdjustmentSet figWarmupDAG 0 9 {8} := by
    rw [isAdjustmentSet_iff]
    refine ⟨(fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide),
      disjoint_left.mpr fun z hz ↦ ?_, disjoint_left.mpr fun z hz ↦ ?_⟩ <;>
      · obtain rfl : z = 8 := by simpa using hz
        exact not_mem_strictDescendants_of_rank' warmupRank (fun _ _ h ↦ warmup_rank_lt h)
          (by decide)
  have hadj02_3 : IsAdjustmentSet figWarmupDAG 0 2 {3} :=
    (warmup_isAdjustmentSet_iff {3}).mpr ⟨by decide, by decide, by decide⟩
  have hadj02_8 : IsAdjustmentSet figWarmupDAG 0 2 {8} :=
    (warmup_isAdjustmentSet_iff {8}).mpr ⟨by decide, by decide, by decide⟩
  refine ⟨isMinimalPrimaryAdjustmentSet_iff.mpr
      ⟨isPrimaryAdjustmentSet_iff.mpr ⟨hadj09_3, hblk3⟩, fun C' hC' hC'p ↦ ?_⟩,
    isMinimalPrimaryAdjustmentSet_iff.mpr
      ⟨isPrimaryAdjustmentSet_iff.mpr ⟨hadj09_8, hblk8⟩, fun C' hC' hC'p ↦ ?_⟩,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr
      ⟨isTargetPrimaryAdjustmentSet_iff.mpr
        ⟨(fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide), hadj02_3, hblk3⟩,
        fun C' hC' hC'tp ↦ ?_⟩,
    isMinimalTargetPrimaryAdjustmentSet_iff.mpr
      ⟨isTargetPrimaryAdjustmentSet_iff.mpr
        ⟨(fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide), hadj02_8, hblk8⟩,
        fun C' hC' hC'tp ↦ ?_⟩⟩
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hC'p).2; rw [union_empty] at hfail
    exact hfail hconn
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hC'p).2; rw [union_empty] at hfail
    exact hfail hconn
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'tp).2.2; rw [union_empty] at hfail
    exact hfail hconn
  · obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'tp).2.2; rw [union_empty] at hfail
    exact hfail hconn

/-- Step 7 of `fig:warmup` (`main.tex:2437`): `T` (`3`) and `X` (`0`) have no unblocked confounding
arc given `{F}` (`{9}`) or `{Y, F}` (`{2, 9}`). -/
theorem figWarmupDAG_step7 :
    ¬ HasConfArcConn figWarmupDAG 3 0 {9} ∧
      ¬ HasConfArcConn figWarmupDAG 3 0 {2, 9} := by
  have hno : ∀ {T : Set (Fin 13)}, (9 : Fin 13) ∈ T → ¬ HasConfArcConn figWarmupDAG 3 0 T := by
    intro T h9T; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    obtain ⟨_, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp_arc
    have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
    cases p with
    | @cons _ m₁ _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      obtain ⟨h3q, _⟩ := isPath_tail hp_path
      cases s₁ with
      | fwd _ => simp at hinit
      | bidir h => simp at h
      | bwd h₁ =>
        obtain rfl : m₁ = 8 := warmup_adj_to_3 h₁
        cases q with
        | @cons _ m₂ _ s₂ r =>
          cases s₂ with
          | bidir h => simp at h
          | bwd h₂ => exact (warmup_adj_to_8 h₂).elim
          | fwd h₂ =>
            rcases warmup_adj_from_8 h₂ with rfl | rfl
            · exact h3q (by simp)
            · cases r with
              | @cons _ _ _ s₃ _ =>
                cases s₃ with
                | bidir h => simp at h
                | bwd _ =>
                  rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons,
                    Walk.colliders_cons_cons] at hcf
                  simp [Step.hasTermHead_fwd, Step.hasInitHead_bwd] at hcf
                | fwd _ =>
                  exact hnc 9 (mem_nc_cons (by
                    rw [Walk.nonColliders_cons_cons, Step.hasInitHead_fwd]; simp)) h9T
  exact ⟨hno (by simp), hno (by simp)⟩

/-- Soundness and completeness of `confounderSelectQueue` on `figWarmupDAG` for any `selectEdge`
and `priority` (including the Section 5.3 min-cut priority): every output is sufficient for `(0, 2)`
and every one of the seven minimal sufficient adjustment sets (`{9, 10}`, `{3, 9}`, `{7, 8}`,
`{8, 9}`, `{6, 12}`, `{6, 11}`, `{3, 7}`) is produced. -/
theorem figWarmupDAG_confounderSelectQueue
    {selectEdge : (st : ExpansionState (Fin 13)) →
      (uncertainEdges (0 : Fin 13) 2 st).Nonempty → Fin 13 × Fin 13}
    (hSelect : ∀ st h,
      s((selectEdge st h).1, (selectEdge st h).2) ∈ uncertainEdges (0 : Fin 13) 2 st)
    (priority : ExpansionState (Fin 13) → ℕ∞) :
    (∀ S ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority,
      IsSufficientAdjustmentSet figWarmupDAG 0 2 (S : Set (Fin 13))) ∧
    ({9, 10} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({3, 9} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({7, 8} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({8, 9} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({6, 12} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({6, 11} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority ∧
    ({3, 7} : Finset (Fin 13)) ∈ confounderSelectQueue (0 : Fin 13) 2 selectEdge hSelect
        (allMinimalTargetPrimarySets figWarmupDAG 0 2) priority := by
  have hthm := thm4_allMinimalTargetPrimarySets isDAG_figWarmupDAG.isADMG (by decide) hSelect
    priority
  refine ⟨hthm.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hthm.2 _ ((isMinimalSufficientAdjustmentSet_figWarmupDAG_iff _).mpr (by simp))

end Section6WarmupDAG

end Papers.arxiv_2309_06053
