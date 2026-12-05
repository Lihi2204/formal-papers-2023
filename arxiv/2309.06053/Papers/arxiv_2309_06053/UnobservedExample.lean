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
public import Papers.arxiv_2309_06053.FindPrimary
public import Papers.arxiv_2309_06053.GraphExpansion
public import Papers.arxiv_2309_06053.GraphExpansionTheorems

/-!
# Worked Example: Appendix D (`fig:unobserved`)

This module formalizes the 7-vertex DAG with unobserved variables `U₁, U₂` and its 5-vertex
latent-projection ADMG from Appendix D (`fig:unobserved`, `main.tex:3565–4285`) of
`arXiv:2309.06053v2` (*Confounder selection via iterative graph expansion* by F. Richard Guo and
Qingyuan Zhao) on `Statistics.DirectedMixedGraph` under standard Lean axioms:

- **DAG and latent projection**: `figUnobservedDAG` on `Fin 7` (`0 = X, 1 = Y, 2 = B, 3 = D,
  4 = C, 5 = U₁, 6 = U₂`), `isDAG_figUnobservedDAG`, and `figUnobservedObsGraph` obtained via
  `figUnobservedDAG.latentProjection {v : Fin 7 | v.1 < 5}` with explicit directed and bidirected
  edge characterizations (`figUnobservedObsGraph_directed_adj` and
  `figUnobservedObsGraph_bidirected_adj`).
- **Adjustment set classification**: complete classification of sufficient adjustment sets
  (`{B, D}` and `{B, C, D}`) and the unique minimal sufficient adjustment set (`{B, D}`) in
  `figUnobservedObsGraph`, plus minimality of `{2, 3}` in `figUnobservedDAG`.
- **Appendix D expansion trace**: Step 1 `minCut = 1`, Step 2 (`{B, C}` and `{B, D}`), Steps 3
  and 9 (`C ↔ Y` from `C ← U₂ → Y`), Step 4 (`main.tex:3700` literal `(C, X)`-primary failure of
  `{D}` since `C → D`, alongside repaired target-admissible `{{D}}` relative to `{B, Y}`),
  Steps 5, 6, 8, 10, 11, 13, and `thm4_allMinimalTargetPrimarySets` guarantees on
  `confounderSelectQueue`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section Helpers

private lemma rank_lt_of_transGen'' {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) {a b : V}
    (ht : TransGen G.directed.Adj a b) : r a < r b := by
  induction ht with | single h => exact hstep _ _ h | tail _ h ih => exact ih.trans (hstep _ _ h)

private lemma isADMG_of_rank_lt'' {V : Type*} {G : DirectedMixedGraph V} (r : V → ℕ)
    (hstep : ∀ u v : V, G.directed.Adj u v → r u < r v) : G.IsADMG :=
  isADMG_iff_forall_not_transGen.mpr fun v hv ↦ lt_irrefl (r v) (rank_lt_of_transGen'' r hstep hv)

private lemma minCut_empty_eq_one' {V : Type*} [DecidableEq V] {X Y : V} (hne : X ≠ Y) :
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
  · refine le_iInf ?_; rintro ⟨K, _, hKdisc⟩
    have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hKdisc (SimpleGraph.Adj.reachable (by simp [h0, hne] :
        (unblockedPairGraph X Y ⟨∅, ∅, ∅ ∪ K⟩).Adj X Y))
    exact Nat.one_le_cast.mpr (Finset.one_le_card.mpr hKne)

end Helpers

/-! ### Appendix D: Example with unobserved variables (`fig:unobserved`, `main.tex:3565–4285`) -/

section AppendixDUnobservedDAG

/-- The 7-vertex DAG `fig:unobserved` on `Fin 7` (`0 = X, 1 = Y, 2 = B, 3 = D, 4 = C,
5 = U₁, 6 = U₂`), with `U₁` (`5`) and `U₂` (`6`) unobserved. -/
def figUnobservedDAG : DirectedMixedGraph (Fin 7) :=
  pureDirected ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 3) ∨
    (u = 5 ∧ v = 4) ∨ (u = 6 ∧ v = 4) ∨ (u = 6 ∧ v = 1) ∨ (u = 4 ∧ v = 1)⟩

lemma figUnobservedDAG_def : figUnobservedDAG =
    pureDirected ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 3) ∨
      (u = 5 ∧ v = 4) ∨ (u = 6 ∧ v = 4) ∨ (u = 6 ∧ v = 1) ∨ (u = 4 ∧ v = 1)⟩ := by rfl

@[simp, grind =] theorem figUnobservedDAG_directed_adj (u v : Fin 7) :
    figUnobservedDAG.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 3) ∨
      (u = 5 ∧ v = 4) ∨ (u = 6 ∧ v = 4) ∨ (u = 6 ∧ v = 1) ∨ (u = 4 ∧ v = 1) := by
  simp [figUnobservedDAG]

@[simp, grind =] theorem figUnobservedDAG_bidirected :
    figUnobservedDAG.bidirected = ⊥ := by simp [figUnobservedDAG]

private def unobservedRank : Fin 7 → ℕ := ![4, 5, 3, 2, 1, 0, 0]

private lemma unobserved_rank_lt {u v : Fin 7} (h : figUnobservedDAG.directed.Adj u v) :
    unobservedRank u < unobservedRank v := by
  rcases (figUnobservedDAG_directed_adj u v).mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `figUnobservedDAG` is a pure DAG (`IsDAG`). -/
theorem isDAG_figUnobservedDAG : figUnobservedDAG.IsDAG :=
  isDAG_iff.mpr ⟨isADMG_of_rank_lt'' unobservedRank (fun _ _ h ↦ unobserved_rank_lt h), by simp⟩

/-- Observed treatment vertex `X` (`0`) in `{v : Fin 7 // v.1 < 5}`. -/
@[expose] def figUnobservedX : {v : Fin 7 // v.1 < 5} := ⟨0, by decide⟩
/-- Observed outcome vertex `Y` (`1`) in `{v : Fin 7 // v.1 < 5}`. -/
@[expose] def figUnobservedY : {v : Fin 7 // v.1 < 5} := ⟨1, by decide⟩
/-- Observed vertex `B` (`2`) in `{v : Fin 7 // v.1 < 5}`. -/
@[expose] def figUnobservedB : {v : Fin 7 // v.1 < 5} := ⟨2, by decide⟩
/-- Observed vertex `D` (`3`) in `{v : Fin 7 // v.1 < 5}`. -/
@[expose] def figUnobservedD : {v : Fin 7 // v.1 < 5} := ⟨3, by decide⟩
/-- Observed vertex `C` (`4`) in `{v : Fin 7 // v.1 < 5}`. -/
@[expose] def figUnobservedC : {v : Fin 7 // v.1 < 5} := ⟨4, by decide⟩

@[simp] theorem figUnobservedX_val : figUnobservedX.1 = 0 := rfl
@[simp] theorem figUnobservedY_val : figUnobservedY.1 = 1 := rfl
@[simp] theorem figUnobservedB_val : figUnobservedB.1 = 2 := rfl
@[simp] theorem figUnobservedD_val : figUnobservedD.1 = 3 := rfl
@[simp] theorem figUnobservedC_val : figUnobservedC.1 = 4 := rfl

/-- Latent projection of `figUnobservedDAG` onto the observed vertices `{0, 1, 2, 3, 4}`
(`{X, Y, B, D, C}`). -/
noncomputable def figUnobservedObsGraph : DirectedMixedGraph {v : Fin 7 // v.1 < 5} :=
  figUnobservedDAG.latentProjection {v : Fin 7 | v.1 < 5}

lemma figUnobservedObsGraph_def :
    figUnobservedObsGraph = figUnobservedDAG.latentProjection {v : Fin 7 | v.1 < 5} := by rfl

/-- `figUnobservedObsGraph` is an ADMG. -/
theorem isADMG_figUnobservedObsGraph : figUnobservedObsGraph.IsADMG :=
  isDAG_figUnobservedDAG.isADMG.latentProjection {v : Fin 7 | v.1 < 5}

private lemma unobserved_target_lt_five {u v : Fin 7} (h : figUnobservedDAG.directed.Adj u v) :
    v.1 < 5 := by
  rcases (figUnobservedDAG_directed_adj u v).mp h with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private lemma unobserved_no_adj_to_latent {u v : Fin 7} (h : figUnobservedDAG.directed.Adj u v)
    (hv : ¬ v.1 < 5) : False := hv (unobserved_target_lt_five h)

@[simp, grind =] theorem figUnobservedObsGraph_directed_adj (a b : {v : Fin 7 // v.1 < 5}) :
    figUnobservedObsGraph.directed.Adj a b ↔ figUnobservedDAG.directed.Adj a.1 b.1 := by
  rcases a with ⟨a', ha'⟩; rcases b with ⟨b', hb'⟩
  rw [figUnobservedObsGraph_def, latentProjection_directed_adj]; dsimp only
  refine ⟨fun ⟨p, hl, _, hdir, hint⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases p with
    | nil => simp at hl
    | @cons _ m _ s q =>
      obtain ⟨hs, _⟩ := Walk.isDirected_cons.mp hdir
      cases q with
      | nil => exact hs.adj
      | cons _ _ => exact (unobserved_no_adj_to_latent hs.adj (hint m (by simp))).elim
  · exact ⟨.single (.fwd h), by simp, Walk.isPath_cons_nil_iff.mpr fun heq ↦
      lt_irrefl _ (unobserved_rank_lt (by rw [heq] at h; exact h)), by simp, by simp⟩

@[simp, grind =] theorem figUnobservedObsGraph_bidirected_adj (a b : {v : Fin 7 // v.1 < 5}) :
    figUnobservedObsGraph.bidirected.Adj a b ↔
      (a.1 = 3 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 3) ∨
      (a.1 = 4 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 4) := by
  rcases a with ⟨a', ha'⟩; rcases b with ⟨b', hb'⟩
  rw [figUnobservedObsGraph_def, latentProjection_bidirected_adj]; dsimp only
  refine ⟨fun ⟨p, hlen, hp_path, hcf, hinit, hterm, hint⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases p with
    | nil => simp at hlen
    | @cons _ m₁ _ s₁ q =>
      rw [Walk.hasInitHead_cons] at hinit
      cases s₁ with
      | fwd _ => simp at hinit
      | bidir h => simp at h
      | bwd h₁ =>
        cases q with
        | nil => simp [Walk.hasTermHead_cons_nil] at hterm
        | @cons _ m₂ _ s₂ r =>
          have hm₁ : ¬ m₁.1 < 5 := hint m₁ (by simp)
          have hu : ∀ {x y : Fin 7}, figUnobservedDAG.directed.Adj x y → ¬ x.1 < 5 →
              x = 5 ∨ x = 6 := by
            intro x y _ hx; fin_cases x <;> simp_all
          have hno_in : ∀ {x y : Fin 7}, figUnobservedDAG.directed.Adj x y →
              ¬ y.1 < 5 → False := fun hxy hy ↦ unobserved_no_adj_to_latent hxy hy
          cases s₂ with
          | bidir h => simp at h
          | bwd h₂ => exact (hno_in h₂ hm₁).elim
          | fwd h₂ =>
            cases r with
            | nil =>
              rcases hu h₁ hm₁ with rfl | rfl
              · rcases (by simpa using h₁ : a' = 3 ∨ a' = 4) with ha | ha <;>
                  rcases (by simpa using h₂ : b' = 3 ∨ b' = 4) with hb | hb
                · exact False.elim (by
                    rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
                      Walk.support_nil] at hp_path
                    simp [ha, hb] at hp_path)
                · exact .inl ⟨ha, hb⟩
                · exact .inr (.inl ⟨ha, hb⟩)
                · exact False.elim (by
                    rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
                      Walk.support_nil] at hp_path
                    simp [ha, hb] at hp_path)
              · rcases (by simpa using h₁ : a' = 4 ∨ a' = 1) with ha | ha <;>
                  rcases (by simpa using h₂ : b' = 4 ∨ b' = 1) with hb | hb
                · exact False.elim (by
                    rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
                      Walk.support_nil] at hp_path
                    simp [ha, hb] at hp_path)
                · exact .inr (.inr (.inl ⟨ha, hb⟩))
                · exact .inr (.inr (.inr ⟨ha, hb⟩))
                · exact False.elim (by
                    rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
                      Walk.support_nil] at hp_path
                    simp [ha, hb] at hp_path)
            | cons s₃ t =>
              have hm₂ : ¬ m₂.1 < 5 := hint m₂ (by simp)
              exact (unobserved_no_adj_to_latent h₂ hm₂).elim
  · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨.cons (.bwd (v := 5) (by simp [ha])) (.single (.fwd (by simp [hb]))),
        by simp, Walk.isPath_iff.mpr (by simp [ha, hb]),
        Walk.isColliderFree_iff.mpr (by simp), by simp, by simp, fun z hz ↦ ?_⟩
      obtain rfl : z = 5 := by simpa using hz
      decide
    · refine ⟨.cons (.bwd (v := 5) (by simp [ha])) (.single (.fwd (by simp [hb]))),
        by simp, Walk.isPath_iff.mpr (by simp [ha, hb]),
        Walk.isColliderFree_iff.mpr (by simp), by simp, by simp, fun z hz ↦ ?_⟩
      obtain rfl : z = 5 := by simpa using hz
      decide
    · refine ⟨.cons (.bwd (v := 6) (by simp [ha])) (.single (.fwd (by simp [hb]))),
        by simp, Walk.isPath_iff.mpr (by simp [ha, hb]),
        Walk.isColliderFree_iff.mpr (by simp), by simp, by simp, fun z hz ↦ ?_⟩
      obtain rfl : z = 6 := by simpa using hz
      decide
    · refine ⟨.cons (.bwd (v := 6) (by simp [ha])) (.single (.fwd (by simp [hb]))),
        by simp, Walk.isPath_iff.mpr (by simp [ha, hb]),
        Walk.isColliderFree_iff.mpr (by simp), by simp, by simp, fun z hz ↦ ?_⟩
      obtain rfl : z = 6 := by simpa using hz
      decide

private lemma obs_vertex_cases (u : {v : Fin 7 // v.1 < 5}) :
    u = figUnobservedX ∨ u = figUnobservedY ∨ u = figUnobservedB ∨
      u = figUnobservedD ∨ u = figUnobservedC := by
  rcases u with ⟨⟨k, hk7⟩, hk5⟩
  change k < 5 at hk5
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    simp [figUnobservedX, figUnobservedY, figUnobservedB, figUnobservedD, figUnobservedC]

private lemma obs_adj_to_X {u : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.directed.Adj u figUnobservedX) :
    u = figUnobservedB ∨ u = figUnobservedD := by
  rcases obs_vertex_cases u with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_adj_from_Y {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.directed.Adj figUnobservedY v) : False := by
  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_adj_from_B {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.directed.Adj figUnobservedB v) :
    v = figUnobservedX ∨ v = figUnobservedY := by
  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_adj_to_D {u : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.directed.Adj u figUnobservedD) : u = figUnobservedC := by
  rcases obs_vertex_cases u with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_adj_from_D {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.directed.Adj figUnobservedD v) :
    v = figUnobservedB ∨ v = figUnobservedX := by
  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_bi_X {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.bidirected.Adj figUnobservedX v) : False := by
  simp at h

private lemma obs_bi_B {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.bidirected.Adj figUnobservedB v) : False := by
  simp at h

private lemma obs_bi_D {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.bidirected.Adj figUnobservedD v) : v = figUnobservedC := by
  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma obs_bi_C {v : {v : Fin 7 // v.1 < 5}}
    (h : figUnobservedObsGraph.bidirected.Adj figUnobservedC v) :
    v = figUnobservedD ∨ v = figUnobservedY := by
  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma isPath_tail' {V : Type*} {G : DirectedMixedGraph V} {u v w : V}
    {s : G.Step u v} {q : G.Walk v w} (h : (Walk.cons s q).IsPath) : u ∉ q.support ∧ q.IsPath := by
  rwa [Walk.isPath_iff, Walk.support_cons, List.nodup_cons, ← Walk.isPath_iff] at h

private lemma obs_isAdjustmentSet_iff (S : Set {v : Fin 7 // v.1 < 5}) :
    IsAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY S ↔
      figUnobservedX ∉ S ∧ figUnobservedY ∉ S := by
  have hdX : figUnobservedObsGraph.strictDescendants figUnobservedX = {figUnobservedY} := by
    ext z; simp only [mem_strictDescendants_iff, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨w, hXw, hwz⟩ := TransGen.head'_iff.mp hz
      have hwY : w = figUnobservedY := by
        rcases obs_vertex_cases w with rfl | rfl | rfl | rfl | rfl <;> simp_all
      subst hwY
      rcases ReflTransGen.cases_head hwz with rfl | ⟨t, hYt, _⟩
      · rfl
      · exact (obs_adj_from_Y hYt).elim
    · subst hz; exact .single (by simp)
  have hdY : figUnobservedObsGraph.strictDescendants figUnobservedY = ∅ := by
    ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
    intro hz; obtain ⟨w, hYw, _⟩ := TransGen.head'_iff.mp hz; exact obs_adj_from_Y hYw
  rw [isAdjustmentSet_iff, hdX, hdY]
  simp [Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right,
    Set.disjoint_singleton_right]

private lemma obs_confPath_XY {p : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY}
    (hp : p ∈ confoundingPaths figUnobservedObsGraph figUnobservedX figUnobservedY) :
    figUnobservedB ∈ p.nonColliders ∨ figUnobservedD ∈ p.nonColliders := by
  obtain ⟨_, _, hinit, _⟩ := mem_confoundingPaths_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => exact (obs_bi_X h).elim
    | bwd h₁ =>
      rcases obs_adj_to_X h₁ with rfl | rfl
      · cases q with
        | cons _ _ => exact .inl (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
      · cases q with
        | cons _ _ => exact .inr (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)

private lemma obs_confArc_XY {p : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY}
    (hp : p ∈ confoundingArcs figUnobservedObsGraph figUnobservedX figUnobservedY) :
    figUnobservedB ∈ p.nonColliders ∨
      (figUnobservedD ∈ p.nonColliders ∧ figUnobservedC ∈ p.nonColliders) := by
  obtain ⟨_, hp_path, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    obtain ⟨hXq, hq_path⟩ := isPath_tail' hp_path
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => exact (obs_bi_X h).elim
    | bwd h₁ =>
      rcases obs_adj_to_X h₁ with rfl | rfl
      · cases q with
        | cons _ _ => exact .inl (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
      · cases q with
        | @cons _ m₂ _ s₂ r =>
          have hDm : figUnobservedD ∈
              (Walk.cons (.bwd h₁) (Walk.cons s₂ r)).nonColliders := by
            rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp
          cases s₂ with
          | fwd h₂ =>
            rcases obs_adj_from_D h₂ with rfl | rfl
            · cases r with
              | cons _ _ =>
                exact .inl (by
                  rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons,
                    Walk.interiorSupport_cons_cons]; simp)
            · exact (hXq (by simp)).elim
          | bwd h₂ =>
            obtain rfl := obs_adj_to_D h₂
            cases r with
            | cons _ _ =>
              exact .inr ⟨hDm, by
                rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons,
                  Walk.interiorSupport_cons_cons]; simp⟩
          | bidir h₂ =>
            obtain rfl := obs_bi_D h₂
            cases r with
            | cons _ _ =>
              exact .inr ⟨hDm, by
                rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons,
                  Walk.interiorSupport_cons_cons]; simp⟩

private lemma obs_confPath_XD {p : figUnobservedObsGraph.Walk figUnobservedX figUnobservedD}
    (hp : p ∈ confoundingPaths figUnobservedObsGraph figUnobservedX figUnobservedD) :
    figUnobservedB ∈ p.nonColliders := by
  obtain ⟨_, hp_path, hinit, hterm⟩ := mem_confoundingPaths_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    have hq_path := (isPath_tail' hp_path).2
    cases s₁ with
    | fwd _ => simp at hinit
    | bidir h => exact (obs_bi_X h).elim
    | bwd h₁ =>
      rcases obs_adj_to_X h₁ with rfl | rfl
      · cases q with
        | cons _ _ => rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp
      · cases q with
        | nil => simp [Walk.hasTermHead_cons_nil] at hterm
        | cons _ r => exact ((isPath_tail' hq_path).1 r.end_mem_support).elim

private lemma obs_confPath_BX {p : figUnobservedObsGraph.Walk figUnobservedB figUnobservedX}
    (hp : p ∈ confoundingPaths figUnobservedObsGraph figUnobservedB figUnobservedX) :
    figUnobservedD ∈ p.nonColliders := by
  obtain ⟨hl, hp_path, hinit, hterm⟩ := mem_confoundingPaths_iff.mp hp
  have hp_rev : p.reverse ∈ confoundingPaths figUnobservedObsGraph figUnobservedX figUnobservedB :=
    mem_confoundingPaths_iff.mpr ⟨by simpa using hl, hp_path.reverse,
      by rwa [Walk.hasInitHead_reverse], by rwa [Walk.hasTermHead_reverse]⟩
  obtain ⟨_, hrev_path, hrev_init, hrev_term⟩ := mem_confoundingPaths_iff.mp hp_rev
  suffices figUnobservedD ∈ p.reverse.nonColliders by simpa using this
  cases hpr : p.reverse with
  | @cons _ m₁ _ s₁ q =>
    rw [hpr, Walk.hasInitHead_cons] at hrev_init
    rw [hpr] at hrev_path hrev_term
    have hq_path := (isPath_tail' hrev_path).2
    cases s₁ with
    | fwd _ => simp at hrev_init
    | bidir h => exact (obs_bi_X h).elim
    | bwd h₁ =>
      rcases obs_adj_to_X h₁ with rfl | rfl
      · cases q with
        | nil => simp [Walk.hasTermHead_cons_nil] at hrev_term
        | cons _ r => exact ((isPath_tail' hq_path).1 r.end_mem_support).elim
      · cases q with
        | cons _ _ => rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp

private lemma obs_confPath_CX {p : figUnobservedObsGraph.Walk figUnobservedC figUnobservedX}
    (hp : p ∈ confoundingPaths figUnobservedObsGraph figUnobservedC figUnobservedX) :
    figUnobservedB ∈ p.nonColliders ∨ figUnobservedD ∈ p.nonColliders := by
  obtain ⟨hl, hp_path, hinit, hterm⟩ := mem_confoundingPaths_iff.mp hp
  have hp_rev : p.reverse ∈ confoundingPaths figUnobservedObsGraph figUnobservedX figUnobservedC :=
    mem_confoundingPaths_iff.mpr ⟨by simpa using hl, hp_path.reverse,
      by rwa [Walk.hasInitHead_reverse], by rwa [Walk.hasTermHead_reverse]⟩
  obtain ⟨_, _, hrev_init, _⟩ := mem_confoundingPaths_iff.mp hp_rev
  suffices figUnobservedB ∈ p.reverse.nonColliders ∨ figUnobservedD ∈ p.reverse.nonColliders by
    simpa using this
  cases hpr : p.reverse with
  | @cons _ m₁ _ s₁ q =>
    rw [hpr, Walk.hasInitHead_cons] at hrev_init
    cases s₁ with
    | fwd _ => simp at hrev_init
    | bidir h => exact (obs_bi_X h).elim
    | bwd h₁ =>
      rcases obs_adj_to_X h₁ with rfl | rfl
      · cases q with
        | cons _ _ => exact .inl (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)
      · cases q with
        | cons _ _ => exact .inr (by rw [Walk.nonColliders_cons_cons, Step.hasTermHead_bwd]; simp)

private lemma obs_confArc_DY {p : figUnobservedObsGraph.Walk figUnobservedD figUnobservedY}
    (hp : p ∈ confoundingArcs figUnobservedObsGraph figUnobservedD figUnobservedY) :
    figUnobservedC ∈ p.nonColliders := by
  obtain ⟨_, _, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    have hm₁ : m₁ = figUnobservedC := by
      cases s₁ with
      | fwd _ => simp at hinit
      | bwd h₁ => exact obs_adj_to_D h₁
      | bidir h₁ => exact obs_bi_D h₁
    subst hm₁
    cases q with
    | cons _ _ =>
      rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]; simp

private lemma obs_confArc_CX {p : figUnobservedObsGraph.Walk figUnobservedC figUnobservedX}
    (hp : p ∈ confoundingArcs figUnobservedObsGraph figUnobservedC figUnobservedX) :
    figUnobservedD ∈ p.nonColliders ∨ figUnobservedY ∈ p.nonColliders := by
  obtain ⟨_, _, hinit, _, hcf⟩ := mem_confoundingArcs_iff.mp hp
  cases p with
  | @cons _ m₁ _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hinit
    have hm₁ : m₁ = figUnobservedD ∨ m₁ = figUnobservedY := by
      cases s₁ with
      | fwd _ => simp at hinit
      | bwd h₁ =>
        exfalso
        rcases obs_vertex_cases m₁ with rfl | rfl | rfl | rfl | rfl <;> simp at h₁
      | bidir h₁ => exact obs_bi_C h₁
    rcases hm₁ with rfl | rfl
    · cases q with
      | cons _ _ =>
        exact .inl
          (by rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]; simp)
    · cases q with
      | cons _ _ =>
        exact .inr
          (by rw [hcf.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]; simp)

/-- Classification of all sufficient adjustment sets for `(X, Y)` in `figUnobservedObsGraph`:
`{B, D}` and `{B, C, D}`. -/
theorem isSufficientAdjustmentSet_figUnobservedObsGraph_iff
    (S : Set {v : Fin 7 // v.1 < 5}) :
    IsSufficientAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY S ↔
      S = {figUnobservedB, figUnobservedD} ∨
        S = {figUnobservedB, figUnobservedC, figUnobservedD} := by
  classical
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨hadj, hnconf⟩ := isSufficientAdjustmentSet_iff.mp hS
    obtain ⟨hXn, hYn⟩ := (obs_isAdjustmentSet_iff S).mp hadj
    rw [hasConfPathConn_iff] at hnconf
    have hB : figUnobservedB ∈ S := by
      by_contra hBn
      let w : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY :=
        .cons (.bwd (v := figUnobservedB) (by simp)) (.single (.fwd (by simp)))
      refine hnconf ⟨w, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
          by simp [w], by simp [w]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
      obtain rfl : z = figUnobservedB := by simpa [w] using hz
      exact hBn
    have hD : figUnobservedD ∈ S := by
      by_contra hDn
      by_cases hC : figUnobservedC ∈ S
      · let w : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY :=
          .cons (.bwd (v := figUnobservedD) (by simp))
            (.cons (.bidir (v := figUnobservedC) (by simp)) (.single (.bidir (by simp))))
        refine hnconf ⟨w, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
          ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
            by simp [w], by simp [w]⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩⟩
        · obtain rfl : z = figUnobservedD := by simpa [w] using hz
          exact hDn
        · obtain rfl : z = figUnobservedC := by simpa [w] using hz
          exact figUnobservedObsGraph.subset_ancestorSet S hC
      · let w : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY :=
          .cons (.bwd (v := figUnobservedD) (by simp))
            (.cons (.bwd (v := figUnobservedC) (by simp)) (.single (.fwd (by simp))))
        refine hnconf ⟨w, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
          ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
            by simp [w], by simp [w]⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
        rcases (by simpa [w] using hz : z = figUnobservedD ∨ z = figUnobservedC) with rfl | rfl <;>
          assumption
    by_cases hC : figUnobservedC ∈ S
    · right; ext z; simp only [mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases obs_vertex_cases z with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · rcases hz with rfl | rfl | rfl <;> assumption
    · left; ext z; simp only [mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases obs_vertex_cases z with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · rcases hz with rfl | rfl <;> assumption
  · have hsub : {figUnobservedB, figUnobservedD} ⊆ S := by
      rcases hS with rfl | rfl <;> simp [Set.subset_def]
    have hadj : IsAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY S :=
      (obs_isAdjustmentSet_iff S).mpr (by rcases hS with rfl | rfl <;> decide)
    refine isSufficientAdjustmentSet_iff.mpr ⟨hadj, ?_⟩
    rw [hasConfPathConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_cp, hp_unb⟩ := mem_unblockedConfoundingPaths_iff.mp hp
    rcases obs_confPath_XY hp_cp with hB | hD
    · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 figUnobservedB hB (hsub (by simp))
    · exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 figUnobservedD hD (hsub (by simp))

/-- Appendix D (`main.tex:3568, 4283`): `{B, D}` is the unique minimal sufficient adjustment set
for `(X, Y)` in `figUnobservedObsGraph`. -/
theorem isMinimalSufficientAdjustmentSet_figUnobservedObsGraph_iff
    (S : Set {v : Fin 7 // v.1 < 5}) :
    IsMinimalSufficientAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY S ↔
      S = {figUnobservedB, figUnobservedD} := by
  rw [isMinimalSufficientAdjustmentSet_iff, isSufficientAdjustmentSet_figUnobservedObsGraph_iff]
  refine ⟨fun ⟨hS, hmin⟩ ↦ hS.elim id fun heq ↦ False.elim (by
      have hss : ({figUnobservedB, figUnobservedD} : Set _) ⊂ S := by
        rw [heq]; exact ⟨by simp [Set.subset_def], fun hsub ↦ by
          have : figUnobservedC ∈ ({figUnobservedB, figUnobservedD} : Set _) := hsub (by simp)
          simp [figUnobservedB, figUnobservedC, figUnobservedD] at this⟩
      exact hmin {figUnobservedB, figUnobservedD} hss
        ((isSufficientAdjustmentSet_figUnobservedObsGraph_iff _).mpr (.inl rfl))),
    fun hS ↦ ⟨.inl hS, fun S' hS' hS's ↦ ?_⟩⟩
  rw [hS] at hS'
  rcases (isSufficientAdjustmentSet_figUnobservedObsGraph_iff S').mp hS's with rfl | rfl
  · exact hS'.ne rfl
  · have : figUnobservedC ∈ ({figUnobservedB, figUnobservedD} : Set _) := hS'.subset (by simp)
    simp [figUnobservedB, figUnobservedC, figUnobservedD] at this

/-- In the full 7-vertex DAG `figUnobservedDAG`, `{2, 3}` (`{B, D}`) is a minimal sufficient
adjustment set for `(0, 1)` (`(X, Y)`). -/
theorem isMinimalSufficientAdjustmentSet_figUnobservedDAG_BD :
    IsMinimalSufficientAdjustmentSet figUnobservedDAG 0 1 {2, 3} := by
  have hd0 : figUnobservedDAG.strictDescendants 0 = {1} := by
    ext z; simp only [mem_strictDescendants_iff, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ .single (by simp)⟩
    obtain ⟨w, h0w, hwz⟩ := TransGen.head'_iff.mp hz
    have hw1 : w = 1 := by fin_cases w <;> simp_all
    subst hw1
    rcases ReflTransGen.cases_head hwz with rfl | ⟨t, h1t, _⟩
    · rfl
    · exfalso; fin_cases t <;> simp_all
  have hd1 : figUnobservedDAG.strictDescendants 1 = ∅ := by
    ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
    intro hz; obtain ⟨w, h1w, _⟩ := TransGen.head'_iff.mp hz
    fin_cases w <;> simp_all
  have hadj : IsAdjustmentSet figUnobservedDAG 0 1 {2, 3} := by
    rw [isAdjustmentSet_iff, hd0, hd1]
    refine ⟨fun z hz ↦ by rcases hz with rfl | rfl <;> decide,
      disjoint_left.mpr fun z hz h1 ↦ by rcases hz with rfl | rfl <;> simp at h1, by simp⟩
  have hobs : {x : {v : Fin 7 | v.1 < 5} | x.1 ∈ ({2, 3} : Set (Fin 7))} =
      {figUnobservedB, figUnobservedD} := by
    ext ⟨x, hx⟩; simp [figUnobservedB, figUnobservedD]
  have hsuff_dag : IsSufficientAdjustmentSet figUnobservedDAG 0 1 {2, 3} := by
    refine isSufficientAdjustmentSet_iff.mpr ⟨hadj, fun hc ↦ ?_⟩
    have hc' := (thm2_preserve_confPath isDAG_figUnobservedDAG.isADMG (A := (0 : Fin 7)) (B := 1)
      (C := {2, 3}) (V' := {v : Fin 7 | v.1 < 5}) (by decide) (by decide)
      (fun z hz ↦ by rcases hz with rfl | rfl <;> decide)).mp hc
    rw [hobs] at hc'
    exact (isSufficientAdjustmentSet_iff.mp
      ((isSufficientAdjustmentSet_figUnobservedObsGraph_iff _).mpr (.inl rfl))).2 hc'
  refine isMinimalSufficientAdjustmentSet_iff.mpr ⟨hsuff_dag, fun S' hS' hS's ↦ ?_⟩
  have hsub5 : S' ⊆ {v : Fin 7 | v.1 < 5} :=
    hS'.subset.trans fun z hz ↦ by rcases hz with rfl | rfl <;> decide
  have h23_fail : ∀ (x : Fin 7), (x = 2 ∨ x = 3) → x ∉ S' → False := by
    intro x hx hxn
    have hc : HasConfPathConn figUnobservedDAG 0 1 S' := by
      rcases hx with rfl | rfl
      · let w : figUnobservedDAG.Walk 0 1 :=
          .cons (.bwd (v := 2) (by simp)) (.single (.fwd (by simp)))
        refine hasConfPathConn_iff.mpr ⟨w, mem_unblockedConfoundingPaths_iff.mpr
          ⟨mem_confoundingPaths_iff.mpr ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w]),
            by simp [w], by simp [w]⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
        obtain rfl : z = 2 := by simpa [w] using hz
        exact hxn
      · let w : figUnobservedDAG.Walk 0 1 :=
          .cons (.bwd (v := 3) (by simp))
            (.cons (.bwd (v := 4) (by simp)) (.single (.fwd (by simp))))
        refine hasConfPathConn_iff.mpr ⟨w, mem_unblockedConfoundingPaths_iff.mpr
          ⟨mem_confoundingPaths_iff.mpr ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w]),
            by simp [w], by simp [w]⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
        rcases (by simpa [w] using hz : z = 3 ∨ z = 4) with rfl | rfl
        · exact hxn
        · exact fun h4 ↦ by rcases hS'.subset h4 with h | h <;> simp at h
    exact (isSufficientAdjustmentSet_iff.mp hS's).2 hc
  exact hS'.ne (Set.Subset.antisymm hS'.subset fun z hz ↦ by
    by_contra hzn; rcases hz with rfl | rfl <;> exact h23_fail _ (by simp) hzn)

private lemma obs_primary_XY_iff (C : Set {v : Fin 7 // v.1 < 5}) :
    IsPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY ∅ C ↔
      figUnobservedX ∉ C ∧ figUnobservedY ∉ C ∧
        figUnobservedB ∈ C ∧ (figUnobservedC ∈ C ∨ figUnobservedD ∈ C) := by
  refine ⟨fun hC ↦ ?_, fun ⟨hXn, hYn, hB, hCD⟩ ↦ ?_⟩
  · obtain ⟨hadj, hnconf⟩ := isPrimaryAdjustmentSet_iff.mp hC
    obtain ⟨hXn, hYn⟩ := (obs_isAdjustmentSet_iff C).mp hadj
    rw [empty_union, hasConfArcConn_iff] at hnconf
    have hB : figUnobservedB ∈ C := by
      by_contra hBn
      let w : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY :=
        .cons (.bwd (v := figUnobservedB) (by simp)) (.single (.fwd (by simp)))
      refine hnconf ⟨w, mem_unblockedConfoundingArcs_iff.mpr ⟨mem_confoundingArcs_iff.mpr
        ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
          by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
      obtain rfl : z = figUnobservedB := by simpa [w] using hz
      exact hBn
    have hCD : figUnobservedC ∈ C ∨ figUnobservedD ∈ C := by
      by_contra hCDn; rw [not_or] at hCDn
      let w : figUnobservedObsGraph.Walk figUnobservedX figUnobservedY :=
        .cons (.bwd (v := figUnobservedD) (by simp))
          (.cons (.bwd (v := figUnobservedC) (by simp)) (.single (.fwd (by simp))))
      refine hnconf ⟨w, mem_unblockedConfoundingArcs_iff.mpr ⟨mem_confoundingArcs_iff.mpr
        ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
          by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
      rcases (by simpa [w] using hz : z = figUnobservedD ∨ z = figUnobservedC) with rfl | rfl <;>
        tauto
    exact ⟨hXn, hYn, hB, hCD⟩
  · refine isPrimaryAdjustmentSet_iff.mpr ⟨(obs_isAdjustmentSet_iff C).mpr ⟨hXn, hYn⟩, ?_⟩
    rw [empty_union, hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
    rcases obs_confArc_XY hp_arc with hBp | ⟨hDp, hCp⟩
    · exact hnc figUnobservedB hBp hB
    · rcases hCD with hC | hD
      · exact hnc figUnobservedC hCp hC
      · exact hnc figUnobservedD hDp hD

/-- Step 2 of Appendix D (`main.tex:3626`): `{B, C}` and `{B, D}` are the exact minimal primary
and minimal target-admissible primary adjustment sets for `(X, Y)` relative to `∅`. -/
theorem isMinimalPrimaryAdjustmentSet_figUnobservedObsGraph_X_Y_iff
    (C : Set {v : Fin 7 // v.1 < 5}) :
    IsMinimalPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY ∅ C ↔
      C = {figUnobservedB, figUnobservedC} ∨ C = {figUnobservedB, figUnobservedD} := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨hCp, hCmin⟩ := isMinimalPrimaryAdjustmentSet_iff.mp hC
    obtain ⟨_, _, hB, hC | hD⟩ := (obs_primary_XY_iff C).mp hCp
    · left; by_contra hne
      have hsub : ({figUnobservedB, figUnobservedC} : Set _) ⊂ C :=
        ⟨fun z hz ↦ by rcases hz with rfl | rfl <;> assumption, fun h ↦ hne (Subset.antisymm h
          (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption))⟩
      exact hCmin _ hsub
        ((obs_primary_XY_iff _).mpr ⟨by decide, by decide, by simp, .inl (by simp)⟩)
    · right; by_contra hne
      have hsub : ({figUnobservedB, figUnobservedD} : Set _) ⊂ C :=
        ⟨fun z hz ↦ by rcases hz with rfl | rfl <;> assumption, fun h ↦ hne (Subset.antisymm h
          (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption))⟩
      exact hCmin _ hsub
        ((obs_primary_XY_iff _).mpr ⟨by decide, by decide, by simp, .inr (by simp)⟩)
  · rcases hC with rfl | rfl
    · refine isMinimalPrimaryAdjustmentSet_iff.mpr
        ⟨(obs_primary_XY_iff _).mpr ⟨by decide, by decide, by simp, .inl (by simp)⟩,
          fun C' hC' hC'p ↦ ?_⟩
      obtain ⟨_, _, hB, hC | hD⟩ := (obs_primary_XY_iff C').mp hC'p
      · exact hC'.ne
          (Subset.antisymm hC'.subset fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
      · have : figUnobservedD ∈ ({figUnobservedB, figUnobservedC} : Set _) := hC'.subset hD
        simp [figUnobservedB, figUnobservedC, figUnobservedD] at this
    · refine isMinimalPrimaryAdjustmentSet_iff.mpr
        ⟨(obs_primary_XY_iff _).mpr ⟨by decide, by decide, by simp, .inr (by simp)⟩,
          fun C' hC' hC'p ↦ ?_⟩
      obtain ⟨_, _, hB, hC | hD⟩ := (obs_primary_XY_iff C').mp hC'p
      · have : figUnobservedC ∈ ({figUnobservedB, figUnobservedD} : Set _) := hC'.subset hC
        simp [figUnobservedB, figUnobservedC, figUnobservedD] at this
      · exact hC'.ne
          (Subset.antisymm hC'.subset fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)

/-- Step 2 target-admissible counterpart of
`isMinimalPrimaryAdjustmentSet_figUnobservedObsGraph_X_Y_iff`. -/
theorem isMinimalTargetPrimaryAdjustmentSet_figUnobservedObsGraph_X_Y_iff
    (C : Set {v : Fin 7 // v.1 < 5}) :
    IsMinimalTargetPrimaryAdjustmentSet figUnobservedObsGraph
        figUnobservedX figUnobservedY figUnobservedX figUnobservedY ∅ C ↔
      C = {figUnobservedB, figUnobservedC} ∨ C = {figUnobservedB, figUnobservedD} := by
  rw [isMinimalTargetPrimaryAdjustmentSet_self_iff,
    isMinimalPrimaryAdjustmentSet_figUnobservedObsGraph_X_Y_iff]

/-- Step 1 of Appendix D (`main.tex:3615–3624`): initial min-cut equals `1`. -/
theorem figUnobservedObsGraph_step1_minCut :
    minCut figUnobservedX figUnobservedY ⟨∅, ∅, ∅⟩ = 1 :=
  minCut_empty_eq_one' (by decide)

/-- Steps 3 and 9 of Appendix D (`main.tex:3663, 3938`): `C` and `Y` remain confounded by an
unblocked confounding arc for every conditioning set `T` because `C ← U₂ → Y` produces the
bidirected edge `C ↔ Y` in `figUnobservedObsGraph`. -/
theorem figUnobservedObsGraph_step3_and_step9 (T : Set {v : Fin 7 // v.1 < 5}) :
    HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedY T := by
  refine hasConfArcConn_iff.mpr ⟨.single (.bidir (by simp)), mem_unblockedConfoundingArcs_iff.mpr
    ⟨mem_confoundingArcs_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr (by decide), by simp,
      by simp, Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩

/-- Step 4 of Appendix D (`main.tex:3700`):
- Literally calling `FindPrimary((C, X); {B})` fails because `D ∈ strictDescendants C`, so `{D}`
  is not even an adjustment set for `(C, X)` (neither relative to `{B}` nor relative to
  `{B, Y}`);
- Under the repaired target-admissible conditioning set `S̄ \ {C, X} = {B, Y}`, `{D}` is the
  unique minimal target-admissible primary adjustment set for `(C, X)` relative to `{B, Y}`. -/
theorem figUnobservedObsGraph_step4 :
    ¬ IsPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedC figUnobservedX
        {figUnobservedB} {figUnobservedD} ∧
      ¬ IsPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedC figUnobservedX
        {figUnobservedB, figUnobservedY} {figUnobservedD} ∧
      ∀ C : Set {v : Fin 7 // v.1 < 5},
        IsMinimalTargetPrimaryAdjustmentSet figUnobservedObsGraph
          figUnobservedX figUnobservedY figUnobservedC figUnobservedX
          {figUnobservedB, figUnobservedY} C ↔ C = {figUnobservedD} := by
  have hCD : figUnobservedD ∈ figUnobservedObsGraph.strictDescendants figUnobservedC :=
    mem_strictDescendants_iff.mpr (.single (by simp))
  have hnot :
      ¬ IsAdjustmentSet figUnobservedObsGraph figUnobservedC figUnobservedX {figUnobservedD} :=
    fun hadj ↦ disjoint_left.mp (isAdjustmentSet_iff.mp hadj).2.1 (by simp) hCD
  refine ⟨fun hp ↦ hnot (isPrimaryAdjustmentSet_iff.mp hp).1,
    fun hp ↦ hnot (isPrimaryAdjustmentSet_iff.mp hp).1, fun C ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have hconn : HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX
        {figUnobservedB, figUnobservedY} := by
      let w : figUnobservedObsGraph.Walk figUnobservedC figUnobservedX :=
        .cons (.bidir (v := figUnobservedD) (by simp)) (.single (.fwd (by simp)))
      refine hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
        ⟨mem_confoundingArcs_iff.mpr
          ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
            by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
      obtain rfl : z = figUnobservedD := by simpa [w] using hz
      decide
    have hD_in : figUnobservedD ∈ C := by
      by_contra hDn
      refine (isTargetPrimaryAdjustmentSet_iff.mp
        (isMinimalTargetPrimaryAdjustmentSet_iff.mp hmin).1).2.2 ?_
      let w : figUnobservedObsGraph.Walk figUnobservedC figUnobservedX :=
        .cons (.bidir (v := figUnobservedD) (by simp)) (.single (.fwd (by simp)))
      refine hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
        ⟨mem_confoundingArcs_iff.mpr
          ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
            by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
          Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
      obtain rfl : z = figUnobservedD := by simpa [w] using hz
      rintro (h | h) <;> [exact absurd h (by decide); exact hDn h]
    by_contra hne
    have hsub : ({figUnobservedD} : Set _) ⊂ C :=
      ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hD_in,
        fun h ↦ hne (Subset.antisymm h (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hD_in))⟩
    have hblkD : ¬ HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX
        ({figUnobservedB, figUnobservedY} ∪ {figUnobservedD}) := by
      rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
      obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
      have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
      rcases obs_confArc_CX hp_arc with hDp | hYp
      · exact hnc figUnobservedD hDp (by simp)
      · exact hnc figUnobservedY hYp (by simp)
    exact (isMinimalTargetPrimaryAdjustmentSet_iff.mp hmin).2 {figUnobservedD} hsub
      (isTargetPrimaryAdjustmentSet_iff.mpr ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide,
        (obs_isAdjustmentSet_iff {figUnobservedD}).mpr (by decide), hblkD⟩)
  · rintro rfl
    have hblkD : ¬ HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX
        ({figUnobservedB, figUnobservedY} ∪ {figUnobservedD}) := by
      rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
      obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
      have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
      rcases obs_confArc_CX hp_arc with hDp | hYp
      · exact hnc figUnobservedD hDp (by simp)
      · exact hnc figUnobservedY hYp (by simp)
    refine isMinimalTargetPrimaryAdjustmentSet_iff.mpr ⟨isTargetPrimaryAdjustmentSet_iff.mpr
      ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide,
        (obs_isAdjustmentSet_iff {figUnobservedD}).mpr (by decide), hblkD⟩,
      fun C' hC' hC'tp ↦ ?_⟩
    obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'tp).2.2; rw [union_empty] at hfail
    let w : figUnobservedObsGraph.Walk figUnobservedC figUnobservedX :=
      .cons (.bidir (v := figUnobservedD) (by simp)) (.single (.fwd (by simp)))
    exact hfail (hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr
        ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
          by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨(fun z hz ↦ by
          obtain rfl : z = figUnobservedD := by simpa [w] using hz
          decide), by simp [w]⟩⟩⟩)

/-- Steps 5, 10, and 15 of Appendix D (`main.tex:3751, 3989, 4205`): `X` and `D` have no
unblocked confounding arc whenever `B` is conditioned on. -/
theorem figUnobservedObsGraph_steps5_10_15 :
    ¬ HasConfArcConn figUnobservedObsGraph figUnobservedD figUnobservedX {figUnobservedB} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedD figUnobservedX
        {figUnobservedB, figUnobservedY} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedX figUnobservedD
        {figUnobservedB, figUnobservedC} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedX figUnobservedD
        {figUnobservedB, figUnobservedC, figUnobservedY} := by
  have hno : ∀ {T : Set {v : Fin 7 // v.1 < 5}}, figUnobservedB ∈ T →
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedX figUnobservedD T := by
    intro T hBT; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 figUnobservedB
      (obs_confPath_XD (confoundingArcs_subset_confoundingPaths _ _ _ hp_arc)) hBT
  exact ⟨fun h ↦ hno (by simp) h.symm, fun h ↦ hno (by simp) h.symm,
    hno (by simp), hno (by simp)⟩

/-- Steps 6, 11, and 14 of Appendix D (`main.tex:3801, 4039, 4167`): `B` and `X` have no unblocked
confounding arc whenever `D` is conditioned on. -/
theorem figUnobservedObsGraph_steps6_11_14 :
    ¬ HasConfArcConn figUnobservedObsGraph figUnobservedB figUnobservedX {figUnobservedD} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedB figUnobservedX
        {figUnobservedD, figUnobservedY} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedB figUnobservedX
        {figUnobservedC, figUnobservedD} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedB figUnobservedX
        {figUnobservedC, figUnobservedD, figUnobservedY} := by
  have hno : ∀ {T : Set {v : Fin 7 // v.1 < 5}}, figUnobservedD ∈ T →
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedB figUnobservedX T := by
    intro T hDT; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 figUnobservedD
      (obs_confPath_BX (confoundingArcs_subset_confoundingPaths _ _ _ hp_arc)) hDT
  exact ⟨hno (by simp), hno (by simp), hno (by simp), hno (by simp)⟩

/-- Step 8 of Appendix D (`main.tex:3887`): `{C}` is the unique minimal primary adjustment set for
`(D, Y)` relative to `{B}` and the unique minimal target-admissible primary adjustment set for
`(D, Y)` relative to `{B, X}`. -/
theorem figUnobservedObsGraph_step8 :
    (∀ C : Set {v : Fin 7 // v.1 < 5},
        IsMinimalPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedD figUnobservedY
          {figUnobservedB} C ↔ C = {figUnobservedC}) ∧
      (∀ C : Set {v : Fin 7 // v.1 < 5},
        IsMinimalTargetPrimaryAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY
          figUnobservedD figUnobservedY {figUnobservedB, figUnobservedX} C ↔
          C = {figUnobservedC}) := by
  have hconn : ∀ {T : Set {v : Fin 7 // v.1 < 5}}, figUnobservedC ∉ T →
      HasConfArcConn figUnobservedObsGraph figUnobservedD figUnobservedY T := by
    intro T hCn
    let w : figUnobservedObsGraph.Walk figUnobservedD figUnobservedY :=
      .cons (.bwd (v := figUnobservedC) (by simp)) (.single (.fwd (by simp)))
    refine hasConfArcConn_iff.mpr ⟨w, mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr
        ⟨by simp [w], Walk.isPath_iff.mpr (by simp [w, Subtype.ext_iff]),
          by simp [w], by simp [w], Walk.isColliderFree_iff.mpr (by simp [w])⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [w]⟩⟩⟩
    obtain rfl : z = figUnobservedC := by simpa [w] using hz
    exact hCn
  have hblk : ∀ {T : Set {v : Fin 7 // v.1 < 5}}, figUnobservedC ∈ T →
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedD figUnobservedY T := by
    intro T hCT; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    exact (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1 figUnobservedC (obs_confArc_DY hp_arc) hCT
  have hadjDY : IsAdjustmentSet figUnobservedObsGraph figUnobservedD figUnobservedY
      {figUnobservedC} := by
    have hdD : figUnobservedObsGraph.strictDescendants figUnobservedD =
        {figUnobservedB, figUnobservedX, figUnobservedY} := by
      ext z; simp only [mem_strictDescendants_iff, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨w, hDw, hwz⟩ := TransGen.head'_iff.mp hz
        rcases obs_adj_from_D hDw with rfl | rfl
        · rcases ReflTransGen.cases_head hwz with rfl | ⟨u, hBu, huz⟩
          · exact .inl rfl
          · rcases obs_adj_from_B hBu with rfl | rfl
            · rcases ReflTransGen.cases_head huz with rfl | ⟨v, hXv, hvz⟩
              · exact .inr (.inl rfl)
              · have hvY : v = figUnobservedY := by
                  rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all
                subst hvY
                rcases ReflTransGen.cases_head hvz with rfl | ⟨t, hYt, _⟩
                · exact .inr (.inr rfl)
                · exact (obs_adj_from_Y hYt).elim
            · rcases ReflTransGen.cases_head huz with rfl | ⟨t, hYt, _⟩
              · exact .inr (.inr rfl)
              · exact (obs_adj_from_Y hYt).elim
        · rcases ReflTransGen.cases_head hwz with rfl | ⟨v, hXv, hvz⟩
          · exact .inr (.inl rfl)
          · have hvY : v = figUnobservedY := by
              rcases obs_vertex_cases v with rfl | rfl | rfl | rfl | rfl <;> simp_all
            subst hvY
            rcases ReflTransGen.cases_head hvz with rfl | ⟨t, hYt, _⟩
            · exact .inr (.inr rfl)
            · exact (obs_adj_from_Y hYt).elim
      · rcases hz with rfl | rfl | rfl
        · exact .single (by simp)
        · exact .single (by simp)
        · exact .head (b := figUnobservedX) (by simp) (.single (by simp))
    have hdY : figUnobservedObsGraph.strictDescendants figUnobservedY = ∅ := by
      ext z; simp only [mem_strictDescendants_iff, mem_empty_iff_false, iff_false]
      intro hz; obtain ⟨w, hYw, _⟩ := TransGen.head'_iff.mp hz; exact obs_adj_from_Y hYw
    rw [isAdjustmentSet_iff, hdD, hdY]
    exact ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide,
      by simp [Subtype.ext_iff], by simp⟩
  have hadjXY : IsAdjustmentSet figUnobservedObsGraph figUnobservedX figUnobservedY
      {figUnobservedC} := (obs_isAdjustmentSet_iff {figUnobservedC}).mpr (by decide)
  refine ⟨fun C ↦ ⟨fun hmin ↦ ?_, ?_⟩, fun C ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have hC_in : figUnobservedC ∈ C := by
      by_contra hCn
      exact (isPrimaryAdjustmentSet_iff.mp
        (isMinimalPrimaryAdjustmentSet_iff.mp hmin).1).2 (hconn fun h ↦ by
          rcases h with hB | hC
          · exact absurd hB (by decide)
          · exact hCn hC)
    by_contra hne
    have hsub : ({figUnobservedC} : Set _) ⊂ C :=
      ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hC_in,
        fun h ↦ hne (Subset.antisymm h (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hC_in))⟩
    exact (isMinimalPrimaryAdjustmentSet_iff.mp hmin).2 {figUnobservedC} hsub
      (isPrimaryAdjustmentSet_iff.mpr ⟨hadjDY, hblk (by simp)⟩)
  · rintro rfl
    refine isMinimalPrimaryAdjustmentSet_iff.mpr ⟨isPrimaryAdjustmentSet_iff.mpr
      ⟨hadjDY, hblk (by simp)⟩, fun C' hC' hC'p ↦ ?_⟩
    obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isPrimaryAdjustmentSet_iff.mp hC'p).2; rw [union_empty] at hfail
    exact hfail (hconn (by decide))
  · have hC_in : figUnobservedC ∈ C := by
      by_contra hCn
      exact (isTargetPrimaryAdjustmentSet_iff.mp
        (isMinimalTargetPrimaryAdjustmentSet_iff.mp hmin).1).2.2 (hconn fun h ↦ by
          rcases h with h | hC
          · exact absurd h (by decide)
          · exact hCn hC)
    by_contra hne
    have hsub : ({figUnobservedC} : Set _) ⊂ C :=
      ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hC_in,
        fun h ↦ hne (Subset.antisymm h (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact hC_in))⟩
    exact (isMinimalTargetPrimaryAdjustmentSet_iff.mp hmin).2 {figUnobservedC} hsub
      (isTargetPrimaryAdjustmentSet_iff.mpr ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide,
        hadjXY, hblk (by simp)⟩)
  · rintro rfl
    refine isMinimalTargetPrimaryAdjustmentSet_iff.mpr ⟨isTargetPrimaryAdjustmentSet_iff.mpr
      ⟨fun z hz ↦ by rw [mem_singleton_iff.mp hz]; decide, hadjXY, hblk (by simp)⟩,
      fun C' hC' hC'tp ↦ ?_⟩
    obtain rfl := Set.ssubset_singleton_iff.mp hC'
    have hfail := (isTargetPrimaryAdjustmentSet_iff.mp hC'tp).2.2; rw [union_empty] at hfail
    exact hfail (hconn (by decide))

/-- Step 13 of Appendix D (`main.tex:4128`): `C` and `X` have no unblocked confounding arc given
`{B, D}` (or `{B, D, Y}`). -/
theorem figUnobservedObsGraph_step13 :
    ¬ HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX
        {figUnobservedB, figUnobservedD} ∧
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX
        {figUnobservedB, figUnobservedD, figUnobservedY} := by
  have hno : ∀ {T : Set {v : Fin 7 // v.1 < 5}}, figUnobservedB ∈ T → figUnobservedD ∈ T →
      ¬ HasConfArcConn figUnobservedObsGraph figUnobservedC figUnobservedX T := by
    intro T hBT hDT; rw [hasConfArcConn_iff]; rintro ⟨p, hp⟩
    obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
    have hnc := (Walk.isAncestrallyUnblocked_iff.mp hp_unb).1
    rcases obs_confPath_CX (confoundingArcs_subset_confoundingPaths _ _ _ hp_arc) with hBp | hDp
    · exact hnc figUnobservedB hBp hBT
    · exact hnc figUnobservedD hDp hDT
  exact ⟨hno (by simp) (by simp), hno (by simp) (by simp)⟩

/-- Initial concrete `concreteFindPrimaryCompleteTarget` call on `figUnobservedDAG` (`Step 2`):
outputs the exact minimal target-admissible primary sets `{B, C}` and `{B, D}`. -/
theorem figUnobservedObsGraph_step2_concreteFindPrimary (L : Finset {v : Fin 7 // v.1 < 5}) :
    L ∈ concreteFindPrimaryCompleteTarget figUnobservedDAG (fun v ↦ v.1 < 5)
        figUnobservedX figUnobservedY figUnobservedX figUnobservedY ∅ true ↔
      L = {figUnobservedB, figUnobservedC} ∨ L = {figUnobservedB, figUnobservedD} := by
  have hmem := mem_concreteFindPrimaryCompleteTarget_true_iff isDAG_figUnobservedDAG
    (fun v ↦ v.1 < 5) (X := figUnobservedX) (Y := figUnobservedY)
    (by decide : figUnobservedX ≠ figUnobservedY) ∅ L (by simp) (by simp) (by simp)
  change L ∈ concreteFindPrimaryCompleteTarget figUnobservedDAG (fun v ↦ v.1 < 5)
      figUnobservedX figUnobservedY figUnobservedX figUnobservedY ∅ true ↔ _ at hmem
  rw [hmem, ← figUnobservedObsGraph_def, Finset.coe_empty,
    isMinimalTargetPrimaryAdjustmentSet_figUnobservedObsGraph_X_Y_iff]
  refine ⟨fun h ↦ h.imp (fun hc ↦ Finset.coe_injective (by simpa using hc))
      (fun hd ↦ Finset.coe_injective (by simpa using hd)),
    fun h ↦ h.imp (fun hc ↦ by subst hc; simp) (fun hd ↦ by subst hd; simp)⟩

/-- Soundness and completeness of `confounderSelectQueue` on `figUnobservedObsGraph` for every
`selectEdge` and `priority` (including min-cut priority): every output is sufficient for `(X, Y)`
(hence `{B, D}` or `{B, C, D}`), and the unique minimal sufficient adjustment set `{B, D}` is always
found. -/
theorem figUnobservedObsGraph_confounderSelectQueue
    {selectEdge : (st : ExpansionState {v : Fin 7 // v.1 < 5}) →
      (uncertainEdges figUnobservedX figUnobservedY st).Nonempty →
      {v : Fin 7 // v.1 < 5} × {v : Fin 7 // v.1 < 5}}
    (hSelect : ∀ st h, s((selectEdge st h).1, (selectEdge st h).2) ∈
      uncertainEdges figUnobservedX figUnobservedY st)
    (priority : ExpansionState {v : Fin 7 // v.1 < 5} → ℕ∞) :
    (∀ S ∈ confounderSelectQueue figUnobservedX figUnobservedY selectEdge hSelect
        (allMinimalTargetPrimarySets figUnobservedObsGraph figUnobservedX figUnobservedY) priority,
      S = {figUnobservedB, figUnobservedD} ∨
        S = {figUnobservedB, figUnobservedC, figUnobservedD}) ∧
    ({figUnobservedB, figUnobservedD} : Finset {v : Fin 7 // v.1 < 5}) ∈
      confounderSelectQueue figUnobservedX figUnobservedY selectEdge hSelect
        (allMinimalTargetPrimarySets figUnobservedObsGraph figUnobservedX figUnobservedY)
          priority := by
  have hthm := thm4_allMinimalTargetPrimarySets isADMG_figUnobservedObsGraph
    (by decide : figUnobservedX ≠ figUnobservedY) hSelect priority
  refine ⟨fun S hS ↦ ?_, hthm.2 _ ?_⟩
  · rcases (isSufficientAdjustmentSet_figUnobservedObsGraph_iff (S : Set _)).mp
        (hthm.1 S hS) with hBD | hBCD
    · exact .inl (Finset.coe_injective (by simpa using hBD))
    · exact .inr (Finset.coe_injective (by simpa using hBCD))
  · rw [isMinimalSufficientAdjustmentSet_figUnobservedObsGraph_iff]; simp

end AppendixDUnobservedDAG

end Papers.arxiv_2309_06053
