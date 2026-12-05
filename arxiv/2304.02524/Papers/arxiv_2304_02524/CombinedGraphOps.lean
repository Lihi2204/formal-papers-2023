module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.CombinedEqCNF

import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths

/-!
# Appendix B.2 (Theorem 7): Straight-Line Planar Multi-Edge Graph Combinators

Provides reusable straight-line planar multi-edge replacement combinators for Stages 2–5 of
**Theorem 7** (, `qpl_paper.tex:690–710`):
- `subdivideEdgesFixedGraph` / `isStraightLinePlanar_subdivideEdgesFixed`: uniform `(d + 1)`-vertex
  subdivision across any duplicate-free list of edges.
- `multiNotLadderGraph` / `isStraightLinePlanar_multiNotLadder`: degree-`≤ 3` `r`-rung positive
  NOT-ladder replacement across any duplicate-free list of edges.
- CNF variable helpers including `cnf_vars_append_eq`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Logic.PL PaperLib PaperLib.SimpleGraph

/-! ### 1.CNF Variable and Occurrence Helpers -/

theorem cnf_vars_append_eq (f₁ f₂ : CNF ℕ) :
    CNF.vars (f₁ ++ f₂) = CNF.vars f₁ ++ CNF.vars f₂ := by
  simp [CNF.vars, List.flatten_append]

theorem nodup_count_le_one_nat {l : List ℕ} (h : l.Nodup) (x : ℕ) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax; rw [List.count_eq_zero.mpr h.1]; simp
    · have : (if a == x then 1 else 0) = 0 := by simp [hax]
      rw [this, add_zero]
      exact ih h.2

/-- Flattened list of `(clauseIdx, posInClause)` occurrences of `clauses`. -/
@[expose]
def eqClauseOccs (clauses : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range clauses.length).flatMap fun j ↦
    (List.range (clauses.getD j []).length).map fun i ↦ (j, i)

theorem eqClauseOccs_eq_flatMap (clauses : CNF ℕ) :
    eqClauseOccs clauses =
      (List.range clauses.length).flatMap fun j ↦
        (List.range (clauses.getD j []).length).map fun i ↦ (j, i) := rfl

theorem nodup_eqClauseOccs (clauses : CNF ℕ) : (eqClauseOccs clauses).Nodup := by
  dsimp only [eqClauseOccs]
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ List.nodup_range.map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro j₁ j₂ _ _ hlt p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
  have := (Prod.mk.inj heq).1
  omega

theorem mem_eqClauseOccs_iff (clauses : CNF ℕ) (p : ℕ × ℕ) :
    p ∈ eqClauseOccs clauses ↔ ∃ hj : p.1 < clauses.length, p.2 < clauses[p.1].length := by
  rcases p with ⟨j, i⟩
  simp only [eqClauseOccs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', i', hi', rfl, rfl⟩
    rw [List.getD_eq_getElem _ _ hj'] at hi'
    exact ⟨hj', hi'⟩
  · rintro ⟨hj, hi⟩
    exact ⟨j, hj, i, by rwa [List.getD_eq_getElem _ _ hj], rfl, rfl⟩

theorem map_eqClauseOccs_vars (clauses : CNF ℕ) :
    ((eqClauseOccs clauses).map fun p ↦ ((clauses.getD p.1 []).getD p.2 (0, false)).1) =
      clauses.vars := by
  dsimp only [eqClauseOccs, CNF.vars]
  have hgen : ∀ k ≤ clauses.length,
      (((List.range k).flatMap fun j ↦
          (List.range (clauses.getD j []).length).map fun i ↦ (j, i)).map
        fun p ↦ ((clauses.getD p.1 []).getD p.2 (0, false)).1) =
      ((clauses.take k).flatten.map Prod.fst) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hk_lt : k < clauses.length := hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
        ih (Nat.le_of_succ_le hk), List.take_add_one, List.getElem?_eq_getElem hk_lt,
        Option.toList_some, List.flatten_append, List.flatten_singleton, List.map_append]
      congr 1
      rw [List.getD_eq_getElem _ _ hk_lt, List.map_map]
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi1
      rw [List.getElem_map, List.getElem_range, List.getElem_map]
      dsimp only [Function.comp_apply]
      rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hi1]
  simpa [List.take_of_length_le le_rfl] using hgen clauses.length le_rfl

/-! ### 2. Simultaneous Uniform Edge Subdivision (`subdivideEdgesFixedGraph`) -/

/-- Simultaneously subdivide every edge `edges[q] = (u_q, v_q)` of `G` by inserting `d + 1`
internal path vertices `(q, 0), …, (q, d)`. -/
@[expose]
def subdivideEdgesFixedGraph {W : Type*} (G : _root_.SimpleGraph W) (edges : List (W × W))
    (d : ℕ) : _root_.SimpleGraph (W ⊕ (Fin edges.length × Fin (d + 1))) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ ∀ p ∈ edges, s(x, y) ≠ s(p.1, p.2)
    | Sum.inl x, Sum.inr (q, i) =>
        (x = edges[q.1].1 ∧ i.1 = 0) ∨ (x = edges[q.1].2 ∧ i.1 = d)
    | Sum.inr (q, i), Sum.inl y =>
        (y = edges[q.1].1 ∧ i.1 = 0) ∨ (y = edges[q.1].2 ∧ i.1 = d)
    | Sum.inr (q₁, i₁), Sum.inr (q₂, i₂) =>
        q₁ = q₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)
  symm := ⟨by
    rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
    · exact ⟨h.1.symm, fun p hp heq ↦ h.2 p hp (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨_, i⟩) h
    · exact G.loopless.irrefl x h.1
    · omega⟩

theorem isStraightLinePlanar_subdivideEdgesFixed {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : PaperLib.SimpleGraph.HasStraightLineDrawing G) (d : ℕ) :
    ∀ (edges : List (W × W)),
      (∀ p ∈ edges, G.Adj p.1 p.2) →
      (edges.map fun p ↦ s(p.1, p.2)).Nodup →
      PaperLib.SimpleGraph.HasStraightLineDrawing (subdivideEdgesFixedGraph G edges d)
  | [], _, _ => by
    let emb : W ⊕ (Fin ([] : List (W × W)).length × Fin (d + 1)) → W
      | Sum.inl x => x
      | Sum.inr (q, _) => q.elim0
    have hemb : Function.Injective emb := by
      rintro (x | ⟨q, _⟩) (y | ⟨q', _⟩) h
      exacts [congrArg Sum.inl h, q'.elim0, q.elim0, q.elim0]
    exact (isStraightLinePlanar_comap_injective hG hemb).mono (by
      rintro (x | ⟨q, _⟩) (y | ⟨q', _⟩) h
      exacts [h.1, q'.elim0, q.elim0, q.elim0])
  | p₀ :: tl, hadj, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := isStraightLinePlanar_subdivideEdgesFixed hG d tl
      (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp)) hnd.2
    have hadj0 : (subdivideEdgesFixedGraph G tl d).Adj (Sum.inl p₀.1) (Sum.inl p₀.2) :=
      ⟨hadj p₀ (List.mem_cons_self ..),
       fun p hp heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    have hstep := isStraightLinePlanar_subdivideEdgeIter ih hadj0 (d + 1)
    let emb : W ⊕ (Fin (p₀ :: tl).length × Fin (d + 1)) →
        (W ⊕ (Fin tl.length × Fin (d + 1))) ⊕ Fin (d + 1)
      | Sum.inl x => Sum.inl (Sum.inl x)
      | Sum.inr (q, i) =>
          Fin.cases (Sum.inr i) (fun q' ↦ Sum.inl (Sum.inr (q', i))) q
    have hemb : Function.Injective emb := by
      rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
      · refine Fin.cases (fun h ↦ by cases h) (fun _ h ↦ by cases Sum.inl.inj h) q₂ h
      · refine Fin.cases (fun h ↦ by cases h) (fun _ h ↦ by cases Sum.inl.inj h) q₁ h
      · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
        · refine Fin.cases (fun h ↦ ?_) (fun _ h ↦ by cases h) q₂
          rw [Sum.inr.inj h]
        · refine Fin.cases (fun h ↦ by cases h) (fun q₂' h ↦ ?_) q₂
          rcases Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h)) with ⟨hq, hi⟩
          exact congrArg Sum.inr (Prod.ext (congrArg Fin.succ (Fin.ext (Fin.mk.inj hq))) hi)
    refine (isStraightLinePlanar_comap_injective hstep hemb).mono ?_
    rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
    · rw [SimpleGraph.comap_adj]
      dsimp only [emb]
      rw [subdivideEdgeIterGraph_adj_inl_inl]
      dsimp only [subdivideEdgesFixedGraph] at h ⊢
      refine ⟨⟨h.1, fun p hp ↦ h.2 p (List.mem_cons_of_mem _ hp)⟩, Or.inr fun heq ↦ ?_⟩
      apply h.2 p₀ (List.mem_cons_self ..)
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
    · refine Fin.cases ?_ (fun q₂' ↦ ?_) q₂ h
      · intro h; rw [SimpleGraph.comap_adj]; dsimp only [emb, Fin.cases_zero]
        rw [subdivideEdgeIterGraph_adj_inl_inr]
        rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
        · exact Or.inl ⟨hi, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
      · intro h
        refine ⟨h, Or.inr fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
      · intro h; rw [SimpleGraph.comap_adj]; dsimp only [emb, Fin.cases_zero]
        rw [subdivideEdgeIterGraph_adj_inr_inl]
        rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
        · exact Or.inl ⟨hi, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
      · intro h
        refine ⟨h, Or.inr fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
      · refine Fin.cases (fun h ↦ h.2) (fun _ h ↦ absurd h.1.symm (Fin.succ_ne_zero _)) q₂
      · refine Fin.cases (fun h ↦ absurd h.1 (Fin.succ_ne_zero _)) (fun _ h ↦ ?_) q₂
        refine ⟨⟨Fin.succ_inj.mp h.1, h.2⟩, Or.inr fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-! ### 3. Degree-`≤ 3` `r`-Rung Positive NOT-Ladder Replacement (`multiNotLadderGraph`) -/

/-- Top `x`-rail index of an `r`-rung NOT-ladder (`1` at `r = 0`, `6 + 9 * (r - 1) + 1` for
`r ≥ 1`). -/
@[expose]
def notLadderXTop : ℕ → ℕ
  | 0 => 1
  | r + 1 => 6 + 9 * r + 1

@[simp] theorem notLadderXTop_zero : notLadderXTop 0 = 1 := rfl
@[simp] theorem notLadderXTop_succ (r : ℕ) : notLadderXTop (r + 1) = 6 + 9 * r + 1 := rfl

/-- Top `u`-rail index of an `r`-rung NOT-ladder (`3` at `r = 0`, `6 + 9 * (r - 1) + 7` for
`r ≥ 1`). -/
@[expose]
def notLadderUTop : ℕ → ℕ
  | 0 => 3
  | r + 1 => 6 + 9 * r + 7

@[simp] theorem notLadderUTop_zero : notLadderUTop 0 = 3 := rfl
@[simp] theorem notLadderUTop_succ (r : ℕ) : notLadderUTop (r + 1) = 6 + 9 * r + 7 := rfl

theorem notLadderXTop_lt (r : ℕ) : notLadderXTop r < 6 + 9 * r := by
  cases r <;> dsimp only [notLadderXTop] <;> omega

theorem notLadderUTop_lt (r : ℕ) : notLadderUTop r < 6 + 9 * r := by
  cases r <;> dsimp only [notLadderUTop] <;> omega

theorem notLadderXTop_ne_uTop (r : ℕ) : notLadderXTop r ≠ notLadderUTop r := by
  cases r <;> dsimp only [notLadderXTop, notLadderUTop] <;> omega

/-- Directed internal edge predicate on `0, …, 6 + 9 * r - 1` for an `r`-rung NOT-ladder. -/
@[expose]
def notLadderDirEdge : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i < 5 ∧ j = i + 1
  | r + 1, i, j =>
      notLadderDirEdge r i j ∨
        (i = notLadderXTop r ∧ j = 6 + 9 * r) ∨
        (6 + 9 * r ≤ i ∧ i < 6 + 9 * r + 8 ∧ j = i + 1) ∨
        (i = 6 + 9 * r + 8 ∧ j = notLadderUTop r)

/-- Symmetric internal adjacency of an `r`-rung NOT-ladder. -/
@[expose]
def notLadderInternalAdj (r i j : ℕ) : Prop :=
  notLadderDirEdge r i j ∨ notLadderDirEdge r j i

private lemma notLadderDirEdge_lt : ∀ r i j, notLadderDirEdge r i j →
    i < 6 + 9 * r ∧ j < 6 + 9 * r ∧ i ≠ j
  | 0, i, j, h => by dsimp only [notLadderDirEdge] at h; omega
  | r + 1, i, j, h => by
    rcases h with h0 | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := notLadderDirEdge_lt r i j h0
      exact ⟨by omega, by omega, c⟩
    · have hx := notLadderXTop_lt r
      exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · have hu := notLadderUTop_lt r
      exact ⟨by omega, by omega, by omega⟩

private lemma not_notLadderDirEdge_top : ∀ r,
    ¬ notLadderDirEdge r (notLadderXTop r) (notLadderUTop r) ∧
    ¬ notLadderDirEdge r (notLadderUTop r) (notLadderXTop r)
  | 0 => by dsimp only [notLadderDirEdge, notLadderXTop, notLadderUTop]; omega
  | r + 1 => by
    have hx := notLadderXTop_lt r
    have hu := notLadderUTop_lt r
    refine ⟨?_, ?_⟩
    · rintro (h0 | h1 | h2 | h3)
      · have := (notLadderDirEdge_lt r _ _ h0).1
        dsimp only [notLadderXTop] at this; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h1; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h2; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h3; omega
    · rintro (h0 | h1 | h2 | h3)
      · have := (notLadderDirEdge_lt r _ _ h0).1
        dsimp only [notLadderUTop] at this; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h1; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h2; omega
      · dsimp only [notLadderXTop, notLadderUTop] at h3; omega

private def chordNotLadderGraph {W : Type*} (G : _root_.SimpleGraph W) (a b : W) (r : ℕ) :
    _root_.SimpleGraph (W ⊕ Fin (6 + 9 * r)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(a, b)
    | Sum.inl x, Sum.inr k => (x = a ∧ k.1 = 0) ∨ (x = b ∧ k.1 = 5)
    | Sum.inr k, Sum.inl y => (y = a ∧ k.1 = 0) ∨ (y = b ∧ k.1 = 5)
    | Sum.inr i, Sum.inr j =>
        notLadderInternalAdj r i.1 j.1 ∨ s(i.1, j.1) = s(notLadderXTop r, notLadderUTop r)
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact h.imp Or.symm (fun heq ↦ Sym2.eq_swap.trans heq)⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h.1
    · rcases h with (hd | hd) | hch
      · exact (notLadderDirEdge_lt r i.1 i.1 hd).2.2 rfl
      · exact (notLadderDirEdge_lt r i.1 i.1 hd).2.2 rfl
      · rcases Sym2.eq_iff.mp hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact notLadderXTop_ne_uTop r (h1.symm.trans h2)
        · exact notLadderXTop_ne_uTop r (h2.symm.trans h1)⟩

private lemma isStraightLinePlanar_chordNotLadder {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : PaperLib.SimpleGraph.HasStraightLineDrawing G)
    {a b : W} (hab : G.Adj a b) :
    ∀ r : ℕ, PaperLib.SimpleGraph.HasStraightLineDrawing (chordNotLadderGraph G a b r)
  | 0 => by
    have h₁ := isStraightLinePlanar_subdivideEdgeIter hG hab 5
    have hadj12 : (subdivideEdgeIterGraph G a b 5).Adj (Sum.inr 1) (Sum.inr 2) := Or.inl rfl
    have h₂ := isStraightLinePlanar_addParallelTwoPath h₁ hadj12
    let emb : W ⊕ Fin 6 → Option (W ⊕ Fin 5)
      | Sum.inl x => some (Sum.inl x)
      | Sum.inr 0 => some (Sum.inr 0)
      | Sum.inr 1 => some (Sum.inr 1)
      | Sum.inr 2 => none
      | Sum.inr 3 => some (Sum.inr 2)
      | Sum.inr 4 => some (Sum.inr 3)
      | Sum.inr 5 => some (Sum.inr 4)
    have hemb : Function.Injective emb := by
      rintro (x | ⟨_ | _ | _ | _ | _ | _ | k, hk⟩) (y | ⟨_ | _ | _ | _ | _ | _ | l, hl⟩) h <;>
        first | rfl | omega | (cases h; rfl) | (cases h)
    refine (isStraightLinePlanar_comap_injective h₂ hemb).mono ?_
    rintro (x | i) (y | j) hadj
    · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
      rw [addParallelTwoPathGraph_adj_some_some]
      exact ⟨hadj.1, Or.inr hadj.2⟩
    · rcases j with ⟨_ | _ | _ | _ | _ | _ | j, hj⟩ <;>
        dsimp only [chordNotLadderGraph] at hadj
      · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
        rw [addParallelTwoPathGraph_adj_some_some]
        rcases hadj with ⟨rfl, _⟩ | ⟨_, h5⟩; exacts [Or.inl ⟨rfl, rfl⟩, by omega]
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
        rw [addParallelTwoPathGraph_adj_some_some]
        rcases hadj with ⟨_, h0⟩ | ⟨rfl, _⟩; exacts [by omega, Or.inr ⟨rfl, rfl⟩]
      · omega
    · rcases i with ⟨_ | _ | _ | _ | _ | _ | i, hi⟩ <;>
        dsimp only [chordNotLadderGraph] at hadj
      · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
        rw [addParallelTwoPathGraph_adj_some_some]
        rcases hadj with ⟨rfl, _⟩ | ⟨_, h5⟩; exacts [Or.inl ⟨rfl, rfl⟩, by omega]
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
        rw [addParallelTwoPathGraph_adj_some_some]
        rcases hadj with ⟨_, h0⟩ | ⟨rfl, _⟩; exacts [by omega, Or.inr ⟨rfl, rfl⟩]
      · omega
    · fin_cases i <;> fin_cases j <;>
        simp [emb, chordNotLadderGraph, notLadderInternalAdj, notLadderDirEdge,
          notLadderXTop, notLadderUTop, addParallelTwoPathGraph_adj_some_some,
          addParallelTwoPathGraph_adj_none_some, addParallelTwoPathGraph_adj_some_none] at hadj ⊢
  | r + 1 => by
    have ih := isStraightLinePlanar_chordNotLadder hG hab r
    let xR : W ⊕ Fin (6 + 9 * r) := Sum.inr ⟨notLadderXTop r, notLadderXTop_lt r⟩
    let uR : W ⊕ Fin (6 + 9 * r) := Sum.inr ⟨notLadderUTop r, notLadderUTop_lt r⟩
    have hch : (chordNotLadderGraph G a b r).Adj xR uR := Or.inr rfl
    have h₁ := isStraightLinePlanar_subdivideEdgeIter ih hch 4
    have hadj12 : (subdivideEdgeIterGraph (chordNotLadderGraph G a b r) xR uR 4).Adj
        (Sum.inr 1) (Sum.inr 2) := Or.inl rfl
    have h₂ := isStraightLinePlanar_addParallelTwoPath h₁ hadj12
    have hadj_none : (addParallelTwoPathGraph
        (subdivideEdgeIterGraph (chordNotLadderGraph G a b r) xR uR 4) (Sum.inr 1) (Sum.inr 2)).Adj
        (some (Sum.inr 1)) none :=
      (addParallelTwoPathGraph_adj_some_none _ _ _ _).mpr (Or.inl rfl)
    have h₃ := isStraightLinePlanar_subdivideEdgeIter h₂ hadj_none 4
    let stepMap : Fin 9 →
        Option ((W ⊕ Fin (6 + 9 * r)) ⊕ Fin 4) ⊕ Fin 4
      | 0 => Sum.inl (some (Sum.inr 0))
      | 1 => Sum.inl (some (Sum.inr 1))
      | 2 => Sum.inr 0
      | 3 => Sum.inr 1
      | 4 => Sum.inr 2
      | 5 => Sum.inr 3
      | 6 => Sum.inl none
      | 7 => Sum.inl (some (Sum.inr 2))
      | 8 => Sum.inl (some (Sum.inr 3))
    have hstep_inj : Function.Injective stepMap := by
      intro a₁ a₂ h; fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | cases h
    let emb : W ⊕ Fin (6 + 9 * (r + 1)) →
        Option ((W ⊕ Fin (6 + 9 * r)) ⊕ Fin 4) ⊕ Fin 4
      | Sum.inl x => Sum.inl (some (Sum.inl (Sum.inl x)))
      | Sum.inr k =>
        if hk : k.1 < 6 + 9 * r then
          Sum.inl (some (Sum.inl (Sum.inr ⟨k.1, hk⟩)))
        else
          stepMap ⟨k.1 - (6 + 9 * r), by omega⟩
    have hstep_not_old : ∀ (s : Fin 9) (z : W ⊕ Fin (6 + 9 * r)),
        stepMap s ≠ Sum.inl (some (Sum.inl z)) := by
      intro s z; fin_cases s <;> intro h <;> cases h
    have hemb : Function.Injective emb := by
      rintro (x | k₁) (y | k₂) h
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (Option.some.inj (Sum.inl.inj h))))
      · dsimp only [emb] at h
        split_ifs at h with hk₂
        · cases Sum.inl.inj (Option.some.inj (Sum.inl.inj h))
        · exact (hstep_not_old _ _ h.symm).elim
      · dsimp only [emb] at h
        split_ifs at h with hk₁
        · cases Sum.inl.inj (Option.some.inj (Sum.inl.inj h))
        · exact (hstep_not_old _ _ h).elim
      · dsimp only [emb] at h
        by_cases hk₁ : k₁.1 < 6 + 9 * r <;> by_cases hk₂ : k₂.1 < 6 + 9 * r <;>
          simp only [hk₁, hk₂, ↓reduceDIte] at h
        · have := Fin.mk.inj (Sum.inr.inj (Sum.inl.inj (Option.some.inj (Sum.inl.inj h))))
          exact congrArg Sum.inr (Fin.ext this)
        · exact (hstep_not_old _ _ h.symm).elim
        · exact (hstep_not_old _ _ h).elim
        · have hs := Fin.mk.inj (hstep_inj h)
          exact congrArg Sum.inr (Fin.ext (by omega))
    have hne_none : ∀ (z₁ z₂ : (W ⊕ Fin (6 + 9 * r)) ⊕ Fin 4),
        s((some z₁ : Option ((W ⊕ Fin (6 + 9 * r)) ⊕ Fin 4)), some z₂) ≠
          s(some (Sum.inr 1), none) := by
      intro z₁ z₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    refine (isStraightLinePlanar_comap_injective h₃ hemb).mono ?_
    have hdir_sub : ∀ (i j : Fin (6 + 9 * (r + 1))),
        notLadderDirEdge (r + 1) i.1 j.1 →
          (subdivideEdgeIterGraph
            (addParallelTwoPathGraph
              (subdivideEdgeIterGraph (chordNotLadderGraph G a b r) xR uR 4)
              (Sum.inr 1) (Sum.inr 2))
            (some (Sum.inr 1)) none 4).Adj (emb (Sum.inr i)) (emb (Sum.inr j)) := by
      intro i j hd
      rcases hd with h0 | ⟨hi_eq, hj_eq⟩ | ⟨hge, hlt, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
      · obtain ⟨hi_lt, hj_lt, _⟩ := notLadderDirEdge_lt r i.1 j.1 h0
        dsimp only [emb]; rw [dite_eq_left hi_lt, dite_eq_left hj_lt]
        refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr
          ⟨Or.inl (Or.inl h0), Or.inr fun heq ↦ ?_⟩, Or.inr (hne_none _ _)⟩
        have hnot := not_notLadderDirEdge_top r
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have a1 := Fin.mk.inj (Sum.inr.inj h1); have a2 := Fin.mk.inj (Sum.inr.inj h2)
          exact hnot.1 (by rwa [a1, a2] at h0)
        · have a1 := Fin.mk.inj (Sum.inr.inj h1); have a2 := Fin.mk.inj (Sum.inr.inj h2)
          exact hnot.2 (by rwa [a1, a2] at h0)
      · have hi_lt : i.1 < 6 + 9 * r := hi_eq ▸ notLadderXTop_lt r
        have hj_not : ¬ j.1 < 6 + 9 * r := by omega
        dsimp only [emb]; rw [dite_eq_left hi_lt, dite_eq_right hj_not]
        have hsub : j.1 - (6 + 9 * r) = 0 := by omega
        have hfin0 : (⟨j.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 0 := Fin.ext hsub
        rw [hfin0]
        refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr
          (Or.inl ⟨rfl, congrArg Sum.inr (Fin.ext hi_eq)⟩), Or.inr (hne_none _ _)⟩
      · have hi_not : ¬ i.1 < 6 + 9 * r := by omega
        have hj_not : ¬ j.1 < 6 + 9 * r := by omega
        dsimp only [emb]; rw [dite_eq_right hi_not, dite_eq_right hj_not]
        set s : Fin 8 := ⟨i.1 - (6 + 9 * r), by omega⟩
        have hs1 : (⟨i.1 - (6 + 9 * r), by omega⟩ : Fin 9) = ⟨s.1, by have := s.2; omega⟩ := rfl
        have hs2 : (⟨j.1 - (6 + 9 * r), by omega⟩ : Fin 9) =
            ⟨s.1 + 1, by have := s.2; omega⟩ :=
          Fin.ext (by dsimp only [s]; omega)
        rw [hs1, hs2]
        have hstep_adj : ∀ t : Fin 8, (subdivideEdgeIterGraph
            (addParallelTwoPathGraph
              (subdivideEdgeIterGraph (chordNotLadderGraph G a b r) xR uR 4)
              (Sum.inr 1) (Sum.inr 2))
            (some (Sum.inr 1)) none 4).Adj
            (stepMap ⟨t.1, by omega⟩) (stepMap ⟨t.1 + 1, by omega⟩) := by
          intro t; fin_cases t <;> simp [stepMap]
        exact hstep_adj s
      · have hi_not : ¬ i.1 < 6 + 9 * r := by omega
        have hj_lt : j.1 < 6 + 9 * r := hj_eq ▸ notLadderUTop_lt r
        dsimp only [emb]; rw [dite_eq_right hi_not, dite_eq_left hj_lt]
        have hfin8 : (⟨i.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 8 :=
          Fin.ext (by dsimp only; omega)
        rw [hfin8]
        refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr
          (Or.inr ⟨rfl, congrArg Sum.inr (Fin.ext hj_eq)⟩), Or.inr (hne_none _ _)⟩
    rintro (x | i) (y | j) hadj
    · rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
      refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr ⟨hadj, Or.inr fun h ↦ ?_⟩,
        Or.inr (hne_none _ _)⟩
      dsimp only [xR, uR] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · cases h2
    · have hk_lt : j.1 < 6 + 9 * r := by
        rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]; rw [dite_eq_left hk_lt]
      refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr ⟨hadj, Or.inr fun heq ↦ ?_⟩,
        Or.inr (hne_none _ _)⟩
      dsimp only [xR, uR] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · have hk_lt : i.1 < 6 + 9 * r := by
        rcases hadj with ⟨_, h0⟩ | ⟨_, h5⟩ <;> omega
      rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]; rw [dite_eq_left hk_lt]
      refine ⟨(addParallelTwoPathGraph_adj_some_some ..).mpr ⟨hadj, Or.inr fun heq ↦ ?_⟩,
        Or.inr (hne_none _ _)⟩
      dsimp only [xR, uR] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hadj with (hd | hd) | hch_new
      · exact hdir_sub i j hd
      · exact (hdir_sub j i hd).symm
      · rcases Sym2.eq_iff.mp hch_new with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
        · dsimp only [notLadderXTop, notLadderUTop] at hi_eq hj_eq
          have hi_not : ¬ i.1 < 6 + 9 * r := by omega
          have hj_not : ¬ j.1 < 6 + 9 * r := by omega
          rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
          rw [dite_eq_right hi_not, dite_eq_right hj_not]
          have hf1 : (⟨i.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 1 :=
            Fin.ext (by dsimp only; omega)
          have hf7 : (⟨j.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 7 :=
            Fin.ext (by dsimp only; omega)
          rw [hf1, hf7]
          simp [stepMap, addParallelTwoPathGraph_adj_some_some]
        · dsimp only [notLadderXTop, notLadderUTop] at hi_eq hj_eq
          have hi_not : ¬ i.1 < 6 + 9 * r := by omega
          have hj_not : ¬ j.1 < 6 + 9 * r := by omega
          rw [_root_.SimpleGraph.comap_adj]; dsimp only [emb]
          rw [dite_eq_right hi_not, dite_eq_right hj_not]
          have hf7 : (⟨i.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 7 :=
            Fin.ext (by dsimp only; omega)
          have hf1 : (⟨j.1 - (6 + 9 * r), by omega⟩ : Fin 9) = 1 :=
            Fin.ext (by dsimp only; omega)
          rw [hf7, hf1]
          simp [stepMap, addParallelTwoPathGraph_adj_some_some]

/-- Simultaneously replace every edge `edges[q] = (a_q, b_q)` of `G` with an independent `r`-rung
degree-`≤ 3` NOT-ladder on `6 + 9 * r` internal vertices. -/
@[expose]
def multiNotLadderGraph {W : Type*} (G : _root_.SimpleGraph W) (edges : List (W × W)) (r : ℕ) :
    _root_.SimpleGraph (W ⊕ (Fin edges.length × Fin (6 + 9 * r))) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ ∀ p ∈ edges, s(x, y) ≠ s(p.1, p.2)
    | Sum.inl x, Sum.inr (q, k) =>
        (x = edges[q.1].1 ∧ k.1 = 0) ∨ (x = edges[q.1].2 ∧ k.1 = 5)
    | Sum.inr (q, k), Sum.inl y =>
        (y = edges[q.1].1 ∧ k.1 = 0) ∨ (y = edges[q.1].2 ∧ k.1 = 5)
    | Sum.inr (q₁, i₁), Sum.inr (q₂, i₂) =>
        q₁ = q₂ ∧ notLadderInternalAdj r i₁.1 i₂.1
  symm := ⟨by
    rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
    · exact ⟨h.1.symm, fun p hp heq ↦ h.2 p hp (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨_, i⟩) h
    · exact G.loopless.irrefl x h.1
    · rcases h.2 with hd | hd <;> exact (notLadderDirEdge_lt r i.1 i.1 hd).2.2 rfl⟩

theorem isStraightLinePlanar_multiNotLadder {W : Type*} [Finite W] {G : _root_.SimpleGraph W}
    (hG : PaperLib.SimpleGraph.HasStraightLineDrawing G) (r : ℕ) :
    ∀ (edges : List (W × W)),
      (∀ p ∈ edges, G.Adj p.1 p.2) →
      (edges.map fun p ↦ s(p.1, p.2)).Nodup →
      PaperLib.SimpleGraph.HasStraightLineDrawing (multiNotLadderGraph G edges r)
  | [], _, _ => by
    let emb : W ⊕ (Fin ([] : List (W × W)).length × Fin (6 + 9 * r)) → W
      | Sum.inl x => x
      | Sum.inr (q, _) => q.elim0
    have hemb : Function.Injective emb := by
      rintro (x | ⟨q, _⟩) (y | ⟨q', _⟩) h
      exacts [congrArg Sum.inl h, q'.elim0, q.elim0, q.elim0]
    exact (isStraightLinePlanar_comap_injective hG hemb).mono (by
      rintro (x | ⟨q, _⟩) (y | ⟨q', _⟩) h
      exacts [h.1, q'.elim0, q.elim0, q.elim0])
  | p₀ :: tl, hadj, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := isStraightLinePlanar_multiNotLadder hG r tl
      (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp)) hnd.2
    have hadj0 : (multiNotLadderGraph G tl r).Adj (Sum.inl p₀.1) (Sum.inl p₀.2) :=
      ⟨hadj p₀ (List.mem_cons_self ..),
       fun p hp heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    have hstep := isStraightLinePlanar_chordNotLadder ih hadj0 r
    let emb : W ⊕ (Fin (p₀ :: tl).length × Fin (6 + 9 * r)) →
        (W ⊕ (Fin tl.length × Fin (6 + 9 * r))) ⊕ Fin (6 + 9 * r)
      | Sum.inl x => Sum.inl (Sum.inl x)
      | Sum.inr (q, k) =>
          Fin.cases (Sum.inr k) (fun q' ↦ Sum.inl (Sum.inr (q', k))) q
    have hemb : Function.Injective emb := by
      rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
      · refine Fin.cases (fun h ↦ by cases h) (fun _ h ↦ by cases Sum.inl.inj h) q₂ h
      · refine Fin.cases (fun h ↦ by cases h) (fun _ h ↦ by cases Sum.inl.inj h) q₁ h
      · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
        · refine Fin.cases (fun h ↦ ?_) (fun _ h ↦ by cases h) q₂
          rw [Sum.inr.inj h]
        · refine Fin.cases (fun h ↦ by cases h) (fun q₂' h ↦ ?_) q₂
          rcases Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h)) with ⟨hq, hi⟩
          exact congrArg Sum.inr (Prod.ext (congrArg Fin.succ (Fin.ext (Fin.mk.inj hq))) hi)
    refine (isStraightLinePlanar_comap_injective hstep hemb).mono ?_
    rintro (x | ⟨q₁, i₁⟩) (y | ⟨q₂, i₂⟩) h
    · refine ⟨⟨h.1, fun p hp ↦ h.2 p (List.mem_cons_of_mem _ hp)⟩, fun heq ↦ ?_⟩
      apply h.2 p₀ (List.mem_cons_self ..)
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
    · refine Fin.cases ?_ (fun q₂' ↦ ?_) q₂ h
      · intro h; exact h.imp (fun ⟨hx, hk⟩ ↦ ⟨congrArg Sum.inl hx, hk⟩)
          (fun ⟨hx, hk⟩ ↦ ⟨congrArg Sum.inl hx, hk⟩)
      · intro h
        refine ⟨h, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
      · intro h; exact h.imp (fun ⟨hx, hk⟩ ↦ ⟨congrArg Sum.inl hx, hk⟩)
          (fun ⟨hx, hk⟩ ↦ ⟨congrArg Sum.inl hx, hk⟩)
      · intro h
        refine ⟨h, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · refine Fin.cases ?_ (fun q₁' ↦ ?_) q₁ h
      · refine Fin.cases (fun h ↦ Or.inl h.2)
          (fun _ h ↦ absurd h.1.symm (Fin.succ_ne_zero _)) q₂
      · refine Fin.cases (fun h ↦ absurd h.1 (Fin.succ_ne_zero _)) (fun _ h ↦ ?_) q₂
        refine ⟨⟨Fin.succ_inj.mp h.1, h.2⟩, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

end Papers.arxiv_2304_02524

end
