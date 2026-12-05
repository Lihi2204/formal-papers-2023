module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Manjanath Hegde, Shashanka
   Kulamarva, "A Graph-Theoretic Model for a Generic Three-Jug Puzzle", arXiv:2308.13868 (v4),
   https://arxiv.org/abs/2308.13868. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13868.Solvability

/-!
# Verified BFS Shortest-Path Decision Algorithm

This module implements and verifies the graph-theoretic decision and shortest-path algorithm
sketched in Section 4 (Steps 1--5) of Hegde and Kulamarva (`arXiv:2308.13868v4`):

1. **Layered BFS search on `jugGraph Q`**: `expandVertexList`, `bfsNextLayer`,
   `bfsShortestAux`, `bfsShortestPath`, and `solvePuzzle`.
2. **Soundness, optimality, and completeness**: `bfsShortestPath_eq_some`,
   `bfsShortestPath_eq_none_iff`, `bfsShortestPath_isSome_iff`, `solvePuzzle_eq_some`,
   `solvePuzzle_eq_none_iff`, `solvePuzzle_isSome_iff`, and computable reachability decidability
   `decidableReflTransGen_jugGraph`.

## Main declarations

- `Papers.arxiv_2308_13868.expandVertexList`
- `Papers.arxiv_2308_13868.bfsNextLayer`
- `Papers.arxiv_2308_13868.bfsShortestAux`
- `Papers.arxiv_2308_13868.bfsShortestPath`
- `Papers.arxiv_2308_13868.solvePuzzle`
- `Papers.arxiv_2308_13868.bfsShortestPath_eq_some`
- `Papers.arxiv_2308_13868.bfsShortestPath_eq_none_iff`
- `Papers.arxiv_2308_13868.decidableReflTransGen_jugGraph`
- `Papers.arxiv_2308_13868.solvePuzzle_eq_some`
- `Papers.arxiv_2308_13868.solvePuzzle_eq_none_iff`
- `Papers.arxiv_2308_13868.solvePuzzle_isSome_iff`

## Source correspondence

- `ThreeJug.tex` (`arXiv:2308.13868v4`):
  - Section 4 (Algorithm Steps 1--5): `bfsShortestPath`, `solvePuzzle`, `solvePuzzle_eq_some`,
    `solvePuzzle_eq_none_iff`, and `solvePuzzle_isSome_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2308_13868

open Relation TauCeti

/-! ### 1. Distance and Path Helpers for BFS Invariants -/

private lemma length_vertices_eq_length_succ {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons q _ ih =>
    rw [ArrowWalk.vertices_cons, List.length_concat, ih]
    rfl

private lemma edist_le_length_of_mem_vertices {V : Type*} {D : Digraph V} {u v z : V}
    (p : ArrowWalk D.AdjHom u v) (hz : z ∈ p.vertices) : D.edist u z ≤ p.length := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz
    simp
  | @cons x _ q e ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact (ih hz).trans (Nat.cast_le.mpr (Nat.le_succ _))
    · exact Digraph.edist_le_length (q.cons e)

private lemma isDirectedPathFromTo_concat_of_adj {V : Type*} {D : Digraph V}
    {L : List V} {s u v : V} (hL : D.IsDirectedPathFromTo L s u) (hadj : D.Adj u v)
    (hv : v ∉ L) : D.IsDirectedPathFromTo (L ++ [v]) s v := by
  obtain ⟨p, hp, rfl⟩ := isDirectedPathFromTo_iff_exists_arrowWalk.mp hL
  refine isDirectedPathFromTo_iff_exists_arrowWalk.mpr ⟨p.cons ⟨hadj⟩, ?_, ?_⟩
  · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append]
    exact ((ArrowWalk.isPath_def p).mp hp).append (List.nodup_singleton v)
      (List.disjoint_singleton.mpr hv)
  · rw [ArrowWalk.vertices_cons, List.concat_eq_append]

private lemma edist_le_of_isDirectedPathFromTo {V : Type*} {D : Digraph V}
    {L : List V} {s u z : V} {d : ℕ} (hL : D.IsDirectedPathFromTo L s u)
    (hlen : L.length = d + 1) (hz : z ∈ L) : D.edist s z ≤ d := by
  obtain ⟨p, _, rfl⟩ := isDirectedPathFromTo_iff_exists_arrowWalk.mp hL
  have hplen : p.length = d := by
    have := length_vertices_eq_length_succ p
    omega
  simpa [hplen] using edist_le_length_of_mem_vertices p hz

private lemma edist_pred_of_arrowWalk_cons {V : Type*} {D : Digraph V} {s u v : V}
    {q : ArrowWalk D.AdjHom s u} (e : D.AdjHom u v) {d : ℕ}
    (hdist : D.edist s v = (d + 1 : ℕ)) (hlen : q.length = d) : D.edist s u = d := by
  have hle : D.edist s u ≤ d := by simpa [hlen] using Digraph.edist_le_length q
  have htri : D.edist s v ≤ D.edist s u + D.edist u v := D.edist_triangle s u v
  have huv : D.edist u v ≤ 1 := Digraph.edist_le_of_adj e.down
  have hge : (d : ℕ∞) ≤ D.edist s u := by
    rw [hdist] at htri
    have hsum : ((d + 1 : ℕ) : ℕ∞) ≤ D.edist s u + 1 := htri.trans (add_le_add_right huv _)
    cases hsu : D.edist s u with
    | top => exact le_top
    | coe m =>
      rw [hsu] at hsum
      norm_cast at hsum ⊢
      omega
  exact le_antisymm hle hge

private lemma exists_edist_eq_of_le {V : Type*} {D : Digraph V} {s : V} {d m : ℕ}
    (hdm : d ≤ m) : ∀ {t : V} (p : ArrowWalk D.AdjHom s t),
      D.edist s t = m → p.length = m → ∃ x : V, D.edist s x = d := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction hdm with
  | refl =>
    intro t _ hm _
    exact ⟨t, hm⟩
  | @step k _ ih =>
    intro t p hm hplen
    cases p with
    | nil => simp at hplen
    | @cons u _ q e =>
      have hqlen : q.length = k := by simpa [Quiver.Path.length_cons] using hplen
      exact ih q (edist_pred_of_arrowWalk_cons e hm hqlen) hqlen

/-! ### 2. Computable BFS Shortest-Path Algorithm -/

/-- Expand a single frontier entry `(u, rpath)` over candidate target vertices `cands`, appending
newly discovered neighbors `(v, v :: rpath)` and recording `v` as visited. -/
def expandVertexList (Q : JugQuadruple) (u : GridVertex Q.b Q.c)
    (rpath : List (GridVertex Q.b Q.c)) (cands : List (GridVertex Q.b Q.c))
    (acc : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) ×
      List (GridVertex Q.b Q.c)) :
    List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) × List (GridVertex Q.b Q.c) :=
  cands.foldl (fun state v ↦
    if jugGraphAdjBool Q u v && !(v ∈ state.2) then
      ((v, v :: rpath) :: state.1, v :: state.2)
    else
      state) acc

/-- Definitional unfolding of `expandVertexList`. -/
lemma expandVertexList_def (Q : JugQuadruple) (u : GridVertex Q.b Q.c)
    (rpath : List (GridVertex Q.b Q.c)) (cands : List (GridVertex Q.b Q.c))
    (acc : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) ×
      List (GridVertex Q.b Q.c)) :
    expandVertexList Q u rpath cands acc =
      cands.foldl (fun state v ↦
        if jugGraphAdjBool Q u v && !(v ∈ state.2) then
          ((v, v :: rpath) :: state.1, v :: state.2)
        else
          state) acc := rfl

/-- Advance BFS by one layer from `frontier`, keeping track of all visited vertices. -/
def bfsNextLayer (Q : JugQuadruple)
    (frontier : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
    (visited : List (GridVertex Q.b Q.c)) :
    List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) × List (GridVertex Q.b Q.c) :=
  frontier.foldl (fun state entry ↦
    expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) ([], visited)

/-- Definitional unfolding of `bfsNextLayer`. -/
lemma bfsNextLayer_def (Q : JugQuadruple)
    (frontier : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
    (visited : List (GridVertex Q.b Q.c)) :
    bfsNextLayer Q frontier visited =
      frontier.foldl (fun state entry ↦
        expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) ([], visited) := rfl

/-- Bounded-fuel layered BFS search returning the vertex list of a shortest directed path to `t`,
or `none` if `t` is unreachable. -/
def bfsShortestAux (Q : JugQuadruple) (t : GridVertex Q.b Q.c) :
    ℕ →
    List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) →
    List (GridVertex Q.b Q.c) →
    Option (List (GridVertex Q.b Q.c))
  | 0, _, _ => none
  | fuel + 1, frontier, visited =>
    match frontier.find? (fun entry ↦ decide (entry.1 = t)) with
    | some (_, rpath) => some rpath.reverse
    | none =>
      match frontier with
      | [] => none
      | _ =>
        let next := bfsNextLayer Q frontier visited
        bfsShortestAux Q t fuel next.1 next.2

/-- Computable shortest directed `st`-path finder in `jugGraph Q`. -/
def bfsShortestPath (Q : JugQuadruple) (s t : GridVertex Q.b Q.c) :
    Option (List (GridVertex Q.b Q.c)) :=
  bfsShortestAux Q t ((Q.b + 1) * (Q.c + 1) + 1) [(s, [s])] [s]

/-- Definitional unfolding of `bfsShortestPath`. -/
lemma bfsShortestPath_def (Q : JugQuadruple) (s t : GridVertex Q.b Q.c) :
    bfsShortestPath Q s t =
      bfsShortestAux Q t ((Q.b + 1) * (Q.c + 1) + 1) [(s, [s])] [s] := rfl

/-- Algorithmic solver (Section 4, Steps 1--5) returning a shortest directed path in `G_P` from
`(b', c')` to `(d / 2, 0)` when `P` has a solution, and `none` otherwise. -/
def solvePuzzle (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    Option (List (GridVertex P.b P.c)) :=
  bfsShortestPath P.quad (P.initCoord hP) (P.targetCoord hP)

/-- Definitional unfolding of `solvePuzzle`. -/
lemma solvePuzzle_def (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    solvePuzzle P hP = bfsShortestPath P.quad (P.initCoord hP) (P.targetCoord hP) := rfl

/-! ### 3. BFS Invariants, Soundness, Optimality, and Completeness -/

private def BfsLayerInv (Q : JugQuadruple) (s : GridVertex Q.b Q.c) (d : ℕ)
    (frontier : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
    (visited : List (GridVertex Q.b Q.c)) : Prop :=
  (∀ p ∈ frontier,
    (jugGraph Q).IsDirectedPathFromTo p.2.reverse s p.1 ∧
      p.2.length = d + 1 ∧ (jugGraph Q).edist s p.1 = d) ∧
  (∀ x ∈ visited, (jugGraph Q).edist s x ≤ d) ∧
  (∀ x : GridVertex Q.b Q.c, (jugGraph Q).edist s x ≤ d → x ∈ visited) ∧
  (∀ x : GridVertex Q.b Q.c, (jugGraph Q).edist s x = d → ∃ rpath, (x, rpath) ∈ frontier)

private def BfsMidInv (Q : JugQuadruple) (s : GridVertex Q.b Q.c) (d : ℕ)
    (frontierNext : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
    (visitedNext : List (GridVertex Q.b Q.c)) : Prop :=
  (∀ p ∈ frontierNext,
    (jugGraph Q).IsDirectedPathFromTo p.2.reverse s p.1 ∧
      p.2.length = d + 2 ∧ (jugGraph Q).edist s p.1 = (d + 1 : ℕ)) ∧
  (∀ x ∈ visitedNext, (jugGraph Q).edist s x ≤ (d + 1 : ℕ)) ∧
  (∀ x : GridVertex Q.b Q.c, (jugGraph Q).edist s x ≤ d → x ∈ visitedNext) ∧
  (∀ x : GridVertex Q.b Q.c, x ∈ visitedNext → (jugGraph Q).edist s x = (d + 1 : ℕ) →
    ∃ rpath, (x, rpath) ∈ frontierNext)

private lemma bfsLayerInv_zero (Q : JugQuadruple) (s : GridVertex Q.b Q.c) :
    BfsLayerInv Q s 0 [(s, [s])] [s] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    refine ⟨isDirectedPathFromTo_iff_exists_arrowWalk.mpr
      ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, rfl⟩, rfl, by simp⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    simp
  · intro x hx
    have h0 : (jugGraph Q).edist s x = 0 := le_antisymm hx bot_le
    have hsx : s = x := Digraph.edist_eq_zero_iff.mp h0
    subst hsx
    exact List.mem_singleton_self s
  · intro x hx
    have h0 : (jugGraph Q).edist s x = 0 := by simpa using hx
    have hsx : s = x := Digraph.edist_eq_zero_iff.mp h0
    subst hsx
    exact ⟨[s], List.mem_singleton_self _⟩

private lemma expandVertexList_step (Q : JugQuadruple) (s u : GridVertex Q.b Q.c)
    (rpath : List (GridVertex Q.b Q.c)) (d : ℕ)
    (hu_path : (jugGraph Q).IsDirectedPathFromTo rpath.reverse s u)
    (hu_len : rpath.length = d + 1) (hu_dist : (jugGraph Q).edist s u = d)
    (cands : List (GridVertex Q.b Q.c))
    (acc : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) ×
      List (GridVertex Q.b Q.c))
    (hacc : BfsMidInv Q s d acc.1 acc.2) :
    BfsMidInv Q s d (expandVertexList Q u rpath cands acc).1
      (expandVertexList Q u rpath cands acc).2 ∧
    (∀ p ∈ acc.1, p ∈ (expandVertexList Q u rpath cands acc).1) ∧
    (∀ x ∈ acc.2, x ∈ (expandVertexList Q u rpath cands acc).2) ∧
    (∀ v ∈ cands, (jugGraph Q).Adj u v → (jugGraph Q).edist s v = (d + 1 : ℕ) →
      v ∈ (expandVertexList Q u rpath cands acc).2 ∧
        ∃ rp, (v, rp) ∈ (expandVertexList Q u rpath cands acc).1) := by
  induction cands generalizing acc with
  | nil =>
    refine ⟨hacc, fun _ h ↦ h, fun _ h ↦ h, fun _ h _ _ ↦ nomatch h⟩
  | cons c cs ih =>
    rw [expandVertexList_def, List.foldl_cons]
    change BfsMidInv Q s d (expandVertexList Q u rpath cs _).1
        (expandVertexList Q u rpath cs _).2 ∧
      (∀ p ∈ acc.1, p ∈ (expandVertexList Q u rpath cs _).1) ∧
      (∀ x ∈ acc.2, x ∈ (expandVertexList Q u rpath cs _).2) ∧
      (∀ v ∈ c :: cs, (jugGraph Q).Adj u v → (jugGraph Q).edist s v = (d + 1 : ℕ) →
        v ∈ (expandVertexList Q u rpath cs _).2 ∧
          ∃ rp, (v, rp) ∈ (expandVertexList Q u rpath cs _).1)
    let acc' :=
      if jugGraphAdjBool Q u c && !(c ∈ acc.2) then
        ((c, c :: rpath) :: acc.1, c :: acc.2)
      else acc
    have hacc' : BfsMidInv Q s d acc'.1 acc'.2 := by
      by_cases hcond : (jugGraphAdjBool Q u c && !(c ∈ acc.2)) = true
      · simp only [acc', hcond, ↓reduceIte]
        have hadj : (jugGraph Q).Adj u c := by
          rw [Bool.and_eq_true] at hcond
          exact (jugGraphAdjBool_eq_true_iff Q u c).mp hcond.1
        have hnot : c ∉ acc.2 := by
          rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
          exact hcond.2
        have hc_dist : (jugGraph Q).edist s c = (d + 1 : ℕ) := by
          have hle : (jugGraph Q).edist s c ≤ (d + 1 : ℕ) := by
            have htri := (jugGraph Q).edist_triangle s u c
            have h1 := Digraph.edist_le_of_adj hadj
            rw [hu_dist] at htri
            exact htri.trans (by simpa [Nat.cast_add] using add_le_add_right h1 (d : ℕ∞))
          have hge : ((d + 1 : ℕ) : ℕ∞) ≤ (jugGraph Q).edist s c := by
            by_contra hlt
            push Not at hlt
            have hle_d : (jugGraph Q).edist s c ≤ d := by
              cases hdc : (jugGraph Q).edist s c with
              | top => simp [hdc] at hlt
              | coe m =>
                rw [hdc] at hlt
                norm_cast at hlt ⊢
                omega
            exact hnot (hacc.2.2.1 c hle_d)
          exact le_antisymm hle hge
        have hc_not_rpath : c ∉ rpath.reverse := by
          intro hmem
          have hle_d := edist_le_of_isDirectedPathFromTo hu_path
            (by rw [List.length_reverse, hu_len]) hmem
          exact hnot (hacc.2.2.1 c hle_d)
        have hc_path : (jugGraph Q).IsDirectedPathFromTo (c :: rpath).reverse s c := by
          rw [List.reverse_cons]
          exact isDirectedPathFromTo_concat_of_adj hu_path hadj hc_not_rpath
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hc_path, by simp [hu_len], hc_dist⟩
          · exact hacc.1 p hp
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc_dist.le
          · exact hacc.2.1 x hx
        · intro x hx
          exact List.mem_cons_of_mem c (hacc.2.2.1 x hx)
        · intro x hx hdx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨x :: rpath, List.mem_cons_self ..⟩
          · obtain ⟨rp, hrp⟩ := hacc.2.2.2 x hx hdx
            exact ⟨rp, List.mem_cons_of_mem _ hrp⟩
      · simp only [acc', hcond]
        exact hacc
    have hacc'_sub1 : ∀ p ∈ acc.1, p ∈ acc'.1 := by
      intro p hp
      dsimp only [acc']
      split_ifs <;> simp [hp]
    have hacc'_sub2 : ∀ x ∈ acc.2, x ∈ acc'.2 := by
      intro x hx
      dsimp only [acc']
      split_ifs <;> simp [hx]
    obtain ⟨hmid, hfsub, hvsub, hcov⟩ := ih acc' hacc'
    refine ⟨hmid, fun p hp ↦ hfsub p (hacc'_sub1 p hp), fun x hx ↦ hvsub x (hacc'_sub2 x hx),
      fun v hv hadj hdv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · have htrue : jugGraphAdjBool Q u v = true :=
        (jugGraphAdjBool_eq_true_iff Q u v).mpr hadj
      by_cases hmem : v ∈ acc.2
      · obtain ⟨rp, hrp⟩ := hacc.2.2.2 v hmem hdv
        exact ⟨hvsub v (hacc'_sub2 v hmem), rp, hfsub _ (hacc'_sub1 _ hrp)⟩
      · have hcond : (jugGraphAdjBool Q u v && !(v ∈ acc.2)) = true := by
          simp [htrue, hmem]
        have hv_in : v ∈ acc'.2 := by
          simp only [acc', hcond, ↓reduceIte, List.mem_cons_self]
        have hrp_in : (v, v :: rpath) ∈ acc'.1 := by
          simp only [acc', hcond, ↓reduceIte, List.mem_cons_self]
        exact ⟨hvsub v hv_in, v :: rpath, hfsub _ hrp_in⟩
    · exact hcov v hv hadj hdv

private lemma bfsNextLayer_fold_step (Q : JugQuadruple) (s : GridVertex Q.b Q.c) (d : ℕ)
    (fs : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
    (hfs : ∀ p ∈ fs, (jugGraph Q).IsDirectedPathFromTo p.2.reverse s p.1 ∧
      p.2.length = d + 1 ∧ (jugGraph Q).edist s p.1 = d)
    (acc : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)) ×
      List (GridVertex Q.b Q.c))
    (hacc : BfsMidInv Q s d acc.1 acc.2) :
    BfsMidInv Q s d
      (fs.foldl (fun state entry ↦
        expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).1
      (fs.foldl (fun state entry ↦
        expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).2 ∧
    (∀ u rpath, (u, rpath) ∈ fs → ∀ v, (jugGraph Q).Adj u v →
      (jugGraph Q).edist s v = (d + 1 : ℕ) →
      v ∈ (fs.foldl (fun state entry ↦
        expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).2 ∧
      ∃ rp, (v, rp) ∈ (fs.foldl (fun state entry ↦
        expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).1) ∧
    (∀ p ∈ acc.1, p ∈ (fs.foldl (fun state entry ↦
      expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).1) ∧
    (∀ x ∈ acc.2, x ∈ (fs.foldl (fun state entry ↦
      expandVertexList Q entry.1 entry.2 (allGridVertices Q.b Q.c) state) acc).2) := by
  induction fs generalizing acc with
  | nil =>
    refine ⟨hacc, ?_, fun _ h ↦ h, fun _ h ↦ h⟩
    intro _ _ h
    exact (List.not_mem_nil h).elim
  | cons entry rest ih =>
    rw [List.foldl_cons]
    have hentry := hfs entry (List.mem_cons_self ..)
    obtain ⟨hmid1, hf1, hv1, hcov1⟩ :=
      expandVertexList_step Q s entry.1 entry.2 d hentry.1 hentry.2.1 hentry.2.2
        (allGridVertices Q.b Q.c) acc hacc
    obtain ⟨hmid2, hcov2, hf2, hv2⟩ :=
      ih (fun p hp ↦ hfs p (List.mem_cons_of_mem _ hp)) _ hmid1
    refine ⟨hmid2, fun u rpath hur v hadj hdv ↦ ?_, fun p hp ↦ hf2 p (hf1 p hp),
      fun x hx ↦ hv2 x (hv1 x hx)⟩
    rcases List.mem_cons.mp hur with heq | hmem
    · subst heq
      obtain ⟨hvx, rp, hrp⟩ := hcov1 v (mem_allGridVertices v) hadj hdv
      exact ⟨hv2 v hvx, rp, hf2 _ hrp⟩
    · exact hcov2 u rpath hmem v hadj hdv

private lemma bfsLayerInv_nextLayer {Q : JugQuadruple} {s : GridVertex Q.b Q.c} {d : ℕ}
    {frontier : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c))}
    {visited : List (GridVertex Q.b Q.c)} (hinv : BfsLayerInv Q s d frontier visited) :
    BfsLayerInv Q s (d + 1) (bfsNextLayer Q frontier visited).1
      (bfsNextLayer Q frontier visited).2 := by
  let _ : Quiver (GridVertex Q.b Q.c) := ⟨(jugGraph Q).AdjHom⟩
  have hinit : BfsMidInv Q s d [] visited := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h
      exact (List.not_mem_nil h).elim
    · intro x hx
      exact (hinv.2.1 x hx).trans (Nat.cast_le.mpr (Nat.le_succ d))
    · exact hinv.2.2.1
    · intro x hx hdx
      have hle := hinv.2.1 x hx
      rw [hdx] at hle
      norm_cast at hle
      omega
  rw [bfsNextLayer_def]
  obtain ⟨hmid, hcov, _, _⟩ :=
    bfsNextLayer_fold_step Q s d frontier hinv.1 ([], visited) hinit
  refine ⟨hmid.1, hmid.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_le : (jugGraph Q).edist s x ≤ d ∨ (jugGraph Q).edist s x = (d + 1 : ℕ) := by
      cases hdx : (jugGraph Q).edist s x with
      | top => simp [hdx] at hx
      | coe m =>
        rw [hdx] at hx
        norm_cast at hx ⊢
        omega
    rcases hx_le with hle | heq
    · exact hmid.2.2.1 x hle
    · obtain ⟨p, _, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe heq
      cases p with
      | nil => simp at hp_len
      | @cons u _ q e =>
        have hq_len : q.length = d := by simpa [Quiver.Path.length_cons] using hp_len
        have hu_dist := edist_pred_of_arrowWalk_cons e heq hq_len
        obtain ⟨rp, hrp⟩ := hinv.2.2.2 u hu_dist
        exact (hcov u rp hrp x e.down heq).1
  · obtain ⟨p, _, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hx
    cases p with
    | nil => simp at hp_len
    | @cons u _ q e =>
      have hq_len : q.length = d := by simpa [Quiver.Path.length_cons] using hp_len
      have hu_dist := edist_pred_of_arrowWalk_cons e hx hq_len
      obtain ⟨rp, hrp⟩ := hinv.2.2.2 u hu_dist
      exact (hcov u rp hrp x e.down hx).2

private lemma edist_lt_card_of_ne_top {Q : JugQuadruple} {s t : GridVertex Q.b Q.c}
    (hne : (jugGraph Q).edist s t ≠ ⊤) :
    ((jugGraph Q).edist s t).toNat < (Q.b + 1) * (Q.c + 1) := by
  set n := ((jugGraph Q).edist s t).toNat
  have hn : (jugGraph Q).edist s t = n := (ENat.natCast_toNat hne).symm
  obtain ⟨p, hp_path, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hn
  have hsub : p.vertices ⊆ allGridVertices Q.b Q.c := fun v _ ↦ mem_allGridVertices v
  have hcard : p.vertices.length ≤ (allGridVertices Q.b Q.c).length := by
    classical
    calc
      p.vertices.length = p.vertices.toFinset.card :=
        (List.toFinset_card_of_nodup ((ArrowWalk.isPath_def p).mp hp_path)).symm
      _ ≤ (allGridVertices Q.b Q.c).toFinset.card :=
        Finset.card_le_card fun x hx ↦
          List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
      _ ≤ (allGridVertices Q.b Q.c).length := List.toFinset_card_le _
  have hlen_v := length_vertices_eq_length_succ p
  rw [length_allGridVertices] at hcard
  omega

private lemma bfsShortestAux_spec {Q : JugQuadruple} {s t : GridVertex Q.b Q.c} :
    ∀ (fuel d : ℕ) (frontier : List (GridVertex Q.b Q.c × List (GridVertex Q.b Q.c)))
      (visited : List (GridVertex Q.b Q.c)),
      BfsLayerInv Q s d frontier visited →
      (∀ m : ℕ, m < d → (jugGraph Q).edist s t ≠ m) →
      (∀ (m : ℕ), (jugGraph Q).edist s t = m → m < d + fuel) →
      match bfsShortestAux Q t fuel frontier visited with
      | some L =>
        (jugGraph Q).IsDirectedPathFromTo L s t ∧
          (L.length - 1 : ℕ∞) = (jugGraph Q).edist s t
      | none => ¬ ReflTransGen (jugGraph Q).Adj s t := by
  intro fuel
  induction fuel with
  | zero =>
    intro d frontier visited _ hge hlt
    simp only [bfsShortestAux]
    intro hreach
    have hne := Digraph.edist_ne_top_iff_reflTransGen.mpr hreach
    set m := ((jugGraph Q).edist s t).toNat
    have hm : (jugGraph Q).edist s t = m := (ENat.natCast_toNat hne).symm
    have hlt' := hlt m hm
    have hm_ge : d ≤ m := by
      by_contra hmlt
      push Not at hmlt
      exact hge m hmlt hm
    omega
  | succ fuel ih =>
    intro d frontier visited hinv hge hlt
    simp only [bfsShortestAux]
    cases hfind : frontier.find? (fun entry ↦ decide (entry.1 = t)) with
    | some entry =>
      have hmem : entry ∈ frontier := List.mem_of_find?_eq_some hfind
      have hpred : decide (entry.1 = t) = true :=
        List.find?_some
          (p := fun entry : GridVertex Q.b Q.c × List (GridVertex Q.b Q.c) ↦ decide (entry.1 = t))
          hfind
      have het : entry.1 = t := decide_eq_true_eq.mp hpred
      obtain ⟨hpath, hlen, hdist⟩ := hinv.1 entry hmem
      rw [het] at hpath hdist
      refine ⟨hpath, ?_⟩
      rw [List.length_reverse, hlen, hdist]
      simp
    | none =>
      have ht_not_mem : ∀ rpath, (t, rpath) ∉ frontier := by
        intro rpath hmem
        have hnone := List.find?_eq_none.mp hfind (t, rpath) hmem
        simp at hnone
      have hne_d : (jugGraph Q).edist s t ≠ d := by
        intro hd
        obtain ⟨rp, hrp⟩ := hinv.2.2.2 t hd
        exact ht_not_mem rp hrp
      have hge' : ∀ m : ℕ, m < d + 1 → (jugGraph Q).edist s t ≠ m := by
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hltm | rfl
        · exact hge m hltm
        · exact hne_d
      cases hfr : frontier with
      | nil =>
        intro hreach
        have hne := Digraph.edist_ne_top_iff_reflTransGen.mpr hreach
        set m := ((jugGraph Q).edist s t).toNat
        have hm : (jugGraph Q).edist s t = m := (ENat.natCast_toNat hne).symm
        have hm_ge : d ≤ m := by
          by_contra hmlt
          push Not at hmlt
          exact hge m hmlt hm
        obtain ⟨p, _, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hm
        obtain ⟨x, hx⟩ := exists_edist_eq_of_le hm_ge p hm hp_len
        obtain ⟨rp, hrp⟩ := hinv.2.2.2 x hx
        rw [hfr] at hrp
        exact nomatch hrp
      | cons hd tl =>
        have hinv_next := bfsLayerInv_nextLayer (hfr ▸ hinv)
        have hlt' : ∀ m : ℕ, (jugGraph Q).edist s t = m → m < (d + 1) + fuel := by
          intro m hm
          have := hlt m hm
          omega
        exact ih (d + 1) _ _ hinv_next hge' hlt'

/-- Soundness and optimality of `bfsShortestPath`: any list returned by `bfsShortestPath Q s t` is
a shortest simple directed path from `s` to `t` in `jugGraph Q`. -/
theorem bfsShortestPath_eq_some {Q : JugQuadruple} {s t : GridVertex Q.b Q.c}
    {L : List (GridVertex Q.b Q.c)} (h : bfsShortestPath Q s t = some L) :
    (jugGraph Q).IsDirectedPathFromTo L s t ∧
      (L.length - 1 : ℕ∞) = (jugGraph Q).edist s t := by
  have hspec := bfsShortestAux_spec ((Q.b + 1) * (Q.c + 1) + 1) 0 [(s, [s])] [s]
    (bfsLayerInv_zero Q s) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (fun m hm ↦ by
      have hne : (jugGraph Q).edist s t ≠ ⊤ := by rw [hm]; exact ENat.natCast_ne_top m
      have hlt := edist_lt_card_of_ne_top hne
      rw [hm, ENat.toNat_natCast] at hlt
      omega)
  rw [← bfsShortestPath_def, h] at hspec
  exact hspec

/-- Completeness of `bfsShortestPath`: `bfsShortestPath Q s t = none` iff `t` is unreachable from
`s` in `jugGraph Q`. -/
theorem bfsShortestPath_eq_none_iff (Q : JugQuadruple) (s t : GridVertex Q.b Q.c) :
    bfsShortestPath Q s t = none ↔ ¬ ReflTransGen (jugGraph Q).Adj s t := by
  have hspec := bfsShortestAux_spec ((Q.b + 1) * (Q.c + 1) + 1) 0 [(s, [s])] [s]
    (bfsLayerInv_zero Q s) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (fun m hm ↦ by
      have hne : (jugGraph Q).edist s t ≠ ⊤ := by rw [hm]; exact ENat.natCast_ne_top m
      have hlt := edist_lt_card_of_ne_top hne
      rw [hm, ENat.toNat_natCast] at hlt
      omega)
  rw [← bfsShortestPath_def] at hspec
  cases hres : bfsShortestPath Q s t with
  | none =>
    rw [hres] at hspec
    exact ⟨fun _ ↦ hspec, fun _ ↦ rfl⟩
  | some L =>
    rw [hres] at hspec
    obtain ⟨p, _, _⟩ := isDirectedPathFromTo_iff_exists_arrowWalk.mp hspec.1
    have hreach : ReflTransGen (jugGraph Q).Adj s t :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    exact ⟨fun h ↦ by simp at h, fun h ↦ (h hreach).elim⟩

/-- `bfsShortestPath Q s t` succeeds iff `t` is reachable from `s` in `jugGraph Q`. -/
theorem bfsShortestPath_isSome_iff (Q : JugQuadruple) (s t : GridVertex Q.b Q.c) :
    (bfsShortestPath Q s t).isSome = true ↔ ReflTransGen (jugGraph Q).Adj s t := by
  cases hres : bfsShortestPath Q s t with
  | none =>
    simp [(bfsShortestPath_eq_none_iff Q s t).mp hres]
  | some L =>
    have hspec := bfsShortestPath_eq_some hres
    obtain ⟨p, _, _⟩ := isDirectedPathFromTo_iff_exists_arrowWalk.mp hspec.1
    simp [Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩]

/-- Computable decidability of reachability in `jugGraph Q`. -/
instance decidableReflTransGen_jugGraph (Q : JugQuadruple) (s t : GridVertex Q.b Q.c) :
    Decidable (ReflTransGen (jugGraph Q).Adj s t) :=
  decidable_of_bool (bfsShortestPath Q s t).isSome (bfsShortestPath_isSome_iff Q s t)

/-- Any path returned by `solvePuzzle P hP` is a shortest directed path in `G_P` solving `P`. -/
theorem solvePuzzle_eq_some {P : ThreeJugPuzzle} {hP : P.IsGeneric}
    {L : List (GridVertex P.b P.c)} (h : solvePuzzle P hP = some L) :
    (jugGraph P.quad).IsDirectedPathFromTo L (P.initCoord hP) (P.targetCoord hP) ∧
      (L.length - 1 : ℕ∞) = (jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP) :=
  bfsShortestPath_eq_some h

/-- `solvePuzzle P hP = none` holds if and only if the puzzle `P` has no solution. -/
theorem solvePuzzle_eq_none_iff (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    solvePuzzle P hP = none ↔ ¬ P.HasEqualHalvesSolution := by
  rw [solvePuzzle_def]
  exact (bfsShortestPath_eq_none_iff P.quad (P.initCoord hP) (P.targetCoord hP)).trans
    ((not_congr (canReachTarget_iff_reflTransGen P hP).symm).trans
      (not_congr (hasEqualHalvesSolution_iff_canReachTarget P hP).symm))

/-- `solvePuzzle P hP` returns `some _` if and only if the puzzle `P` has a solution. -/
theorem solvePuzzle_isSome_iff (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    (solvePuzzle P hP).isSome = true ↔ P.HasEqualHalvesSolution := by
  rw [solvePuzzle_def]
  exact (bfsShortestPath_isSome_iff P.quad (P.initCoord hP) (P.targetCoord hP)).trans
    ((canReachTarget_iff_reflTransGen P hP).symm.trans
      (hasEqualHalvesSolution_iff_canReachTarget P hP).symm)

end Papers.arxiv_2308_13868
