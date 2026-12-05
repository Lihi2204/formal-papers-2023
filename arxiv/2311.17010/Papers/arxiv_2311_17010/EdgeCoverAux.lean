module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.WeightedMatching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum `N`-Edge Cover Reduction & Decoding Auxiliary (`Lemma~\ref{lem:SEdgeCover}`)

Exact reduction of the Minimum `N`-Edge Cover problem (`main.tex:192-201`) with arbitrary integer
edge costs to minimum-weight perfect matching via `edmondsMinWeightPerfectMatching`.

## Main definitions

* `Papers.arxiv_2311_17010.bestNeighborOpt`: cheapest incident neighbor of a vertex `v` in `G`.
* `Papers.arxiv_2311_17010.solveNEdgeCover`: exact executable Minimum `N`-Edge Cover solver.

## Main results

* `Papers.arxiv_2311_17010.exists_matching_of_pos_cover`: upper bound from a positive-cost
  `N`-edge cover to a perfect matching on `2 * (remReq inst).length` vertices.
* `Papers.arxiv_2311_17010.decode_halves_spec`: lower bound and feasibility of decoding both
  halves of an optimal perfect matching.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Executable Reduction to Weighted Perfect Matching -/

/-- Find a neighbor `w` of `v` in `inst.graph` minimizing `inst.cost s(v, w)`, or `none` if `v`
is isolated. -/
@[expose] def bestNeighborOpt (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) : Option (Fin inst.n) :=
  (List.finRange inst.n).foldl
    (fun acc w =>
      if inst.graph.Adj v w then
        match acc with
        | none => some w
        | some best => if inst.cost s(v, w) < inst.cost s(v, best) then some w else some best
      else acc)
    none

/-- All edges of `inst.graph` with non-positive cost (`≤ 0`). -/
@[expose] def negEdges (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    Finset (Sym2 (Fin inst.n)) :=
  inst.graph.edgeFinset.filter fun e => inst.cost e ≤ 0

/-- Duplicate-free list of required vertices not yet covered by any non-positive edge. -/
@[expose] def remReq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    List (Fin inst.n) :=
  (List.finRange inst.n).filter fun v =>
    decide (v ∈ inst.req) && !decide (∃ e ∈ negEdges inst, v ∈ e)

/-- Cheapest incident edge cost `μ(v)` for a vertex `v` (`0` if isolated). -/
@[expose] def minIncidentCost (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) : ℤ :=
  match bestNeighborOpt inst v with
  | some w => inst.cost s(v, w)
  | none => 0

/-- Symmetric cost matrix on `2 * L.length` vertices for the Schrijver–Edmonds reduction of
positive-cost `N`-edge cover on `L` to minimum-weight perfect matching. -/
@[expose] def edgeCoverMatchCost (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (a b : ℕ) : ℤ :=
  if a = b then 0
  else if a < L.length ∧ b < L.length then
    match L[a]?, L[b]? with
    | some u, some v =>
      if inst.graph.Adj u v then
        min (inst.cost s(u, v)) (minIncidentCost inst u + minIncidentCost inst v)
      else minIncidentCost inst u + minIncidentCost inst v
    | _, _ => 0
  else if L.length ≤ a ∧ a < 2 * L.length ∧ L.length ≤ b ∧ b < 2 * L.length then
    match L[a - L.length]?, L[b - L.length]? with
    | some u, some v =>
      if inst.graph.Adj u v then
        min (inst.cost s(u, v)) (minIncidentCost inst u + minIncidentCost inst v)
      else minIncidentCost inst u + minIncidentCost inst v
    | _, _ => 0
  else if (a < L.length ∧ b = L.length + a) ∨ (b < L.length ∧ a = L.length + b) then
    2 * (match L[min a b]? with | some v => minIncidentCost inst v | none => 0)
  else
    2 * ((List.range L.length).map fun i =>
      match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1

/-- Edge selected for index `i < L.length` in half `offset ∈ {0, L.length}` of a perfect matching
`mate` on `2 * L.length` vertices. -/
@[expose] def decodeEdgeAt (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (mate : List (Option ℕ)) (offset i : ℕ) :
    Option (Sym2 (Fin inst.n)) :=
  match L[i]? with
  | none => none
  | some u =>
    match mate.getD (offset + i) none with
    | some b =>
      if offset ≤ b ∧ b < offset + L.length then
        match L[b - offset]? with
        | some v =>
          if inst.graph.Adj u v ∧
              inst.cost s(u, v) ≤ minIncidentCost inst u + minIncidentCost inst v then
            some s(u, v)
          else (bestNeighborOpt inst u).map fun w => s(u, w)
        | none => (bestNeighborOpt inst u).map fun w => s(u, w)
      else (bestNeighborOpt inst u).map fun w => s(u, w)
    | none => (bestNeighborOpt inst u).map fun w => s(u, w)

/-- Decode one half (`offset = 0` or `offset = L.length`) of the perfect matching into an edge set
covering `L`. -/
@[expose] def decodeHalfCover (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (mate : List (Option ℕ)) (offset : ℕ) :
    Finset (Sym2 (Fin inst.n)) :=
  ((List.range L.length).filterMap (decodeEdgeAt inst L mate offset)).toFinset

/-- **Minimum `N`-Edge Cover Solver (`Lemma~\ref{lem:SEdgeCover}`)**: returns `none` if no
`N`-edge cover exists, and otherwise returns a minimum-cost `N`-edge cover `some F`. -/
@[expose] def solveNEdgeCover (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    Option (Finset (Sym2 (Fin inst.n))) :=
  if (remReq inst).all fun v => (bestNeighborOpt inst v).isSome then
    if (remReq inst).length = 0 then some (negEdges inst)
    else
      let mate := edmondsMinWeightPerfectMatching (2 * (remReq inst).length)
        (edgeCoverMatchCost inst (remReq inst))
      let fL := decodeHalfCover inst (remReq inst) mate 0
      let fR := decodeHalfCover inst (remReq inst) mate (remReq inst).length
      some (negEdges inst ∪ if nEdgeCoverCost inst fL ≤ nEdgeCoverCost inst fR then fL else fR)
  else none

/-! ### Semantic Characterization Lemmas -/

lemma bestNeighborOpt_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    bestNeighborOpt inst v =
      (List.finRange inst.n).foldl
        (fun acc w =>
          if inst.graph.Adj v w then
            match acc with
            | none => some w
            | some best => if inst.cost s(v, w) < inst.cost s(v, best) then some w else some best
          else acc)
        none := rfl

lemma negEdges_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    negEdges inst = inst.graph.edgeFinset.filter fun e => inst.cost e ≤ 0 := rfl

lemma remReq_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    remReq inst =
      (List.finRange inst.n).filter fun v =>
        decide (v ∈ inst.req) && !decide (∃ e ∈ negEdges inst, v ∈ e) := rfl

lemma minIncidentCost_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    minIncidentCost inst v =
      match bestNeighborOpt inst v with
      | some w => inst.cost s(v, w)
      | none => 0 := rfl

lemma edgeCoverMatchCost_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (a b : ℕ) :
    edgeCoverMatchCost inst L a b =
      if a = b then 0
      else if a < L.length ∧ b < L.length then
        match L[a]?, L[b]? with
        | some u, some v =>
          if inst.graph.Adj u v then
            min (inst.cost s(u, v)) (minIncidentCost inst u + minIncidentCost inst v)
          else minIncidentCost inst u + minIncidentCost inst v
        | _, _ => 0
      else if L.length ≤ a ∧ a < 2 * L.length ∧ L.length ≤ b ∧ b < 2 * L.length then
        match L[a - L.length]?, L[b - L.length]? with
        | some u, some v =>
          if inst.graph.Adj u v then
            min (inst.cost s(u, v)) (minIncidentCost inst u + minIncidentCost inst v)
          else minIncidentCost inst u + minIncidentCost inst v
        | _, _ => 0
      else if (a < L.length ∧ b = L.length + a) ∨ (b < L.length ∧ a = L.length + b) then
        2 * (match L[min a b]? with | some v => minIncidentCost inst v | none => 0)
      else
        2 * ((List.range L.length).map fun i =>
          match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1 := rfl

lemma decodeEdgeAt_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (mate : List (Option ℕ)) (offset i : ℕ) :
    decodeEdgeAt inst L mate offset i =
      match L[i]? with
      | none => none
      | some u =>
        match mate.getD (offset + i) none with
        | some b =>
          if offset ≤ b ∧ b < offset + L.length then
            match L[b - offset]? with
            | some v =>
              if inst.graph.Adj u v ∧
                  inst.cost s(u, v) ≤ minIncidentCost inst u + minIncidentCost inst v then
                some s(u, v)
              else (bestNeighborOpt inst u).map fun w => s(u, w)
            | none => (bestNeighborOpt inst u).map fun w => s(u, w)
          else (bestNeighborOpt inst u).map fun w => s(u, w)
        | none => (bestNeighborOpt inst u).map fun w => s(u, w) := rfl

lemma decodeHalfCover_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (mate : List (Option ℕ)) (offset : ℕ) :
    decodeHalfCover inst L mate offset =
      ((List.range L.length).filterMap (decodeEdgeAt inst L mate offset)).toFinset := rfl

lemma solveNEdgeCover_eq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    solveNEdgeCover inst =
      if (remReq inst).all fun v => (bestNeighborOpt inst v).isSome then
        if (remReq inst).length = 0 then some (negEdges inst)
        else
          let mate := edmondsMinWeightPerfectMatching (2 * (remReq inst).length)
            (edgeCoverMatchCost inst (remReq inst))
          let fL := decodeHalfCover inst (remReq inst) mate 0
          let fR := decodeHalfCover inst (remReq inst) mate (remReq inst).length
          some (negEdges inst ∪
            if nEdgeCoverCost inst fL ≤ nEdgeCoverCost inst fR then fL else fR)
      else none := rfl

/-! ### Correctness Proofs -/

private def bestNeighborStep (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) (acc : Option (Fin inst.n)) (w : Fin inst.n) : Option (Fin inst.n) :=
  if inst.graph.Adj v w then
    match acc with
    | none => some w
    | some best =>
      if inst.cost s(v, w) < inst.cost s(v, best) then some w else some best
  else acc

lemma bestNeighborOpt_spec (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    (bestNeighborOpt inst v = none → ∀ w : Fin inst.n, ¬ inst.graph.Adj v w) ∧
    (∀ w, bestNeighborOpt inst v = some w →
      inst.graph.Adj v w ∧ ∀ w' : Fin inst.n, inst.graph.Adj v w' →
        inst.cost s(v, w) ≤ inst.cost s(v, w')) := by
  have haux : ∀ (xs : List (Fin inst.n)) (init : Option (Fin inst.n)),
      (∀ b, init = some b → inst.graph.Adj v b) →
      let res := xs.foldl (bestNeighborStep inst v) init
      (res = none → init = none ∧ ∀ w ∈ xs, ¬ inst.graph.Adj v w) ∧
      (∀ w, res = some w →
        inst.graph.Adj v w ∧
        (∀ b, init = some b → inst.cost s(v, w) ≤ inst.cost s(v, b)) ∧
        (∀ w' ∈ xs, inst.graph.Adj v w' → inst.cost s(v, w) ≤ inst.cost s(v, w'))) := by
    intro xs
    induction xs with
    | nil =>
      intro init hinit
      exact ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun w hw =>
        ⟨hinit w hw, fun b hb => by rw [hb] at hw; cases Option.some.inj hw; exact le_rfl,
          fun _ hm => by cases hm⟩⟩
    | cons a rest ih =>
      intro init hinit
      simp only [List.foldl_cons]
      let init1 := bestNeighborStep inst v init a
      have hinit1 : ∀ b, init1 = some b → inst.graph.Adj v b := by
        intro b hb
        unfold init1 bestNeighborStep at hb
        by_cases ha : inst.graph.Adj v a
        · simp only [ha, ↓reduceIte] at hb
          cases init with
          | none => cases Option.some.inj hb; exact ha
          | some best =>
            dsimp only at hb
            split_ifs at hb
            · cases Option.some.inj hb; exact ha
            · cases Option.some.inj hb; exact hinit b rfl
        · simp only [ha, ↓reduceIte] at hb
          exact hinit b hb
      obtain ⟨hnone, hsome⟩ := ih init1 hinit1
      constructor
      · intro hres
        obtain ⟨hi1, hrest⟩ := hnone hres
        have ha_no : ¬ inst.graph.Adj v a := by
          intro ha
          unfold init1 bestNeighborStep at hi1
          simp only [ha, ↓reduceIte] at hi1
          cases init with
          | none => cases hi1
          | some best => dsimp only at hi1; split_ifs at hi1
        have hi0 : init = none := by
          unfold init1 bestNeighborStep at hi1; simp only [ha_no, ↓reduceIte] at hi1; exact hi1
        refine ⟨hi0, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact ha_no
        · exact hrest w hwr
      · intro w hw
        obtain ⟨hadj, hle1, hler⟩ := hsome w hw
        refine ⟨hadj, ?_, ?_⟩
        · intro b hb
          subst hb
          unfold init1 bestNeighborStep at hle1
          by_cases ha : inst.graph.Adj v a
          · simp only [ha, ↓reduceIte] at hle1
            split_ifs at hle1 with hlt
            · exact le_trans (hle1 a rfl) (le_of_lt hlt)
            · exact hle1 b rfl
          · simp only [ha, ↓reduceIte] at hle1
            exact hle1 b rfl
        · intro w' hw' hadj'
          rcases List.mem_cons.mp hw' with rfl | hwr
          · unfold init1 bestNeighborStep at hle1
            simp only [hadj', ↓reduceIte] at hle1
            cases init with
            | none => exact hle1 w' rfl
            | some best =>
              dsimp only at hle1
              split_ifs at hle1 with hlt
              · exact hle1 w' rfl
              · exact le_trans (hle1 best rfl) (le_of_not_gt hlt)
          · exact hler w' hwr hadj'
  obtain ⟨hnone, hsome⟩ := haux (List.finRange inst.n) none (fun _ h => by cases h)
  exact ⟨fun h w => (hnone h).2 w (List.mem_finRange w), fun w hw =>
    ⟨(hsome w hw).1, fun w' hadj => (hsome w hw).2.2 w' (List.mem_finRange w') hadj⟩⟩

lemma mem_negEdges_iff (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (e : Sym2 (Fin inst.n)) :
    e ∈ negEdges inst ↔ e ∈ inst.graph.edgeSet ∧ inst.cost e ≤ 0 := by
  simp [negEdges, SimpleGraph.mem_edgeFinset]

lemma mem_remReq_iff (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    v ∈ remReq inst ↔ v ∈ inst.req ∧ ∀ e ∈ negEdges inst, v ∉ e := by
  simp [remReq]

private lemma nodup_remReq (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    (remReq inst).Nodup :=
  (List.nodup_finRange inst.n).filter _

private lemma list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma cost_pos_of_mem_remReq {inst : NEdgeCoverInstance} [DecidableRel inst.graph.Adj]
    {v : Fin inst.n} (hv : v ∈ remReq inst) {e : Sym2 (Fin inst.n)}
    (he : e ∈ inst.graph.edgeSet) (hve : v ∈ e) :
    0 < inst.cost e := by
  by_contra hle
  push Not at hle
  exact ((mem_remReq_iff inst v).mp hv).2 e ((mem_negEdges_iff inst e).mpr ⟨he, hle⟩) hve

private lemma edgeCoverMatchCost_LL (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) {a b : ℕ} (hab : a ≠ b) (ha : a < L.length) (hb : b < L.length) :
    edgeCoverMatchCost inst L a b =
      if inst.graph.Adj (L[a]'ha) (L[b]'hb) then
        min (inst.cost s(L[a]'ha, L[b]'hb))
          (minIncidentCost inst (L[a]'ha) + minIncidentCost inst (L[b]'hb))
      else minIncidentCost inst (L[a]'ha) + minIncidentCost inst (L[b]'hb) := by
  unfold edgeCoverMatchCost
  simp only [hab, ha, hb, and_self, ↓reduceIte, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]

private lemma edgeCoverMatchCost_RR (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) {a b : ℕ} (hab : a ≠ b)
    (ha1 : L.length ≤ a) (ha2 : a < 2 * L.length) (hb1 : L.length ≤ b) (hb2 : b < 2 * L.length) :
    edgeCoverMatchCost inst L a b =
      if inst.graph.Adj (L[a - L.length]'(by omega)) (L[b - L.length]'(by omega)) then
        min (inst.cost s(L[a - L.length]'(by omega), L[b - L.length]'(by omega)))
          (minIncidentCost inst (L[a - L.length]'(by omega)) +
            minIncidentCost inst (L[b - L.length]'(by omega)))
      else
        minIncidentCost inst (L[a - L.length]'(by omega)) +
          minIncidentCost inst (L[b - L.length]'(by omega)) := by
  unfold edgeCoverMatchCost
  have hn1 : ¬ (a < L.length ∧ b < L.length) := by omega
  have ha' : a - L.length < L.length := by omega
  have hb' : b - L.length < L.length := by omega
  simp only [hab, hn1, ha1, ha2, hb1, hb2, and_self, ↓reduceIte,
    List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb']

private lemma edgeCoverMatchCost_cross (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) {i : ℕ} (hi : i < L.length) :
    edgeCoverMatchCost inst L i (L.length + i) = 2 * minIncidentCost inst (L[i]'hi) := by
  unfold edgeCoverMatchCost
  split_ifs with h0 h1 h2 h3
  · omega
  · omega
  · omega
  · rw [Nat.min_eq_left (by omega), List.getElem?_eq_getElem hi]
  · exfalso; exact h3 (Or.inl ⟨hi, rfl⟩)

lemma edgeCoverMatchCost_symm (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    (L : List (Fin inst.n)) (a b : ℕ) :
    edgeCoverMatchCost inst L a b = edgeCoverMatchCost inst L b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h1 : a < L.length ∧ b < L.length
    · rw [edgeCoverMatchCost_LL inst L hab h1.1 h1.2,
        edgeCoverMatchCost_LL inst L hba h1.2 h1.1]
      by_cases hadj : inst.graph.Adj (L[a]'h1.1) (L[b]'h1.2)
      · simp only [hadj, hadj.symm, ↓reduceIte, Sym2.eq_swap, add_comm]
      · have hna : ¬ inst.graph.Adj (L[b]'h1.2) (L[a]'h1.1) := fun h => hadj h.symm
        simp only [hadj, hna, ↓reduceIte, add_comm]
    · by_cases h2 : L.length ≤ a ∧ a < 2 * L.length ∧ L.length ≤ b ∧ b < 2 * L.length
      · rw [edgeCoverMatchCost_RR inst L hab h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          edgeCoverMatchCost_RR inst L hba h2.2.2.1 h2.2.2.2 h2.1 h2.2.1]
        have ha' : a - L.length < L.length := by omega
        have hb' : b - L.length < L.length := by omega
        by_cases hadj : inst.graph.Adj (L[a - L.length]'ha') (L[b - L.length]'hb')
        · simp only [hadj, hadj.symm, ↓reduceIte, Sym2.eq_swap, add_comm]
        · have hna : ¬ inst.graph.Adj (L[b - L.length]'hb') (L[a - L.length]'ha') :=
            fun h => hadj h.symm
          simp only [hadj, hna, ↓reduceIte, add_comm]
      · unfold edgeCoverMatchCost
        have h1' : ¬ (b < L.length ∧ a < L.length) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬ (L.length ≤ b ∧ b < 2 * L.length ∧ L.length ≤ a ∧ a < 2 * L.length) :=
          fun h => h2 ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
        simp only [hab, hba, h1, h1', h2, h2', ↓reduceIte]
        by_cases h3 : (a < L.length ∧ b = L.length + a) ∨ (b < L.length ∧ a = L.length + b)
        · have h3' : (b < L.length ∧ a = L.length + b) ∨ (a < L.length ∧ b = L.length + a) :=
            h3.symm
          simp only [h3, h3', ↓reduceIte, min_comm]
        · have h3' : ¬ ((b < L.length ∧ a = L.length + b) ∨ (a < L.length ∧ b = L.length + a)) :=
            fun h => h3 h.symm
          simp only [h3, h3', ↓reduceIte]

/-- Key combinatorial upper bound: any set `F_pos` of positive-cost edges of `inst.graph` covering
all vertices in `L = remReq inst` induces a perfect matching `mate'` on `2 * L.length` vertices
with `doubleMatchingCost (2 * L.length) (edgeCoverMatchCost inst L) mate' ≤ 4 * cost(F_pos)`. -/
theorem exists_matching_of_pos_cover {inst : NEdgeCoverInstance}
    [DecidableRel inst.graph.Adj]
    (hall : ∀ v ∈ remReq inst, (bestNeighborOpt inst v).isSome = true)
    (Fpos : Finset (Sym2 (Fin inst.n)))
    (hF_edges : ∀ e ∈ Fpos, e ∈ inst.graph.edgeSet)
    (hF_pos : ∀ e ∈ Fpos, 0 < inst.cost e)
    (hF_cov : ∀ v ∈ remReq inst, ∃ e ∈ Fpos, v ∈ e) :
    let L := remReq inst
    ∃ mate', IsPerfectMatching (2 * L.length) mate' ∧
      doubleMatchingCost (2 * L.length) (edgeCoverMatchCost inst L) mate' ≤
        4 * ∑ e ∈ Fpos, inst.cost e := by
  set L := remReq inst
  set k := L.length
  have hndL : L.Nodup := nodup_remReq inst
  have hmu_le : ∀ (i : ℕ) (hi : i < k) (e : Sym2 (Fin inst.n)),
      e ∈ inst.graph.edgeSet → L[i]'hi ∈ e → minIncidentCost inst (L[i]'hi) ≤ inst.cost e := by
    intro i hi e he hmem
    have hv_mem : L[i]'hi ∈ L := List.getElem_mem hi
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall (L[i]'hi) hv_mem)
    have hspec := (bestNeighborOpt_spec inst (L[i]'hi)).2 w hw
    unfold minIncidentCost; rw [hw]
    revert he hmem
    refine Sym2.ind (fun x y he hmem => ?_) e
    have hadj : inst.graph.Adj x y := he
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · rw [← h1] at hadj ⊢; exact hspec.2 y hadj
    · rw [← h2] at hadj ⊢; rw [Sym2.eq_swap]; exact hspec.2 x hadj.symm
  -- Step 1: By induction on `Fpos`, construct a matching `M : Finset (Sym2 (Fin k))` on `Fin k`
  -- (pairwise disjoint edges in `inst.graph` among `L`) such that
  -- `∑ p ∈ M, cost_L(p) + ∑ i ∉ V(M), μ(L[i]) ≤ ∑ e ∈ Fpos, cost(e)`!
  have hmatch_exists : ∀ (F : Finset (Sym2 (Fin inst.n))) (S : Finset (Fin k)),
      (∀ e ∈ F, e ∈ inst.graph.edgeSet) →
      (∀ e ∈ F, 0 < inst.cost e) →
      (∀ i ∈ S, ∃ e ∈ F, L[i.1]'i.2 ∈ e) →
      ∃ (pair : Fin k → Option (Fin k)),
        (∀ i, ∀ j, pair i = some j →
          i ∈ S ∧ j ∈ S ∧ j ≠ i ∧ pair j = some i ∧ inst.graph.Adj (L[i.1]'i.2) (L[j.1]'j.2)) ∧
        (∑ i ∈ S,
          match pair i with
          | some j => inst.cost s(L[i.1]'i.2, L[j.1]'j.2)
          | none => 2 * minIncidentCost inst (L[i.1]'i.2)) ≤
          2 * ∑ e ∈ F, inst.cost e := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro S _ _ hcov
      have hS_empty : S = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; obtain ⟨e, he, _⟩ := hcov i hi; exact Finset.notMem_empty e he
      subst hS_empty
      exact ⟨fun _ => none, (fun _ _ h => by cases h),
        by simp only [Finset.sum_empty, mul_zero, le_rfl]⟩
    | insert e F' heF' ih =>
      intro S hFe hFpos hcov
      set U : Finset (Fin k) := S.filter fun i => ¬ ∃ e' ∈ F', L[i.1]'i.2 ∈ e'
      set S' : Finset (Fin k) := S \ U
      have hcov' : ∀ i ∈ S', ∃ e' ∈ F', L[i.1]'i.2 ∈ e' := by
        intro i hi
        have ⟨hiS, hiU⟩ := Finset.mem_sdiff.mp hi
        by_contra hno
        exact hiU (Finset.mem_filter.mpr ⟨hiS, hno⟩)
      obtain ⟨pair', hpair'_ok, hsum'⟩ := ih S'
        (fun e' he' => hFe e' (Finset.mem_insert_of_mem he'))
        (fun e' he' => hFpos e' (Finset.mem_insert_of_mem he'))
        hcov'
      have hU_in_e : ∀ i ∈ U, L[i.1]'i.2 ∈ e := by
        intro i hi
        have ⟨hiS, hno⟩ := Finset.mem_filter.mp hi
        obtain ⟨e', he', hv⟩ := hcov i hiS
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact hv
        · exact absurd ⟨e', he'', hv⟩ hno
      have he_edge : e ∈ inst.graph.edgeSet := hFe e (Finset.mem_insert_self e F')
      have he_pos : 0 < inst.cost e := hFpos e (Finset.mem_insert_self e F')
      have hU_card : U.card ≤ 2 := by
        have hsub : ∃ x y, U.image (fun i : Fin k => L[i.1]'i.2) ⊆ {x, y} := by
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨x, y, fun v hv => ?_⟩
            obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hv
            have hm := hU_in_e i hiU
            rw [Sym2.mem_iff] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact hm
        obtain ⟨x, y, hsub⟩ := hsub
        have hinj : Set.InjOn (fun i : Fin k => L[i.1]'i.2) U := fun i _ j _ heq =>
          Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp heq)
        calc U.card = (U.image (fun i : Fin k => L[i.1]'i.2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({x, y} : Finset (Fin inst.n)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hS_split : S = S' ∪ U := by
        ext i; simp only [S', U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        by_cases hiS : i ∈ S <;> by_cases hcov' : ∃ e' ∈ F', L[i.1]'i.2 ∈ e' <;> simp [hiS, hcov']
      have hdisj : Disjoint S' U := Finset.sdiff_disjoint
      have hcost_ins : ∑ e' ∈ insert e F', inst.cost e' = inst.cost e + ∑ e' ∈ F', inst.cost e' :=
        Finset.sum_insert heF'
      by_cases hU2 : U.card = 2
      · -- `U = {i, j}` with `i ≠ j` and `e = s(L[i], L[j])`: add pair `(i, j)`!
        obtain ⟨i, j, hij, hUeq⟩ := Finset.card_eq_two.mp hU2
        have hiU : i ∈ U := by rw [hUeq]; simp
        have hjU : j ∈ U := by rw [hUeq]; simp
        have hiS : i ∈ S := (Finset.mem_filter.mp hiU).1
        have hjS : j ∈ S := (Finset.mem_filter.mp hjU).1
        have hLi_ne : L[i.1]'i.2 ≠ L[j.1]'j.2 := fun heq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp heq))
        have he_eq_ij : e = s(L[i.1]'i.2, L[j.1]'j.2) := by
          have h1 := hU_in_e i hiU; have h2 := hU_in_e j hjU
          revert h1 h2
          refine Sym2.ind (fun x y h1 h2 => ?_) e
          rw [Sym2.mem_iff] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hLi_ne
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hLi_ne
        have hadj_ij : inst.graph.Adj (L[i.1]'i.2) (L[j.1]'j.2) := by
          rw [he_eq_ij] at he_edge; exact he_edge
        let pair (r : Fin k) : Option (Fin k) :=
          if r = i then some j else if r = j then some i else pair' r
        have hpair_ok : ∀ a b, pair a = some b →
            a ∈ S ∧ b ∈ S ∧ b ≠ a ∧ pair b = some a ∧
            inst.graph.Adj (L[a.1]'a.2) (L[b.1]'b.2) := by
          intro a b hab
          dsimp only [pair] at hab ⊢
          by_cases hai : a = i
          · subst hai; simp only [↓reduceIte, Option.some.injEq] at hab; subst hab
            refine ⟨hiS, hjS, Ne.symm hij, ?_, hadj_ij⟩
            simp only [Ne.symm hij, ↓reduceIte]
          · by_cases haj : a = j
            · subst haj; simp only [hai, ↓reduceIte, Option.some.injEq] at hab; subst hab
              exact ⟨hjS, hiS, hij, by simp only [↓reduceIte], hadj_ij.symm⟩
            · simp only [hai, haj, ↓reduceIte] at hab
              have hp := hpair'_ok a b hab
              have hbi : b ≠ i := fun h => (Finset.mem_sdiff.mp hp.2.1).2 (h ▸ hiU)
              have hbj : b ≠ j := fun h => (Finset.mem_sdiff.mp hp.2.1).2 (h ▸ hjU)
              exact ⟨(Finset.mem_sdiff.mp hp.1).1, (Finset.mem_sdiff.mp hp.2.1).1, hp.2.2.1,
                by simp only [hbi, hbj, ↓reduceIte]; exact hp.2.2.2.1, hp.2.2.2.2⟩
        refine ⟨pair, hpair_ok, ?_⟩
        rw [hS_split, Finset.sum_union hdisj, hcost_ins]
        have hsum_S' :
            (∑ r ∈ S', match pair r with
              | some b => inst.cost s(L[r.1]'r.2, L[b.1]'b.2)
              | none => 2 * minIncidentCost inst (L[r.1]'r.2)) =
            (∑ r ∈ S', match pair' r with
              | some b => inst.cost s(L[r.1]'r.2, L[b.1]'b.2)
              | none => 2 * minIncidentCost inst (L[r.1]'r.2)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hri : r ≠ i := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hiU)
          have hrj : r ≠ j := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hjU)
          dsimp only [pair]; simp only [hri, hrj, ↓reduceIte]
        have hsum_U :
            (∑ r ∈ U, match pair r with
              | some b => inst.cost s(L[r.1]'r.2, L[b.1]'b.2)
              | none => 2 * minIncidentCost inst (L[r.1]'r.2)) = 2 * inst.cost e := by
          rw [hUeq, Finset.sum_pair hij]
          dsimp only [pair]
          simp only [↓reduceIte, Ne.symm hij, Sym2.eq_swap, ← he_eq_ij]
          ring
        rw [hsum_S', hsum_U]
        linarith
      · -- `U.card ≤ 1`: keep `pair'` unchanged!
        have hpair_ok : ∀ a b, pair' a = some b →
            a ∈ S ∧ b ∈ S ∧ b ≠ a ∧ pair' b = some a ∧
            inst.graph.Adj (L[a.1]'a.2) (L[b.1]'b.2) := fun a b hab =>
          let hp := hpair'_ok a b hab
          ⟨(Finset.mem_sdiff.mp hp.1).1, (Finset.mem_sdiff.mp hp.2.1).1, hp.2.2⟩
        refine ⟨pair', hpair_ok, ?_⟩
        rw [hS_split, Finset.sum_union hdisj, hcost_ins]
        have hU_sum :
            (∑ r ∈ U, match pair' r with
              | some b => inst.cost s(L[r.1]'r.2, L[b.1]'b.2)
              | none => 2 * minIncidentCost inst (L[r.1]'r.2)) ≤ 2 * inst.cost e := by
          have hcard1 : U.card ≤ 1 := by omega
          by_cases hUne : U.Nonempty
          · obtain ⟨i, hiU⟩ := hUne
            have hUeq : U = {i} := by
              ext r
              simp only [Finset.mem_singleton]
              exact ⟨fun hr => Finset.card_le_one.mp hcard1 r hr i hiU, fun hr => hr ▸ hiU⟩
            rw [hUeq, Finset.sum_singleton]
            have hnone : pair' i = none := by
              cases hp : pair' i with
              | none => rfl
              | some b => exact absurd hiU (Finset.mem_sdiff.mp (hpair'_ok i b hp).1).2
            rw [hnone]
            have hle := hmu_le i.1 i.2 e he_edge (hU_in_e i hiU)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hUne, Finset.sum_empty]; linarith
        linarith
  obtain ⟨pair, hpair_ok, hpair_sum⟩ := hmatch_exists Fpos Finset.univ hF_edges hF_pos
    fun i _ => hF_cov (L[i.1]'i.2) (List.getElem_mem i.2)
  -- Step 2: Lift `pair` on `Fin k` to a perfect matching `mate'` on `2 * k` vertices!
  let mate' : List (Option ℕ) := (List.range (2 * k)).map fun a =>
    if ha : a < k then
      match pair ⟨a, ha⟩ with
      | some j => some j.1
      | none => some (k + a)
    else
      if ha2 : a - k < k then
        match pair ⟨a - k, ha2⟩ with
        | some j => some (k + j.1)
        | none => some (a - k)
      else none
  have hmate'_getD_L : ∀ (i : ℕ) (hi : i < k),
      mate'.getD i none = match pair ⟨i, hi⟩ with | some j => some j.1 | none => some (k + i) := by
    intro i hi
    rw [getD_map_range (2 * k) i _ none (by omega)]
    simp only [hi, ↓reduceDIte]
  have hmate'_getD_R : ∀ (i : ℕ) (hi : i < k),
      mate'.getD (k + i) none =
        match pair ⟨i, hi⟩ with | some j => some (k + j.1) | none => some i := by
    intro i hi
    rw [getD_map_range (2 * k) (k + i) _ none (by omega)]
    have hnot : ¬ (k + i < k) := by omega
    have hsub : k + i - k = i := by omega
    simp only [hnot, ↓reduceDIte, hsub, hi]
  have hpm' : IsPerfectMatching (2 * k) mate' := by
    refine ⟨⟨by simp [mate'], fun a ha b hab => ?_⟩, fun a ha => ?_⟩
    · by_cases hal : a < k
      · rw [hmate'_getD_L a hal] at hab
        cases hp : pair ⟨a, hal⟩ with
        | some j =>
          rw [hp] at hab; cases Option.some.inj hab
          have hok := hpair_ok ⟨a, hal⟩ j hp
          refine ⟨by omega, fun heq => hok.2.2.1 (Fin.ext heq), ?_⟩
          rw [hmate'_getD_L j.1 j.2, hok.2.2.2.1]
        | none =>
          rw [hp] at hab; cases Option.some.inj hab
          refine ⟨by omega, by omega, ?_⟩
          rw [hmate'_getD_R a hal, hp]
      · have hi : a - k < k := by omega
        have haeq : a = k + (a - k) := by omega
        rw [haeq, hmate'_getD_R (a - k) hi] at hab
        cases hp : pair ⟨a - k, hi⟩ with
        | some j =>
          rw [hp] at hab; cases Option.some.inj hab
          have hok := hpair_ok ⟨a - k, hi⟩ j hp
          have hjlt : j.1 < k := j.2
          refine ⟨by omega, fun heq => hok.2.2.1 (Fin.ext (by dsimp only; omega)), ?_⟩
          rw [hmate'_getD_R j.1 j.2, hok.2.2.2.1]
          dsimp only
          rw [show k + (a - k) = a by omega]
        | none =>
          rw [hp] at hab; cases Option.some.inj hab
          refine ⟨by omega, by omega, ?_⟩
          rw [hmate'_getD_L (a - k) hi, hp, ← haeq]
    · by_cases hal : a < k
      · rw [hmate'_getD_L a hal]; cases pair ⟨a, hal⟩ <;> rfl
      · have hi : a - k < k := by omega
        have haeq : a = k + (a - k) := by omega
        rw [haeq, hmate'_getD_R (a - k) hi]; cases pair ⟨a - k, hi⟩ <;> rfl
  refine ⟨mate', hpm', ?_⟩
  -- Compute `doubleMatchingCost (2 * k) (edgeCoverMatchCost inst L) mate'`:
  have hsum_split : ∀ (f : ℕ → ℤ),
      ((List.range (2 * k)).map f).sum =
      ((List.range k).map f).sum + ((List.range k).map fun i => f (k + i)).sum := by
    intro f
    rw [show 2 * k = k + k by omega, List.range_add, List.map_append, List.sum_append,
      List.map_map]
    rfl
  have hterm_le : ∀ (i : ℕ) (hi : i < k),
      (match mate'.getD i none with
        | some b => edgeCoverMatchCost inst L i b | none => 0) +
      (match mate'.getD (k + i) none with
        | some b => edgeCoverMatchCost inst L (k + i) b | none => 0) ≤
      2 * (match pair ⟨i, hi⟩ with
        | some j => inst.cost s(L[i]'hi, L[j.1]'j.2)
        | none => 2 * minIncidentCost inst (L[i]'hi)) := by
    intro i hi
    rw [hmate'_getD_L i hi, hmate'_getD_R i hi]
    cases hp : pair ⟨i, hi⟩ with
    | some j =>
      have hok := hpair_ok ⟨i, hi⟩ j hp
      have hne : i ≠ j.1 := fun h => hok.2.2.1 (Fin.ext h.symm)
      have hne_R : k + i ≠ k + j.1 := by omega
      have hL_val : edgeCoverMatchCost inst L i j.1 ≤ inst.cost s(L[i]'hi, L[j.1]'j.2) := by
        rw [edgeCoverMatchCost_LL inst L hne hi j.2]
        simp only [hok.2.2.2.2, ↓reduceIte]
        exact min_le_left _ _
      have hR_val :
          edgeCoverMatchCost inst L (k + i) (k + j.1) ≤ inst.cost s(L[i]'hi, L[j.1]'j.2) := by
        rw [edgeCoverMatchCost_RR inst L hne_R (by omega) (by omega) (by omega) (by omega)]
        have hs1 : k + i - k = i := by omega
        have hs2 : k + j.1 - k = j.1 := by omega
        simp only [show L.length = k from rfl, hs1, hs2, hok.2.2.2.2, ↓reduceIte]
        exact min_le_left _ _
      linarith
    | none =>
      have hL_val : edgeCoverMatchCost inst L i (k + i) = 2 * minIncidentCost inst (L[i]'hi) :=
        edgeCoverMatchCost_cross inst L hi
      have hR_val : edgeCoverMatchCost inst L (k + i) i = 2 * minIncidentCost inst (L[i]'hi) := by
        rw [edgeCoverMatchCost_symm]; exact hL_val
      linarith
  have hsum_range_fin : ∀ (f : Fin k → ℤ),
      ((List.range k).map fun i => if hi : i < k then f ⟨i, hi⟩ else 0).sum =
      ∑ i : Fin k, f i := by
    intro f
    rw [list_sum_range_eq_finset_sum]
    refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext rfl⟩)
      (fun i hi => by simp only [Finset.mem_range.mp hi, ↓reduceDIte])
  simp only [doubleMatchingCost_eq_sum]
  rw [hsum_split]
  have hsum_add : ∀ (g₁ g₂ : ℕ → ℤ),
      ((List.range k).map g₁).sum + ((List.range k).map g₂).sum =
      ((List.range k).map fun i => g₁ i + g₂ i).sum := by
    intro g₁ g₂
    simp only [list_sum_range_eq_finset_sum, ← Finset.sum_add_distrib]
  rw [hsum_add]
  have hle_sum :
      ((List.range k).map fun i =>
        (match mate'.getD i none with
          | some b => edgeCoverMatchCost inst L i b | none => 0) +
        (match mate'.getD (k + i) none with
          | some b => edgeCoverMatchCost inst L (k + i) b | none => 0)).sum ≤
      ((List.range k).map fun i =>
        if hi : i < k then
          2 * (match pair ⟨i, hi⟩ with
            | some j => inst.cost s(L[i]'hi, L[j.1]'j.2)
            | none => 2 * minIncidentCost inst (L[i]'hi))
        else 0).sum := by
    simp only [list_sum_range_eq_finset_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [hi', ↓reduceDIte]
    exact hterm_le i hi'
  have hfin_eq := hsum_range_fin fun i : Fin k =>
    2 * (match pair i with
      | some j => inst.cost s(L[i.1]'i.2, L[j.1]'j.2)
      | none => 2 * minIncidentCost inst (L[i.1]'i.2))
  rw [hfin_eq, ← Finset.mul_sum] at hle_sum
  exact hle_sum.trans (by linarith [hpair_sum])

/-- Lower bound & decoding: from any minimum-weight perfect matching `mate` on `2 * L.length`
vertices, `fL = decodeHalfCover inst L mate 0` and `fR = decodeHalfCover inst L mate L.length` are
both valid positive-cost covers of `L` satisfying
`2 * nEdgeCoverCost inst fL + 2 * nEdgeCoverCost inst fR ≤ doubleMatchingCost (2*k) w mate`. -/
theorem decode_halves_spec {inst : NEdgeCoverInstance} [DecidableRel inst.graph.Adj]
    (hall : ∀ v ∈ remReq inst, (bestNeighborOpt inst v).isSome = true)
    (hk_pos : 0 < (remReq inst).length) :
    let L := remReq inst
    let k := L.length
    let mate := edmondsMinWeightPerfectMatching (2 * k) (edgeCoverMatchCost inst L)
    let fL := decodeHalfCover inst L mate 0
    let fR := decodeHalfCover inst L mate k
    (∀ e ∈ fL, e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e) ∧
    (∀ v ∈ L, ∃ e ∈ fL, v ∈ e) ∧
    (∀ e ∈ fR, e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e) ∧
    (∀ v ∈ L, ∃ e ∈ fR, v ∈ e) ∧
    2 * nEdgeCoverCost inst fL + 2 * nEdgeCoverCost inst fR ≤
      doubleMatchingCost (2 * k) (edgeCoverMatchCost inst L) mate := by
  set L := remReq inst
  set k := L.length
  set w := edgeCoverMatchCost inst L
  set mate := edmondsMinWeightPerfectMatching (2 * k) w
  have hspec := edmondsMinWeightPerfectMatching_spec (n := 2 * k) (c := w) ⟨k, by omega⟩
    (fun a _ b _ => edgeCoverMatchCost_symm inst L a b)
  have hpm : IsPerfectMatching (2 * k) mate := hspec.1
  have hopt := hspec.2.1
  have hmu_pos : ∀ (i : ℕ) (hi : i < k), 0 < minIncidentCost inst (L[i]'hi) := by
    intro i hi
    obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp (hall (L[i]'hi) (List.getElem_mem hi))
    unfold minIncidentCost; rw [hwb]
    have hadj' := (bestNeighborOpt_spec inst (L[i]'hi)).2 wb hwb
    exact cost_pos_of_mem_remReq (List.getElem_mem hi) hadj'.1 (Sym2.mem_mk_left _ _)
  have hw_nonneg : ∀ a < 2 * k, ∀ b < 2 * k, 0 ≤ w a b := by
    intro a ha b hb
    by_cases h0 : a = b
    · subst h0; simp [w, edgeCoverMatchCost]
    · by_cases h1 : a < k ∧ b < k
      · rw [show w a b = _ from edgeCoverMatchCost_LL inst L h0 h1.1 h1.2]
        have hpa := hmu_pos a h1.1; have hpb := hmu_pos b h1.2
        split_ifs with hadj
        · exact le_min (le_of_lt (cost_pos_of_mem_remReq (List.getElem_mem h1.1)
            hadj (Sym2.mem_mk_left _ _))) (by linarith)
        · linarith
      · by_cases h2 : k ≤ a ∧ a < 2 * k ∧ k ≤ b ∧ b < 2 * k
        · rw [show w a b = _ from edgeCoverMatchCost_RR inst L h0 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
          have ha' : a - L.length < k := by omega
          have hb' : b - L.length < k := by omega
          have hpa := hmu_pos (a - L.length) ha'; have hpb := hmu_pos (b - L.length) hb'
          split_ifs with hadj
          · exact le_min (le_of_lt (cost_pos_of_mem_remReq (List.getElem_mem ha')
              hadj (Sym2.mem_mk_left _ _))) (by linarith)
          · linarith
        · by_cases h3 : (a < k ∧ b = k + a) ∨ (b < k ∧ a = k + b)
          · rcases h3 with ⟨ha', rfl⟩ | ⟨hb', rfl⟩
            · rw [show w a (k + a) = _ from edgeCoverMatchCost_cross inst L ha']
              have hp := hmu_pos a ha'; linarith
            · rw [show w (k + b) b = w b (k + b) from edgeCoverMatchCost_symm inst L (k + b) b,
                show w b (k + b) = _ from edgeCoverMatchCost_cross inst L hb']
              have hp := hmu_pos b hb'; linarith
          · unfold w edgeCoverMatchCost
            split_ifs
            have hsum_nn : 0 ≤ ((List.range k).map fun i =>
                match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
              rw [list_sum_range_eq_finset_sum]
              refine Finset.sum_nonneg fun i hi => ?_
              have hi' := Finset.mem_range.mp hi
              rw [List.getElem?_eq_getElem hi']
              exact le_of_lt (hmu_pos i hi')
            change 0 ≤ 2 * ((List.range k).map fun i =>
              match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1
            linarith
  -- Step 1: Compare `mate` with the trivial cross matching `i ↔ k + i` to rule out `bigM` edges!
  let trivMate : List (Option ℕ) := (List.range (2 * k)).map fun a =>
    if a < k then some (k + a) else some (a - k)
  have htriv_pm : IsPerfectMatching (2 * k) trivMate := by
    refine ⟨⟨by simp [trivMate], fun a ha b hab => ?_⟩, fun a ha => ?_⟩
    · rw [getD_map_range (2 * k) a _ none ha] at hab
      by_cases hal : a < k
      · simp only [hal, ↓reduceIte, Option.some.injEq] at hab; subst hab
        refine ⟨by omega, by omega, ?_⟩
        rw [getD_map_range (2 * k) (k + a) _ none (by omega)]
        simp only [show ¬ k + a < k by omega, ↓reduceIte, show k + a - k = a by omega]
      · simp only [hal, ↓reduceIte, Option.some.injEq] at hab; subst hab
        refine ⟨by omega, by omega, ?_⟩
        rw [getD_map_range (2 * k) (a - k) _ none (by omega)]
        simp only [show a - k < k by omega, ↓reduceIte, show k + (a - k) = a by omega]
    · rw [getD_map_range (2 * k) a _ none ha]; split_ifs <;> rfl
  have htriv_cost :
      doubleMatchingCost (2 * k) w trivMate =
      4 * ((List.range k).map fun i =>
        match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
    simp only [doubleMatchingCost_eq_sum]
    rw [show 2 * k = k + k by omega, List.range_add, List.map_append, List.sum_append,
      List.map_map]
    have hL : ((List.range k).map fun i =>
        match trivMate.getD i none with | some b => w i b | none => 0).sum =
        2 * ((List.range k).map fun i =>
          match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
      simp only [list_sum_range_eq_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [getD_map_range (2 * k) i _ none (by omega)]
      simp only [hi', ↓reduceIte, List.getElem?_eq_getElem hi']
      exact edgeCoverMatchCost_cross inst L hi'
    have hR : ((List.range k).map fun i =>
        match trivMate.getD (k + i) none with | some b => w (k + i) b | none => 0).sum =
        2 * ((List.range k).map fun i =>
          match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
      simp only [list_sum_range_eq_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [getD_map_range (2 * k) (k + i) _ none (by omega)]
      simp only [show ¬ k + i < k by omega, ↓reduceIte, show k + i - k = i by omega,
        List.getElem?_eq_getElem hi']
      rw [show w (k + i) i = w i (k + i) from edgeCoverMatchCost_symm inst L (k + i) i]
      exact edgeCoverMatchCost_cross inst L hi'
    change ((List.range k).map fun i =>
        match trivMate.getD i none with | some b => w i b | none => 0).sum +
      ((List.range k).map fun i =>
        match trivMate.getD (k + i) none with | some b => w (k + i) b | none => 0).sum = _
    linarith [hL, hR]
  have hmate_le_triv :
      doubleMatchingCost (2 * k) w mate ≤
      4 * ((List.range k).map fun i =>
        match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
    rw [← htriv_cost]; exact hopt trivMate htriv_pm
  -- No edge in `mate` can be a mismatched cross-edge `(i, k + j)` with `i ≠ j`!
  have hno_bad_cross : ∀ a < 2 * k, ∀ b, mate.getD a none = some b →
      (a < k ∧ b < k) ∨ (k ≤ a ∧ k ≤ b) ∨ (a < k ∧ b = k + a) ∨ (b < k ∧ a = k + b) := by
    intro a ha b hab
    have hb_ok := hpm.1.2 a ha b hab
    by_contra hbad
    have hge_big : 2 * (2 * ((List.range k).map fun i =>
        match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1) ≤
        doubleMatchingCost (2 * k) w mate := by
      have hw_ab : w a b = 2 * ((List.range k).map fun i =>
          match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1 := by
        unfold w edgeCoverMatchCost
        split_ifs with c0 c1 c2 c3
        · exact absurd c0 hb_ok.2.1.symm
        · exact absurd (Or.inl c1) hbad
        · exact absurd (Or.inr (Or.inl ⟨c2.1, c2.2.2.1⟩)) hbad
        · exact absurd (Or.inr (Or.inr c3)) hbad
        · rfl
      have hw_ba : w b a = w a b := edgeCoverMatchCost_symm inst L b a
      simp only [doubleMatchingCost_eq_sum]
      rw [list_sum_range_eq_finset_sum]
      have ha_mem : a ∈ Finset.range (2 * k) := Finset.mem_range.mpr ha
      have hb_mem : b ∈ Finset.range (2 * k) := Finset.mem_range.mpr hb_ok.1
      have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range (2 * k) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x => match mate.getD x none with | some y => w x y | none => 0) hsub
        (fun x hx _ => by
          cases hmx : mate.getD x none with
          | none => exact le_rfl
          | some y =>
            exact hw_nonneg x (Finset.mem_range.mp hx) y
              (hpm.1.2 x (Finset.mem_range.mp hx) y hmx).1)
      rw [Finset.sum_pair hb_ok.2.1.symm, hab, hb_ok.2.2] at hsum_ge
      dsimp only at hsum_ge
      rw [hw_ba, hw_ab] at hsum_ge
      change 2 * (2 * ((List.range k).map fun i =>
        match L[i]? with | some v => minIncidentCost inst v | none => 0).sum + 1) ≤
        ∑ i ∈ Finset.range (2 * k),
          match mate.getD i none with | some b => w i b | none => 0
      linarith
    linarith
  -- Helper proving validity, coverage, and
  -- `2 * cost(decodeHalfCover offset) ≤ ∑_{i < k} w(offset+i, mate[offset+i])`!
  have hhalf_props : ∀ (offset : ℕ), offset = 0 ∨ offset = k →
      let fH := decodeHalfCover inst L mate offset
      (∀ e ∈ fH, e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e) ∧
      (∀ v ∈ L, ∃ e ∈ fH, v ∈ e) ∧
      2 * nEdgeCoverCost inst fH ≤
        ((List.range k).map fun i =>
          match mate.getD (offset + i) none with
          | some b => w (offset + i) b
          | none => 0).sum := by
    intro offset hoff
    set fH := decodeHalfCover inst L mate offset
    have hdec_some : ∀ (i : ℕ) (hi : i < k), ∃ e, decodeEdgeAt inst L mate offset i = some e ∧
        e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e ∧ L[i]'hi ∈ e := by
      intro i hi
      obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp (hall (L[i]'hi) (List.getElem_mem hi))
      have hwb_spec := (bestNeighborOpt_spec inst (L[i]'hi)).2 wb hwb
      have hfb_ok : s(L[i]'hi, wb) ∈ inst.graph.edgeSet ∧
          0 < inst.cost s(L[i]'hi, wb) ∧ L[i]'hi ∈ s(L[i]'hi, wb) :=
        ⟨hwb_spec.1,
          cost_pos_of_mem_remReq (List.getElem_mem hi) hwb_spec.1 (Sym2.mem_mk_left _ _),
          Sym2.mem_mk_left _ _⟩
      unfold decodeEdgeAt
      rw [List.getElem?_eq_getElem hi]
      dsimp only
      cases hmb : mate.getD (offset + i) none with
      | none => exact ⟨s(L[i]'hi, wb), by simp [hwb], hfb_ok⟩
      | some b =>
        by_cases hbin : offset ≤ b ∧ b < offset + L.length
        · have hj_b : b - offset < L.length := by omega
          dsimp only
          simp only [hbin.1, hbin.2, and_self, ↓reduceIte, List.getElem?_eq_getElem hj_b]
          split_ifs with hdir
          · exact ⟨s(L[i]'hi, L[b - offset]'hj_b), rfl,
              hdir.1,
              cost_pos_of_mem_remReq (List.getElem_mem hi) hdir.1 (Sym2.mem_mk_left _ _),
              Sym2.mem_mk_left _ _⟩
          · exact ⟨s(L[i]'hi, wb), by simp [hwb], hfb_ok⟩
        · dsimp only
          simp only [hbin, ↓reduceIte]
          exact ⟨s(L[i]'hi, wb), by simp [hwb], hfb_ok⟩
    have hfH_valid : ∀ e ∈ fH, e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e := by
      intro e he
      simp only [fH, decodeHalfCover, List.mem_toFinset, List.mem_filterMap, List.mem_range] at he
      obtain ⟨i, hi, hdi⟩ := he
      obtain ⟨e', he', hed, hpos, _⟩ := hdec_some i hi
      rw [hdi] at he'; cases Option.some.inj he'
      exact ⟨hed, hpos⟩
    have hfH_cov : ∀ v ∈ L, ∃ e ∈ fH, v ∈ e := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨e, he, _, _, hve⟩ := hdec_some i hi
      refine ⟨e, ?_, hve⟩
      simp only [fH, decodeHalfCover, List.mem_toFinset, List.mem_filterMap, List.mem_range]
      exact ⟨i, hi, he⟩
    -- Cost bound: assign each `i < k` its exact edge `edge_i` and credit `w(offset+i, mate[i])`:
    -- Specifically, define `contrib i : ℤ`:
    --   if direct same-half edge `s(u_i, u_j)` then `cost(e_i)` (`i, j` give `2 * cost(e_i)`)
    --   else `2 * minIncidentCost inst u_i` (covers `2 * cost(e_i)` by itself!).
    have hcost_bound : 2 * nEdgeCoverCost inst fH ≤
        ((List.range k).map fun i =>
          match mate.getD (offset + i) none with
          | some b => w (offset + i) b
          | none => 0).sum := by
      let isDir (i : ℕ) : Bool :=
        match L[i]?, mate.getD (offset + i) none with
        | some u, some b =>
          if offset ≤ b ∧ b < offset + L.length then
            match L[b - offset]? with
            | some v =>
              decide (inst.graph.Adj u v ∧
                inst.cost s(u, v) ≤ minIncidentCost inst u + minIncidentCost inst v)
            | none => false
          else false
        | _, _ => false
      have he_le : ∀ e ∈ fH,
          2 * inst.cost e ≤
          ∑ i ∈ (Finset.range k).filter (fun i => decodeEdgeAt inst L mate offset i = some e),
            (if isDir i then inst.cost e else 2 * inst.cost e) := by
        intro e he
        have hpos_e : 0 < inst.cost e := (hfH_valid e he).2
        simp only [fH, decodeHalfCover, List.mem_toFinset, List.mem_filterMap, List.mem_range] at he
        obtain ⟨i, hi, hdi⟩ := he
        set S_e := (Finset.range k).filter fun r => decodeEdgeAt inst L mate offset r = some e
        have hi_in : i ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hdi⟩
        by_cases hdir : isDir i = true
        · have hma := hpm.2 (offset + i) (by rcases hoff with rfl | rfl <;> omega)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hma
          have hbin : offset ≤ b ∧ b < offset + L.length := by
            dsimp only [isDir] at hdir
            rw [List.getElem?_eq_getElem hi, hb] at hdir
            dsimp only at hdir
            split_ifs at hdir with h
            exact h
          set j := b - offset
          have hj_lt : j < L.length := by omega
          have hb_eq : b = offset + j := by omega
          have hok_b := hpm.1.2 (offset + i) (by rcases hoff with rfl | rfl <;> omega) b hb
          have hji : j ≠ i := fun h => hok_b.2.1 (by omega)
          have hcond_ij : inst.graph.Adj (L[i]'hi) (L[j]'hj_lt) ∧
              inst.cost s(L[i]'hi, L[j]'hj_lt) ≤
                minIncidentCost inst (L[i]'hi) + minIncidentCost inst (L[j]'hj_lt) := by
            dsimp only [isDir] at hdir
            rw [List.getElem?_eq_getElem hi, hb] at hdir
            dsimp only at hdir
            split_ifs at hdir
            rw [List.getElem?_eq_getElem hj_lt] at hdir
            simpa only [decide_eq_true_eq] using hdir
          have he_eq : e = s(L[i]'hi, L[j]'hj_lt) := by
            unfold decodeEdgeAt at hdi
            rw [List.getElem?_eq_getElem hi, hb] at hdi
            dsimp only at hdi
            split_ifs at hdi
            rw [List.getElem?_eq_getElem hj_lt] at hdi
            dsimp only at hdi
            split_ifs at hdi
            exact (Option.some.inj hdi).symm
          have hdj : decodeEdgeAt inst L mate offset j = some e := by
            unfold decodeEdgeAt
            rw [List.getElem?_eq_getElem hj_lt, ← hb_eq, hok_b.2.2]
            dsimp only
            have hbi' : offset ≤ offset + i ∧ offset + i < offset + L.length := by omega
            have hsub : offset + i - offset = i := by omega
            have hcond_ji : inst.graph.Adj (L[j]'hj_lt) (L[i]'hi) ∧
                inst.cost s(L[j]'hj_lt, L[i]'hi) ≤
                  minIncidentCost inst (L[j]'hj_lt) + minIncidentCost inst (L[i]'hi) :=
              ⟨hcond_ij.1.symm, by rw [Sym2.eq_swap, add_comm]; exact hcond_ij.2⟩
            split_ifs
            rw [hsub, List.getElem?_eq_getElem hi]
            dsimp only
            split_ifs
            rw [he_eq, Sym2.eq_swap]
          have hj_in : j ∈ S_e := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hdj⟩
          have hsub : ({i, j} : Finset ℕ) ⊆ S_e := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun r => if isDir r then inst.cost e else 2 * inst.cost e) hsub
            (fun r _ _ => by split_ifs <;> linarith)
          rw [Finset.sum_pair (Ne.symm hji)] at hle
          have ht1 : inst.cost e ≤ if isDir i = true then inst.cost e else 2 * inst.cost e := by
            simp only [hdir, ↓reduceIte, le_rfl]
          have ht2 : inst.cost e ≤ if isDir j = true then inst.cost e else 2 * inst.cost e := by
            split_ifs <;> linarith
          linarith
        · have hsub : ({i} : Finset ℕ) ⊆ S_e := Finset.singleton_subset_iff.mpr hi_in
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun r => if isDir r then inst.cost e else 2 * inst.cost e) hsub
            (fun r _ _ => by split_ifs <;> linarith)
          rw [Finset.sum_singleton] at hle
          simp only [hdir] at hle
          exact hle
      -- Second: for each `i < k`, `(if isDir i then cost(e_i) else 2 * cost(e_i)) ≤
      --   match mate[offset + i] with | some b => w (offset + i) b | none => 0`!
      -- Wait: in the fallback same-half case (`i ↔ j`, `mu i + mu j < cost(u_i, u_j)` or non-adj),
      -- `w (offset + i) (offset + j) = mu i + mu j` whereas `i` needs `2 * mu i` and `j` needs
      -- `2 * mu j`, so sum over `{i, j}` equals `2 * (mu i + mu j) = w(i, j) + w(j, i)`!
      -- So compare sums over ALL `i ∈ Finset.range k` by pairing `i` with `mate[offset + i]`!
      have hpart :
          2 * nEdgeCoverCost inst fH ≤
          ∑ i ∈ Finset.range k,
            match decodeEdgeAt inst L mate offset i with
            | some e => if isDir i then inst.cost e else 2 * inst.cost e
            | none => 0 := by
        rw [nEdgeCoverCost_eq_sum]
        rw [Finset.mul_sum]
        calc ∑ e ∈ fH, 2 * inst.cost e
            ≤ ∑ e ∈ fH, ∑ i ∈ (Finset.range k).filter
                (fun i => decodeEdgeAt inst L mate offset i = some e),
                (if isDir i then inst.cost e else 2 * inst.cost e) :=
              Finset.sum_le_sum he_le
          _ = ∑ e ∈ fH, ∑ i ∈ (Finset.range k).filter
                (fun i => decodeEdgeAt inst L mate offset i = some e),
                (match decodeEdgeAt inst L mate offset i with
                  | some e' => if isDir i then inst.cost e' else 2 * inst.cost e'
                  | none => 0) := by
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ i ∈ Finset.range k,
                match decodeEdgeAt inst L mate offset i with
                | some e' => if isDir i then inst.cost e' else 2 * inst.cost e'
                | none => 0 := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext i
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
                constructor
                · rintro ⟨_, _, hi, _⟩; exact hi
                · intro hi
                  obtain ⟨e, he, _, _, _⟩ := hdec_some i hi
                  refine ⟨e, ?_, hi, he⟩
                  simp only [fH, decodeHalfCover, List.mem_toFinset, List.mem_filterMap,
                    List.mem_range]
                  exact ⟨i, hi, he⟩
              · intro e₁ _ e₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]
                intro i hi₁ hi₂
                exact hne (Option.some.inj ((Finset.mem_filter.mp hi₁).2.symm.trans
                  (Finset.mem_filter.mp hi₂).2))
      -- Third: express the RHS `∑ i ∈ range k, w (offset + i) (mate[offset + i])` via the
      -- symmetric involution `σ` on `Finset.range k` swapping same-half mates and fixing others!
      have hterm_pair : ∀ i (hi : i ∈ Finset.range k),
          let a := offset + i
          match mate.getD a none with
          | some b =>
            (match decodeEdgeAt inst L mate offset i with
              | some e => if isDir i then inst.cost e else 2 * inst.cost e
              | none => 0) =
            if offset ≤ b ∧ b < offset + L.length then
              if isDir i then w a b
              else 2 * minIncidentCost inst (L[i]'(Finset.mem_range.mp hi))
            else w a b
          | none => True := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have ha_lt : offset + i < 2 * k := by rcases hoff with rfl | rfl <;> omega
        dsimp only
        cases hb : mate.getD (offset + i) none with
        | none => trivial
        | some b =>
          have hok_b := hpm.1.2 (offset + i) ha_lt b hb
          have hcross := hno_bad_cross (offset + i) ha_lt b hb
          obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp (hall (L[i]'hi') (List.getElem_mem hi'))
          have hmu_eq : minIncidentCost inst (L[i]'hi') = inst.cost s(L[i]'hi', wb) := by
            unfold minIncidentCost; rw [hwb]
          unfold decodeEdgeAt
          rw [List.getElem?_eq_getElem hi', hb]
          dsimp only
          by_cases hbin : offset ≤ b ∧ b < offset + L.length
          · have hj : b - offset < L.length := by omega
            by_cases hdir : isDir i = true
            · have hcond : inst.graph.Adj (L[i]'hi') (L[b - offset]'hj) ∧
                  inst.cost s(L[i]'hi', L[b - offset]'hj) ≤
                    minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[b - offset]'hj) := by
                dsimp only [isDir] at hdir
                rw [List.getElem?_eq_getElem hi', hb] at hdir
                dsimp only at hdir
                split_ifs at hdir
                rw [List.getElem?_eq_getElem hj] at hdir
                simpa only [decide_eq_true_eq] using hdir
              simp only [hdir, ↓reduceIte]
              split_ifs
              rw [List.getElem?_eq_getElem hj]
              dsimp only
              split_ifs
              rcases hoff with rfl | rfl
              · simp only [zero_add, Nat.sub_zero] at hok_b hj hcond ⊢
                rw [show w i b = _ from edgeCoverMatchCost_LL inst L hok_b.2.1.symm hi' hj]
                simp only [hcond.1, ↓reduceIte]
                exact (min_eq_left hcond.2).symm
              · rw [show w (k + i) b = _ from
                  edgeCoverMatchCost_RR inst L hok_b.2.1.symm (by omega) (by omega)
                    hbin.1 (by omega)]
                have hs1 : k + i - k = i := by omega
                simp only [show L.length = k from rfl, hs1, hcond.1, ↓reduceIte]
                exact (min_eq_left hcond.2).symm
            · have hnc : ¬ (inst.graph.Adj (L[i]'hi') (L[b - offset]'hj) ∧
                  inst.cost s(L[i]'hi', L[b - offset]'hj) ≤
                    minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[b - offset]'hj)) := by
                intro hc; apply hdir
                dsimp only [isDir]
                rw [List.getElem?_eq_getElem hi', hb]
                dsimp only
                split_ifs
                rw [List.getElem?_eq_getElem hj]
                simpa only [decide_eq_true_eq] using hc
              have hdf : isDir i = false := Bool.eq_false_iff.mpr hdir
              simp only [hdf, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              rw [List.getElem?_eq_getElem hj]
              dsimp only
              split_ifs
              rw [hwb, Option.map_some]
              dsimp only
              rw [hmu_eq]
          · have hdir_f : isDir i = false := by
              dsimp only [isDir]; rw [List.getElem?_eq_getElem hi', hb]; dsimp only
              split_ifs; rfl
            simp only [hdir_f, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            rw [hwb, Option.map_some]
            dsimp only
            rw [← hmu_eq]
            rcases hoff with rfl | rfl
            · have hbeq : b = k + i := by
                rcases hcross with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              rw [hbeq]; simp only [zero_add]
              exact (edgeCoverMatchCost_cross inst L hi').symm
            · have hbeq : b = i := by
                rcases hcross with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
              rw [hbeq]
              rw [show w (k + i) i = w i (k + i) from edgeCoverMatchCost_symm inst L (k + i) i]
              exact (edgeCoverMatchCost_cross inst L hi').symm
      let σ (i : ℕ) : ℕ :=
        match mate.getD (offset + i) none with
        | some b => if offset ≤ b ∧ b < offset + L.length then b - offset else i
        | none => i
      have hσ_mem : ∀ i ∈ Finset.range k, σ i ∈ Finset.range k := by
        intro i hi; dsimp only [σ]
        cases mate.getD (offset + i) none with
        | none => exact hi
        | some b =>
          dsimp only
          split_ifs with h
          · exact Finset.mem_range.mpr (by omega)
          · exact hi
      have hσ_invol : ∀ i ∈ Finset.range k, σ (σ i) = i := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have ha_lt : offset + i < 2 * k := by rcases hoff with rfl | rfl <;> omega
        dsimp only [σ]
        cases hb : mate.getD (offset + i) none with
        | none => dsimp only; rw [hb]
        | some b =>
          dsimp only
          split_ifs with hbin
          · have hok_b := hpm.1.2 (offset + i) ha_lt b hb
            rw [show offset + (b - offset) = b by omega, hok_b.2.2]
            dsimp only
            have hbi' : offset ≤ offset + i ∧ offset + i < offset + L.length := by omega
            split_ifs; omega
          · rw [hb]; dsimp only; split_ifs; rfl
      let f_dec (i : ℕ) : ℤ :=
        match decodeEdgeAt inst L mate offset i with
        | some e => if isDir i then inst.cost e else 2 * inst.cost e
        | none => 0
      let g_w (i : ℕ) : ℤ :=
        match mate.getD (offset + i) none with
        | some b => w (offset + i) b
        | none => 0
      have hsum_σ_f : ∑ i ∈ Finset.range k, f_dec (σ i) = ∑ i ∈ Finset.range k, f_dec i :=
        Finset.sum_bij (fun i _ => σ i) hσ_mem
          (fun i₁ hi₁ i₂ hi₂ heq => by rw [← hσ_invol i₁ hi₁, ← hσ_invol i₂ hi₂, heq])
          (fun j hj => ⟨σ j, hσ_mem j hj, hσ_invol j hj⟩) (fun _ _ => rfl)
      have hsum_σ_g : ∑ i ∈ Finset.range k, g_w (σ i) = ∑ i ∈ Finset.range k, g_w i :=
        Finset.sum_bij (fun i _ => σ i) hσ_mem
          (fun i₁ hi₁ i₂ hi₂ heq => by rw [← hσ_invol i₁ hi₁, ← hσ_invol i₂ hi₂, heq])
          (fun j hj => ⟨σ j, hσ_mem j hj, hσ_invol j hj⟩) (fun _ _ => rfl)
      have hpair_eq : ∀ i ∈ Finset.range k, f_dec i + f_dec (σ i) = g_w i + g_w (σ i) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have ha_lt : offset + i < 2 * k := by rcases hoff with rfl | rfl <;> omega
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpm.2 (offset + i) ha_lt)
        have ht_i := hterm_pair i hi
        dsimp only at ht_i
        rw [hb] at ht_i
        dsimp only at ht_i
        by_cases hbin : offset ≤ b ∧ b < offset + L.length
        · set j := b - offset
          have hj_lt : j < L.length := by omega
          have hσi : σ i = j := by dsimp only [σ]; rw [hb]; dsimp only; split_ifs; rfl
          have hok_b := hpm.1.2 (offset + i) ha_lt b hb
          have hmj : mate.getD (offset + j) none = some (offset + i) := by
            rw [show offset + j = b by omega]; exact hok_b.2.2
          have ht_j := hterm_pair j (Finset.mem_range.mpr hj_lt)
          dsimp only at ht_j
          rw [hmj] at ht_j
          dsimp only at ht_j
          have hbin_j : offset ≤ offset + i ∧ offset + i < offset + L.length := by omega
          have hdir_sym : isDir j = isDir i := by
            dsimp only [isDir]
            rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj_lt, hb, hmj]
            dsimp only
            split_ifs
            rw [show offset + i - offset = i by omega, List.getElem?_eq_getElem hi',
              List.getElem?_eq_getElem hj_lt]
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨ha, hc⟩; exact ⟨ha.symm, by rw [Sym2.eq_swap, add_comm]; exact hc⟩
            · rintro ⟨ha, hc⟩; exact ⟨ha.symm, by rw [Sym2.eq_swap, add_comm]; exact hc⟩
          rw [hσi]
          change _ + _ = g_w i + g_w j
          have hfi : f_dec i = if isDir i = true then w (offset + i) b
              else 2 * minIncidentCost inst (L[i]'hi') := by
            dsimp only [f_dec]; rw [ht_i]; split_ifs <;> rfl
          have hfj : f_dec j = if isDir j = true then w (offset + j) (offset + i)
              else 2 * minIncidentCost inst (L[j]'hj_lt) := by
            dsimp only [f_dec]; rw [ht_j]; split_ifs <;> rfl
          have hgi : g_w i = w (offset + i) b := by dsimp only [g_w]; rw [hb]
          have hgj : g_w j = w (offset + j) (offset + i) := by dsimp only [g_w]; rw [hmj]
          rw [hfi, hfj, hgi, hgj, hdir_sym]
          by_cases hd : isDir i = true
          · simp only [hd, ↓reduceIte]
          · have hdf : isDir i = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            have hnc : ¬ (inst.graph.Adj (L[i]'hi') (L[j]'hj_lt) ∧
                inst.cost s(L[i]'hi', L[j]'hj_lt) ≤
                  minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[j]'hj_lt)) := by
              intro hc; apply hd; dsimp only [isDir]
              rw [List.getElem?_eq_getElem hi', hb]; dsimp only
              split_ifs
              rw [List.getElem?_eq_getElem hj_lt]
              simpa only [decide_eq_true_eq] using hc
            have hw_eq : w (offset + i) b =
                minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[j]'hj_lt) := by
              rcases hoff with rfl | rfl
              · simp only [zero_add] at hok_b hj_lt hnc ⊢
                rw [show w i b = _ from edgeCoverMatchCost_LL inst L hok_b.2.1.symm hi' hj_lt]
                have hjb : j = b := Nat.sub_zero b
                by_cases hadj : inst.graph.Adj (L[i]'hi') (L[b]'hj_lt)
                · simp only [hadj, ↓reduceIte]
                  have hgt : minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[b]'hj_lt) <
                      inst.cost s(L[i]'hi', L[b]'hj_lt) := by
                    by_contra hle; exact hnc ⟨hadj, not_lt.mp hle⟩
                  rw [min_eq_right (le_of_lt hgt)]; congr 2
                · simp only [hadj, ↓reduceIte]; rfl
              · rw [show w (k + i) b = _ from
                  edgeCoverMatchCost_RR inst L hok_b.2.1.symm (by omega) (by omega)
                    hbin.1 (by omega)]
                have hs1 : k + i - k = i := by omega
                simp only [show L.length = k from rfl, hs1]
                by_cases hadj : inst.graph.Adj (L[i]'hi') (L[b - k]'hj_lt)
                · simp only [hadj, ↓reduceIte]
                  have hgt :
                      minIncidentCost inst (L[i]'hi') + minIncidentCost inst (L[b - k]'hj_lt) <
                      inst.cost s(L[i]'hi', L[b - k]'hj_lt) := by
                    by_contra hle; exact hnc ⟨hadj, not_lt.mp hle⟩
                  rw [min_eq_right (le_of_lt hgt)]
                · simp only [hadj, ↓reduceIte]; rfl
            have hw_eq2 : w (offset + j) (offset + i) = w (offset + i) b := by
              rw [show offset + j = b by omega]; exact edgeCoverMatchCost_symm inst L b (offset + i)
            rw [hw_eq2, hw_eq]; ring
        · have hσi : σ i = i := by dsimp only [σ]; rw [hb]; dsimp only; split_ifs; rfl
          rw [hσi]
          have hfi : f_dec i = w (offset + i) b := by
            dsimp only [f_dec]; rw [ht_i]; split_ifs; rfl
          have hgi : g_w i = w (offset + i) b := by dsimp only [g_w]; rw [hb]
          rw [hfi, hgi]
      have hsum_eq : ∑ i ∈ Finset.range k, f_dec i = ∑ i ∈ Finset.range k, g_w i := by
        have h2 : ∑ i ∈ Finset.range k, (f_dec i + f_dec (σ i)) =
            ∑ i ∈ Finset.range k, (g_w i + g_w (σ i)) := Finset.sum_congr rfl hpair_eq
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_σ_f, hsum_σ_g] at h2
        linarith
      rw [list_sum_range_eq_finset_sum]
      exact hpart.trans (le_of_eq hsum_eq)
    exact ⟨hfH_valid, hfH_cov, hcost_bound⟩
  have hL := hhalf_props 0 (Or.inl rfl)
  have hR := hhalf_props k (Or.inr rfl)
  refine ⟨hL.1, hL.2.1, hR.1, hR.2.1, ?_⟩
  have hsplit : doubleMatchingCost (2 * k) w mate =
      ((List.range k).map fun i =>
        match mate.getD (0 + i) none with | some b => w (0 + i) b | none => 0).sum +
      ((List.range k).map fun i =>
        match mate.getD (k + i) none with | some b => w (k + i) b | none => 0).sum := by
    simp only [doubleMatchingCost_eq_sum]
    rw [show 2 * k = k + k by omega, List.range_add, List.map_append, List.sum_append,
      List.map_map]
    simp only [zero_add]
    rfl
  linarith [hL.2.2, hR.2.2]


end Papers.arxiv_2311_17010
