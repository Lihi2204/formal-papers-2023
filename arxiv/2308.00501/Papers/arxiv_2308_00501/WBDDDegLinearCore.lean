module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.FeedbackEdgeNum
public import Papers.arxiv_2308_00501.WBDDDegCSR
public import Papers.arxiv_2308_00501.WBDDRules

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Pure Linear-Time Worklist Kernel for Lemma 16 (`WBDDDegLinearCore`)

Defines the pure worklist state machine `WState` / `wStep` applying Rules 2–5
(`rr:wbdd_low_weight_rule`, `rr:wbdd_high_weight_rule`, `rr:wbdd_deg_0`, `rr:wbdd_deg_1`)
exhaustively, together with:
- `WInv`: loop invariant giving exact `HasWBDDSolution` equivalence, induced degree consistency,
  weight bounds, and worklist reducedness;
- `wInv_terminal`: reducedness, `HasWBDDSolution` equivalence, and `SimpleGraph.fesNum`
  monotonicity upon termination.

## Main definitions

* `Papers.«arxiv-2308.00501».WState`, `wInit`, `pushAliveNeighbors`, `findAliveNeighbor`, `wStep`
* `Papers.«arxiv-2308.00501».WInv`

## Main results

* `Papers.«arxiv-2308.00501».wInit_inv`, `wStep_inv`, `wInv_terminal`
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

/-! ### Pure worklist state machine and invariant for Rules 2–5 -/

/-- Pure state of the linear-time Rules 2–5 worklist kernel on `n` vertices. -/
structure WState (n : ℕ) where
  /-- Whether vertex `v` is still present in the reduced graph. -/
  alive : Fin n → Bool
  /-- Current degree of `v` in the induced subgraph on alive vertices (accurate on alive `v`). -/
  deg : Fin n → ℕ
  /-- Current vertex weights. -/
  wt : Fin n → ℕ
  /-- Remaining deletion budget. -/
  k : ℕ
  /-- Feasibility flag (`false` when budget `k = 0` cannot afford a forced deletion). -/
  ok : Bool
  /-- FIFO worklist of vertices to inspect. -/
  queue : List (Fin n)
  /-- Membership indicator for `queue`. -/
  inQ : Fin n → Bool

/-- Initial worklist state for `G : WBDDCSRInstance`. -/
def wInit (G : WBDDCSRInstance) : WState G.n where
  alive := fun _ => true
  deg := fun v => (G.adj v).length
  wt := G.weights
  k := G.k
  ok := true
  queue := List.finRange G.n
  inQ := fun _ => true

theorem wInit_alive (G : WBDDCSRInstance) (v : Fin G.n) :
    (wInit G).alive v = true := by unfold wInit; rfl
theorem wInit_deg (G : WBDDCSRInstance) (v : Fin G.n) :
    (wInit G).deg v = (G.adj v).length := by unfold wInit; rfl
theorem wInit_wt (G : WBDDCSRInstance) (v : Fin G.n) :
    (wInit G).wt v = G.weights v := by unfold wInit; rfl
theorem wInit_k (G : WBDDCSRInstance) : (wInit G).k = G.k := by unfold wInit; rfl
theorem wInit_ok (G : WBDDCSRInstance) : (wInit G).ok = true := by unfold wInit; rfl
theorem wInit_queue (G : WBDDCSRInstance) :
    (wInit G).queue = List.finRange G.n := by unfold wInit; rfl
theorem wInit_inQ (G : WBDDCSRInstance) (v : Fin G.n) :
    (wInit G).inQ v = true := by unfold wInit; rfl

/-- Scan `adjList`, decrementing `deg z` and pushing `z` onto `queue` if `alive z` and `!inQ z`. -/
def pushAliveNeighbors {n : ℕ} (adjList : List (Fin n)) (s : WState n) : WState n :=
  adjList.foldl (fun st z =>
    if st.alive z then
      let st1 := { st with deg := Function.update st.deg z (st.deg z - 1) }
      if st1.inQ z then st1
      else { st1 with inQ := Function.update st1.inQ z true, queue := st1.queue ++ [z] }
    else st) s

theorem pushAliveNeighbors_nil {n : ℕ} (s : WState n) :
    pushAliveNeighbors ([] : List (Fin n)) s = s := by
  cases s; unfold pushAliveNeighbors; rfl

theorem pushAliveNeighbors_cons {n : ℕ} (a : Fin n) (rest : List (Fin n)) (s : WState n) :
    pushAliveNeighbors (a :: rest) s =
      pushAliveNeighbors rest
        (if s.alive a then
          let st1 := { s with deg := Function.update s.deg a (s.deg a - 1) }
          if st1.inQ a then st1
          else { st1 with inQ := Function.update st1.inQ a true, queue := st1.queue ++ [a] }
        else s) := by
  unfold pushAliveNeighbors
  rfl

theorem pushAliveNeighbors_ok {n : ℕ} (l : List (Fin n)) (s : WState n) :
    (pushAliveNeighbors l s).ok = s.ok := by
  induction l generalizing s with
  | nil => rw [pushAliveNeighbors_nil]
  | cons a rest ih =>
    rw [pushAliveNeighbors_cons, ih]
    split_ifs
    · dsimp only; split_ifs <;> rfl
    · rfl

/-- Scan `adjList`, returning the last entry `z` with `alive z = true` (default `dflt`). -/
def findAliveNeighbor {n : ℕ} (adjList : List (Fin n)) (alive : Fin n → Bool)
    (dflt : Fin n) : Fin n :=
  adjList.foldl (fun acc z => if alive z then z else acc) dflt

theorem findAliveNeighbor_nil {n : ℕ} (alive : Fin n → Bool) (dflt : Fin n) :
    findAliveNeighbor ([] : List (Fin n)) alive dflt = dflt := by unfold findAliveNeighbor; rfl

theorem findAliveNeighbor_cons {n : ℕ} (a : Fin n) (rest : List (Fin n))
    (alive : Fin n → Bool) (dflt : Fin n) :
    findAliveNeighbor (a :: rest) alive dflt =
      findAliveNeighbor rest alive (if alive a then a else dflt) := by
  unfold findAliveNeighbor
  rfl

/-- Single worklist step matching `mainLoopBody` in `WBDDDegWordRAM.lean`. -/
def wStep (G : WBDDCSRInstance) (s : WState G.n) : WState G.n :=
  if s.ok = false then s
  else match s.queue with
  | [] => s
  | v :: q' =>
    let s1 := { s with queue := q' }
    if s1.alive v = false then s1
    else
      let s2 := { s1 with inQ := Function.update s1.inQ v false }
      let d := s2.deg v
      let wv0 := s2.wt v
      let wv := if d + wv0 < G.r then G.r - d else wv0
      let s3 := { s2 with wt := Function.update s2.wt v wv }
      if G.r < wv then
        if s3.k = 0 then { s3 with ok := false, queue := [] }
        else
          let s4 := { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
          pushAliveNeighbors (G.adj v) s4
      else if d = 0 then
        { s3 with alive := Function.update s3.alive v false }
      else if d = 1 then
        if wv < G.r then
          let u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
          let s4 := { s3 with alive := Function.update s3.alive v false }
          let s5 := { s4 with
            deg := Function.update s4.deg u (s4.deg u - 1),
            wt := Function.update s4.wt u (s4.wt u + 1) }
          if s5.inQ u then s5
          else { s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] }
        else
          if s3.k = 0 then { s3 with ok := false, queue := [] }
          else
            let u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
            let s4 := { s3 with alive := Function.update s3.alive v false }
            let s5 := { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
            pushAliveNeighbors (G.adj u) s5
      else s3

theorem wStep_eq_def (G : WBDDCSRInstance) (s : WState G.n) :
    wStep G s =
      if s.ok = false then s
      else match s.queue with
      | [] => s
      | v :: q' =>
        let s1 := { s with queue := q' }
        if s1.alive v = false then s1
        else
          let s2 := { s1 with inQ := Function.update s1.inQ v false }
          let d := s2.deg v
          let wv0 := s2.wt v
          let wv := if d + wv0 < G.r then G.r - d else wv0
          let s3 := { s2 with wt := Function.update s2.wt v wv }
          if G.r < wv then
            if s3.k = 0 then { s3 with ok := false, queue := [] }
            else
              let s4 := { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
              pushAliveNeighbors (G.adj v) s4
          else if d = 0 then
            { s3 with alive := Function.update s3.alive v false }
          else if d = 1 then
            if wv < G.r then
              let u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
              let s4 := { s3 with alive := Function.update s3.alive v false }
              let s5 := { s4 with
                deg := Function.update s4.deg u (s4.deg u - 1),
                wt := Function.update s4.wt u (s4.wt u + 1) }
              if s5.inQ u then s5
              else { s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] }
            else
              if s3.k = 0 then { s3 with ok := false, queue := [] }
              else
                let u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
                let s4 := { s3 with alive := Function.update s3.alive v false }
                let s5 := { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
                pushAliveNeighbors (G.adj u) s5
          else s3 := by
  unfold wStep
  rfl

/-- Loop invariant for `WState` on `G`. -/
def WInv (G : WBDDCSRInstance) (s : WState G.n) : Prop :=
  s.k ≤ G.k ∧
  (∀ v : Fin G.n, s.alive v = true → s.deg v = ((G.adj v).filter fun u => s.alive u).length) ∧
  (∀ v : Fin G.n, s.deg v ≤ (G.adj v).length) ∧
  (∀ v : Fin G.n, s.wt v ≤ max (G.weights v) G.r +
    ((G.adj v).filter fun u => !s.alive u).length) ∧
  s.queue.Nodup ∧
  (s.ok = true → ∀ v : Fin G.n, s.alive v = true → s.inQ v = decide (v ∈ s.queue)) ∧
  (s.ok = true → ∀ v : Fin G.n, s.alive v = true → s.inQ v = false →
    G.r ≤ s.deg v + s.wt v ∧ s.wt v ≤ G.r ∧ 2 ≤ s.deg v) ∧
  ((s.ok = true ∧
      HasWBDDSolution (G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true})
        G.r s.k (fun v => s.wt v.1)) ↔
    HasWBDDSolution G.toSimpleGraph G.r G.k G.weights)

theorem WInv_iff (G : WBDDCSRInstance) (s : WState G.n) :
    WInv G s ↔
      s.k ≤ G.k ∧
      (∀ v : Fin G.n, s.alive v = true →
        s.deg v = ((G.adj v).filter fun u => s.alive u).length) ∧
      (∀ v : Fin G.n, s.deg v ≤ (G.adj v).length) ∧
      (∀ v : Fin G.n, s.wt v ≤ max (G.weights v) G.r +
        ((G.adj v).filter fun u => !s.alive u).length) ∧
      s.queue.Nodup ∧
      (s.ok = true → ∀ v : Fin G.n, s.alive v = true → s.inQ v = decide (v ∈ s.queue)) ∧
      (s.ok = true → ∀ v : Fin G.n, s.alive v = true → s.inQ v = false →
        G.r ≤ s.deg v + s.wt v ∧ s.wt v ≤ G.r ∧ 2 ≤ s.deg v) ∧
      ((s.ok = true ∧
          HasWBDDSolution (G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true})
            G.r s.k (fun v => s.wt v.1)) ↔
        HasWBDDSolution G.toSimpleGraph G.r G.k G.weights) := by
  cases s; unfold WInv; rfl

/-! ### Helper lemmas for induced degrees, `pushAliveNeighbors`, and `findAliveNeighbor` -/

private lemma induce_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (v : {x : V // x ∈ S}) :
    (G.induce S).degree v =
      (Finset.univ.filter fun u : V => G.Adj v.1 u ∧ u ∈ S).card := by
  classical
  rw [← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu, u.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨⟨u, hu.2⟩, by simpa [mem_neighborFinset] using hu.1, rfl⟩

private lemma filter_adj_length_eq_card (G : WBDDCSRInstance) (alive : Fin G.n → Bool)
    (v : Fin G.n) :
    ((G.adj v).filter fun u => alive u).length =
      (Finset.univ.filter fun u : Fin G.n => G.toSimpleGraph.Adj v u ∧ alive u = true).card := by
  have hnd : ((G.adj v).filter fun u => alive u).Nodup := (G.adj_nodup v).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext u
  simp [WBDDCSRInstance.toSimpleGraph_adj]

theorem induced_degree_eq (G : WBDDCSRInstance) (alive : Fin G.n → Bool)
    (v : {x : Fin G.n // alive x = true}) :
    ((G.adj v.1).filter fun u => alive u).length =
      (G.toSimpleGraph.induce {x : Fin G.n | alive x = true}).degree v := by
  classical
  rw [filter_adj_length_eq_card G alive v.1]
  exact (induce_degree_eq G.toSimpleGraph {x : Fin G.n | alive x = true} v).symm

lemma findAliveNeighbor_spec {n : ℕ} :
    ∀ (l : List (Fin n)) (alive : Fin n → Bool) (dflt : Fin n),
      l.Nodup →
      (l.filter fun z => alive z).length = 1 →
      let u := findAliveNeighbor l alive dflt
      u ∈ l ∧ alive u = true ∧ (∀ z ∈ l, alive z = true → z = u) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp at h
  | cons x xs ih =>
    intro alive dflt hnd hlen
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons] at hlen
    by_cases hx : alive x = true
    · simp only [hx, ↓reduceIte, List.length_cons] at hlen
      have hxs0 : (xs.filter fun z => alive z).length = 0 := by omega
      have hxs_none : ∀ z ∈ xs, alive z = false := by
        intro z hz
        by_contra hza
        have hza' : alive z = true := Bool.eq_true_of_not_eq_false hza
        have hmem : z ∈ xs.filter fun z => alive z := List.mem_filter.mpr ⟨hz, hza'⟩
        have hpos := List.length_pos_of_mem hmem
        omega
      have hfold : ∀ (ys : List (Fin n)) (acc : Fin n),
          (∀ z ∈ ys, alive z = false) →
          ys.foldl (fun a z => if alive z then z else a) acc = acc := by
        intro ys
        induction ys with
        | nil => intro acc _; rfl
        | cons y ys' ih' =>
          intro acc hys
          simp only [List.foldl_cons, hys y (by simp), Bool.false_eq_true, ↓reduceIte]
          exact ih' acc fun z hz => hys z (by simp [hz])
      have hu : findAliveNeighbor (x :: xs) alive dflt = x := by
        simp only [findAliveNeighbor, List.foldl_cons, hx, ↓reduceIte]
        exact hfold xs x hxs_none
      rw [hu]
      refine ⟨by simp, hx, fun z hz hza => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exfalso; have := hxs_none z hz; simp_all
    · have hxf : alive x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hlen
      have hu : findAliveNeighbor (x :: xs) alive dflt = findAliveNeighbor xs alive dflt := by
        simp [findAliveNeighbor, List.foldl_cons, hxf]
      rw [hu]
      obtain ⟨hmem, hal, huniq⟩ := ih alive dflt hnd.2 hlen
      refine ⟨by simp [hmem], hal, fun z hz hza => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · simp_all
      · exact huniq z hz hza

lemma pushAliveNeighbors_nodup_and_mem {n : ℕ} (l : List (Fin n)) (s : WState n) :
    s.queue.Nodup → (∀ v, s.alive v = true → s.inQ v = decide (v ∈ s.queue)) →
    let s' := pushAliveNeighbors l s
    s'.queue.Nodup ∧ (∀ v, s'.alive v = true → s'.inQ v = decide (v ∈ s'.queue)) ∧
    (∀ v, s'.alive v = s.alive v) ∧ (s'.ok = s.ok) ∧ (s'.k = s.k) ∧ (s'.wt = s.wt) ∧
    (∀ v, s.inQ v = true → s'.inQ v = true) ∧
    (∀ v ∈ l, s.alive v = true → s'.inQ v = true) ∧
    (s'.queue.length ≤ s.queue.length + l.length) := by
  induction l generalizing s with
  | nil =>
    intro hnd hinQ
    dsimp only [pushAliveNeighbors, List.foldl_nil]
    exact ⟨hnd, hinQ, fun _ => rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => by simp at h,
      by simp⟩
  | cons x xs ih =>
    intro hnd hinQ
    simp only [pushAliveNeighbors, List.foldl_cons] at ih ⊢
    by_cases hal : s.alive x = true
    · simp only [hal, ↓reduceIte]
      set s1 : WState n := { s with deg := Function.update s.deg x (s.deg x - 1) }
      have hnd1 : s1.queue.Nodup := hnd
      have hinQ1 : ∀ v, s1.alive v = true → s1.inQ v = decide (v ∈ s1.queue) := hinQ
      by_cases hq : s1.inQ x = true
      · have hq' : s.inQ x = true := hq
        simp only [hq', ↓reduceIte]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih s1 hnd1 hinQ1
        dsimp only [s1] at a9
        refine ⟨a1, a2, fun v => (a3 v), a4, a5, a6, a7, fun v hv hva => ?_, by
          simp only [List.length_cons]; exact a9.trans (by omega)⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact a7 v hq
        · exact a8 v hv hva
      · have hqf : s1.inQ x = false := Bool.eq_false_iff.mpr hq
        have hqf' : s.inQ x = false := hqf
        simp only [hqf', Bool.false_eq_true, ↓reduceIte]
        set s2 : WState n :=
          { s1 with inQ := Function.update s1.inQ x true, queue := s1.queue ++ [x] }
        have hxnot : x ∉ s1.queue := by
          have := hinQ1 x hal
          rw [hqf] at this
          simpa using this.symm
        have hnd2 : s2.queue.Nodup :=
          List.nodup_append.mpr ⟨hnd1, List.nodup_singleton x, fun a ha b hb hab => by
            subst hab; simp only [List.mem_singleton] at hb; subst hb; exact hxnot ha⟩
        have hinQ2 : ∀ v, s2.alive v = true → s2.inQ v = decide (v ∈ s2.queue) := fun v hval => by
          dsimp [s2]
          by_cases hvx : v = x
          · subst hvx; simp
          · simp [hinQ1 v hval, hvx]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih s2 hnd2 hinQ2
        refine ⟨a1, a2, fun v => (a3 v), a4, a5, a6, fun v hv => a7 v (by
          dsimp [s2]
          by_cases hvx : v = x
          · subst hvx; simp
          · rw [Function.update_of_ne hvx]; exact hv), fun v hv hva => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact a7 v (by simp [s2])
          · exact a8 v hv hva
        · have hlen2 : s2.queue.length = s.queue.length + 1 := by
            simp [s2, s1]
          simp only [List.length_cons]
          omega
    · have half : s.alive x = false := Bool.eq_false_iff.mpr hal
      simp only [half, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih s hnd hinQ
      refine ⟨a1, a2, a3, a4, a5, a6, a7, fun v hv hva => ?_, by
        simp only [List.length_cons]; exact a9.trans (by omega)⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · simp_all
      · exact a8 v hv hva

private lemma pushAliveNeighbors_deg {n : ℕ} :
    ∀ (l : List (Fin n)) (s : WState n), l.Nodup →
      ∀ z : Fin n,
        (pushAliveNeighbors l s).deg z =
          if s.alive z = true ∧ z ∈ l then s.deg z - 1 else s.deg z := by
  intro l
  induction l with
  | nil => intro s _ z; simp [pushAliveNeighbors]
  | cons x xs ih =>
    intro s hnd z
    simp only [List.nodup_cons] at hnd
    have hcons : pushAliveNeighbors (x :: xs) s =
        pushAliveNeighbors xs
          (if s.alive x then
            let st1 := { s with deg := Function.update s.deg x (s.deg x - 1) }
            if st1.inQ x then st1
            else { st1 with inQ := Function.update st1.inQ x true, queue := st1.queue ++ [x] }
          else s) := by
      simp [pushAliveNeighbors, List.foldl_cons]
    rw [hcons]
    by_cases hal : s.alive x = true
    · simp only [hal, ↓reduceIte]
      set s1 : WState n := { s with deg := Function.update s.deg x (s.deg x - 1) }
      set s2 : WState n :=
        if s1.inQ x then s1
        else { s1 with inQ := Function.update s1.inQ x true, queue := s1.queue ++ [x] }
      have hs2_al : s2.alive = s.alive := by dsimp [s2]; split_ifs <;> rfl
      have hs2_deg : s2.deg = s1.deg := by dsimp [s2]; split_ifs <;> rfl
      rw [ih s2 hnd.2 z, hs2_al, hs2_deg]
      by_cases hzx : z = x
      · subst hzx; simp [hal, hnd.1, s1]
      · simp [hzx, s1]
    · have half : s.alive x = false := Bool.eq_false_iff.mpr hal
      simp only [half, Bool.false_eq_true, ↓reduceIte]
      rw [ih s hnd.2 z]
      by_cases hzx : z = x
      · subst hzx; simp [half]
      · simp [hzx]

private lemma filter_update_false_length {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (alive : Fin n → Bool) (v : Fin n) (hv_alive : alive v = true) :
    (l.filter fun u => (Function.update alive v false) u).length =
      if v ∈ l then (l.filter fun u => alive u).length - 1
      else (l.filter fun u => alive u).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    have ih' := ih hl.2
    by_cases hxv : x = v
    · subst hxv
      have hnot : x ∉ xs := hl.1
      have hxs : (xs.filter fun u => Function.update alive x false u) =
          xs.filter fun u => alive u := by
        refine List.filter_congr fun u hu => ?_
        have hux : u ≠ x := fun h => hnot (h ▸ hu)
        simp [Function.update_of_ne hux]
      simp [hv_alive, hxs]
    · have hup : Function.update alive v false x = alive x :=
        Function.update_of_ne hxv false alive
      simp only [List.filter_cons, List.mem_cons, hup]
      by_cases hax : alive x = true
      · simp only [hax, ↓reduceIte, List.length_cons, ih']
        by_cases hvin : v ∈ xs
        · have hpos : 0 < (xs.filter fun u => alive u).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hvin, hv_alive⟩)
          simp only [hvin, ↓reduceIte, or_true]
          omega
        · simp [hvin, Ne.symm hxv]
      · have haxf : alive x = false := Bool.eq_false_iff.mpr hax
        simp only [haxf, Bool.false_eq_true, ↓reduceIte, ih']
        by_cases hvin : v ∈ xs
        · simp [hvin]
        · simp [hvin, Ne.symm hxv]

private lemma filter_not_update_false_length {n : ℕ} (l : List (Fin n))
    (alive : Fin n → Bool) (v : Fin n) (hv_alive : alive v = true) :
    (l.filter fun u => !(Function.update alive v false) u).length =
      (l.filter fun u => !alive u).length + (l.filter fun u => decide (u = v)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxv : x = v
    · subst hxv
      simp [hv_alive, ih]
      omega
    · have hup : Function.update alive v false x = alive x :=
        Function.update_of_ne hxv false alive
      simp only [List.filter_cons, hup, decide_eq_true_eq, hxv, ↓reduceIte]
      by_cases hax : alive x = true
      · simp [hax, ih]
      · simp [hax, ih]; omega

private lemma filter_not_update_false_ge {n : ℕ} (l : List (Fin n))
    (alive : Fin n → Bool) (v : Fin n) :
    (l.filter fun u => !alive u).length ≤
      (l.filter fun u => !(Function.update alive v false) u).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxv : x = v
    · subst hxv
      simp only [List.filter_cons, Function.update_self, Bool.not_false, ↓reduceIte]
      by_cases hax : alive x = true <;> simp [hax] <;> omega
    · simp only [List.filter_cons, Function.update_of_ne hxv]
      by_cases hax : alive x = true <;> simp [hax] <;> omega

private lemma filter_eq_length_pos_of_mem {n : ℕ} {l : List (Fin n)} {v : Fin n} (hv : v ∈ l) :
    1 ≤ (l.filter fun u => decide (u = v)).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hv, by simp⟩)

/-! ### Graph isomorphism lemmas for induced vertex deletion -/

private def induceUpdateFalseIso (G : WBDDCSRInstance) (alive : Fin G.n → Bool)
    (v : {x : Fin G.n // alive x = true}) :
    (G.toSimpleGraph.induce {x : Fin G.n | Function.update alive v.1 false x = true}) ≃g
    ((G.toSimpleGraph.induce {x : Fin G.n | alive x = true}).induce ({v}ᶜ : Set _)) where
  toFun u := ⟨⟨u.1, by
    have hu : Function.update alive v.1 false u.1 = true := u.2
    by_cases huv : u.1 = v.1
    · rw [huv, Function.update_self] at hu; cases hu
    · rw [Function.update_of_ne huv] at hu; exact hu⟩, fun h => by
    have hu : Function.update alive v.1 false u.1 = true := u.2
    have huv : u.1 = v.1 := congrArg Subtype.val h
    rw [huv, Function.update_self] at hu; cases hu⟩
  invFun u := ⟨u.1.1, by
    have huv : u.1.1 ≠ v.1 := fun h => u.2 (Subtype.ext h)
    simpa [Function.update_of_ne huv] using u.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceUpdateTwoFalseIso (G : WBDDCSRInstance) (alive : Fin G.n → Bool)
    (v u : {x : Fin G.n // alive x = true}) :
    (G.toSimpleGraph.induce
      {x : Fin G.n | Function.update (Function.update alive v.1 false) u.1 false x = true}) ≃g
    ((G.toSimpleGraph.induce {x : Fin G.n | alive x = true}).induce ({v, u}ᶜ : Set _)) where
  toFun z := ⟨⟨z.1, by
    have hz : Function.update (Function.update alive v.1 false) u.1 false z.1 = true := z.2
    by_cases hzu : z.1 = u.1
    · rw [hzu, Function.update_self] at hz; cases hz
    · rw [Function.update_of_ne hzu] at hz
      by_cases hzv : z.1 = v.1
      · rw [hzv, Function.update_self] at hz; cases hz
      · rw [Function.update_of_ne hzv] at hz; exact hz⟩, by
    intro h
    have hz : Function.update (Function.update alive v.1 false) u.1 false z.1 = true := z.2
    rcases h with h | h
    · have hzv : z.1 = v.1 := congrArg Subtype.val h
      by_cases hzu : z.1 = u.1
      · rw [hzu, Function.update_self] at hz; cases hz
      · rw [Function.update_of_ne hzu, hzv, Function.update_self] at hz; cases hz
    · have hzu : z.1 = u.1 := congrArg Subtype.val h
      rw [hzu, Function.update_self] at hz; cases hz⟩
  invFun z := ⟨z.1.1, by
    have hzv : z.1.1 ≠ v.1 := fun h => z.2 (Or.inl (Subtype.ext h))
    have hzu : z.1.1 ≠ u.1 := fun h => z.2 (Or.inr (Subtype.ext h))
    simpa [Function.update_of_ne hzu, Function.update_of_ne hzv] using z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ### Invariant preservation and terminal theorem -/

theorem wInit_inv (G : WBDDCSRInstance) : WInv G (wInit G) := by
  refine ⟨le_rfl, fun v _ => by simp [wInit], fun v => by simp [wInit],
    fun v => by simp [wInit], List.nodup_finRange G.n, fun _ v _ => by simp [wInit],
    fun _ v _ h => by simp [wInit] at h, ?_⟩
  let iso : G.toSimpleGraph.induce {v : Fin G.n | (wInit G).alive v = true} ≃g G.toSimpleGraph :=
    { toFun := fun v => v.1
      invFun := fun v => ⟨v, by simp [wInit]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heq : HasWBDDSolution (G.toSimpleGraph.induce {v : Fin G.n | (wInit G).alive v = true})
      G.r G.k (fun v => (wInit G).wt v.1) ↔ HasWBDDSolution G.toSimpleGraph G.r G.k G.weights :=
    hasWBDDSolution_iso_iff iso fun _ => rfl
  simpa [wInit] using heq

lemma s2_inQ_eq {n : ℕ} {q' : List (Fin n)} {v : Fin n}
    {inQ alive : Fin n → Bool} {ok : Bool}
    (hok : ok = true) (hv_not_q' : v ∉ q')
    (hinQ : ok = true → ∀ z : Fin n, alive z = true → inQ z = decide (z ∈ v :: q')) :
    ∀ z : Fin n, alive z = true →
      Function.update inQ v false z = decide (z ∈ q') := by
  intro z hzal
  by_cases hzv : z = v
  · subst hzv; simp [hv_not_q']
  · simp [hinQ hok z hzal, hzv]

lemma alive_of_update_false {n : ℕ} {al : Fin n → Bool} {v z : Fin n}
    (h : Function.update al v false z = true) : al z = true := by
  by_cases hzv : z = v
  · subst hzv; simp at h
  · simpa [Function.update_of_ne hzv] using h

theorem wStep_inv (G : WBDDCSRInstance) {s : WState G.n} (hs : WInv G s) :
    WInv G (wStep G s) := by
  rcases hs with ⟨hk, hdeg, hdeg_le, hwt, hnd, hinQ, hred, hsol⟩
  unfold wStep
  by_cases hok : s.ok = false
  · simp only [hok, ↓reduceIte]; exact ⟨hk, hdeg, hdeg_le, hwt, hnd, hinQ, hred, hsol⟩
  have hok_t : s.ok = true := Bool.eq_true_of_not_eq_false hok
  simp only [eq_false hok, ite_false]
  cases hq : s.queue with
  | nil => exact ⟨hk, hdeg, hdeg_le, hwt, hnd, hinQ, hred, hsol⟩
  | cons v q' =>
    dsimp only
    rw [hq] at hnd
    have hnd_q' : q'.Nodup := (List.nodup_cons.mp hnd).2
    have hv_not_q' : v ∉ q' := (List.nodup_cons.mp hnd).1
    have hinQ_t : ∀ z : Fin G.n, s.alive z = true → s.inQ z = decide (z ∈ v :: q') := by
      intro z hzal
      simpa [hq] using hinQ hok_t z hzal
    set s1 : WState G.n := { s with queue := q' }
    by_cases hval : s1.alive v = false
    · have hvals : s.alive v = false := hval
      simp only [hvals, ↓reduceIte]
      refine ⟨hk, hdeg, hdeg_le, hwt, hnd_q', fun _ z hzal => ?_, fun _ z hzal hzinQ => ?_, ?_⟩
      · have hzv : z ≠ v := fun h => by
          rw [h] at hzal
          have hv_t : s.alive v = true := hzal
          rw [hvals] at hv_t
          cases hv_t
        have hzal' : s.alive z = true := hzal
        simpa [s1, hzv] using hinQ_t z hzal'
      · have hzv : z ≠ v := fun h => by
          rw [h] at hzal
          have hv_t : s.alive v = true := hzal
          rw [hvals] at hv_t
          cases hv_t
        have hzs : s.inQ z = false := hzinQ
        exact hred hok_t z hzal hzs
      · simpa [s1] using hsol
    have hval_t : s.alive v = true := Bool.eq_true_of_not_eq_false hval
    simp only [hval_t, Bool.true_eq_false, ↓reduceIte]
    set s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
    have hs2_inQ : ∀ z, s2.alive z = true → s2.inQ z = decide (z ∈ s2.queue) :=
      s2_inQ_eq hok_t hv_not_q' (fun _ z hzal => hinQ_t z hzal)
    set d := s2.deg v
    set wv0 := s2.wt v
    set wv := if d + wv0 < G.r then G.r - d else wv0
    set s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
    have hd_eq : d = ((G.adj v).filter fun u => s.alive u).length := hdeg v hval_t
    have hG'_deg : d = (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).degree
        ⟨v, hval_t⟩ := by
      rw [hd_eq]; exact induced_degree_eq G s.alive ⟨v, hval_t⟩
    have hwv_ge : G.r ≤ d + wv := by dsimp [wv]; split_ifs <;> omega
    have hs3_wt : ∀ z : Fin G.n,
        s3.wt z ≤ max (G.weights z) G.r + ((G.adj z).filter fun u => !s.alive u).length := by
      intro z
      by_cases hzv : z = v
      · subst hzv
        dsimp [s3, s2, s1]
        rw [Function.update_self]
        dsimp [wv]
        split_ifs
        · exact le_trans (Nat.sub_le _ _) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
        · exact hwt z
      · simpa [s3, s2, s1, Function.update_of_ne hzv] using hwt z
    have hs3_sol :
        (s3.ok = true ∧ HasWBDDSolution (G.toSimpleGraph.induce {x : Fin G.n | s3.alive x = true})
          G.r s3.k (fun z => s3.wt z.1)) ↔
        HasWBDDSolution G.toSimpleGraph G.r G.k G.weights := by
      rw [← hsol]
      have hsame : s3.ok = s.ok ∧ s3.k = s.k := ⟨rfl, rfl⟩
      have hsame_al : (fun x => s3.alive x = true) = (fun x => s.alive x = true) := rfl
      simp only [hsame.1, hsame.2]
      refine and_congr_right fun _ => ?_
      change HasWBDDSolution (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
        G.r s.k (fun z => s3.wt z.1) ↔ _
      by_cases hlt : d + wv0 < G.r
      · have hwv_eq : wv = G.r - d := by simp [wv, hlt]
        rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
        refine exists_congr fun S => ?_
        have hrule2 := rule2_wbdd_low_weight
          (G := G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
          (r := G.r) (k := s.k) (w := fun z => s.wt z.1) (v := ⟨v, hval_t⟩) (c := G.r - d)
          (by rw [← hG'_deg]; exact hlt.le) (by rw [← hG'_deg]; omega) S
        refine (iff_of_eq (congrArg
          (fun fn => IsWBDDSolution (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
            G.r s.k fn S) ?_)).trans hrule2.symm
        funext z
        by_cases hzv : z.1 = v
        · have hzsub : z = ⟨v, hval_t⟩ := Subtype.ext hzv
          subst hzsub
          simp [s3, s2, s1, hwv_eq]
        · have hne : z ≠ ⟨v, hval_t⟩ := fun h => hzv (congrArg Subtype.val h)
          simp [s3, s2, s1, Function.update_of_ne hne, Function.update_of_ne hzv]
      · have hwv_eq : wv = wv0 := by simp [wv, hlt]
        have heq : (fun z : {x : Fin G.n | s.alive x = true} => s3.wt z.1) =
            (fun z => s.wt z.1) := by
          funext z
          by_cases hzv : z.1 = v
          · simp [s3, s2, s1, hzv, hwv_eq, wv0]
          · simp [s3, s2, s1, Function.update_of_ne hzv]
        rw [heq]
    by_cases hw_hi : G.r < wv
    · -- Rule 3
      simp only [hw_hi, ↓reduceIte]
      by_cases hk0 : s3.k = 0
      · have hk0' : s.k = 0 := hk0
        simp only [hk0', ↓reduceIte]
        have hno : ¬ HasWBDDSolution
            (G.toSimpleGraph.induce {x : Fin G.n | s3.alive x = true})
            G.r 0 (fun z => s3.wt z.1) :=
          rule3_wbdd_high_weight_zero (v := ⟨v, hval_t⟩) (by simpa [s3, s2, s1] using hw_hi)
        have hnoG : ¬ HasWBDDSolution G.toSimpleGraph G.r G.k G.weights := by
          rw [← hs3_sol]
          rintro ⟨_, h⟩
          exact hno (by simpa [hk0] using h)
        refine ⟨Nat.zero_le G.k, hdeg, hdeg_le, hs3_wt, List.nodup_nil,
          (fun hf => by cases hf), (fun hf => by cases hf),
          ⟨(fun ⟨hf, _⟩ => by cases hf), fun h => (hnoG h).elim⟩⟩
      · have hk_pos : 1 ≤ s3.k := Nat.one_le_iff_ne_zero.mpr hk0
        have hk0' : s.k ≠ 0 := hk0
        simp only [hk0', ↓reduceIte]
        set s4 : WState G.n :=
          { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
        change WInv G (pushAliveNeighbors (G.adj v) s4)
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, _⟩ :=
          pushAliveNeighbors_nodup_and_mem (G.adj v) s4 hnd_q'
            (fun z hz => hs2_inQ z (alive_of_update_false hz))
        refine ⟨by rw [p5]; exact Nat.le_trans (Nat.sub_le _ _) hk,
          fun z hzal => ?_, fun z => ?_, fun z => ?_,
          p1, fun _ z hzal => p2 z hzal, fun _ z hzal hzinQ => ?_, ?_⟩
        · have hzal' : s.alive z = true := by
            rw [p3 z] at hzal
            by_cases hzv : z = v
            · subst hzv; simp [s4] at hzal
            · simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
          rw [pushAliveNeighbors_deg (G.adj v) s4 (G.adj_nodup v) z]
          simp_rw [p3]
          have hup : ((G.adj z).filter fun u => s4.alive u).length =
              if v ∈ G.adj z then ((G.adj z).filter fun u => s.alive u).length - 1
              else ((G.adj z).filter fun u => s.alive u).length :=
            filter_update_false_length (G.adj z) (G.adj_nodup z) s.alive v hval_t
          rw [hup, ← hdeg z hzal']
          have hsym : z ∈ G.adj v ↔ v ∈ G.adj z := G.adj_symm v z
          by_cases hzv : z ∈ G.adj v
          · have hvz : v ∈ G.adj z := hsym.mp hzv
            have hs4z : s4.alive z = true := (p3 z) ▸ hzal
            simp only [hzv, hvz, hs4z, and_self, ↓reduceIte]
            rfl
          · have hvz : v ∉ G.adj z := fun h => hzv (hsym.mpr h)
            simp only [hzv, hvz, and_false, ↓reduceIte]
            rfl
        · rw [pushAliveNeighbors_deg (G.adj v) s4 (G.adj_nodup v) z]
          split_ifs
          · exact le_trans (Nat.sub_le _ _) (hdeg_le z)
          · exact hdeg_le z
        · rw [p6]
          simp_rw [p3]
          exact (hs3_wt z).trans (Nat.add_le_add_left
            (filter_not_update_false_ge (G.adj z) s.alive v) _)
        · have hzal' : s.alive z = true := by
            rw [p3 z] at hzal
            by_cases hzv : z = v
            · subst hzv; simp [s4] at hzal
            · simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
          have hzn_adj : z ∉ G.adj v := fun hmem => by
            have := p8 z hmem (by
              have hzv : z ≠ v := fun h => by subst h; exact G.adj_irrefl z hmem
              simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal')
            rw [this] at hzinQ; cases hzinQ
          have hzv : z ≠ v := fun h => by
            subst h; rw [p3 z] at hzal; simp [s4] at hzal
          have hsinQ : s.inQ z = false := by
            by_contra hcon
            have hcon' : s.inQ z = true := Bool.eq_true_of_not_eq_false hcon
            have hmemv : z ∈ v :: q' := of_decide_eq_true ((hinQ_t z hzal').symm.trans hcon')
            have hmemq : z ∈ q' := by
              rcases List.mem_cons.mp hmemv with rfl | hz
              · exact (hzv rfl).elim
              · exact hz
            have hs4inQ : s4.inQ z = true := by
              rw [hs2_inQ z (by simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal')]
              simp [s2, s1, hmemq]
            have := p7 z hs4inQ
            rw [this] at hzinQ; cases hzinQ
          have hredz := hred hok_t z hzal' hsinQ
          have hs4deg : (pushAliveNeighbors (G.adj v) s4).deg z = s.deg z := by
            rw [pushAliveNeighbors_deg (G.adj v) s4 (G.adj_nodup v) z]
            simp [hzn_adj, s4, s3, s2, s1]
          have hs4wt : (pushAliveNeighbors (G.adj v) s4).wt z = s.wt z := by
            rw [p6]; simp [s4, s3, s2, s1, Function.update_of_ne hzv]
          rw [hs4deg, hs4wt]
          exact hredz
        · rw [← hs3_sol]
          simp only [p4, p5, p6, show s4.ok = true from hok_t,
            show s3.ok = true from hok_t, true_and]
          let hiso1 :
              (G.toSimpleGraph.induce
                {x : Fin G.n | (pushAliveNeighbors (G.adj v) s4).alive x = true}) ≃g
              (G.toSimpleGraph.induce
                {x : Fin G.n | Function.update s.alive v false x = true}) :=
            { toFun := fun z => ⟨z.1, by
                have h : (pushAliveNeighbors (G.adj v) s4).alive z.1 = true := z.2
                rw [p3 z.1] at h; exact h⟩
              invFun := fun z => ⟨z.1, by
                change (pushAliveNeighbors (G.adj v) s4).alive z.1 = true
                rw [p3 z.1]; exact z.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          have heq1 : HasWBDDSolution
              (G.toSimpleGraph.induce
                {x : Fin G.n | (pushAliveNeighbors (G.adj v) s4).alive x = true})
              G.r s4.k (fun z => s4.wt z.1) ↔
              HasWBDDSolution
                (G.toSimpleGraph.induce {x : Fin G.n | Function.update s.alive v false x = true})
                G.r (s3.k - 1) (fun z => s3.wt z.1) :=
            hasWBDDSolution_iso_iff hiso1 fun _ => rfl
          rw [heq1]
          let hiso := induceUpdateFalseIso G s.alive ⟨v, hval_t⟩
          have hrule3 := rule3_wbdd_high_weight
            (G := G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
            (r := G.r) (k := s3.k) (w := fun z => s3.wt z.1) (v := ⟨v, hval_t⟩)
            (by simpa [s3, s2, s1] using hw_hi) hk_pos
          have heq2 : HasWBDDSolution
              (G.toSimpleGraph.induce {x : Fin G.n | Function.update s.alive v false x = true})
              G.r (s3.k - 1) (fun z => s3.wt z.1) ↔
              HasWBDDSolution
                ((G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).induce ({⟨v, hval_t⟩}ᶜ))
                G.r (s3.k - 1) (fun z => s3.wt z.1.1) :=
            hasWBDDSolution_iso_iff hiso fun _ => rfl
          rw [heq2, ← hrule3]
    have hw_le : wv ≤ G.r := Nat.le_of_not_lt hw_hi
    simp only [hw_hi, ↓reduceIte]
    by_cases hd0 : d = 0
    · -- Rule 4
      simp only [hd0, ↓reduceIte]
      set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
      change WInv G s4
      have hno_alive_nbr : ∀ z ∈ G.adj v, s.alive z = false := by
        intro z hz
        by_contra hza
        have hza' : s.alive z = true := Bool.eq_true_of_not_eq_false hza
        have hpos : 0 < ((G.adj v).filter fun u => s.alive u).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hz, hza'⟩)
        omega
      refine ⟨hk, fun z hzal => ?_, hdeg_le, fun z => ?_, hnd_q',
        fun _ z hzal => hs2_inQ z (alive_of_update_false hzal),
        fun _ z hzal hzinQ => ?_, ?_⟩
      · have hzv : z ≠ v := fun h => by subst h; simp [s4] at hzal
        have hzal' : s.alive z = true := by
          simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
        have hvnot : v ∉ G.adj z := fun hvz => by
          have := hno_alive_nbr z ((G.adj_symm v z).mpr hvz)
          simp [hzal'] at this
        rw [show s4.deg z = s.deg z from rfl, hdeg z hzal']
        have hup := filter_update_false_length (G.adj z) (G.adj_nodup z) s.alive v hval_t
        change _ = (List.filter (fun u => Function.update s.alive v false u) (G.adj z)).length
        rw [hup]
        simp [hvnot]
      · exact (hs3_wt z).trans (Nat.add_le_add_left
          (filter_not_update_false_ge (G.adj z) s.alive v) _)
      · have hzv : z ≠ v := fun h => by subst h; simp [s4] at hzal
        have hzal' : s.alive z = true := by
          simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
        have hsinQ : s.inQ z = false := by
          by_contra hcon
          have hcon' : s.inQ z = true := Bool.eq_true_of_not_eq_false hcon
          have hmemv : z ∈ v :: q' := of_decide_eq_true ((hinQ_t z hzal').symm.trans hcon')
          have hmemq : z ∈ q' := by
            rcases List.mem_cons.mp hmemv with rfl | hz
            · exact (hzv rfl).elim
            · exact hz
          have hs4inQ : s4.inQ z = true := by
            rw [hs2_inQ z (by simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hzal')]
            simp [s2, s1, hmemq]
          rw [hs4inQ] at hzinQ; cases hzinQ
        simpa [s4, s3, s2, s1, Function.update_of_ne hzv] using hred hok_t z hzal' hsinQ
      · rw [← hs3_sol]
        simp only [show s4.ok = true from hok_t, show s3.ok = true from hok_t, true_and]
        have hnbr0 : (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).neighborSet
            ⟨v, hval_t⟩ = ∅ := by
          ext u
          simp only [mem_neighborSet, induce_adj, Set.mem_empty_iff_false, iff_false]
          intro hadj
          rw [WBDDCSRInstance.toSimpleGraph_adj] at hadj
          have h1 := hno_alive_nbr u.1 hadj
          have hu2 : s.alive u.1 = true := u.2
          rw [h1] at hu2
          cases hu2
        have hwv_le3 : s3.wt v ≤ G.r := by simpa [s3, s2, s1] using hw_le
        have hrule4 := rule4_wbdd_deg_0
          (G := G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
          (r := G.r) (k := s3.k) (w := fun z => s3.wt z.1) (v := ⟨v, hval_t⟩) hnbr0 hwv_le3
        let hiso := induceUpdateFalseIso G s.alive ⟨v, hval_t⟩
        have heq2 : HasWBDDSolution
            (G.toSimpleGraph.induce {x : Fin G.n | s4.alive x = true})
            G.r s4.k (fun z => s4.wt z.1) ↔
            HasWBDDSolution
              ((G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).induce ({⟨v, hval_t⟩}ᶜ))
              G.r s3.k (fun z => s3.wt z.1.1) :=
          hasWBDDSolution_iso_iff hiso fun _ => rfl
        rw [heq2, ← hrule4]
    simp only [hd0, ↓reduceIte]
    by_cases hd1 : d = 1
    · -- Rule 5
      simp only [hd1, ↓reduceIte]
      have hfilt1 : ((G.adj v).filter fun u => s.alive u).length = 1 := by omega
      obtain ⟨hu_adj, hu_al, hu_uniq⟩ :=
        findAliveNeighbor_spec (G.adj v) s3.alive ⟨0, v.pos⟩ (G.adj_nodup v) hfilt1
      set u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
      have huv : u ≠ v := fun h => G.adj_irrefl v (h ▸ hu_adj)
      have hvu_adj : v ∈ G.adj u := (G.adj_symm v u).mp hu_adj
      have hnbr_vu : (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).neighborSet
          ⟨v, hval_t⟩ = {⟨u, hu_al⟩} := by
        ext z
        simp only [mem_neighborSet, induce_adj, Set.mem_singleton_iff, Subtype.ext_iff,
          WBDDCSRInstance.toSimpleGraph_adj]
        exact ⟨fun hz => hu_uniq z.1 hz z.2, fun hz => hz ▸ hu_adj⟩
      set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
      have hs4_deg_u : ((G.adj u).filter fun z => s4.alive z).length = s.deg u - 1 := by
        rw [filter_update_false_length (G.adj u) (G.adj_nodup u) s.alive v hval_t,
          ← hdeg u hu_al]
        simp [hvu_adj]
      by_cases hwv_lt : wv < G.r
      · -- Rule 5a: `wv + 1 = G.r`, delete `v`, `deg u --`, `wt u ++`, push `u`
        simp only [hwv_lt, ↓reduceIte]
        set s5 : WState G.n := { s4 with
          deg := Function.update s4.deg u (s4.deg u - 1),
          wt := Function.update s4.wt u (s4.wt u + 1) }
        change WInv G (if s5.inQ u then s5 else
          { s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] })
        have hs5_wt : ∀ z : Fin G.n,
            s5.wt z ≤ max (G.weights z) G.r + ((G.adj z).filter fun x => !s4.alive x).length := by
          intro z
          by_cases hzu : z = u
          · rw [hzu]
            have h1 := hs3_wt u
            have h2 := filter_not_update_false_length (G.adj u) s.alive v hval_t
            have h3 := filter_eq_length_pos_of_mem hvu_adj
            dsimp [s5, s4]
            rw [Function.update_self]
            change s3.wt u + 1 ≤ _
            rw [h2]
            omega
          · dsimp [s5, s4]
            rw [Function.update_of_ne hzu]
            exact (hs3_wt z).trans (Nat.add_le_add_left
              (filter_not_update_false_ge (G.adj z) s.alive v) _)
        have hs5_deg : ∀ z : Fin G.n, s5.alive z = true →
            s5.deg z = ((G.adj z).filter fun x => s5.alive x).length := by
          intro z hzal
          have hzv : z ≠ v := fun h => by subst h; simp [s5, s4] at hzal
          have hzal' : s.alive z = true := by
            simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
          by_cases hzu : z = u
          · rw [hzu]
            simpa [s5, s4, s3, s2, s1] using hs4_deg_u.symm
          · have hznot : v ∉ G.adj z := fun hvz => by
              have hz_eq := hu_uniq z ((G.adj_symm v z).mpr hvz) hzal'
              exact hzu hz_eq
            have hup := filter_update_false_length (G.adj z) (G.adj_nodup z) s.alive v hval_t
            dsimp [s5, s4]
            rw [Function.update_of_ne hzu]
            change s.deg z = _
            rw [hdeg z hzal', hup]
            simp [hznot]
        have hs5_deg_le : ∀ z : Fin G.n, s5.deg z ≤ (G.adj z).length := by
          intro z
          dsimp [s5, s4]
          by_cases hzu : z = u
          · rw [hzu, Function.update_self]; exact le_trans (Nat.sub_le _ _) (hdeg_le u)
          · rw [Function.update_of_ne hzu]; exact hdeg_le z
        have hs5_sol :
            (s5.ok = true ∧
              HasWBDDSolution (G.toSimpleGraph.induce {x : Fin G.n | s5.alive x = true})
                G.r s5.k (fun z => s5.wt z.1)) ↔
            HasWBDDSolution G.toSimpleGraph G.r G.k G.weights := by
          rw [← hs3_sol]
          simp only [show s5.ok = true from hok_t, show s3.ok = true from hok_t, true_and]
          have hwv_succ : s3.wt v + 1 = G.r := by
            have : s3.wt v = wv := by simp [s3, s2, s1]
            omega
          have hrule5a := rule5_wbdd_deg_1_pred
            (G := G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
            (r := G.r) (k := s3.k) (w := fun z => s3.wt z.1) (v := ⟨v, hval_t⟩)
            (u := ⟨u, hu_al⟩) hnbr_vu hwv_succ
          let hiso := induceUpdateFalseIso G s.alive ⟨v, hval_t⟩
          have heq2 : HasWBDDSolution
              (G.toSimpleGraph.induce {x : Fin G.n | s5.alive x = true})
              G.r s5.k (fun z => s5.wt z.1) ↔
              HasWBDDSolution
                ((G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).induce ({⟨v, hval_t⟩}ᶜ))
                G.r s3.k (fun z => if z.1 = ⟨u, hu_al⟩ then s3.wt u + 1 else s3.wt z.1.1) := by
            refine hasWBDDSolution_iso_iff hiso fun z => ?_
            by_cases hzu : z.1 = u
            · have h1 : (hiso z).1 = ⟨u, hu_al⟩ := Subtype.ext hzu
              simp only [eq_true h1, ite_true]
              simp [s5, s4, hzu]
            · have h1 : (hiso z).1 ≠ ⟨u, hu_al⟩ := fun h => hzu (congrArg Subtype.val h)
              simp only [eq_false h1, ite_false]
              simp [s5, s4, Function.update_of_ne hzu]
              rfl
          rw [heq2, ← hrule5a]
        have hred_ne : ∀ z : Fin G.n, z ≠ u → s5.alive z = true →
            (if s5.inQ u then s5 else
              { s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] }).inQ z =
                false →
            G.r ≤ s5.deg z + s5.wt z ∧ s5.wt z ≤ G.r ∧ 2 ≤ s5.deg z := by
          intro z hzu hzal hzinQ
          have hzv : z ≠ v := fun h => by subst h; simp [s5, s4] at hzal
          have hzal' : s.alive z = true := by
            simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzv] using hzal
          have hs5inQz : s5.inQ z = false := by
            split_ifs at hzinQ with hq
            · exact hzinQ
            · simpa [Function.update_of_ne hzu] using hzinQ
          have hsinQ : s.inQ z = false := by
            by_contra hcon
            have hcon' : s.inQ z = true := Bool.eq_true_of_not_eq_false hcon
            have hmemv : z ∈ v :: q' := of_decide_eq_true ((hinQ_t z hzal').symm.trans hcon')
            have hmemq : z ∈ q' := by
              rcases List.mem_cons.mp hmemv with rfl | hz
              · exact (hzv rfl).elim
              · exact hz
            have : s5.inQ z = true := by
              rw [hs2_inQ z hzal']; simp [s2, s1, hmemq]
            rw [this] at hs5inQz; cases hs5inQz
          have hredz := hred hok_t z hzal' hsinQ
          have hzdeg : s5.deg z = s.deg z := by
            dsimp [s5, s4]; rw [Function.update_of_ne hzu]
          have hzwt : s5.wt z = s.wt z := by
            dsimp [s5, s4]; rw [Function.update_of_ne hzu]
            simp [s3, s2, s1, Function.update_of_ne hzv]
          rw [hzdeg, hzwt]
          exact hredz
        by_cases hqin : s5.inQ u = true
        · simp only [hqin, ↓reduceIte]
          refine ⟨hk, hs5_deg, hs5_deg_le, hs5_wt, hnd_q',
            fun _ z hzal => hs2_inQ z (alive_of_update_false hzal),
            fun _ z hzal hzinQ => ?_, hs5_sol⟩
          have hzu : z ≠ u := fun h => by
            rw [h] at hzinQ
            rw [hqin] at hzinQ; cases hzinQ
          exact hred_ne z hzu hzal (by simpa [hqin] using hzinQ)
        · have hqinf : s5.inQ u = false := Bool.eq_false_iff.mpr hqin
          simp only [hqinf, Bool.false_eq_true, ↓reduceIte]
          have hunot : u ∉ s5.queue := by
            have := hs2_inQ u (by simpa [s5, s4, s3, s2, s1, Function.update_of_ne huv] using hu_al)
            change s5.inQ u = _ at this
            rw [hqinf] at this
            simpa using this.symm
          have hnd_out : (s5.queue ++ [u]).Nodup :=
            List.nodup_append.mpr ⟨hnd_q', List.nodup_singleton u, fun a ha b hb hab => by
              subst hab; simp only [List.mem_singleton] at hb; subst hb; exact hunot ha⟩
          have hinQ_out : ∀ z,
              ({ s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] }).alive z =
                  true →
              ({ s5 with inQ := Function.update s5.inQ u true, queue := s5.queue ++ [u] }).inQ z =
                decide (z ∈ s5.queue ++ [u]) := fun z hzal => by
            by_cases hzu : z = u
            · rw [hzu]; simp
            · simpa [hzu] using hs2_inQ z (alive_of_update_false hzal)
          refine ⟨hk, hs5_deg, hs5_deg_le, hs5_wt, hnd_out, fun _ z hzal => hinQ_out z hzal,
            fun _ z hzal hzinQ => ?_, hs5_sol⟩
          have hzu : z ≠ u := fun h => by rw [h] at hzinQ; simp at hzinQ
          exact hred_ne z hzu hzal (by simpa [hqinf] using hzinQ)
      · -- Rule 5b: `wv = G.r`, delete both `v` and `u`, `k --`
        have hwv_eq : s3.wt v = G.r := by
          have : s3.wt v = wv := by simp [s3, s2, s1]
          omega
        simp only [hwv_lt, ↓reduceIte]
        by_cases hk0 : s3.k = 0
        · have hk0' : s.k = 0 := hk0
          simp only [hk0', ↓reduceIte]
          have hno : ¬ HasWBDDSolution
              (G.toSimpleGraph.induce {x : Fin G.n | s3.alive x = true})
              G.r 0 (fun z => s3.wt z.1) :=
            rule5_wbdd_deg_1_eq_zero hnbr_vu hwv_eq
          have hnoG : ¬ HasWBDDSolution G.toSimpleGraph G.r G.k G.weights := by
            rw [← hs3_sol]
            rintro ⟨_, h⟩
            exact hno (by simpa [hk0] using h)
          refine ⟨Nat.zero_le G.k, hdeg, hdeg_le, hs3_wt, List.nodup_nil,
            (fun hf => by cases hf), (fun hf => by cases hf),
            ⟨(fun ⟨hf, _⟩ => by cases hf), fun h => (hnoG h).elim⟩⟩
        · have hk_pos : 1 ≤ s3.k := Nat.one_le_iff_ne_zero.mpr hk0
          have hk0' : s.k ≠ 0 := hk0
          simp only [hk0', ↓reduceIte]
          set s5 : WState G.n :=
            { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
          change WInv G (pushAliveNeighbors (G.adj u) s5)
          obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, _⟩ :=
            pushAliveNeighbors_nodup_and_mem (G.adj u) s5 hnd_q'
              (fun z hz => hs2_inQ z (alive_of_update_false (alive_of_update_false hz)))
          refine ⟨by rw [p5]; exact Nat.le_trans (Nat.sub_le _ _) hk,
            fun z hzal => ?_, fun z => ?_, fun z => ?_,
            p1, fun _ z hzal => p2 z hzal, fun _ z hzal hzinQ => ?_, ?_⟩
          · have hzv : z ≠ v := fun h => by
              subst h; rw [p3] at hzal; simp [s5, s4, Function.update_of_ne huv.symm] at hzal
            have hzu : z ≠ u := fun h => by
              subst h; rw [p3] at hzal; simp [s5] at hzal
            have hzal' : s.alive z = true := by
              rw [p3 z] at hzal
              simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzu, Function.update_of_ne hzv]
                using hzal
            have hvnot : v ∉ G.adj z := fun hvz => by
              have := hu_uniq z ((G.adj_symm v z).mpr hvz) hzal'
              exact hzu this
            have hup1 := filter_update_false_length (G.adj z) (G.adj_nodup z) s.alive v hval_t
            have hup2 := filter_update_false_length (G.adj z) (G.adj_nodup z) s4.alive u
              (by simpa [s4, Function.update_of_ne huv] using hu_al)
            rw [pushAliveNeighbors_deg (G.adj u) s5 (G.adj_nodup u) z]
            simp_rw [p3]
            change _ = ((G.adj z).filter fun x => Function.update s4.alive u false x).length
            rw [hup2]
            have hs4z : ((G.adj z).filter fun x => s4.alive x).length = s.deg z := by
              change ((G.adj z).filter fun x => Function.update s.alive v false x).length = _
              rw [hup1, ← hdeg z hzal']
              simp [hvnot]
            rw [hs4z]
            have hsym : z ∈ G.adj u ↔ u ∈ G.adj z := G.adj_symm u z
            by_cases hmemu : z ∈ G.adj u
            · have huz : u ∈ G.adj z := hsym.mp hmemu
              have hs5z : s5.alive z = true := (p3 z) ▸ hzal
              simp only [hmemu, huz, hs5z, and_self, ↓reduceIte]
              rfl
            · have huz : u ∉ G.adj z := fun h => hmemu (hsym.mpr h)
              simp only [hmemu, huz, and_false, ↓reduceIte]
              rfl
          · rw [pushAliveNeighbors_deg (G.adj u) s5 (G.adj_nodup u) z]
            split_ifs
            · exact le_trans (Nat.sub_le _ _) (hdeg_le z)
            · exact hdeg_le z
          · rw [p6]
            simp_rw [p3]
            exact (hs3_wt z).trans (Nat.add_le_add_left
              ((filter_not_update_false_ge (G.adj z) s.alive v).trans
                (filter_not_update_false_ge (G.adj z) (Function.update s.alive v false) u)) _)
          · have hzv : z ≠ v := fun h => by
              subst h; rw [p3] at hzal; simp [s5, s4, Function.update_of_ne huv.symm] at hzal
            have hzu : z ≠ u := fun h => by
              subst h; rw [p3] at hzal; simp [s5] at hzal
            have hzal' : s.alive z = true := by
              rw [p3 z] at hzal
              simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzu, Function.update_of_ne hzv]
                using hzal
            have hznot_u : z ∉ G.adj u := fun hmem => by
              have := p8 z hmem (by
                simpa [s5, s4, s3, s2, s1, Function.update_of_ne hzu, Function.update_of_ne hzv]
                  using hzal')
              rw [this] at hzinQ; cases hzinQ
            have hsinQ : s.inQ z = false := by
              by_contra hcon
              have hcon' : s.inQ z = true := Bool.eq_true_of_not_eq_false hcon
              have hmemv : z ∈ v :: q' := of_decide_eq_true ((hinQ_t z hzal').symm.trans hcon')
              have hmemq : z ∈ q' := by
                rcases List.mem_cons.mp hmemv with rfl | hz
                · exact (hzv rfl).elim
                · exact hz
              have hs5inQ : s5.inQ z = true := by
                rw [hs2_inQ z hzal']; simp [s2, s1, hmemq]
              have := p7 z hs5inQ
              rw [this] at hzinQ; cases hzinQ
            have hredz := hred hok_t z hzal' hsinQ
            have hs5deg : (pushAliveNeighbors (G.adj u) s5).deg z = s.deg z := by
              rw [pushAliveNeighbors_deg (G.adj u) s5 (G.adj_nodup u) z]
              simp [hznot_u, s5, s4, s3, s2, s1]
            have hs5wt : (pushAliveNeighbors (G.adj u) s5).wt z = s.wt z := by
              rw [p6]; simp [s5, s4, s3, s2, s1, Function.update_of_ne hzv]
            rw [hs5deg, hs5wt]
            exact hredz
          · rw [← hs3_sol]
            simp only [p4, p5, p6, show s5.ok = true from hok_t,
              show s3.ok = true from hok_t, true_and]
            let hiso1 :
                (G.toSimpleGraph.induce
                  {x : Fin G.n | (pushAliveNeighbors (G.adj u) s5).alive x = true}) ≃g
                (G.toSimpleGraph.induce
                  {x : Fin G.n |
                    Function.update (Function.update s.alive v false) u false x = true}) :=
              { toFun := fun z => ⟨z.1, by
                  have h : (pushAliveNeighbors (G.adj u) s5).alive z.1 = true := z.2
                  rw [p3 z.1] at h; exact h⟩
                invFun := fun z => ⟨z.1, by
                  change (pushAliveNeighbors (G.adj u) s5).alive z.1 = true
                  rw [p3 z.1]; exact z.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            have heq1 : HasWBDDSolution
                (G.toSimpleGraph.induce
                  {x : Fin G.n | (pushAliveNeighbors (G.adj u) s5).alive x = true})
                G.r s5.k (fun z => s5.wt z.1) ↔
                HasWBDDSolution
                  (G.toSimpleGraph.induce
                    {x : Fin G.n |
                      Function.update (Function.update s.alive v false) u false x = true})
                  G.r (s4.k - 1) (fun z => s3.wt z.1) :=
              hasWBDDSolution_iso_iff hiso1 fun _ => rfl
            rw [heq1]
            let hiso := induceUpdateTwoFalseIso G s.alive ⟨v, hval_t⟩ ⟨u, hu_al⟩
            have hrule5b := rule5_wbdd_deg_1_eq
              (G := G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true})
              (r := G.r) (k := s4.k) (w := fun z => s3.wt z.1) (v := ⟨v, hval_t⟩)
              (u := ⟨u, hu_al⟩) hnbr_vu hwv_eq hk_pos
            have heq2 : HasWBDDSolution
                (G.toSimpleGraph.induce
                  {x : Fin G.n |
                    Function.update (Function.update s.alive v false) u false x = true})
                G.r (s4.k - 1) (fun z => s3.wt z.1) ↔
                HasWBDDSolution
                  ((G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).induce
                    ({⟨v, hval_t⟩, ⟨u, hu_al⟩}ᶜ))
                G.r (s4.k - 1) (fun z => s3.wt z.1.1) :=
              hasWBDDSolution_iso_iff hiso fun _ => rfl
            rw [heq2, ← hrule5b]
    · -- No-op branch (`2 ≤ d`, `wv ≤ G.r`, `G.r ≤ d + wv`)
      simp only [hd1, ↓reduceIte]
      change WInv G s3
      have hd2 : 2 ≤ d := by omega
      refine ⟨hk, hdeg, hdeg_le, hs3_wt, hnd_q', fun _ z hzal => hs2_inQ z hzal,
        fun _ z hzal hzinQ => ?_, hs3_sol⟩
      · by_cases hzv : z = v
        · subst hzv
          dsimp [s3, s2, s1]
          rw [Function.update_self]
          exact ⟨hwv_ge, hw_le, hd2⟩
        · have hzal' : s.alive z = true := hzal
          have hsinQ : s.inQ z = false := by
            by_contra hcon
            have hcon' : s.inQ z = true := Bool.eq_true_of_not_eq_false hcon
            have hmemv : z ∈ v :: q' := of_decide_eq_true ((hinQ_t z hzal').symm.trans hcon')
            have hmemq : z ∈ q' := by
              rcases List.mem_cons.mp hmemv with rfl | hz
              · exact (hzv rfl).elim
              · exact hz
            have : s3.inQ z = true := by rw [hs2_inQ z hzal']; simp [s2, s1, hmemq]
            rw [this] at hzinQ; cases hzinQ
          simpa [s3, s2, s1, Function.update_of_ne hzv] using hred hok_t z hzal' hsinQ

theorem wInv_terminal (G : WBDDCSRInstance) {s : WState G.n} (hs : WInv G s)
    (hterm : s.ok = false ∨ s.queue = []) :
    s.k ≤ G.k ∧
    ((s.ok = true ∧
        HasWBDDSolution (G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true})
          G.r s.k (fun v => s.wt v.1)) ↔
      HasWBDDSolution G.toSimpleGraph G.r G.k G.weights) ∧
    (s.ok = true →
      ∀ v : {x : Fin G.n // s.alive x = true},
        G.r ≤ (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).degree v + s.wt v.1 ∧
        s.wt v.1 ≤ G.r ∧
        2 ≤ (G.toSimpleGraph.induce {x : Fin G.n | s.alive x = true}).degree v) ∧
    SimpleGraph.fesNum (G.toSimpleGraph.induce {v : Fin G.n | s.alive v = true}) ≤
      SimpleGraph.fesNum G.toSimpleGraph := by
  rcases hs with ⟨hk, hdeg, _, _, _, hinQ, hred, hsol⟩
  refine ⟨hk, hsol, fun hok v => ?_, fesNum_induce_le G.toSimpleGraph _⟩
  rcases hterm with hfalse | hnil
  · rw [hok] at hfalse; cases hfalse
  · have hq : s.inQ v.1 = false := by rw [hinQ hok v.1 v.2, hnil]; simp
    have h := hred hok v.1 v.2 hq
    rw [hdeg v.1 v.2, induced_degree_eq G s.alive v] at h
    exact h

end Papers.arxiv_2308_00501
