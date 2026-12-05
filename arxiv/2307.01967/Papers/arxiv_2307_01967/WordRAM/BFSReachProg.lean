module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.SpinePruning
public import Papers.arxiv_2307_01967.WordRAM.CSRProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM BFS Reachability and Depth-Topological Sort (`bfsReachProg`, `topoSortProg`)

Certified `Memory.Prog` implementations (`Realizes .exact`, zero local work) of:
1. `bfsReachProg`: explicit-queue BFS from root `0` over a CSR adjacency table `(adjHead, adjDst)`,
   marking `reach[v] = 1` iff `v` is reachable from `0` in at most `4 * E + 5 * V + 6` memory ops.
2. `topoSortProg`: `csrFromKeysProg`-based bucket sort of vertices `0..V-1` by `depth[v]`,
   producing a bijection `topo[0..V)` in non-decreasing `depth` order in at most `9 * V + 6 * n + 8`
   memory ops.

## Main definitions

* `Papers.arxiv_2307_01967.BFSArgs`, `Papers.arxiv_2307_01967.BFSDisjoint`,
  `Papers.arxiv_2307_01967.bfsReachProg`, `Papers.arxiv_2307_01967.BFSSafe`:
  descriptor, buffer disjointness, program, and safety predicate for explicit-queue BFS.
* `Papers.arxiv_2307_01967.TopoArgs`, `Papers.arxiv_2307_01967.TopoDisjoint`,
  `Papers.arxiv_2307_01967.topoSortProg`, `Papers.arxiv_2307_01967.TopoSafe`:
  descriptor, buffer disjointness, program, and safety predicate for depth-topological sort.

## Main results

* `Papers.arxiv_2307_01967.bfsReachProg_realizes`, `Papers.arxiv_2307_01967.bfsReachProg_spec`.
* `Papers.arxiv_2307_01967.topoSortProg_realizes`, `Papers.arxiv_2307_01967.topoSortProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Six-word descriptor for `O(V + E)` explicit-queue BFS from root `0`. -/
structure BFSArgs where
  /-- CSR offset array `adjHead[0..V+1)` base address. -/
  adjHead : ℕ
  /-- CSR target array `adjDst[0..E)` base address. -/
  adjDst : ℕ
  /-- Output reachability flag array `reach[0..V)` base address (`0` or `1`). -/
  reach : ℕ
  /-- Scratch BFS queue `queue[0..V)` base address. -/
  queue : ℕ
  /-- Number of vertices `V ≥ 1`. -/
  V : ℕ
  /-- Upper bound `E` on CSR edge count (`adjHead[V] ≤ E`). -/
  E : ℕ

/-- Faithful six-word encoding of `BFSArgs`. -/
word_enc_structure encBFSArgs : BFSArgs where
  adjHead : wordWords, adjDst : wordWords, reach : wordWords, queue : wordWords,
  V : wordWords, E : wordWords

/-- Registered `WordEncoding` for `BFSArgs`. -/
instance : WordEncoding BFSArgs := ⟨6, encBFSArgs⟩

/-- Disjointness of `(reach, queue)` from read-only `(adjHead, adjDst)` and from each other. -/
structure BFSDisjoint (d : BFSArgs) : Prop where
  /-- `adjHead` disjoint from `reach`. -/
  hr : d.adjHead + (d.V + 1) ≤ d.reach ∨ d.reach + d.V ≤ d.adjHead
  /-- `adjHead` disjoint from `queue`. -/
  hq : d.adjHead + (d.V + 1) ≤ d.queue ∨ d.queue + d.V ≤ d.adjHead
  /-- `adjDst` disjoint from `reach`. -/
  dr : d.adjDst + d.E ≤ d.reach ∨ d.reach + d.V ≤ d.adjDst
  /-- `adjDst` disjoint from `queue`. -/
  dq : d.adjDst + d.E ≤ d.queue ∨ d.queue + d.V ≤ d.adjDst
  /-- `reach` disjoint from `queue`. -/
  rq : d.reach + d.V ≤ d.queue ∨ d.queue + d.V ≤ d.reach

end

private structure BFSState where
  qHead : ℕ
  qTail : ℕ
  eIdx : ℕ
  eEnd : ℕ

private word_enc_structure encBFSState : BFSState where
  qHead : wordWords, qTail : wordWords, eIdx : wordWords, eEnd : wordWords

private instance : WordEncoding BFSState := ⟨4, encBFSState⟩

private def bfsStep (x : BFSArgs × BFSState) : Memory.Prog BFSState := do
  let d := x.1
  let st := x.2
  if st.eIdx < st.eEnd then
    let v ← Memory.read (d.adjDst + st.eIdx)
    let rv ← Memory.read (d.reach + v)
    if rv = 0 then
      Memory.write (d.reach + v) 1
      Memory.write (d.queue + st.qTail) v
      pure ⟨st.qHead, st.qTail + 1, st.eIdx + 1, st.eEnd⟩
    else
      pure ⟨st.qHead, st.qTail, st.eIdx + 1, st.eEnd⟩
  else
    let qh1 := st.qHead + 1
    if qh1 < st.qTail then
      let u ← Memory.read (d.queue + qh1)
      let s0 ← Memory.read (d.adjHead + u)
      let s1 ← Memory.read (d.adjHead + (u + 1))
      pure ⟨qh1, st.qTail, s0, s1⟩
    else
      let _ ← Memory.read d.adjHead
      pure ⟨st.qHead, st.qTail, st.eIdx, st.eEnd⟩

private abbrev BFSStepSafe (w : ℕ) (x : BFSArgs × BFSState) (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  Fits w 1 ∧
    (st.eIdx < st.eEnd →
      let v := s.mem (d.adjDst + st.eIdx)
      let rv := s.mem (d.reach + v)
      Fits w (d.adjDst + st.eIdx) ∧ Fits w (d.reach + v) ∧ Fits w (st.eIdx + 1) ∧
        (rv = 0 → Fits w (d.queue + st.qTail) ∧ Fits w (st.qTail + 1))) ∧
    (¬ st.eIdx < st.eEnd →
      Fits w (st.qHead + 1) ∧
        (st.qHead + 1 < st.qTail →
          let u := s.mem (d.queue + (st.qHead + 1))
          Fits w (d.queue + (st.qHead + 1)) ∧ Fits w (d.adjHead + u) ∧
          Fits w (u + 1) ∧ Fits w (d.adjHead + (u + 1))))

private theorem bfsStep_realizes :
    Realizes .exact bfsStep (appendWords encBFSArgs encBFSState) encBFSState
      BFSStepSafe (fun _ _ => 0) := by
  unfold bfsStep
  realize
  all_goals
    rcases h with ⟨h1, hlt, hge⟩
    first
    | exact h1
    | exact (hlt (by assumption)).1
    | exact (hlt (by assumption)).2.1
    | exact (hlt (by assumption)).2.2.1
    | exact ((hlt (by assumption)).2.2.2 (by assumption)).1
    | exact ((hlt (by assumption)).2.2.2 (by assumption)).2
    | exact (hge (by assumption)).1
    | exact ((hge (by assumption)).2 (by assumption)).1
    | exact ((hge (by assumption)).2 (by assumption)).2.1
    | exact ((hge (by assumption)).2 (by assumption)).2.2.2

private theorem one_le_memoryCost_bfsStep (x : BFSArgs × BFSState) (s : Memory.State) :
    1 ≤ memoryCost (bfsStep x) s := by
  unfold bfsStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

private def bfsLoopProg (x : BFSArgs × (ℕ × ℕ)) : Memory.Prog BFSState :=
  iterate bfsStep x.1 (x.1.E + x.1.V) ⟨0, 1, x.2.1, x.2.2⟩

private def BFSLoopSafe (w : ℕ) (x : BFSArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  Fits w 1 ∧ Fits w (x.1.E + x.1.V) ∧
    iterationSafe bfsStep BFSStepSafe w x.1 (x.1.E + x.1.V) ⟨0, 1, x.2.1, x.2.2⟩ s

private theorem iterationSafe_fst_bfs {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (safe : ℕ → α × γ → Memory.State → Prop) (w : ℕ) (x : α × β) (m : ℕ) (st : γ)
    (s : Memory.State) (h : iterationSafe step safe w x.1 m st s) :
    iterationSafe (fun p : (α × β) × γ => step (p.1.1, p.2))
      (fun w p s => safe w (p.1.1, p.2) s) w x m st s := by
  induction m generalizing st s with
  | zero => exact trivial
  | succ m ih => exact ⟨h.1, ih _ _ h.2⟩

private theorem bfsLoopProg_realizes :
    Realizes .exact bfsLoopProg (appendWords encBFSArgs (appendWords wordWords wordWords))
      encBFSState BFSLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact bfsLoopProg
      (appendWords encBFSArgs (appendWords wordWords wordWords)) encBFSState BFSLoopSafe
      (fun x s => iterationWork bfsStep (fun _ _ => 0) x.1 (x.1.E + x.1.V)
        ⟨0, 1, x.2.1, x.2.2⟩ s) := by
    unfold bfsLoopProg
    realize [bfsStep_realizes]
    all_goals
      rcases h with ⟨h1, hEV, hit⟩
      first
      | exact h1
      | exact hEV
      | exact iterationSafe_fst_bfs bfsStep BFSStepSafe _ _ _ _ _ hit
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le bfsStep one_le_memoryCost_bfsStep x.1 (x.1.E + x.1.V)
    ⟨0, 1, x.2.1, x.2.2⟩ s
  unfold bfsLoopProg
  omega

public section

/-- Linear-time explicit-queue BFS from root `0`, marking `reach[v] = 1` iff `v` is reachable from
`0` along CSR edges `(adjHead, adjDst)`, and returning the count of reachable vertices. -/
def bfsReachProg (d : BFSArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.reach, d.V⟩
  Memory.write d.reach 1
  Memory.write d.queue 0
  let e0 ← Memory.read d.adjHead
  let e1 ← Memory.read (d.adjHead + 1)
  let stEnd ← bfsLoopProg (d, (e0, e1))
  pure stEnd.qTail

/-- Safety precondition for `bfsReachProg`. -/
def BFSSafe (w : ℕ) (d : BFSArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (zeroFillProg ⟨d.reach, d.V⟩)
  let s₂ : Memory.State :=
    ⟨Function.update (Function.update s₁.mem d.reach 1) d.queue 0, s₁.frontier⟩
  let e0 := s₂.mem d.adjHead
  let e1 := s₂.mem (d.adjHead + 1)
  Fits w 1 ∧ Fits w (d.adjHead + 1) ∧ ZeroFillSafe w ⟨d.reach, d.V⟩ s ∧
    BFSLoopSafe w (d, (e0, e1)) s₂

/-- `realize` certificate for `bfsReachProg` (`Realizes .exact`, zero local work). -/
theorem bfsReachProg_realizes :
    Realizes .exact bfsReachProg encBFSArgs wordWords BFSSafe (fun _ _ => 0) := by
  unfold bfsReachProg
  realize [zeroFillProg_realizes, bfsLoopProg_realizes]
  all_goals
    rcases h with ⟨h1, hah1, hz, hl⟩
    first
    | exact h1
    | exact hah1
    | exact hz
    | exact hl

end

/-! ### Correctness of `bfsReachProg` -/

private theorem sum_deg_le {V : ℕ} {h : ℕ → ℕ} (hmono : ∀ b < V, h b ≤ h (b + 1))
    {S : Finset ℕ} (hsub : S ⊆ Finset.range V) :
    (∑ u ∈ S, (h (u + 1) - h u)) ≤ h V - h 0 := by
  have hle : (∑ u ∈ S, (h (u + 1) - h u)) ≤ ∑ u ∈ Finset.range V, (h (u + 1) - h u) :=
    Finset.sum_le_sum_of_subset hsub
  refine hle.trans ?_
  have htel : ∀ k ≤ V, (∑ u ∈ Finset.range k, (h (u + 1) - h u)) = h k - h 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have h0k : h 0 ≤ h k := by
        clear ih
        induction k with
        | zero => exact le_rfl
        | succ m ihm => exact (ihm (by omega)).trans (hmono m (by omega))
      have hkm : h k ≤ h (k + 1) := hmono k (by omega)
      omega
  exact le_of_eq (htel V le_rfl)

private def BFSInv (d : BFSArgs) (edges : List (ℕ × ℕ × ℕ)) (s₀ : Memory.State)
    (rem : ℕ) (st : BFSState) (s : Memory.State) : Prop :=
  s.frontier = s₀.frontier ∧
  (∀ a, ¬(d.reach ≤ a ∧ a < d.reach + d.V) → ¬(d.queue ≤ a ∧ a < d.queue + d.V) →
    s.mem a = s₀.mem a) ∧
  ∃ (qList : List ℕ),
    qList.length = st.qTail ∧ qList.Nodup ∧ 0 ∈ qList ∧
    (∀ v ∈ qList, v < d.V ∧ ∃ w, DawgPath edges 0 w v) ∧
    (∀ j (hj : j < qList.length), s.mem (d.queue + j) = qList[j]) ∧
    (∀ v < d.V, s.mem (d.reach + v) = if v ∈ qList then 1 else 0) ∧
    st.qHead < st.qTail ∧
    (∀ j, j < st.qHead →
      let w := qList.getD j 0;
      ∀ p, s₀.mem (d.adjHead + w) ≤ p → p < s₀.mem (d.adjHead + (w + 1)) →
        s₀.mem (d.adjDst + p) ∈ qList) ∧
    (let u := qList.getD st.qHead 0;
      s₀.mem (d.adjHead + u) ≤ st.eIdx ∧ st.eIdx ≤ st.eEnd ∧
      st.eEnd = s₀.mem (d.adjHead + (u + 1)) ∧
      (∀ p, s₀.mem (d.adjHead + u) ≤ p → p < st.eIdx → s₀.mem (d.adjDst + p) ∈ qList) ∧
      ((st.eIdx = st.eEnd ∧ st.qHead + 1 = st.qTail) ∨
        d.E + d.V ≤
          (∑ j ∈ Finset.range st.qHead,
            (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) - s₀.mem (d.adjHead + qList.getD j 0))) +
          (st.eIdx - s₀.mem (d.adjHead + u)) + st.qHead + rem))

private theorem bfsStep_spec {w : ℕ} (d : BFSArgs) {edges : List (ℕ × ℕ × ℕ)} {s₀ : Memory.State}
    (hd : BFSDisjoint d) (hV_pos : 1 ≤ d.V)
    (hhead_mono : ∀ b < d.V, s₀.mem (d.adjHead + b) ≤ s₀.mem (d.adjHead + (b + 1)))
    (hhead_end : s₀.mem (d.adjHead + d.V) ≤ d.E)
    (hedge_fwd : ∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
      s₀.mem (d.adjDst + p) < d.V ∧ ∃ b, (u, b, s₀.mem (d.adjDst + p)) ∈ edges)
    (hfr_h : d.adjHead + (d.V + 1) ≤ s₀.frontier) (hfr_d : d.adjDst + d.E ≤ s₀.frontier)
    (hfr_r : d.reach + d.V ≤ s₀.frontier) (hfr_q : d.queue + d.V ≤ s₀.frontier)
    (hfit_h : Fits w (d.adjHead + (d.V + 1))) (hfit_d : Fits w (d.adjDst + d.E))
    (hfit_r : Fits w (d.reach + d.V)) (hfit_q : Fits w (d.queue + d.V))
    (hfit_EV : Fits w (d.E + d.V + 1)) :
    ∀ rem st s, BFSInv d edges s₀ (rem + 1) st s →
      BFSStepSafe w (d, st) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bfsStep (d, st))) ∧
        memoryCost (bfsStep (d, st)) s ≤ 4 ∧
        BFSInv d edges s₀ rem
          ((Memory.spec 0).clientResult s (bfsStep (d, st)))
          ((Memory.spec 0).clientState s (bfsStep (d, st))) := by
  have hfit1 : Fits w 1 := hfit_EV.of_le (by omega)
  have hhead_le : ∀ b ≤ d.V, s₀.mem (d.adjHead + b) ≤ d.E := by
    intro b hb
    refine le_trans ?_ hhead_end
    have aux : ∀ k, b + k ≤ d.V →
        s₀.mem (d.adjHead + b) ≤ s₀.mem (d.adjHead + (b + k)) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans
          (by rw [show d.adjHead + (b + (k + 1)) = d.adjHead + (b + k + 1) by omega]
              exact hhead_mono (b + k) (by omega))
    have := aux (d.V - b) (by omega); rwa [Nat.add_sub_of_le hb] at this
  intro rem st s ⟨hsfr, hframe, qList, hqlen, hnd, h0in, hqreach, hqmem, hrmem, hqh_lt,
    hprev_done, hcur_lo, hcur_hi, hcur_end, hcur_done, hprog⟩
  set u := qList.getD st.qHead 0 with hu_def
  have hu_getElem : u = qList[st.qHead]'(by omega) := by
    simp [hu_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : st.qHead < qList.length)]
  have hu_mem : u ∈ qList := hu_getElem ▸ List.getElem_mem (by omega)
  have hu_lt : u < d.V := (hqreach u hu_mem).1
  have hu_path : ∃ pw, DawgPath edges 0 pw u := (hqreach u hu_mem).2
  have hqtail_le : st.qTail ≤ d.V := by
    have hsub : qList.toFinset ⊆ Finset.range d.V := fun x hx =>
      Finset.mem_range.mpr (hqreach x (List.mem_toFinset.mp hx)).1
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, hqlen, Finset.card_range] at hc; exact hc
  have hro_h : ∀ b ≤ d.V, s.mem (d.adjHead + b) = s₀.mem (d.adjHead + b) := fun b hb =>
    hframe _ (by have := hd.hr; omega) (by have := hd.hq; omega)
  have hro_d : ∀ p < d.E, s.mem (d.adjDst + p) = s₀.mem (d.adjDst + p) := fun p hp =>
    hframe _ (by have := hd.dr; omega) (by have := hd.dq; omega)
  by_cases hlt : st.eIdx < st.eEnd
  · have heIdx_lt : st.eIdx < d.E := lt_of_lt_of_le hlt (hcur_end ▸ hhead_le (u + 1) (by omega))
    set v := s₀.mem (d.adjDst + st.eIdx)
    obtain ⟨hv_lt, b_e, hedge_uv⟩ := hedge_fwd u hu_lt st.eIdx hcur_lo (hcur_end ▸ hlt)
    have hv_m : s.mem (d.adjDst + st.eIdx) = v := hro_d st.eIdx heIdx_lt
    have hrv_m : s.mem (d.reach + v) = if v ∈ qList then 1 else 0 := hrmem v hv_lt
    by_cases hvin : v ∈ qList
    · have hrv1 : s.mem (d.reach + v) = 1 := by rw [hrv_m, ite_eq_left hvin]
      have hst_s : (Memory.spec 0).clientState s (bfsStep (d, st)) = s := by
        unfold bfsStep; dsimp only
        rw [ite_eq_left hlt, clientState_bind_read, hv_m, clientState_bind_read, hrv1,
          ite_eq_right (by omega), clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (bfsStep (d, st)) =
          ⟨st.qHead, st.qTail, st.eIdx + 1, st.eEnd⟩ := by
        unfold bfsStep; dsimp only
        rw [ite_eq_left hlt, clientResult_bind_read, hv_m, clientResult_bind_read, hrv1,
          ite_eq_right (by omega), clientResult_pure]
      refine ⟨by unfold BFSStepSafe; dsimp only; rw [hv_m, hrv1]
                 exact ⟨hfit1, fun _ => ⟨hfit_d.of_le (by omega), hfit_r.of_le (by omega),
                   hfit_EV.of_le (by omega), fun h => by omega⟩, fun h => absurd hlt h⟩,
        by unfold bfsStep; dsimp only; rw [ite_eq_left hlt]
           refine validHistory_read_bind (by omega) ?_; rw [hv_m]
           refine validHistory_read_bind (by omega) ?_; rw [hrv1, ite_eq_right (by omega)]
           exact validHistory_pure w _ _,
        by unfold bfsStep; dsimp only; rw [ite_eq_left hlt]
           refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
             memoryCost_ite_le
               (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl)
               (by simp [memoryCost_pure]),
        ?_⟩
      rw [hst_s, hres_s]; dsimp only [BFSInv]
      refine ⟨hsfr, hframe, qList, hqlen, hnd, h0in, hqreach, hqmem, hrmem, hqh_lt, hprev_done,
        by dsimp only [u] at hcur_lo; omega, by omega, hcur_end,
        fun p hp1 hp2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with h1 | rfl
          · exact hcur_done p hp1 h1
          · exact hvin,
        Or.inr (by dsimp only [u] at hcur_lo hprog; rcases hprog with ⟨heq, _⟩ | hp <;> omega)⟩
    · have hrv0 : s.mem (d.reach + v) = 0 := by rw [hrv_m, ite_eq_right hvin]
      have hqtail_lt : st.qTail < d.V := by
        have hss : qList.toFinset ⊂ Finset.range d.V :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx => Finset.mem_range.mpr (hqreach x (List.mem_toFinset.mp hx)).1,
              fun heq => hvin (List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hv_lt))⟩
        have hc := Finset.card_lt_card hss
        rw [List.toFinset_card_of_nodup hnd, hqlen, Finset.card_range] at hc; exact hc
      let m' := Function.update (Function.update s.mem (d.reach + v) 1) (d.queue + st.qTail) v
      have hst_s : (Memory.spec 0).clientState s (bfsStep (d, st)) = ⟨m', s.frontier⟩ := by
        unfold bfsStep; dsimp only
        rw [ite_eq_left hlt, clientState_bind_read, hv_m, clientState_bind_read, hrv0,
          ite_eq_left rfl, clientState_bind_write, clientState_bind_write, clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (bfsStep (d, st)) =
          ⟨st.qHead, st.qTail + 1, st.eIdx + 1, st.eEnd⟩ := by
        unfold bfsStep; dsimp only
        rw [ite_eq_left hlt, clientResult_bind_read, hv_m, clientResult_bind_read, hrv0,
          ite_eq_left rfl, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      have hv_path : ∃ pw, DawgPath edges 0 pw v := by
        obtain ⟨pw, hpw⟩ := hu_path; exact ⟨pw ++ [b_e], DawgPath.snoc hpw hedge_uv⟩
      refine ⟨by unfold BFSStepSafe; dsimp only; rw [hv_m, hrv0]
                 exact ⟨hfit1, fun _ => ⟨hfit_d.of_le (by omega), hfit_r.of_le (by omega),
                   hfit_EV.of_le (by omega),
                   fun _ => ⟨hfit_q.of_le (by omega), hfit_EV.of_le (by omega)⟩⟩,
                   fun h => absurd hlt h⟩,
        by unfold bfsStep; dsimp only; rw [ite_eq_left hlt]
           refine validHistory_read_bind (by omega) ?_; rw [hv_m]
           refine validHistory_read_bind (by omega) ?_; rw [hrv0, ite_eq_left rfl]
           refine validHistory_write_bind (by omega) hfit1 ?_
           refine validHistory_write_bind (by dsimp only; omega) (hfit_EV.of_le (by omega)) ?_
           exact validHistory_pure w _ _,
        by unfold bfsStep; dsimp only; rw [ite_eq_left hlt]
           refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
             memoryCost_ite_le
               (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl)
               (by simp [memoryCost_pure]),
        ?_⟩
      rw [hst_s, hres_s]; dsimp only [BFSInv]
      have hgd_app : ∀ j < qList.length, (qList ++ [v]).getD j 0 = qList.getD j 0 := fun j hj => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      refine ⟨hsfr, fun a h1 h2 => by
          dsimp only [m']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hframe a h1 h2,
        qList ++ [v], by simp [hqlen], List.nodup_append.mpr ⟨hnd, List.nodup_singleton v,
          fun x hx y hy hxy => by rw [List.mem_singleton.mp hy] at hxy; exact hvin (hxy ▸ hx)⟩,
        List.mem_append_left _ h0in,
        fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hqreach x h1
          · rw [List.mem_singleton.mp h2]; exact ⟨hv_lt, hv_path⟩,
        fun j hj => by
          dsimp only [m']
          have hj_lt : j < st.qTail + 1 := by simp [hqlen] at hj; omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with h1 | rfl
          · rw [List.getElem_append_left (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by have := hd.rq; omega)]
            exact hqmem j (by omega)
          · rw [List.getElem_append_right (by omega)]; simp [hqlen],
        fun x hx => by
          dsimp only [m']
          rw [Function.update_of_ne (by have := hd.rq; omega)]
          by_cases hxv : x = v
          · subst hxv
            rw [Function.update_self,
              ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
          · rw [Function.update_of_ne (by omega), hrmem x hx]
            by_cases hxin : x ∈ qList
            · rw [ite_eq_left hxin, ite_eq_left (List.mem_append_left _ hxin)]
            · rw [ite_eq_right hxin, ite_eq_right (by simp [hxin, hxv])],
        by omega,
        fun j hj p hp1 hp2 => by
          rw [hgd_app j (by omega)] at hp1 hp2
          exact List.mem_append_left _ (hprev_done j hj p hp1 hp2),
        ?_, by omega, ?_, ?_, ?_⟩
      · rw [hgd_app st.qHead (by omega), ← hu_def]; omega
      · rw [hgd_app st.qHead (by omega), ← hu_def]; exact hcur_end
      · intro p hp1 hp2
        rw [hgd_app st.qHead (by omega), ← hu_def] at hp1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with h1 | rfl
        · exact List.mem_append_left _ (hcur_done p hp1 h1)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · refine Or.inr ?_
        have hsum_eq :
            (∑ j ∈ Finset.range st.qHead,
              (s₀.mem (d.adjHead + ((qList ++ [v]).getD j 0 + 1)) -
                s₀.mem (d.adjHead + (qList ++ [v]).getD j 0))) =
            (∑ j ∈ Finset.range st.qHead,
              (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) -
                s₀.mem (d.adjHead + qList.getD j 0))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hgd_app j (by have := Finset.mem_range.mp hj; omega)]
        rw [hgd_app st.qHead (by omega), ← hu_def, hsum_eq]
        rcases hprog with ⟨heq, _⟩ | hp <;> omega
  · -- `st.eIdx = st.eEnd`
    have heIdx_eq : st.eIdx = st.eEnd := by omega
    by_cases hqh1 : st.qHead + 1 < st.qTail
    · set u' := qList.getD (st.qHead + 1) 0 with hu'_def
      have hu'_getElem : u' = qList[st.qHead + 1]'(by omega) := by
        simp [hu'_def, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : st.qHead + 1 < qList.length)]
      have hu'_lt : u' < d.V := (hqreach u' (hu'_getElem ▸ List.getElem_mem (by omega))).1
      have hu'_m : s.mem (d.queue + (st.qHead + 1)) = u' := by
        rw [hu'_getElem]; exact hqmem (st.qHead + 1) (by omega)
      have hs0_m : s.mem (d.adjHead + u') = s₀.mem (d.adjHead + u') := hro_h u' (by omega)
      have hs1_m : s.mem (d.adjHead + (u' + 1)) = s₀.mem (d.adjHead + (u' + 1)) :=
        hro_h (u' + 1) (by omega)
      have hst_s : (Memory.spec 0).clientState s (bfsStep (d, st)) = s := by
        unfold bfsStep; dsimp only
        rw [ite_eq_right hlt, ite_eq_left hqh1, clientState_bind_read, hu'_m,
          clientState_bind_read, hs0_m, clientState_bind_read, hs1_m, clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (bfsStep (d, st)) =
          ⟨st.qHead + 1, st.qTail, s₀.mem (d.adjHead + u'), s₀.mem (d.adjHead + (u' + 1))⟩ := by
        unfold bfsStep; dsimp only
        rw [ite_eq_right hlt, ite_eq_left hqh1, clientResult_bind_read, hu'_m,
          clientResult_bind_read, hs0_m, clientResult_bind_read, hs1_m, clientResult_pure]
      refine ⟨by unfold BFSStepSafe; dsimp only
                 refine ⟨hfit1, fun h => absurd h hlt, fun _ =>
                   ⟨hfit_EV.of_le (by omega), fun _ => ?_⟩⟩
                 rw [hu'_m]
                 exact ⟨hfit_q.of_le (by omega), hfit_h.of_le (by omega),
                   hfit_EV.of_le (by omega), hfit_h.of_le (by omega)⟩,
        by unfold bfsStep; dsimp only; rw [ite_eq_right hlt, ite_eq_left hqh1]
           refine validHistory_read_bind (by omega) ?_; rw [hu'_m]
           refine validHistory_read_bind (by omega) ?_; rw [hs0_m]
           refine validHistory_read_bind (by omega) ?_; rw [hs1_m]
           exact validHistory_pure w _ _,
        by unfold bfsStep; dsimp only; rw [ite_eq_right hlt, ite_eq_left hqh1]
           refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
             memoryCost_read_bind_le fun _ _ => ?_
           simp [memoryCost_pure],
        ?_⟩
      rw [hst_s, hres_s]; dsimp only [BFSInv]
      refine ⟨hsfr, hframe, qList, hqlen, hnd, h0in, hqreach, hqmem, hrmem, hqh1,
        fun j hj p hp1 hp2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
          · exact hprev_done j h1 p hp1 hp2
          · exact hcur_done p hp1 (by rw [heIdx_eq, hcur_end]; exact hp2),
        le_rfl, hhead_mono u' hu'_lt, rfl,
        fun _ hp1 hp2 => by dsimp only [u'] at hp1 hp2; omega, Or.inr ?_⟩
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.add_zero]
      dsimp only [u, u'] at hcur_lo hcur_end hprog
      rcases hprog with ⟨_, heq⟩ | hp <;> omega
    · -- Idle complete step
      have hst_s : (Memory.spec 0).clientState s (bfsStep (d, st)) = s := by
        unfold bfsStep; dsimp only
        rw [ite_eq_right hlt, ite_eq_right hqh1, clientState_bind_read, clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (bfsStep (d, st)) = st := by
        unfold bfsStep; dsimp only
        rw [ite_eq_right hlt, ite_eq_right hqh1, clientResult_bind_read, clientResult_pure]
      refine ⟨by unfold BFSStepSafe; dsimp only
                 exact ⟨hfit1, fun h => absurd h hlt, fun _ =>
                   ⟨hfit_EV.of_le (by omega), fun h => absurd h hqh1⟩⟩,
        by unfold bfsStep; dsimp only; rw [ite_eq_right hlt, ite_eq_right hqh1]
           exact validHistory_read_bind (by omega) (validHistory_pure w _ _),
        by unfold bfsStep; dsimp only; rw [ite_eq_right hlt, ite_eq_right hqh1]
           refine memoryCost_read_bind_le fun _ _ => ?_; simp [memoryCost_pure],
        ?_⟩
      rw [hst_s, hres_s]
      exact ⟨hsfr, hframe, qList, hqlen, hnd, h0in, hqreach, hqmem, hrmem, hqh_lt, hprev_done,
        hcur_lo, hcur_hi, hcur_end, hcur_done, Or.inl ⟨heIdx_eq, by omega⟩⟩

public section

/-- **Complete Linear-Time Specification of `bfsReachProg`**:
Marks `reach[v] = 1` iff `∃ w, DawgPath edges 0 w v` (and `0` otherwise) for every `v < d.V` in at
most `4 * d.E + 5 * d.V + 5` memory operations. -/
theorem bfsReachProg_spec {w : ℕ} (d : BFSArgs) {edges : List (ℕ × ℕ × ℕ)} {s₀ : Memory.State}
    (hd : BFSDisjoint d) (hV_pos : 1 ≤ d.V)
    (hhead_mono : ∀ b < d.V, s₀.mem (d.adjHead + b) ≤ s₀.mem (d.adjHead + (b + 1)))
    (hhead_end : s₀.mem (d.adjHead + d.V) ≤ d.E)
    (hedge_iff : ∀ u < d.V, ∀ b z, (u, b, z) ∈ edges →
      z < d.V ∧ ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
        s₀.mem (d.adjDst + p) = z)
    (hedge_fwd : ∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
      s₀.mem (d.adjDst + p) < d.V ∧ ∃ b, (u, b, s₀.mem (d.adjDst + p)) ∈ edges)
    (hfr_h : d.adjHead + (d.V + 1) ≤ s₀.frontier) (hfr_d : d.adjDst + d.E ≤ s₀.frontier)
    (hfr_r : d.reach + d.V ≤ s₀.frontier) (hfr_q : d.queue + d.V ≤ s₀.frontier)
    (hfit_h : Fits w (d.adjHead + (d.V + 1))) (hfit_d : Fits w (d.adjDst + d.E))
    (hfit_r : Fits w (d.reach + d.V)) (hfit_q : Fits w (d.queue + d.V))
    (hfit_EV : Fits w (d.E + d.V + 1)) :
    let s' := (Memory.spec 0).clientState s₀ (bfsReachProg d)
    BFSSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bfsReachProg d)) ∧
      memoryCost (bfsReachProg d) s₀ ≤ 4 * d.E + 5 * d.V + 5 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.reach ≤ a ∧ a < d.reach + d.V) → ¬(d.queue ≤ a ∧ a < d.queue + d.V) →
        s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, (s'.mem (d.reach + v) = 1 ↔ ∃ pw, DawgPath edges 0 pw v) ∧
        (s'.mem (d.reach + v) = 0 ∨ s'.mem (d.reach + v) = 1)) := by
  have hfit1 : Fits w 1 := hfit_EV.of_le (by omega)
  obtain ⟨hsf_z, hv_z, hmc_z, hfr_z, hmod_z, hzero_z⟩ :=
    zeroFillProg_spec (w := w) (base := d.reach) (len := d.V) (s₀ := s₀) hfr_r hfit_r
  set s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.reach, d.V⟩) with hs₁_def
  change s₁.frontier = s₀.frontier at hfr_z
  let s₂ : Memory.State :=
    ⟨Function.update (Function.update s₁.mem d.reach 1) d.queue 0, s₁.frontier⟩
  have hs2_h : ∀ b ≤ d.V, s₂.mem (d.adjHead + b) = s₀.mem (d.adjHead + b) := fun b hb => by
    dsimp only [s₂]
    rw [Function.update_of_ne (by have := hd.hq; omega),
      Function.update_of_ne (by have := hd.hr; omega), hmod_z _ (by have := hd.hr; omega)]
  have he0_eq : s₂.mem d.adjHead = s₀.mem (d.adjHead + 0) := by
    simpa [Nat.add_zero] using hs2_h 0 (Nat.zero_le _)
  have he1_eq : s₂.mem (d.adjHead + 1) = s₀.mem (d.adjHead + 1) := hs2_h 1 hV_pos
  have hinit : BFSInv d edges s₀ (d.E + d.V)
      ⟨0, 1, s₂.mem d.adjHead, s₂.mem (d.adjHead + 1)⟩ s₂ := by
    refine ⟨hfr_z, fun a h1 h2 => by
        dsimp only [s₂]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hmod_z a h1,
      [0], rfl, List.nodup_singleton 0, List.mem_singleton_self 0,
      fun v hv => by rw [List.mem_singleton.mp hv]; exact ⟨by omega, [], DawgPath.nil 0⟩,
      fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; dsimp only [s₂]; rw [Nat.add_zero, Function.update_self]; rfl,
      fun v hv => by
        dsimp only [s₂]; rw [Function.update_of_ne (by have := hd.rq; omega)]
        by_cases hv0 : v = 0
        · subst hv0; rw [Nat.add_zero, Function.update_self]; simp
        · rw [Function.update_of_ne (by omega), hzero_z v hv]; simp [hv0],
      Nat.zero_lt_one, fun _ h => absurd h (Nat.not_lt_zero _),
      by simp [he0_eq], by rw [he0_eq, he1_eq]; exact hhead_mono 0 hV_pos, by simp [he1_eq],
      fun _ hp1 hp2 => by
        dsimp only at hp1 hp2
        simp only [List.getD_cons_zero] at hp1
        rw [he0_eq] at hp2
        omega,
      Or.inr (by simp)⟩
  have hstep := bfsStep_spec d hd hV_pos hhead_mono hhead_end hedge_fwd hfr_h hfr_d hfr_r hfr_q
    hfit_h hfit_d hfit_r hfit_q hfit_EV
  have hloop : ∀ m st s, BFSInv d edges s₀ m st s →
      iterationSafe bfsStep BFSStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate bfsStep d m st)) ∧
      memoryCost (iterate bfsStep d m st) s ≤ 4 * m ∧
      BFSInv d edges s₀ 0
        ((Memory.spec 0).clientResult s (iterate bfsStep d m st))
        ((Memory.spec 0).clientState s (iterate bfsStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro st s hi
      exact ⟨trivial, validHistory_pure w _ _, by simp [iterate],
        by rw [iterate, clientResult_pure, clientState_pure]; exact hi⟩
    | succ m ih =>
      intro st s hi
      obtain ⟨hsf, hv, hmc, hi'⟩ := hstep m st s hi
      obtain ⟨hsf', hv', hmc', hi0⟩ := ih _ _ hi'
      have hunf : iterate bfsStep d (m + 1) st = bfsStep (d, st) >>= iterate bfsStep d m := rfl
      refine ⟨⟨hsf, hsf'⟩,
        by rw [hunf]; exact validHistory_bind_step hv hv',
        by rw [hunf, memoryCost_bind']; omega,
        by rw [hunf, clientResult_bind, clientState_bind]; exact hi0⟩
  obtain ⟨hsf_l, hv_l, hmc_l, hi0⟩ := hloop (d.E + d.V) _ s₂ hinit
  set s₃ := (Memory.spec 0).clientState s₂
    (bfsLoopProg (d, (s₂.mem d.adjHead, s₂.mem (d.adjHead + 1)))) with hs₃_def
  set stEnd := (Memory.spec 0).clientResult s₂
    (bfsLoopProg (d, (s₂.mem d.adjHead, s₂.mem (d.adjHead + 1)))) with hstEnd_def
  change BFSInv d edges s₀ 0 stEnd s₃ at hi0
  obtain ⟨hfr3, hmod3, qList, hqlen, hnd, h0in, hqreach, _, hrmem, hqh_lt, hprev_done, hcur_lo,
    hcur_hi, hcur_end, hcur_done, hprog0⟩ := hi0
  have hcomplete : stEnd.eIdx = stEnd.eEnd ∧ stEnd.qHead + 1 = stEnd.qTail := by
    rcases hprog0 with hc | hge
    · exact hc
    · exfalso
      have hsum_bd :
          (∑ j ∈ Finset.range stEnd.qHead,
            (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) -
              s₀.mem (d.adjHead + qList.getD j 0))) +
          (stEnd.eIdx - s₀.mem (d.adjHead + qList.getD stEnd.qHead 0)) ≤ d.E := by
        have h1 : (∑ j ∈ Finset.range stEnd.qHead,
              (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) -
                s₀.mem (d.adjHead + qList.getD j 0))) +
            (s₀.mem (d.adjHead + (qList.getD stEnd.qHead 0 + 1)) -
              s₀.mem (d.adjHead + qList.getD stEnd.qHead 0)) =
            ∑ j ∈ Finset.range (stEnd.qHead + 1),
              (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) -
                s₀.mem (d.adjHead + qList.getD j 0)) := by
          rw [Finset.sum_range_succ]
        have h2 : (∑ j ∈ Finset.range (stEnd.qHead + 1),
              (s₀.mem (d.adjHead + (qList.getD j 0 + 1)) -
                s₀.mem (d.adjHead + qList.getD j 0))) =
            ∑ u ∈ (Finset.range (stEnd.qHead + 1)).image (fun j => qList.getD j 0),
              (s₀.mem (d.adjHead + (u + 1)) - s₀.mem (d.adjHead + u)) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' : a < qList.length := by have := Finset.mem_range.mp ha; omega
          have hb' : b < qList.length := by have := Finset.mem_range.mp hb; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
            List.getElem?_eq_getElem hb', Option.getD_some] at hab
          exact (List.Nodup.getElem_inj_iff hnd).mp hab
        have h3 : (Finset.range (stEnd.qHead + 1)).image (fun j => qList.getD j 0) ⊆
            Finset.range d.V := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have hj' : j < qList.length := by have := Finset.mem_range.mp hj; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact Finset.mem_range.mpr (hqreach _ (List.getElem_mem hj')).1
        have h4 := sum_deg_le (h := fun b => s₀.mem (d.adjHead + b)) hhead_mono h3
        rw [← h2] at h4
        omega
      have hqtail_le : stEnd.qTail ≤ d.V := by
        have hsub' : qList.toFinset ⊆ Finset.range d.V := fun x hx =>
          Finset.mem_range.mpr (hqreach x (List.mem_toFinset.mp hx)).1
        have hc := Finset.card_le_card hsub'
        rw [List.toFinset_card_of_nodup hnd, hqlen, Finset.card_range] at hc; exact hc
      omega
  have hclosed : ∀ u ∈ qList, ∀ b z, (u, b, z) ∈ edges → z ∈ qList := by
    intro u hu b z hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, p, hp1, hp2, hpd⟩ := hedge_iff _ (hqreach _ (List.getElem_mem hj)).1 b z hmem
    have hgdj : qList.getD j 0 = qList[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [← hpd]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < stEnd.qHead + 1) with hltj | rfl
    · exact hprev_done j hltj p (hgdj.symm ▸ hp1) (hgdj.symm ▸ hp2)
    · exact hcur_done p (hgdj.symm ▸ hp1) (by rw [hcomplete.1, hcur_end, hgdj]; exact hp2)
  have hall_reach : ∀ v, (∃ pw, DawgPath edges 0 pw v) ↔ v ∈ qList := by
    intro v
    constructor
    · rintro ⟨pw, hpw⟩
      induction hpw with
      | nil => exact h0in
      | snoc _ hedge ih => exact hclosed _ ih _ _ hedge
    · intro hv; exact (hqreach v hv).2
  have hst_all : (Memory.spec 0).clientState s₀ (bfsReachProg d) = s₃ := by
    unfold bfsReachProg
    rw [clientState_bind, ← hs₁_def, clientState_bind_write, clientState_bind_write,
      clientState_bind_read, clientState_bind_read, clientState_bind, ← hs₃_def, clientState_pure]
  have hsf_all : BFSSafe w d s₀ := by
    unfold BFSSafe; dsimp only; rw [← hs₁_def]
    exact ⟨hfit1, hfit_h.of_le (by omega), hsf_z,
      ⟨hfit1, hfit_EV.of_le (by dsimp only; omega), hsf_l⟩⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (bfsReachProg d)) := by
    unfold bfsReachProg
    refine validHistory_bind_step hv_z ?_; rw [← hs₁_def]
    refine validHistory_write_bind (by omega) hfit1 ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_read_bind (by dsimp only; omega) ?_
    refine validHistory_read_bind (by dsimp only; omega) ?_
    exact validHistory_bind_step hv_l (validHistory_pure w _ _)
  have hmc_all : memoryCost (bfsReachProg d) s₀ ≤ 4 * d.E + 5 * d.V + 5 := by
    unfold bfsReachProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_pure]
    change memoryCost (zeroFillProg ⟨d.reach, d.V⟩) s₀ +
      (1 + (1 + (1 + (1 + (memoryCost (iterate bfsStep d (d.E + d.V)
        ⟨0, 1, s₂.mem d.adjHead, s₂.mem (d.adjHead + 1)⟩) s₂ + 0))))) ≤ _
    omega
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfr3,
    fun a h1 h2 => by rw [hst_all]; exact hmod3 a h1 h2,
    fun v hv => by
      rw [hst_all, hrmem v hv, hall_reach v]
      by_cases hvin : v ∈ qList
      · simp [hvin]
      · simp [hvin]⟩

end

/-! ### Depth-based topological sort (`topoSortProg`) -/

private theorem nat_count_congr_topo {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ {n : ℕ}, (∀ i < n, p i ↔ q i) → Nat.count p n = Nat.count q n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, nat_count_congr_topo fun i hi => h i (Nat.lt_succ_of_lt hi)]
    by_cases hp : p n
    · have hq := (h n (Nat.lt_succ_self n)).mp hp; simp [hp, hq]
    · have hq : ¬q n := fun hq => hp ((h n (Nat.lt_succ_self n)).mpr hq); simp [hp, hq]

private theorem nat_count_le_of_imp_topo {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j → q j) : ∀ n, Nat.count p n ≤ Nat.count q n
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.count_succ, Nat.count_succ]
    have ih := nat_count_le_of_imp_topo h n
    by_cases hp : p n
    · have hq := h n hp; simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega

private theorem nat_count_eq_of_forall_topo {p : ℕ → Prop} [DecidablePred p] :
    ∀ {n : ℕ}, (∀ i < n, p i) → Nat.count p n = n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, nat_count_eq_of_forall_topo fun i hi => h i (Nat.lt_succ_of_lt hi),
      ite_eq_left (h n (Nat.lt_succ_self n))]

public section

/-- Seven-word descriptor for `O(V + n)` bucket sort of vertices `0..V-1` by `depth[v] ≤ n`. -/
structure TopoArgs where
  /-- Input `depth[0..V)` base address. -/
  depthBase : ℕ
  /-- Scratch range buffer `valBuf[0..V)` base address. -/
  valBuf : ℕ
  /-- Scratch CSR offset buffer `headBuf[0..n+2)` base address. -/
  headBuf : ℕ
  /-- Scratch CSR cursor buffer `curBuf[0..n+1)` base address. -/
  curBuf : ℕ
  /-- Output vertex order `topo[0..V)` base address. -/
  topoBase : ℕ
  /-- Number of vertices `V`. -/
  V : ℕ
  /-- Maximum depth bound `n` (`depth[u] ≤ n`, bucket count `B = n + 1`). -/
  n : ℕ

/-- Faithful seven-word encoding of `TopoArgs`. -/
word_enc_structure encTopoArgs : TopoArgs where
  depthBase : wordWords, valBuf : wordWords, headBuf : wordWords, curBuf : wordWords,
  topoBase : wordWords, V : wordWords, n : wordWords

/-- Registered `WordEncoding` for `TopoArgs`. -/
instance : WordEncoding TopoArgs := ⟨7, encTopoArgs⟩

/-- Monotone non-overlapping layout for `topoSortProg`. -/
structure TopoLayout (d : TopoArgs) : Prop where
  /-- `depth` disjoint from `valBuf`. -/
  dv : d.depthBase + d.V ≤ d.valBuf ∨ d.valBuf + d.V ≤ d.depthBase
  /-- `depth` disjoint from `headBuf`. -/
  dh : d.depthBase + d.V ≤ d.headBuf ∨ d.headBuf + (d.n + 2) ≤ d.depthBase
  /-- `depth` disjoint from `curBuf`. -/
  dc : d.depthBase + d.V ≤ d.curBuf ∨ d.curBuf + (d.n + 1) ≤ d.depthBase
  /-- `depth` disjoint from `topoBase`. -/
  dt : d.depthBase + d.V ≤ d.topoBase ∨ d.topoBase + d.V ≤ d.depthBase
  /-- `valBuf` precedes `headBuf`. -/
  vh : d.valBuf + d.V ≤ d.headBuf
  /-- `headBuf` precedes `curBuf`. -/
  hc : d.headBuf + (d.n + 2) ≤ d.curBuf
  /-- `curBuf` precedes `topoBase`. -/
  ct : d.curBuf + (d.n + 1) ≤ d.topoBase

/-- `O(V + n)` `Memory.Prog` sorting vertices `0..V-1` in non-decreasing `depth` order via
`initRangeProg` and `csrFromKeysProg`. -/
def topoSortProg (d : TopoArgs) : Memory.Prog ℕ := do
  let _ ← initRangeProg ⟨d.valBuf, d.V⟩
  let _ ← csrFromKeysProg ⟨d.depthBase, d.valBuf, d.headBuf, d.curBuf, d.topoBase, d.V, d.n + 1⟩
  pure d.V

/-- Safety precondition for `topoSortProg`. -/
def TopoSafe (w : ℕ) (d : TopoArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (initRangeProg ⟨d.valBuf, d.V⟩)
  Fits w 1 ∧ Fits w (d.n + 1) ∧ InitRangeSafe w ⟨d.valBuf, d.V⟩ s ∧
    CSRSafe w ⟨d.depthBase, d.valBuf, d.headBuf, d.curBuf, d.topoBase, d.V, d.n + 1⟩ s₁

/-- `realize` certificate for `topoSortProg` (`Realizes .exact`, zero local work). -/
theorem topoSortProg_realizes :
    Realizes .exact topoSortProg encTopoArgs wordWords TopoSafe (fun _ _ => 0) := by
  unfold topoSortProg
  realize [initRangeProg_realizes, csrFromKeysProg_realizes]
  all_goals
    rcases h with ⟨_, hn1, hi, hc⟩
    first | exact hn1 | exact hi | exact hc

/-- **Complete Linear-Time Specification of `topoSortProg`**:
Produces a permutation `topo[0..V)` of `0..V-1` in non-decreasing `depth` order in at most
`9 * d.V + 6 * d.n + 7` memory operations. -/
theorem topoSortProg_spec {w : ℕ} (d : TopoArgs) {s₀ : Memory.State}
    (hl : TopoLayout d)
    (hdep_le : ∀ u < d.V, s₀.mem (d.depthBase + u) ≤ d.n)
    (hfr_d : d.depthBase + d.V ≤ s₀.frontier)
    (hfr_t : d.topoBase + d.V ≤ s₀.frontier)
    (hfit_d : Fits w (d.depthBase + d.V))
    (hfit_t : Fits w (d.topoBase + d.V))
    (hfit_Vn : Fits w (d.V + d.n + 2)) :
    let s' := (Memory.spec 0).clientState s₀ (topoSortProg d)
    TopoSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (topoSortProg d)) ∧
      memoryCost (topoSortProg d) s₀ ≤ 9 * d.V + 6 * d.n + 7 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.valBuf ≤ a ∧ a < d.topoBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ p < d.V, s'.mem (d.topoBase + p) < d.V) ∧
      (∀ u < d.V, ∃ p < d.V, s'.mem (d.topoBase + p) = u) ∧
      (∀ p₁ p₂, p₁ < p₂ → p₂ < d.V →
        s₀.mem (d.depthBase + s'.mem (d.topoBase + p₁)) ≤
          s₀.mem (d.depthBase + s'.mem (d.topoBase + p₂))) := by
  have hvh := hl.vh; have hhc := hl.hc; have hct := hl.ct
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hinit1⟩ :=
    initRangeProg_spec (w := w) (base := d.valBuf) (len := d.V) (s₀ := s₀)
      (by omega) (hfit_t.of_le (by omega))
  set s₁ := (Memory.spec 0).clientState s₀ (initRangeProg ⟨d.valBuf, d.V⟩) with hs₁_def
  change s₁.frontier = s₀.frontier at hfr1
  have hs1_d : ∀ u < d.V, s₁.mem (d.depthBase + u) = s₀.mem (d.depthBase + u) := fun u hu =>
    hmod1 _ (by have := hl.dv; omega)
  let keyFn : ℕ → ℕ := fun u => s₀.mem (d.depthBase + u)
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hhead2, hout2⟩ :=
    csrFromKeysProg_spec (w := w) ⟨d.depthBase, d.valBuf, d.headBuf, d.curBuf, d.topoBase,
      d.V, d.n + 1⟩ (s₀ := s₁)
      ⟨by have := hl.dh; dsimp only; omega, by have := hl.dc; dsimp only; omega,
       by have := hl.dt; dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      hfit_d (hfit_t.of_le (by dsimp only; omega)) (hfit_t.of_le (by dsimp only; omega))
      (hfit_t.of_le (by dsimp only; omega)) hfit_t
      (fun u hu => by
        dsimp only at hu ⊢; rw [hinit1 u hu]; exact hfit_Vn.of_le (by omega))
      (fun u hu => by
        dsimp only at hu ⊢; rw [hs1_d u hu]; have := hdep_le u hu; omega)
  set s₂ := (Memory.spec 0).clientState s₁
    (csrFromKeysProg ⟨d.depthBase, d.valBuf, d.headBuf, d.curBuf, d.topoBase, d.V, d.n + 1⟩)
    with hs₂_def
  change s₂.frontier = s₁.frontier at hfr2
  have hout2' : ∀ u < d.V, s₂.mem (d.topoBase + position keyFn d.V u) = u := by
    intro u hu
    have hpos_eq : position (fun j => s₁.mem (d.depthBase + j)) d.V u = position keyFn d.V u := by
      unfold position; dsimp only
      congr 1
      · exact nat_count_congr_topo fun j hj => by simp only [hs1_d j hj, hs1_d u hu, keyFn]
      · exact nat_count_congr_topo fun j hj => by
          simp only [hs1_d j (lt_trans hj hu), hs1_d u hu, keyFn]
    have h1 := hout2 u hu; dsimp only at h1
    rwa [hpos_eq, hinit1 u hu] at h1
  have hsurj : ∀ p < d.V, ∃ u < d.V, position keyFn d.V u = p := fun p hp => by
    have hlt_end : p < Nat.count (fun j => keyFn j < d.n + 1) d.V := by
      rw [nat_count_eq_of_forall_topo
        (fun i hi => by dsimp only [keyFn]; have := hdep_le i hi; omega)]
      exact hp
    have aux : ∀ b ≤ d.n + 1, p < Nat.count (fun j => keyFn j < b) d.V →
        ∃ k < b, Nat.count (fun j => keyFn j < k) d.V ≤ p ∧
          p < Nat.count (fun j => keyFn j < k + 1) d.V := by
      intro b; induction b with
      | zero => intro _ h; simp at h
      | succ b ihb =>
        intro hb hlt
        by_cases hle : Nat.count (fun j => keyFn j < b) d.V ≤ p
        · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
        · obtain ⟨k, hk, h1, h2⟩ := ihb (by omega) (by omega)
          exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    obtain ⟨k, _, h1, h2⟩ := aux (d.n + 1) le_rfl hlt_end
    obtain ⟨u, hu, _, hpu⟩ := exists_index_of_mem_csr_bucket keyFn h1 h2
    exact ⟨u, hu, hpu⟩
  have hst_all : (Memory.spec 0).clientState s₀ (topoSortProg d) = s₂ := by
    unfold topoSortProg; rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def,
      clientState_pure]
  have hsf_all : TopoSafe w d s₀ := by
    unfold TopoSafe; dsimp only; rw [← hs₁_def]
    exact ⟨hfit_Vn.of_le (by omega), hfit_Vn.of_le (by omega), hsf1, hsf2⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (topoSortProg d)) := by
    unfold topoSortProg
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    exact validHistory_bind_step hv2 (validHistory_pure w _ _)
  have hmc_all : memoryCost (topoSortProg d) s₀ ≤ 9 * d.V + 6 * d.n + 7 := by
    unfold topoSortProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', memoryCost_pure]
    dsimp only at hmc1 hmc2; omega
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfr2.trans hfr1,
    fun a ha => by
      rw [hst_all]
      exact (hmod2 a (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        (hmod1 a (by omega)),
    fun p hp => by
      rw [hst_all]; obtain ⟨u, hu, rfl⟩ := hsurj p hp; rw [hout2' u hu]; exact hu,
    fun u hu => ⟨position keyFn d.V u, position_lt keyFn hu, by rw [hst_all]; exact hout2' u hu⟩,
    fun p₁ p₂ hp12 hp2 => by
      rw [hst_all]
      obtain ⟨u₁, hu₁, rfl⟩ := hsurj p₁ (lt_trans hp12 hp2)
      obtain ⟨u₂, hu₂, rfl⟩ := hsurj p₂ hp2
      rw [hout2' u₁ hu₁, hout2' u₂ hu₂]
      by_contra hgt
      have hlt : keyFn u₂ < keyFn u₁ := Nat.lt_of_not_le hgt
      have h1 := position_mem_csr_bucket keyFn hu₁
      have h2 := position_mem_csr_bucket keyFn hu₂
      have hmono : Nat.count (fun j => keyFn j < keyFn u₂ + 1) d.V ≤
          Nat.count (fun j => keyFn j < keyFn u₁) d.V :=
        nat_count_le_of_imp_topo (fun _ h => lt_of_lt_of_le h hlt) _
      omega⟩

end

end Papers.arxiv_2307_01967
