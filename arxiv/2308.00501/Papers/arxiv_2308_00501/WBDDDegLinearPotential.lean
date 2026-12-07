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

public import Papers.arxiv_2308_00501.WBDDDegLinearCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Linear `O(n + m)` Potential & Amortized Cost Bounds (`WBDDDegLinearPotential`)

Proves the queue-capacity monotonicity (`wStep_queueCap_le`) and amortized linear potential
decrease (`wStep_potential`) for the pure Rules 2–5 worklist state machine (`WBDDDegLinearCore`).

## Main definitions

* `Papers.«arxiv-2308.00501».wQueueCap`, `wPotential`, `wStepCharge`

## Main results

* `Papers.«arxiv-2308.00501».wInit_queueCap`, `wStep_queueCap_le`
* `Papers.«arxiv-2308.00501».wInit_potential`, `wStep_potential`
* `Papers.«arxiv-2308.00501».wStep_ok_false_queue`, `wStep_iterate_fix`, `wStepCharge_50_20_ge`
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

/-! ### Queue capacity and linear `O(n + m)` amortized potential bounds -/

/-- Remaining queue capacity invariant: `s.queue.length + ∑_{alive v} (adj v).length`. -/
def wQueueCap (G : WBDDCSRInstance) (s : WState G.n) : ℕ :=
  s.queue.length + ∑ v : Fin G.n, if s.alive v then (G.adj v).length else 0

theorem wQueueCap_eq_zero_queue {G : WBDDCSRInstance} {s : WState G.n}
    (h : wQueueCap G s = 0) : s.queue = [] := by
  have hlen : s.queue.length = 0 := by unfold wQueueCap at h; omega
  exact List.length_eq_zero_iff.mp hlen

theorem wInit_queueCap (G : WBDDCSRInstance) :
    wQueueCap G (wInit G) = G.n + G.mDir := by
  simp only [wQueueCap, wInit_queue, wInit_alive, List.length_finRange, ↓reduceIte,
    G.mDir_eq_sum]

theorem sum_alive_update_false {n : ℕ} (f : Fin n → ℕ) (alive : Fin n → Bool) (v : Fin n)
    (hval : alive v = true) :
    (∑ x : Fin n, if Function.update alive v false x then f x else 0) + f v =
      ∑ x : Fin n, if alive x then f x else 0 := by
  have hsplit : (∑ x : Fin n, if alive x then f x else 0) =
      (if alive v then f v else 0) +
        ∑ x ∈ Finset.univ.erase v, if alive x then f x else 0 :=
    (Finset.add_sum_erase Finset.univ
      (fun x => if alive x then f x else 0) (Finset.mem_univ v)).symm
  have hsplit' : (∑ x : Fin n, if Function.update alive v false x then f x else 0) =
      (if Function.update alive v false v then f v else 0) +
        ∑ x ∈ Finset.univ.erase v, if Function.update alive v false x then f x else 0 :=
    (Finset.add_sum_erase Finset.univ
      (fun x => if Function.update alive v false x then f x else 0) (Finset.mem_univ v)).symm
  have hcongr : (∑ x ∈ Finset.univ.erase v,
      if Function.update alive v false x then f x else 0) =
      ∑ x ∈ Finset.univ.erase v, if alive x then f x else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    simp [Function.update_of_ne hxv]
  rw [hsplit, hsplit', hcongr, hval, Function.update_self]
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

/-- Potential function for the `O(n + m)` runtime bound:
`C_pop * queue.length + ∑_{alive v} (C_edge * (adj v).length + C_pop + C_edge)`. -/
def wPotential (C_pop C_edge : ℕ) (G : WBDDCSRInstance) (s : WState G.n) : ℕ :=
  C_pop * s.queue.length +
    ∑ v : Fin G.n, if s.alive v then C_edge * (G.adj v).length + C_pop + C_edge else 0

theorem wInit_potential (C_pop C_edge : ℕ) (G : WBDDCSRInstance) :
    wPotential C_pop C_edge G (wInit G) =
      (2 * C_pop + C_edge) * G.n + C_edge * G.mDir := by
  unfold wPotential
  simp only [wInit_queue, wInit_alive, List.length_finRange, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Finset.mul_sum, ← G.mDir_eq_sum]
  ring

/-- Cost charged to a single `wStep` transition (upper bound on Word-RAM instructions in
`mainLoopBody`, excluding the 2 loop-control instructions). -/
def wStepCharge (K_pop K_edge : ℕ) (G : WBDDCSRInstance) (s : WState G.n) : ℕ :=
  if s.ok = false then 0
  else match s.queue with
  | [] => 0
  | v :: _ =>
    if s.alive v = false then K_pop
    else
      let d := s.deg v
      let wv0 := s.wt v
      let wv := if d + wv0 < G.r then G.r - d else wv0
      if G.r < wv then
        if s.k = 0 then K_pop else K_pop + K_edge * (G.adj v).length
      else if d = 0 then K_pop
      else if d = 1 then
        if wv < G.r then K_pop + K_edge * (G.adj v).length
        else if s.k = 0 then K_pop
        else
          let u := findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩
          K_pop + K_edge * ((G.adj v).length + (G.adj u).length)
      else K_pop

theorem wStepCharge_cons_dead (K_pop K_edge : ℕ) (G : WBDDCSRInstance) (s : WState G.n)
    (v : Fin G.n) (q' : List (Fin G.n)) (hok : s.ok = true) (hq : s.queue = v :: q')
    (hval : s.alive v = false) :
    wStepCharge K_pop K_edge G s = K_pop := by
  simp [wStepCharge, hok, hq, hval]

theorem wStepCharge_50_20_ge (G : WBDDCSRInstance) (s : WState G.n) (v : Fin G.n)
    (q' : List (Fin G.n)) (hok_t : s.ok = true) (hq : s.queue = v :: q')
    (hval_t : s.alive v = true) :
    (let d := s.deg v
     let wv0 := s.wt v
     let wv := if d + wv0 < G.r then G.r - d else wv0
     if G.r < wv then
       if s.k = 0 then 5 else 20 * (G.adj v).length + 14
     else if d = 0 then 6
     else if d = 1 then
       if wv < G.r then 10 * (G.adj v).length + 28
       else if s.k = 0 then 8
       else 10 * (G.adj v).length +
         20 * (G.adj (findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩)).length + 26
     else 6) + 16 ≤ wStepCharge 50 20 G s := by
  simp only [wStepCharge, hok_t, hq, hval_t, Bool.true_eq_false, ↓reduceIte]
  repeat split_ifs
  all_goals omega

theorem wStepCharge_50_20_ge_wordRAM (G : WBDDCSRInstance) (s : WState G.n) (v : Fin G.n)
    (q' : List (Fin G.n)) (hok_t : s.ok = true) (hq : s.queue = v :: q')
    (hval_t : s.alive v = true) :
    (let d := s.deg v
     let wv0 := s.wt v
     let wv := if d + wv0 < G.r then G.r - d else wv0
     if G.r < wv then
       if s.k = 0 then 5 else 20 * (G.adj v).length + 14
     else if d = 0 then 6
     else if d = 1 then
       if wv < G.r then 10 * (G.adj v).length + 30
       else if s.k = 0 then 10
       else 10 * (G.adj v).length +
         20 * (G.adj (findAliveNeighbor (G.adj v) s.alive ⟨0, v.pos⟩)).length + 28
     else 7) + 20 ≤ wStepCharge 50 20 G s := by
  simp only [wStepCharge, hok_t, hq, hval_t, Bool.true_eq_false, ↓reduceIte]
  repeat split_ifs
  all_goals omega

theorem wStep_ok_false_queue (G : WBDDCSRInstance) (s : WState G.n)
    (h : s.ok = false → s.queue = []) :
    (wStep G s).ok = false → (wStep G s).queue = [] := by
  intro hokf
  rw [wStep_eq_def] at hokf ⊢
  by_cases hsok : s.ok = false
  · simpa [hsok] using h hsok
  · have hsok_t : s.ok = true := Bool.eq_true_of_not_eq_false hsok
    cases hq : s.queue with
    | nil => simp [hsok_t, hq]
    | cons v q' =>
      dsimp only at hokf ⊢
      simp only [hsok_t, Bool.true_eq_false, ↓reduceIte, hq] at hokf ⊢
      split_ifs at hokf ⊢
      all_goals try rfl
      all_goals rw [pushAliveNeighbors_ok] at hokf; cases hokf

theorem wStep_eq_self_of_terminal (G : WBDDCSRInstance) (s : WState G.n)
    (h : s.ok = false ∨ s.queue = []) : wStep G s = s := by
  rw [wStep_eq_def]
  by_cases hok : s.ok = true
  · rcases h with h | h
    · rw [hok] at h; cases h
    · simp [hok, h]
  · simp [hok]

theorem wStep_iterate_fix (G : WBDDCSRInstance) (s : WState G.n)
    (h : s.ok = false ∨ s.queue = []) (n : ℕ) : (wStep G)^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, wStep_eq_self_of_terminal G s h]

theorem wStep_queueCap_le (G : WBDDCSRInstance) {s : WState G.n} (hs : WInv G s) :
    wQueueCap G (wStep G s) + (if s.ok = true ∧ s.queue ≠ [] then 1 else 0) ≤ wQueueCap G s := by
  rcases (WInv_iff G s).mp hs with ⟨_, hdeg, _, _, hnd, hinQ, _, _⟩
  rw [wStep_eq_def]
  unfold wQueueCap
  by_cases hok : s.ok = false
  · simp [hok]
  have hok_t : s.ok = true := Bool.eq_true_of_not_eq_false hok
  simp only [hok_t, Bool.true_eq_false, ↓reduceIte]
  cases hq : s.queue with
  | nil => simp [hq]
  | cons v q' =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte, List.length_cons]
    by_cases hval : s.alive v = false
    · simp [hval]
    have hval_t : s.alive v = true := Bool.eq_true_of_not_eq_false hval
    simp only [hval_t, Bool.true_eq_false, ↓reduceIte]
    rw [hq] at hnd hinQ
    have hnd_q' : q'.Nodup := (List.nodup_cons.mp hnd).2
    set s1 : WState G.n := { s with queue := q' }
    set s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
    have hs2_inQ : ∀ z, s2.alive z = true → s2.inQ z = decide (z ∈ s2.queue) :=
      s2_inQ_eq hok_t (List.nodup_cons.mp hnd).1 hinQ
    set d := s2.deg v
    set wv0 := s2.wt v
    set wv := if d + wv0 < G.r then G.r - d else wv0
    set s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
    have hsum_v := sum_alive_update_false (fun x => (G.adj x).length) s.alive v hval_t
    by_cases hw_hi : G.r < wv
    · simp only [hw_hi, ↓reduceIte]
      by_cases hk0 : s3.k = 0
      · have hk0' : s.k = 0 := hk0
        simp only [hk0', ↓reduceIte, List.length_nil]
        change 0 + (∑ x : Fin G.n, if s3.alive x then (G.adj x).length else 0) + 1 ≤ _
        have hsum_le : (∑ x : Fin G.n, if s3.alive x then (G.adj x).length else 0) =
            ∑ x : Fin G.n, if s.alive x then (G.adj x).length else 0 := rfl
        rw [hsum_le]; omega
      · have hk0' : s.k ≠ 0 := hk0
        simp only [hk0', ↓reduceIte]
        set s4 : WState G.n :=
          { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
        obtain ⟨_, _, pal, _, _, _, _, _, hqlen⟩ :=
          pushAliveNeighbors_nodup_and_mem (G.adj v) s4 hnd_q'
            (fun z hz => hs2_inQ z (alive_of_update_false hz))
        have hsum_al : (∑ x : Fin G.n,
            if (pushAliveNeighbors (G.adj v) s4).alive x then (G.adj x).length else 0) =
            ∑ x : Fin G.n, if Function.update s.alive v false x then (G.adj x).length else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pal x]
        dsimp only [s4, s3, s2, s1] at hsum_al hqlen
        simp only [hok_t] at hsum_al hqlen
        rw [hsum_al]
        change (pushAliveNeighbors (G.adj v) _).queue.length + _ + 1 ≤ _
        omega
    simp only [hw_hi, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      change q'.length +
        (∑ x : Fin G.n, if Function.update s.alive v false x then (G.adj x).length else 0) + 1 ≤ _
      omega
    simp only [hd0, ↓reduceIte]
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceIte]
      have hfilt1 : ((G.adj v).filter fun u => s.alive u).length = 1 := by
        have := hdeg v hval_t; dsimp [d, s2, s1] at hd1; omega
      obtain ⟨hu_adj, hu_al, _⟩ :=
        findAliveNeighbor_spec (G.adj v) s3.alive ⟨0, v.pos⟩ (G.adj_nodup v) hfilt1
      set u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
      have huv : u ≠ v := fun h => G.adj_irrefl v (h ▸ hu_adj)
      have hv_adj_pos : 1 ≤ (G.adj v).length := List.length_pos_of_mem hu_adj
      by_cases hwv_lt : wv < G.r
      · simp only [hwv_lt, ↓reduceIte]
        split_ifs
        · change q'.length +
            (∑ x : Fin G.n, if Function.update s.alive v false x then (G.adj x).length else 0) +
            1 ≤ _
          omega
        · simp only [List.length_append, List.length_singleton]
          change q'.length + 1 +
            (∑ x : Fin G.n, if Function.update s.alive v false x then (G.adj x).length else 0) +
            1 ≤ _
          omega
      · simp only [hwv_lt, ↓reduceIte]
        by_cases hk0 : s3.k = 0
        · have hk0' : s.k = 0 := hk0
          simp only [hk0', ↓reduceIte, List.length_nil]
          change 0 + (∑ x : Fin G.n, if s3.alive x then (G.adj x).length else 0) + 1 ≤ _
          have hsum_eq : (∑ x : Fin G.n, if s3.alive x then (G.adj x).length else 0) =
              ∑ x : Fin G.n, if s.alive x then (G.adj x).length else 0 := rfl
          rw [hsum_eq]; omega
        · have hk0' : s.k ≠ 0 := hk0
          simp only [hk0', ↓reduceIte]
          set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
          set s5 : WState G.n :=
            { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
          obtain ⟨_, _, pal, _, _, _, _, _, hqlen⟩ :=
            pushAliveNeighbors_nodup_and_mem (G.adj u) s5 hnd_q'
              (fun z hz => hs2_inQ z (alive_of_update_false (alive_of_update_false hz)))
          have hsum_u := sum_alive_update_false (fun x => (G.adj x).length)
            (Function.update s.alive v false) u
            (by simpa [Function.update_of_ne huv] using hu_al)
          have hsum_al : (∑ x : Fin G.n,
              if (pushAliveNeighbors (G.adj u) s5).alive x then (G.adj x).length else 0) =
              ∑ x : Fin G.n,
                if Function.update (Function.update s.alive v false) u false x then
                  (G.adj x).length else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [pal x]
          dsimp only [s5, s4, s3, s2, s1] at hsum_al hqlen
          simp only [hok_t] at hsum_al hqlen
          rw [hsum_al]
          change (pushAliveNeighbors (G.adj u) _).queue.length + _ + 1 ≤ _
          omega
    · simp only [hd1, ↓reduceIte]
      change q'.length + (∑ x : Fin G.n, if s.alive x then (G.adj x).length else 0) + 1 ≤ _
      omega

theorem wStep_potential {C_pop C_edge K_pop K_edge : ℕ}
    (hpop : K_pop + 2 ≤ C_pop) (hedge : K_edge + C_pop ≤ C_edge)
    (G : WBDDCSRInstance) {s : WState G.n} (hs : WInv G s)
    (hactive : s.ok = true ∧ s.queue ≠ []) :
    wPotential C_pop C_edge G (wStep G s) + wStepCharge K_pop K_edge G s + 2 ≤
      wPotential C_pop C_edge G s := by
  rcases (WInv_iff G s).mp hs with ⟨_, hdeg, _, _, hnd, hinQ, _, _⟩
  rcases hactive with ⟨hok_t, hqne⟩
  cases hq : s.queue with
  | nil => exact (hqne hq).elim
  | cons v q' =>
    rw [wStep_eq_def]
    unfold wStepCharge wPotential
    simp only [hok_t, Bool.true_eq_false, ↓reduceIte, hq, List.length_cons]
    by_cases hval : s.alive v = false
    · simp only [hval, ↓reduceIte]
      have hmul : C_pop * (q'.length + 1) = C_pop * q'.length + C_pop := by ring
      omega
    have hval_t : s.alive v = true := Bool.eq_true_of_not_eq_false hval
    simp only [hval_t, Bool.true_eq_false, ↓reduceIte]
    rw [hq] at hnd hinQ
    have hnd_q' : q'.Nodup := (List.nodup_cons.mp hnd).2
    set s1 : WState G.n := { s with queue := q' }
    set s2 : WState G.n := { s1 with inQ := Function.update s1.inQ v false }
    have hs2_inQ : ∀ z, s2.alive z = true → s2.inQ z = decide (z ∈ s2.queue) :=
      s2_inQ_eq hok_t (List.nodup_cons.mp hnd).1 hinQ
    set d := s2.deg v
    set wv0 := s2.wt v
    set wv := if d + wv0 < G.r then G.r - d else wv0
    set s3 : WState G.n := { s2 with wt := Function.update s2.wt v wv }
    have hsum_v := sum_alive_update_false
      (fun x => C_edge * (G.adj x).length + C_pop + C_edge) s.alive v hval_t
    have hmul_q : C_pop * (q'.length + 1) = C_pop * q'.length + C_pop := by ring
    by_cases hw_hi : G.r < wv
    · simp only [hw_hi, ↓reduceIte]
      by_cases hk0 : s3.k = 0
      · have hk0' : s.k = 0 := hk0
        simp only [hk0', ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.zero_add]
        have hsum_eq : (∑ x : Fin G.n,
            if s3.alive x then C_edge * (G.adj x).length + C_pop + C_edge else 0) =
            ∑ x : Fin G.n, if s.alive x then C_edge * (G.adj x).length + C_pop + C_edge else 0 :=
          rfl
        rw [hsum_eq]
        nlinarith
      · have hk0' : s.k ≠ 0 := hk0
        simp only [hk0', ↓reduceIte]
        set s4 : WState G.n :=
          { s3 with k := s3.k - 1, alive := Function.update s3.alive v false }
        obtain ⟨_, _, pal, _, _, _, _, _, hqlen⟩ :=
          pushAliveNeighbors_nodup_and_mem (G.adj v) s4 hnd_q'
            (fun z hz => hs2_inQ z (alive_of_update_false hz))
        have hsum_al : (∑ x : Fin G.n,
            if (pushAliveNeighbors (G.adj v) s4).alive x then
              C_edge * (G.adj x).length + C_pop + C_edge else 0) =
            ∑ x : Fin G.n,
              if Function.update s.alive v false x then
                C_edge * (G.adj x).length + C_pop + C_edge else 0 := by
          refine Finset.sum_congr rfl fun x _ => by rw [pal x]
        dsimp only [s4, s3, s2, s1] at hsum_al hqlen
        simp only [hok_t] at hsum_al hqlen
        rw [hsum_al]
        have hmul_push : C_pop * (pushAliveNeighbors (G.adj v)
            { alive := Function.update s.alive v false, deg := s.deg,
              wt := Function.update s.wt v wv, k := s.k - 1, ok := true,
              queue := q', inQ := Function.update s.inQ v false }).queue.length ≤
            C_pop * q'.length + C_pop * (G.adj v).length := by
          calc C_pop * (pushAliveNeighbors (G.adj v) _).queue.length
              ≤ C_pop * (q'.length + (G.adj v).length) := Nat.mul_le_mul_left _ hqlen
            _ = C_pop * q'.length + C_pop * (G.adj v).length := by ring
        have hmul_edge : K_edge * (G.adj v).length + C_pop * (G.adj v).length ≤
            C_edge * (G.adj v).length := by
          nlinarith
        omega
    simp only [hw_hi, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      have hsum_eq : (∑ x : Fin G.n,
          if ({ s3 with alive := Function.update s3.alive v false } : WState G.n).alive x then
            C_edge * (G.adj x).length + C_pop + C_edge else 0) =
          ∑ x : Fin G.n,
            if Function.update s.alive v false x then
              C_edge * (G.adj x).length + C_pop + C_edge else 0 := rfl
      rw [hsum_eq]
      omega
    simp only [hd0, ↓reduceIte]
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceIte]
      have hfilt1 : ((G.adj v).filter fun u => s.alive u).length = 1 := by
        have := hdeg v hval_t; dsimp [d, s2, s1] at hd1; omega
      obtain ⟨hu_adj, hu_al, _⟩ :=
        findAliveNeighbor_spec (G.adj v) s3.alive ⟨0, v.pos⟩ (G.adj_nodup v) hfilt1
      set u := findAliveNeighbor (G.adj v) s3.alive ⟨0, v.pos⟩
      have huv : u ≠ v := fun h => G.adj_irrefl v (h ▸ hu_adj)
      by_cases hwv_lt : wv < G.r
      · simp only [hwv_lt, ↓reduceIte]
        have hmul_edge : K_edge * (G.adj v).length ≤ C_edge * (G.adj v).length := by nlinarith
        have hsum_f : ∀ (q : List (Fin G.n)) (iq : Fin G.n → Bool),
            (∑ x : Fin G.n,
              if ({ alive := Function.update s.alive v false,
                    deg := Function.update s.deg u (s.deg u - 1),
                    wt := Function.update (Function.update s.wt v wv) u
                      (Function.update s.wt v wv u + 1),
                    k := s.k, ok := true, queue := q, inQ := iq } : WState G.n).alive x then
                C_edge * (G.adj x).length + C_pop + C_edge else 0) =
            ∑ x : Fin G.n,
              if Function.update s.alive v false x then
                C_edge * (G.adj x).length + C_pop + C_edge else 0 := fun _ _ => rfl
        split_ifs
        · rw [hsum_f]
          dsimp only
          omega
        · have hmul_q1 : C_pop * (q' ++ [u]).length = C_pop * q'.length + C_pop := by
            simp; ring
          rw [hsum_f, hmul_q1]
          omega
      · simp only [hwv_lt, ↓reduceIte]
        by_cases hk0 : s3.k = 0
        · have hk0' : s.k = 0 := hk0
          simp only [hk0', ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.zero_add]
          have hsum_eq : (∑ x : Fin G.n,
              if s3.alive x then C_edge * (G.adj x).length + C_pop + C_edge else 0) =
              ∑ x : Fin G.n,
                if s.alive x then C_edge * (G.adj x).length + C_pop + C_edge else 0 := rfl
          rw [hsum_eq]
          nlinarith
        · have hk0' : s.k ≠ 0 := hk0
          simp only [hk0', ↓reduceIte]
          set s4 : WState G.n := { s3 with alive := Function.update s3.alive v false }
          set s5 : WState G.n :=
            { s4 with k := s4.k - 1, alive := Function.update s4.alive u false }
          obtain ⟨_, _, pal, _, _, _, _, _, hqlen⟩ :=
            pushAliveNeighbors_nodup_and_mem (G.adj u) s5 hnd_q'
              (fun z hz => hs2_inQ z (alive_of_update_false (alive_of_update_false hz)))
          have hsum_u := sum_alive_update_false
            (fun x => C_edge * (G.adj x).length + C_pop + C_edge)
            (Function.update s.alive v false) u
            (by simpa [Function.update_of_ne huv] using hu_al)
          have hsum_al : (∑ x : Fin G.n,
              if (pushAliveNeighbors (G.adj u) s5).alive x then
                C_edge * (G.adj x).length + C_pop + C_edge else 0) =
              ∑ x : Fin G.n,
                if Function.update (Function.update s.alive v false) u false x then
                  C_edge * (G.adj x).length + C_pop + C_edge else 0 := by
            refine Finset.sum_congr rfl fun x _ => by rw [pal x]
          dsimp only [s5, s4, s3, s2, s1] at hsum_al hqlen
          simp only [hok_t] at hsum_al hqlen
          rw [hsum_al]
          have hmul_push : C_pop * (pushAliveNeighbors (G.adj u)
              { alive := Function.update (Function.update s.alive v false) u false, deg := s.deg,
                wt := Function.update s.wt v wv, k := s.k - 1, ok := true,
                queue := q', inQ := Function.update s.inQ v false }).queue.length ≤
              C_pop * q'.length + C_pop * (G.adj u).length := by
            calc C_pop * (pushAliveNeighbors (G.adj u) _).queue.length
                ≤ C_pop * (q'.length + (G.adj u).length) := Nat.mul_le_mul_left _ hqlen
              _ = C_pop * q'.length + C_pop * (G.adj u).length := by ring
          have hmul_e1 : K_edge * (G.adj v).length ≤ C_edge * (G.adj v).length := by nlinarith
          have hmul_e2 : K_edge * (G.adj u).length + C_pop * (G.adj u).length ≤
              C_edge * (G.adj u).length := by nlinarith
          have hmul_ed : K_edge * ((G.adj v).length + (G.adj u).length) =
              K_edge * (G.adj v).length + K_edge * (G.adj u).length := by ring
          omega
    · simp only [hd1, ↓reduceIte]
      omega

end Papers.arxiv_2308_00501
