module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplanePolygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Helper): Exact Minimum-Cost Winding-1 Directed Cycle DP

This module provides a self-contained `TimeM ℕ` Bellman-Ford dynamic program `findMinWind1Cycle`
for finding a minimum-cost directed cycle of `{0, 1}`-winding weight exactly `1` in an `n`-vertex
directed graph in `O(n^4)` steps.

It powers both:
* The `n^{O(k)}` exact MMGSC decision procedure (`HalfplaneExact.lean`, `main.tex:699-702`), where
  every vertex has unit cost `0` and any winding-1 cycle yields a `2π`-cycle in `G`.
* The `n^{O(1)}` exact minimum-size halfplane set cover algorithm (`HalfplaneExact.lean`,
  `main.tex:727-728`), where real halfplanes have cost `1` and bounding dummy halfplanes have
  cost `0`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-- A reverse-ordered walk from `s` to `v` with `{0, 1}`-winding bit `w` and integer cost `c`.
The list `[u_{L-1}, ..., u_0]` records the visited vertices in reverse order, starting at `u_0 = s`
and ending with an edge `u_{L-1} → v`. -/
inductive IsRevWalk {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) : Fin n → Bool → ℕ → List (Fin n) → Prop
  | nil : IsRevWalk edge wind cost s s false 0 []
  | cons {u v : Fin n} {w w' : Bool} {c : ℕ} {rest : List (Fin n)} :
      IsRevWalk edge wind cost s u w c rest →
      edge u v = true →
      (if wind u then w = false ∧ w' = true else w' = w) →
      IsRevWalk edge wind cost s v w' (c + cost u) (u :: rest)

/-- Keep the smaller-cost `Option (ℕ × List α)` candidate. -/
@[expose] def pickBetter {α : Type} (a b : Option (ℕ × List α)) : Option (ℕ × List α) :=
  match a, b with
  | none, x => x
  | x, none => x
  | some p, some q => if p.1 ≤ q.1 then some p else some q

theorem pickBetter_mem {α : Type} {P : ℕ → List α → Prop} {a b : Option (ℕ × List α)}
    (ha : ∀ c l, a = some (c, l) → P c l) (hb : ∀ c l, b = some (c, l) → P c l) :
    ∀ c l, pickBetter a b = some (c, l) → P c l := by
  cases a with
  | none => exact hb
  | some p =>
    cases b with
    | none => exact ha
    | some q =>
      intro c l h
      simp only [pickBetter] at h
      split_ifs at h
      · cases h; exact ha _ _ rfl
      · cases h; exact hb _ _ rfl

theorem pickBetter_le_left {α : Type} {a b : Option (ℕ × List α)} {c : ℕ} {l : List α}
    (ha : a = some (c, l)) :
    ∃ c' l', pickBetter a b = some (c', l') ∧ c' ≤ c := by
  subst ha
  cases b with
  | none => exact ⟨c, l, rfl, le_rfl⟩
  | some q =>
    simp only [pickBetter]
    split_ifs with h
    · exact ⟨c, l, rfl, le_rfl⟩
    · exact ⟨q.1, q.2, rfl, by omega⟩

theorem pickBetter_le_right {α : Type} {a b : Option (ℕ × List α)} {c : ℕ} {l : List α}
    (hb : b = some (c, l)) :
    ∃ c' l', pickBetter a b = some (c', l') ∧ c' ≤ c := by
  subst hb
  cases a with
  | none => exact ⟨c, l, rfl, le_rfl⟩
  | some p =>
    simp only [pickBetter]
    split_ifs with h
    · exact ⟨p.1, p.2, rfl, h⟩
    · exact ⟨c, l, rfl, le_rfl⟩

/-- Entry of the Bellman-Ford DP table for vertex `v`: `(v, bestWind0, bestWind1)`. -/
abbrev BFEntry (n : ℕ) := Fin n × Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n))

private def bfRelaxStep {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (v : Fin n)
    (acc : Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n)))
    (entry : BFEntry n) :
    TimeM ℕ (Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n))) :=
  let u := entry.1
  let d0 := entry.2.1
  let d1 := entry.2.2
  if edge u v then
    if wind u then
      let cand1 := d0.map fun p ↦ (p.1 + cost u, u :: p.2)
      tickRet (acc.1, pickBetter acc.2 cand1)
    else
      let cand0 := d0.map fun p ↦ (p.1 + cost u, u :: p.2)
      let cand1 := d1.map fun p ↦ (p.1 + cost u, u :: p.2)
      tickRet (pickBetter acc.1 cand0, pickBetter acc.2 cand1)
  else
    tickRet acc

private def bfRound {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (tbl : List (BFEntry n)) : TimeM ℕ (List (BFEntry n)) :=
  timeMap (fun e ↦ do
    let res ← timeFoldl (bfRelaxStep edge wind cost e.1) (e.2.1, e.2.2) tbl
    return (e.1, res.1, res.2)) tbl

private def bfRun {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) : ℕ → List (BFEntry n) → TimeM ℕ (List (BFEntry n))
  | 0, tbl => pure tbl
  | r + 1, tbl => do
    let tbl' ← bfRound edge wind cost tbl
    bfRun edge wind cost r tbl'

private def bfInit {n : ℕ} (s : Fin n) : TimeM ℕ (List (BFEntry n)) :=
  timeMap (fun v : Fin n ↦
    tickRet (v, if v = s then some (0, []) else none, none)) (List.finRange n)

private def bfExtract {n : ℕ} (s : Fin n) (tbl : List (BFEntry n)) :
    TimeM ℕ (Option (ℕ × List (Fin n))) :=
  timeFoldl (fun acc e ↦
    if e.1 = s then tickRet (pickBetter acc e.2.2) else tickRet acc) none tbl

/-- Run Bellman-Ford from a single source `s` for `n` rounds, returning a minimum-cost
winding-1 reverse walk from `s` back to `s`. -/
def bfFromSource {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) : TimeM ℕ (Option (ℕ × List (Fin n))) := do
  let init ← bfInit s
  let final ← bfRun edge wind cost n init
  bfExtract s final

/-- Find a minimum-cost winding-1 directed cycle in an `n`-vertex graph in `O(n^4)` steps,
returning `(startVertex, totalCost, revPath)` if any winding-1 cycle exists. -/
def findMinWind1Cycle {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) : TimeM ℕ (Option (Fin n × ℕ × List (Fin n))) :=
  timeFoldl (fun best s ↦ do
    let cand ← bfFromSource edge wind cost s
    match best, cand with
    | none, none => tickRet none
    | none, some p => tickRet (some (s, p.1, p.2))
    | some b, none => tickRet (some b)
    | some b, some p =>
      if p.1 < b.2.1 then tickRet (some (s, p.1, p.2)) else tickRet (some b))
    none (List.finRange n)

/-! ### Correctness of `findMinWind1Cycle` -/

private def TableSound {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) (tbl : List (BFEntry n)) : Prop :=
  ∀ e ∈ tbl,
    (∀ c l, e.2.1 = some (c, l) → IsRevWalk edge wind cost s e.1 false c l) ∧
    (∀ c l, e.2.2 = some (c, l) → IsRevWalk edge wind cost s e.1 true c l)

private def TableComplete {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) (k : ℕ) (tbl : List (BFEntry n)) : Prop :=
  ∀ (v : Fin n) (w : Bool) (c : ℕ) (l : List (Fin n)),
    IsRevWalk edge wind cost s v w c l → l.length ≤ k →
    ∃ e ∈ tbl, e.1 = v ∧
      match w with
      | false => ∃ c' l', e.2.1 = some (c', l') ∧ c' ≤ c
      | true => ∃ c' l', e.2.2 = some (c', l') ∧ c' ≤ c

private theorem bfRelaxStep_sound {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s v : Fin n) {tbl : List (BFEntry n)}
    (hsnd : TableSound edge wind cost s tbl)
    (acc : Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n)))
    (hacc0 : ∀ c l, acc.1 = some (c, l) → IsRevWalk edge wind cost s v false c l)
    (hacc1 : ∀ c l, acc.2 = some (c, l) → IsRevWalk edge wind cost s v true c l) :
    let res := (timeFoldl (bfRelaxStep edge wind cost v) acc tbl).ret
    (∀ c l, res.1 = some (c, l) → IsRevWalk edge wind cost s v false c l) ∧
    (∀ c l, res.2 = some (c, l) → IsRevWalk edge wind cost s v true c l) := by
  dsimp only
  rw [ret_timeFoldl]
  induction tbl generalizing acc with
  | nil => exact ⟨hacc0, hacc1⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    have he := hsnd e (List.mem_cons_self ..)
    have hrest : TableSound edge wind cost s rest :=
      fun x hx ↦ hsnd x (List.mem_cons_of_mem _ hx)
    refine ih hrest _ ?_ ?_
    · intro c l h
      simp only [bfRelaxStep] at h
      split_ifs at h with hedge hwind
      · simp only [ret_tickRet] at h; exact hacc0 c l h
      · simp only [ret_tickRet] at h
        refine pickBetter_mem hacc0 (fun c' l' hm ↦ ?_) c l h
        cases hd0 : e.2.1 with
        | none => rw [hd0] at hm; simp at hm
        | some p =>
          rw [hd0] at hm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact IsRevWalk.cons (he.1 p.1 p.2 hd0) hedge (by simp [hwind])
      · simp only [ret_tickRet] at h; exact hacc0 c l h
    · intro c l h
      simp only [bfRelaxStep] at h
      split_ifs at h with hedge hwind
      · simp only [ret_tickRet] at h
        refine pickBetter_mem hacc1 (fun c' l' hm ↦ ?_) c l h
        cases hd0 : e.2.1 with
        | none => rw [hd0] at hm; simp at hm
        | some p =>
          rw [hd0] at hm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact IsRevWalk.cons (he.1 p.1 p.2 hd0) hedge (by simp [hwind])
      · simp only [ret_tickRet] at h
        refine pickBetter_mem hacc1 (fun c' l' hm ↦ ?_) c l h
        cases hd1 : e.2.2 with
        | none => rw [hd1] at hm; simp at hm
        | some p =>
          rw [hd1] at hm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact IsRevWalk.cons (he.2 p.1 p.2 hd1) hedge (by simp [hwind])
      · simp only [ret_tickRet] at h; exact hacc1 c l h

private theorem bfRelaxStep_mono_acc {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (v : Fin n) (tbl : List (BFEntry n))
    (acc : Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n))) :
    let res := (timeFoldl (bfRelaxStep edge wind cost v) acc tbl).ret
    (∀ c l, acc.1 = some (c, l) → ∃ c' l', res.1 = some (c', l') ∧ c' ≤ c) ∧
    (∀ c l, acc.2 = some (c, l) → ∃ c' l', res.2 = some (c', l') ∧ c' ≤ c) := by
  dsimp only
  rw [ret_timeFoldl]
  induction tbl generalizing acc with
  | nil => exact ⟨fun c l h ↦ ⟨c, l, h, le_rfl⟩, fun c l h ↦ ⟨c, l, h, le_rfl⟩⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    have hstep0 : ∀ c l, acc.1 = some (c, l) →
        ∃ c' l', (bfRelaxStep edge wind cost v acc e).ret.1 = some (c', l') ∧ c' ≤ c := by
      intro c l h
      simp only [bfRelaxStep]
      split_ifs
      · simp only [ret_tickRet]; exact ⟨c, l, h, le_rfl⟩
      · simp only [ret_tickRet]; exact pickBetter_le_left h
      · simp only [ret_tickRet]; exact ⟨c, l, h, le_rfl⟩
    have hstep1 : ∀ c l, acc.2 = some (c, l) →
        ∃ c' l', (bfRelaxStep edge wind cost v acc e).ret.2 = some (c', l') ∧ c' ≤ c := by
      intro c l h
      simp only [bfRelaxStep]
      split_ifs
      · simp only [ret_tickRet]; exact pickBetter_le_left h
      · simp only [ret_tickRet]; exact pickBetter_le_left h
      · simp only [ret_tickRet]; exact ⟨c, l, h, le_rfl⟩
    refine ⟨fun c l h ↦ ?_, fun c l h ↦ ?_⟩
    · obtain ⟨c1, l1, h1, hle1⟩ := hstep0 c l h
      obtain ⟨c2, l2, h2, hle2⟩ := (ih _).1 c1 l1 h1
      exact ⟨c2, l2, h2, hle2.trans hle1⟩
    · obtain ⟨c1, l1, h1, hle1⟩ := hstep1 c l h
      obtain ⟨c2, l2, h2, hle2⟩ := (ih _).2 c1 l1 h1
      exact ⟨c2, l2, h2, hle2.trans hle1⟩

private theorem bfRelaxStep_edge {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (v : Fin n) {tbl : List (BFEntry n)} {e : BFEntry n} (he : e ∈ tbl)
    (hedge : edge e.1 v = true)
    (acc : Option (ℕ × List (Fin n)) × Option (ℕ × List (Fin n))) :
    let res := (timeFoldl (bfRelaxStep edge wind cost v) acc tbl).ret
    (wind e.1 = false →
      (∀ c l, e.2.1 = some (c, l) → ∃ c' l', res.1 = some (c', l') ∧ c' ≤ c + cost e.1) ∧
      (∀ c l, e.2.2 = some (c, l) → ∃ c' l', res.2 = some (c', l') ∧ c' ≤ c + cost e.1)) ∧
    (wind e.1 = true →
      ∀ c l, e.2.1 = some (c, l) → ∃ c' l', res.2 = some (c', l') ∧ c' ≤ c + cost e.1) := by
  dsimp only
  rw [ret_timeFoldl]
  induction tbl generalizing acc with
  | nil => cases he
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hrest
    · have hmono := bfRelaxStep_mono_acc edge wind cost v rest
        (bfRelaxStep edge wind cost v acc e).ret
      rw [ret_timeFoldl] at hmono
      refine ⟨fun hw0 ↦ ⟨fun c l h0 ↦ ?_, fun c l h1 ↦ ?_⟩, fun hw1 c l h0 ↦ ?_⟩
      · have hs : ∃ c1 l1, (bfRelaxStep edge wind cost v acc e).ret.1 = some (c1, l1) ∧
            c1 ≤ c + cost e.1 := by
          simp only [bfRelaxStep, hedge, ↓reduceIte, hw0, Bool.false_eq_true, ret_tickRet, h0,
            Option.map_some]
          exact pickBetter_le_right rfl
        obtain ⟨c1, l1, h1', hle1⟩ := hs
        obtain ⟨c2, l2, h2', hle2⟩ := hmono.1 c1 l1 h1'
        exact ⟨c2, l2, h2', hle2.trans hle1⟩
      · have hs : ∃ c1 l1, (bfRelaxStep edge wind cost v acc e).ret.2 = some (c1, l1) ∧
            c1 ≤ c + cost e.1 := by
          simp only [bfRelaxStep, hedge, ↓reduceIte, hw0, Bool.false_eq_true, ret_tickRet, h1,
            Option.map_some]
          exact pickBetter_le_right rfl
        obtain ⟨c1, l1, h1', hle1⟩ := hs
        obtain ⟨c2, l2, h2', hle2⟩ := hmono.2 c1 l1 h1'
        exact ⟨c2, l2, h2', hle2.trans hle1⟩
      · have hs : ∃ c1 l1, (bfRelaxStep edge wind cost v acc e).ret.2 = some (c1, l1) ∧
            c1 ≤ c + cost e.1 := by
          simp only [bfRelaxStep, hedge, ↓reduceIte, hw1, ret_tickRet, h0, Option.map_some]
          exact pickBetter_le_right rfl
        obtain ⟨c1, l1, h1', hle1⟩ := hs
        obtain ⟨c2, l2, h2', hle2⟩ := hmono.2 c1 l1 h1'
        exact ⟨c2, l2, h2', hle2.trans hle1⟩
    · exact ih hrest _

private theorem bfRound_sound {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) {tbl : List (BFEntry n)}
    (hsnd : TableSound edge wind cost s tbl) :
    TableSound edge wind cost s (bfRound edge wind cost tbl).ret := by
  intro e' he'
  simp only [bfRound, ret_timeMap, TimeM.ret_bind, TimeM.ret_pure, List.mem_map] at he'
  obtain ⟨e, he, rfl⟩ := he'
  have h1 := hsnd e he
  exact bfRelaxStep_sound edge wind cost s e.1 hsnd (e.2.1, e.2.2) h1.1 h1.2

private theorem bfRound_complete {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) {k : ℕ} {tbl : List (BFEntry n)}
    (hverts : ∀ v : Fin n, ∃ e ∈ tbl, e.1 = v)
    (hcomp : TableComplete edge wind cost s k tbl) :
    TableComplete edge wind cost s (k + 1) (bfRound edge wind cost tbl).ret := by
  intro v w c l hwalk hlen
  cases hwalk with
  | nil =>
    obtain ⟨e, he, hev, hopt⟩ := hcomp s false 0 [] IsRevWalk.nil (Nat.zero_le k)
    obtain ⟨c1, l1, h1, hle1⟩ := hopt
    let res := (timeFoldl (bfRelaxStep edge wind cost e.1) (e.2.1, e.2.2) tbl).ret
    have hmono := (bfRelaxStep_mono_acc edge wind cost e.1 tbl (e.2.1, e.2.2)).1 c1 l1 h1
    obtain ⟨c2, l2, h2, hle2⟩ := hmono
    refine ⟨(e.1, res.1, res.2), ?_, hev, c2, l2, h2, hle2.trans hle1⟩
    simp only [bfRound, ret_timeMap, TimeM.ret_bind, TimeM.ret_pure, List.mem_map]
    exact ⟨e, he, rfl⟩
  | @cons u v w0 w1 c0 rest hrest hedge hwind =>
    simp only [List.length_cons] at hlen
    obtain ⟨eu, heu, heu_eq, hopt_u⟩ := hcomp u w0 c0 rest hrest (by omega)
    obtain ⟨ev, hev, hev_eq⟩ := hverts v
    have hedge' : edge eu.1 ev.1 = true := by rwa [heu_eq, hev_eq]
    let res := (timeFoldl (bfRelaxStep edge wind cost ev.1) (ev.2.1, ev.2.2) tbl).ret
    have hstep := bfRelaxStep_edge edge wind cost ev.1 heu hedge' (ev.2.1, ev.2.2)
    refine ⟨(ev.1, res.1, res.2), ?_, hev_eq, ?_⟩
    · simp only [bfRound, ret_timeMap, TimeM.ret_bind, TimeM.ret_pure, List.mem_map]
      exact ⟨ev, hev, rfl⟩
    · cases hwu : wind u with
      | true =>
        simp only [hwu, ↓reduceIte] at hwind
        rcases hwind with ⟨rfl, rfl⟩
        obtain ⟨cu, lu, hcu, hle_u⟩ := hopt_u
        have hwu' : wind eu.1 = true := by rwa [heu_eq]
        obtain ⟨c', l', hc', hle'⟩ := hstep.2 hwu' cu lu hcu
        exact ⟨c', l', hc', by rw [heu_eq] at hle'; omega⟩
      | false =>
        simp only [hwu, Bool.false_eq_true, ↓reduceIte] at hwind
        subst hwind
        have hwu' : wind eu.1 = false := by rwa [heu_eq]
        cases w with
        | false =>
          obtain ⟨cu, lu, hcu, hle_u⟩ := hopt_u
          obtain ⟨c', l', hc', hle'⟩ := (hstep.1 hwu').1 cu lu hcu
          exact ⟨c', l', hc', by rw [heu_eq] at hle'; omega⟩
        | true =>
          obtain ⟨cu, lu, hcu, hle_u⟩ := hopt_u
          obtain ⟨c', l', hc', hle'⟩ := (hstep.1 hwu').2 cu lu hcu
          exact ⟨c', l', hc', by rw [heu_eq] at hle'; omega⟩

private theorem bfRound_verts {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) {tbl : List (BFEntry n)}
    (hv : ∀ v : Fin n, ∃ e ∈ tbl, e.1 = v) :
    ∀ v : Fin n, ∃ e ∈ (bfRound edge wind cost tbl).ret, e.1 = v := by
  intro v
  obtain ⟨e, he, hev⟩ := hv v
  let res := (timeFoldl (bfRelaxStep edge wind cost e.1) (e.2.1, e.2.2) tbl).ret
  refine ⟨(e.1, res.1, res.2), ?_, hev⟩
  simp only [bfRound, ret_timeMap, TimeM.ret_bind, TimeM.ret_pure, List.mem_map]
  exact ⟨e, he, rfl⟩

private theorem bfRun_spec {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) (r : ℕ) {tbl : List (BFEntry n)} {k : ℕ}
    (hv : ∀ v : Fin n, ∃ e ∈ tbl, e.1 = v)
    (hsnd : TableSound edge wind cost s tbl)
    (hcomp : TableComplete edge wind cost s k tbl) :
    (∀ v : Fin n, ∃ e ∈ (bfRun edge wind cost r tbl).ret, e.1 = v) ∧
    TableSound edge wind cost s (bfRun edge wind cost r tbl).ret ∧
    TableComplete edge wind cost s (k + r) (bfRun edge wind cost r tbl).ret := by
  induction r generalizing tbl k with
  | zero => exact ⟨hv, hsnd, hcomp⟩
  | succ r ih =>
    simp only [bfRun, TimeM.ret_bind]
    have h1 := ih (bfRound_verts edge wind cost hv) (bfRound_sound edge wind cost s hsnd)
      (bfRound_complete edge wind cost s hv hcomp)
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using h1

private theorem bfExtract_spec {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) {tbl : List (BFEntry n)}
    (hsnd : TableSound edge wind cost s tbl) :
    (∀ c l, (bfExtract s tbl).ret = some (c, l) → IsRevWalk edge wind cost s s true c l) ∧
    (∀ e ∈ tbl, e.1 = s → ∀ c l, e.2.2 = some (c, l) →
      ∃ c' l', (bfExtract s tbl).ret = some (c', l') ∧ c' ≤ c) := by
  have hgen : ∀ (l : List (BFEntry n)) (acc : Option (ℕ × List (Fin n))),
      TableSound edge wind cost s l →
      (∀ c p, acc = some (c, p) → IsRevWalk edge wind cost s s true c p) →
      let res := l.foldl (fun a e ↦ if e.1 = s then pickBetter a e.2.2 else a) acc
      (∀ c p, res = some (c, p) → IsRevWalk edge wind cost s s true c p) ∧
      (∀ c p, acc = some (c, p) → ∃ c' p', res = some (c', p') ∧ c' ≤ c) ∧
      (∀ e ∈ l, e.1 = s → ∀ c p, e.2.2 = some (c, p) → ∃ c' p', res = some (c', p') ∧ c' ≤ c) := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc
      exact ⟨hacc, fun c p h ↦ ⟨c, p, h, le_rfl⟩, fun _ h ↦ by cases h⟩
    | cons e rest ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      have he := hl e (List.mem_cons_self ..)
      have hrest : TableSound edge wind cost s rest :=
        fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      have hacc' : ∀ c p, (if e.1 = s then pickBetter acc e.2.2 else acc) = some (c, p) →
          IsRevWalk edge wind cost s s true c p := by
        intro c p h
        split_ifs at h with hes
        · refine pickBetter_mem hacc (fun c1 p1 h1 ↦ ?_) c p h
          have h2 := he.2 c1 p1 h1
          rwa [hes] at h2
        · exact hacc c p h
      have hsub := ih _ hrest hacc'
      refine ⟨hsub.1, fun c p h ↦ ?_, fun x hx hxs c p hp ↦ ?_⟩
      · by_cases hes : e.1 = s
        · simp only [hes, ↓reduceIte]
          obtain ⟨c1, p1, h1, hle1⟩ := pickBetter_le_left (b := e.2.2) h
          have hsub1 := hsub.2.1 c1 p1 (by simp only [hes, ↓reduceIte]; exact h1)
          obtain ⟨c2, p2, h2, hle2⟩ := hsub1
          simp only [hes, ↓reduceIte] at h2
          exact ⟨c2, p2, h2, hle2.trans hle1⟩
        · simp only [hes, ↓reduceIte]
          have hsub1 := hsub.2.1 c p (by simp only [hes, ↓reduceIte]; exact h)
          obtain ⟨c2, p2, h2, hle2⟩ := hsub1
          simp only [hes, ↓reduceIte] at h2
          exact ⟨c2, p2, h2, hle2⟩
      · rcases List.mem_cons.mp hx with rfl | hxrest
        · obtain ⟨c1, p1, h1, hle1⟩ := pickBetter_le_right (a := acc) hp
          obtain ⟨c2, p2, h2, hle2⟩ := hsub.2.1 c1 p1 (by simp only [hxs, ↓reduceIte]; exact h1)
          exact ⟨c2, p2, h2, hle2.trans hle1⟩
        · exact hsub.2.2 x hxrest hxs c p hp
  unfold bfExtract
  rw [ret_timeFoldl]
  have hfun : (fun acc (e : BFEntry n) ↦
      (if e.1 = s then tickRet (pickBetter acc e.2.2) else tickRet acc).ret) =
      fun acc e ↦ if e.1 = s then pickBetter acc e.2.2 else acc := by
    funext acc e; split_ifs <;> simp
  rw [hfun]
  have h := hgen tbl none hsnd (fun _ _ h ↦ by cases h)
  exact ⟨h.1, h.2.2⟩

/-- Specification of `bfFromSource`: returns a valid winding-1 cycle from `s` to `s` whose cost is
at most that of any winding-1 cycle from `s` to `s` of length `≤ n`. -/
theorem bfFromSource_spec {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (s : Fin n) :
    (∀ c l, (bfFromSource edge wind cost s).ret = some (c, l) →
      IsRevWalk edge wind cost s s true c l) ∧
    (∀ c l, IsRevWalk edge wind cost s s true c l → l.length ≤ n →
      ∃ c' l', (bfFromSource edge wind cost s).ret = some (c', l') ∧ c' ≤ c) := by
  have hinit_v : ∀ v : Fin n, ∃ e ∈ (bfInit s).ret, e.1 = v := fun v ↦ by
    refine ⟨(v, if v = s then some (0, []) else none, none), ?_, rfl⟩
    simp only [bfInit, ret_timeMap, ret_tickRet, List.mem_map]
    exact ⟨v, List.mem_finRange v, rfl⟩
  have hinit_snd : TableSound edge wind cost s (bfInit s).ret := by
    intro e he
    simp only [bfInit, ret_timeMap, ret_tickRet, List.mem_map] at he
    obtain ⟨v, _, rfl⟩ := he
    refine ⟨fun c l h ↦ ?_, fun _ _ h ↦ by cases h⟩
    split_ifs at h with hvs
    · cases h; subst hvs; exact IsRevWalk.nil
  have hinit_comp : TableComplete edge wind cost s 0 (bfInit s).ret := by
    intro v w c l hwalk hlen
    cases hwalk with
    | nil =>
      refine ⟨(s, some (0, []), none), ?_, rfl, 0, [], rfl, le_rfl⟩
      simp only [bfInit, ret_timeMap, ret_tickRet, List.mem_map]
      exact ⟨s, List.mem_finRange s, by simp⟩
    | cons _ _ _ => simp at hlen
  have hrun := bfRun_spec edge wind cost s n hinit_v hinit_snd hinit_comp
  have hext := bfExtract_spec edge wind cost s hrun.2.1
  unfold bfFromSource
  simp only [TimeM.ret_bind]
  refine ⟨hext.1, fun c l hwalk hlen ↦ ?_⟩
  obtain ⟨e, he, hes, c1, l1, h1, hle1⟩ := hrun.2.2 s true c l hwalk (by omega)
  obtain ⟨c2, l2, h2, hle2⟩ := hext.2 e he hes c1 l1 h1
  exact ⟨c2, l2, h2, hle2.trans hle1⟩

/-- Specification of `findMinWind1Cycle`: returns a valid winding-1 cycle minimizing cost over all
winding-1 cycles of length `≤ n`. -/
theorem findMinWind1Cycle_spec {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) :
    (∀ s c l, (findMinWind1Cycle edge wind cost).ret = some (s, c, l) →
      IsRevWalk edge wind cost s s true c l) ∧
    (∀ s c l, IsRevWalk edge wind cost s s true c l → l.length ≤ n →
      ∃ s' c' l', (findMinWind1Cycle edge wind cost).ret = some (s', c', l') ∧ c' ≤ c) := by
  have hgen : ∀ (ls : List (Fin n)) (acc : Option (Fin n × ℕ × List (Fin n))),
      (∀ s c l, acc = some (s, c, l) → IsRevWalk edge wind cost s s true c l) →
      let res := ls.foldl (fun best s ↦
        match best, (bfFromSource edge wind cost s).ret with
        | none, none => none
        | none, some p => some (s, p.1, p.2)
        | some b, none => some b
        | some b, some p => if p.1 < b.2.1 then some (s, p.1, p.2) else some b) acc
      (∀ s c l, res = some (s, c, l) → IsRevWalk edge wind cost s s true c l) ∧
      (∀ s c l, acc = some (s, c, l) → ∃ s' c' l', res = some (s', c', l') ∧ c' ≤ c) ∧
      (∀ s ∈ ls, ∀ c l, IsRevWalk edge wind cost s s true c l → l.length ≤ n →
        ∃ s' c' l', res = some (s', c', l') ∧ c' ≤ c) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun s c l h ↦ ⟨s, c, l, h, le_rfl⟩, fun _ h ↦ by cases h⟩
    | cons s rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hbf := bfFromSource_spec edge wind cost s
      let acc' := match acc, (bfFromSource edge wind cost s).ret with
        | none, none => none
        | none, some p => some (s, p.1, p.2)
        | some b, none => some b
        | some b, some p => if p.1 < b.2.1 then some (s, p.1, p.2) else some b
      have hacc' : ∀ s0 c0 l0, acc' = some (s0, c0, l0) →
          IsRevWalk edge wind cost s0 s0 true c0 l0 := by
        intro s0 c0 l0 h
        dsimp only [acc'] at h
        cases hacc_eq : acc with
        | none =>
          rw [hacc_eq] at h
          cases hcand : (bfFromSource edge wind cost s).ret with
          | none => rw [hcand] at h; cases h
          | some p =>
            rw [hcand] at h; cases h; exact hbf.1 p.1 p.2 hcand
        | some b =>
          rw [hacc_eq] at h
          cases hcand : (bfFromSource edge wind cost s).ret with
          | none => rw [hcand] at h; cases h; exact hacc _ _ _ hacc_eq
          | some p =>
            rw [hcand] at h
            dsimp only at h
            split_ifs at h
            · cases h; exact hbf.1 p.1 p.2 hcand
            · cases h; exact hacc _ _ _ hacc_eq
      have hsub := ih acc' hacc'
      refine ⟨hsub.1, fun s0 c0 l0 h0 ↦ ?_, fun s0 hs0 c0 l0 hwalk hlen ↦ ?_⟩
      · have hle_acc' : ∃ s1 c1 l1, acc' = some (s1, c1, l1) ∧ c1 ≤ c0 := by
          dsimp only [acc']
          rw [h0]
          cases hcand : (bfFromSource edge wind cost s).ret with
          | none => exact ⟨s0, c0, l0, rfl, le_rfl⟩
          | some p =>
            dsimp only
            split_ifs with hlt
            · exact ⟨s, p.1, p.2, rfl, hlt.le⟩
            · exact ⟨s0, c0, l0, rfl, le_rfl⟩
        obtain ⟨s1, c1, l1, h1, hle1⟩ := hle_acc'
        obtain ⟨s2, c2, l2, h2, hle2⟩ := hsub.2.1 s1 c1 l1 h1
        exact ⟨s2, c2, l2, h2, hle2.trans hle1⟩
      · rcases List.mem_cons.mp hs0 with rfl | hrest
        · obtain ⟨c1, l1, h1, hle1⟩ := hbf.2 c0 l0 hwalk hlen
          have hle_acc' : ∃ s2 c2 l2, acc' = some (s2, c2, l2) ∧ c2 ≤ c1 := by
            dsimp only [acc']
            rw [h1]
            cases acc with
            | none => exact ⟨s0, c1, l1, rfl, le_rfl⟩
            | some b =>
              dsimp only
              split_ifs with hlt
              · exact ⟨s0, c1, l1, rfl, le_rfl⟩
              · exact ⟨b.1, b.2.1, b.2.2, rfl, by omega⟩
          obtain ⟨s2, c2, l2, h2, hle2⟩ := hle_acc'
          obtain ⟨s3, c3, l3, h3, hle3⟩ := hsub.2.1 s2 c2 l2 h2
          exact ⟨s3, c3, l3, h3, hle3.trans (hle2.trans hle1)⟩
        · exact hsub.2.2 s0 hrest c0 l0 hwalk hlen
  have hret_eq : (findMinWind1Cycle edge wind cost).ret =
      (List.finRange n).foldl (fun best s ↦
        match best, (bfFromSource edge wind cost s).ret with
        | none, none => none
        | none, some p => some (s, p.1, p.2)
        | some b, none => some b
        | some b, some p => if p.1 < b.2.1 then some (s, p.1, p.2) else some b) none := by
    unfold findMinWind1Cycle
    rw [ret_timeFoldl]
    congr 1
    funext best s
    simp only [TimeM.ret_bind]
    cases best <;> cases (bfFromSource edge wind cost s).ret <;> simp
    split_ifs <;> simp
  rw [hret_eq]
  have h := hgen (List.finRange n) none (fun _ _ _ h ↦ by cases h)
  exact ⟨h.1, fun s c l hw hl ↦ h.2.2 s (List.mem_finRange s) c l hw hl⟩

/-! ### `O(n^4)` Running Time Bound -/

private theorem bfRound_len {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (tbl : List (BFEntry n)) :
    (bfRound edge wind cost tbl).ret.length = tbl.length := by
  simp [bfRound]

private theorem bfRound_time_le {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (tbl : List (BFEntry n)) :
    (bfRound edge wind cost tbl).time ≤ tbl.length * (2 * tbl.length + 1) := by
  unfold bfRound
  refine time_timeMap_le _ tbl (2 * tbl.length) fun e _ ↦ ?_
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  refine (time_timeFoldl_le _ (e.2.1, e.2.2) tbl 1 fun acc entry _ ↦ ?_).trans (by omega)
  simp only [bfRelaxStep]
  split_ifs <;> simp

private theorem bfRun_time_le {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) (r : ℕ) (tbl : List (BFEntry n)) :
    (bfRun edge wind cost r tbl).time ≤ r * (tbl.length * (2 * tbl.length + 1)) := by
  induction r generalizing tbl with
  | zero => simp [bfRun]
  | succ r ih =>
    simp only [bfRun, TimeM.time_bind]
    have h1 := bfRound_time_le edge wind cost tbl
    have h2 := ih (bfRound edge wind cost tbl).ret
    rw [bfRound_len] at h2
    nlinarith

/-- Quartic `O(n^4)` time bound for `findMinWind1Cycle`. -/
theorem findMinWind1Cycle_time_le {n : ℕ} (edge : Fin n → Fin n → Bool) (wind : Fin n → Bool)
    (cost : Fin n → ℕ) :
    (findMinWind1Cycle edge wind cost).time ≤ 6 * (n + 1) ^ 4 := by
  have hbf : ∀ s : Fin n, (bfFromSource edge wind cost s).time ≤
      n * (n * (2 * n + 1)) + 4 * n := fun s ↦ by
    unfold bfFromSource
    simp only [TimeM.time_bind]
    have h1 : (bfInit s).time ≤ 2 * n := by
      unfold bfInit
      refine (time_timeMap_le _ (List.finRange n) 1 fun _ _ ↦ by simp).trans ?_
      simp [Nat.mul_comm]
    have hinit_len : (bfInit s).ret.length = n := by simp [bfInit]
    have h2 := bfRun_time_le edge wind cost n (bfInit s).ret
    rw [hinit_len] at h2
    have hrun_len : ∀ (r : ℕ) (t : List (BFEntry n)),
        (bfRun edge wind cost r t).ret.length = t.length := fun r ↦ by
      induction r with
      | zero => intro t; simp [bfRun]
      | succ r ih => intro t; simp [bfRun, ih, bfRound_len]
    have h3 : (bfExtract s (bfRun edge wind cost n (bfInit s).ret).ret).time ≤ 2 * n := by
      unfold bfExtract
      refine (time_timeFoldl_le _ none _ 1 fun _ _ _ ↦ by split_ifs <;> simp).trans ?_
      rw [hrun_len, hinit_len]; omega
    omega
  unfold findMinWind1Cycle
  refine (time_timeFoldl_le _ none (List.finRange n)
    (n * (n * (2 * n + 1)) + 4 * n + 1) fun best s _ ↦ ?_).trans ?_
  · simp only [TimeM.time_bind]
    have h1 := hbf s
    have h2 : (match best, (bfFromSource edge wind cost s).ret with
        | none, none => tickRet none
        | none, some p => tickRet (some (s, p.1, p.2))
        | some b, none => tickRet (some b)
        | some b, some p =>
          if p.1 < b.2.1 then tickRet (some (s, p.1, p.2)) else tickRet (some b)).time ≤ 1 := by
      cases best <;> cases (bfFromSource edge wind cost s).ret <;> simp
      split_ifs <;> simp
    omega
  · simp only [List.length_finRange]
    have hL : n * (n * (n * (2 * n + 1)) + 4 * n + 1 + 1) =
        2 * n ^ 4 + n ^ 3 + 4 * n ^ 2 + 2 * n := by ring
    have hR : 6 * (n + 1) ^ 4 =
        6 * n ^ 4 + 24 * n ^ 3 + 36 * n ^ 2 + 24 * n + 6 := by ring
    omega

/-! ### Cycle Extraction Helper from `IsRevWalk` -/

/-- Reverse a valid `IsRevWalk s s true c rev` into a forward cyclic sequence `u : Fin L → Fin n`
(`L = rev.length ≥ 1`) with consecutive edges `edge (u i) (u (i+1 mod L)) = true`, exact winding
count `1`, and exact total cost `c`. -/
theorem cycle_of_isRevWalk {n : ℕ} {edge : Fin n → Fin n → Bool} {wind : Fin n → Bool}
    {cost : Fin n → ℕ} {s : Fin n} {c : ℕ} {rev : List (Fin n)}
    (hwalk : IsRevWalk edge wind cost s s true c rev) :
    ∃ (L : ℕ) (hL : 0 < L) (u : Fin L → Fin n),
      L = rev.length ∧
      (∀ x, x ∈ rev ↔ ∃ i : Fin L, u i = x) ∧
      (∀ i : Fin L, edge (u i) (u (cycNext hL i)) = true) ∧
      (∑ i : Fin L, if wind (u i) then 1 else 0) = 1 ∧
      (∑ i : Fin L, cost (u i)) = c := by
  -- Prove a general path lemma for `IsRevWalk s v w c rev`, then specialize to `v = s, w = true`.
  have hpath : ∀ {v : Fin n} {w : Bool} {c : ℕ} {rev : List (Fin n)},
      IsRevWalk edge wind cost s v w c rev →
      let fwd := rev.reverse
      (∀ (i : Fin fwd.length),
        edge fwd[i] (if h : i.1 + 1 < fwd.length then fwd[i.1 + 1] else v) = true) ∧
      (∀ hne : fwd ≠ [], fwd[0]'(List.length_pos_of_ne_nil hne) = s) ∧
      (∑ i : Fin fwd.length, if wind fwd[i] then 1 else 0) = (if w then 1 else 0) ∧
      (∑ i : Fin fwd.length, cost fwd[i]) = c := by
    intro v w c rev hw
    induction hw with
    | nil =>
      refine ⟨fun i ↦ Fin.elim0 i, fun h ↦ (h rfl).elim, by simp, by simp⟩
    | @cons u v w0 w1 c0 rest hrest hedge hwind ih =>
      dsimp only at ih ⊢
      have hrev : (u :: rest).reverse = rest.reverse ++ [u] := List.reverse_cons
      let fwd0 := rest.reverse
      let fwd := fwd0 ++ [u]
      have hlen : fwd.length = fwd0.length + 1 := by simp [fwd]
      have hget_lt : ∀ (i : ℕ) (hi : i < fwd0.length),
          fwd[i]'(by omega) = fwd0[i] := fun i hi ↦ List.getElem_append_left hi
      have hget_last : fwd[fwd0.length]'(by omega) = u := by
        simp [fwd]
      have htrans : ∀ l₁ l₂ : List (Fin n), l₁ = l₂ →
          ((∀ (i : Fin l₁.length),
              edge l₁[i] (if h : i.1 + 1 < l₁.length then l₁[i.1 + 1] else v) = true) ∧
           (∀ hne : l₁ ≠ [], l₁[0]'(List.length_pos_of_ne_nil hne) = s) ∧
           (∑ i : Fin l₁.length, if wind l₁[i] then 1 else 0) = (if w1 then 1 else 0) ∧
           (∑ i : Fin l₁.length, cost l₁[i]) = c0 + cost u) →
          ((∀ (i : Fin l₂.length),
              edge l₂[i] (if h : i.1 + 1 < l₂.length then l₂[i.1 + 1] else v) = true) ∧
           (∀ hne : l₂ ≠ [], l₂[0]'(List.length_pos_of_ne_nil hne) = s) ∧
           (∑ i : Fin l₂.length, if wind l₂[i] then 1 else 0) = (if w1 then 1 else 0) ∧
           (∑ i : Fin l₂.length, cost l₂[i]) = c0 + cost u) := fun _ _ h ↦ h ▸ id
      refine htrans fwd (u :: rest).reverse hrev.symm ?_
      refine ⟨fun i ↦ ?_, fun hne ↦ ?_, ?_, ?_⟩
      · by_cases hlast : i.1 = fwd0.length
        · have hnot : ¬ i.1 + 1 < fwd.length := by omega
          simp only [hnot, ↓reduceDIte]
          have h1 : fwd[i] = u := by
            simp only [Fin.getElem_fin, hlast]
            exact hget_last
          rw [h1]; exact hedge
        · have hi0 : i.1 < fwd0.length := by omega
          have h1 : fwd[i] = fwd0[i.1] := hget_lt i.1 hi0
          have hlt : i.1 + 1 < fwd.length := by omega
          simp only [hlt, ↓reduceDIte]
          rw [h1]
          have hih : edge fwd0[i.1]
              (if h : i.1 + 1 < fwd0.length then fwd0[i.1 + 1] else u) = true := ih.1 ⟨i.1, hi0⟩
          by_cases hlast0 : i.1 + 1 < fwd0.length
          · simp only [hlast0, ↓reduceDIte] at hih
            rwa [hget_lt (i.1 + 1) hlast0]
          · simp only [hlast0, ↓reduceDIte] at hih
            have heq : i.1 + 1 = fwd0.length := by omega
            have h2 : fwd[i.1 + 1]'hlt = u := by
              simp only [heq]
              exact hget_last
            rwa [h2]
      · cases hrest_eq : fwd0 with
        | nil =>
          have hrest0 : rest = [] := by
            have := congrArg List.reverse hrest_eq
            simpa [fwd0] using this
          subst hrest0
          cases hrest
          simp [fwd, hrest_eq]
        | cons x xs =>
          have hpos : 0 < fwd0.length := by rw [hrest_eq]; simp
          have h0 : fwd[0]'(by omega) = fwd0[0]'hpos := hget_lt 0 hpos
          rw [h0]
          exact ih.2.1 (by change fwd0 ≠ []; rw [hrest_eq]; simp)
      · have hsum_split :
            (∑ i : Fin fwd.length, if wind fwd[i] then 1 else 0) =
            (∑ i : Fin fwd0.length, if wind fwd0[i] then 1 else 0) +
              (if wind u then 1 else 0) := by
          rw [Fintype.sum_equiv (finCongr hlen)
            (fun i : Fin fwd.length ↦ if wind fwd[i] then 1 else 0)
            (fun j : Fin (fwd0.length + 1) ↦ if wind (fwd[j.1]'(by omega)) then 1 else 0)
            (fun _ ↦ rfl)]
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Fin.val_castSucc, hget_lt j.1 j.2, Fin.getElem_fin]
          · simp only [Fin.val_last, hget_last]
        rw [hsum_split, ih.2.2.1]
        cases hwu : wind u with
        | true =>
          simp only [hwu, ↓reduceIte] at hwind ⊢
          rcases hwind with ⟨rfl, rfl⟩; simp
        | false =>
          simp only [hwu, Bool.false_eq_true, ↓reduceIte] at hwind ⊢
          subst hwind; simp
      · have hsum_split :
            (∑ i : Fin fwd.length, cost fwd[i]) =
            (∑ i : Fin fwd0.length, cost fwd0[i]) + cost u := by
          rw [Fintype.sum_equiv (finCongr hlen)
            (fun i : Fin fwd.length ↦ cost fwd[i])
            (fun j : Fin (fwd0.length + 1) ↦ cost (fwd[j.1]'(by omega)))
            (fun _ ↦ rfl)]
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Fin.val_castSucc, hget_lt j.1 j.2, Fin.getElem_fin]
          · simp only [Fin.val_last, hget_last]
        rw [hsum_split, ih.2.2.2]
  have hp := hpath hwalk
  dsimp only at hp
  have hne : rev.reverse ≠ [] := by
    intro h0
    have hlen0 : rev.reverse.length = 0 := by rw [h0]; rfl
    have hsum0 : (∑ i : Fin rev.reverse.length, if wind rev.reverse[i] then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega)
    have hsum1 := hp.2.2.1
    simp only [↓reduceIte] at hsum1
    omega
  have hL : 0 < rev.reverse.length := List.length_pos_of_ne_nil hne
  refine ⟨rev.reverse.length, hL, fun i ↦ rev.reverse[i], List.length_reverse,
    fun x ↦ ?_, fun i ↦ ?_, hp.2.2.1, hp.2.2.2⟩
  · rw [← List.mem_reverse]
    constructor
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
  have he := hp.1 i
  by_cases hlt : i.1 + 1 < rev.reverse.length
  · simp only [hlt, ↓reduceDIte] at he
    have hnx : cycNext hL i = ⟨i.1 + 1, hlt⟩ := by
      apply Fin.ext; simp only [cycNext_val, Nat.mod_eq_of_lt hlt]
    rwa [hnx]
  · simp only [hlt, ↓reduceDIte] at he
    have hlast : i.1 + 1 = rev.reverse.length := by omega
    have hnx : cycNext hL i = ⟨0, hL⟩ := by
      apply Fin.ext; simp [cycNext_val, hlast]
    rw [hnx]
    have h0 := hp.2.1 hne
    change edge rev.reverse[i] rev.reverse[0] = true
    rwa [h0]

/-- Build an `IsRevWalk` of length `L` from any forward cyclic sequence `u : Fin L → Fin n`
whose winding count is `1`. -/
theorem isRevWalk_of_cycle {n L : ℕ} (hL : 0 < L) {edge : Fin n → Fin n → Bool}
    {wind : Fin n → Bool} {cost : Fin n → ℕ} (u : Fin L → Fin n)
    (hedge : ∀ i : Fin L, edge (u i) (u (cycNext hL i)) = true)
    (hwind : (∑ i : Fin L, if wind (u i) then 1 else 0) = 1) :
    ∃ rev : List (Fin n),
      rev.length = L ∧
      IsRevWalk edge wind cost (u ⟨0, hL⟩) (u ⟨0, hL⟩) true (∑ i : Fin L, cost (u i)) rev := by
  have hpref : ∀ m ≤ L,
      (∑ i ∈ Finset.range m,
        if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) ≤ 1 →
      ∃ rev : List (Fin n),
        rev.length = m ∧
        IsRevWalk edge wind cost (u ⟨0, hL⟩)
          (if hm : m < L then u ⟨m, hm⟩ else u ⟨0, hL⟩)
          (decide ((∑ i ∈ Finset.range m,
            if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) = 1))
          (∑ i ∈ Finset.range m, if hi : i < L then cost (u ⟨i, hi⟩) else 0) rev := by
    intro m
    induction m with
    | zero =>
      intro _ _
      refine ⟨[], rfl, ?_⟩
      simp only [hL, ↓reduceDIte, Finset.range_zero, Finset.sum_empty, zero_ne_one, decide_false]
      exact IsRevWalk.nil
    | succ m ih =>
      intro hm hle
      have hm_lt : m < L := by omega
      have hw_split :
          (∑ i ∈ Finset.range (m + 1),
            if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) =
          (∑ i ∈ Finset.range m,
            if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) +
          (if wind (u ⟨m, hm_lt⟩) then 1 else 0) := by
        rw [Finset.sum_range_succ]
        simp only [hm_lt, ↓reduceDIte]
      have hc_split :
          (∑ i ∈ Finset.range (m + 1), if hi : i < L then cost (u ⟨i, hi⟩) else 0) =
          (∑ i ∈ Finset.range m, if hi : i < L then cost (u ⟨i, hi⟩) else 0) +
          cost (u ⟨m, hm_lt⟩) := by
        rw [Finset.sum_range_succ]
        simp only [hm_lt, ↓reduceDIte]
      obtain ⟨rev, hlen, hwalk⟩ := ih (by omega) (by omega)
      simp only [hm_lt, ↓reduceDIte] at hwalk
      refine ⟨u ⟨m, hm_lt⟩ :: rev, by simp [hlen], ?_⟩
      rw [hc_split]
      have he_m : edge (u ⟨m, hm_lt⟩) (if hm1 : m + 1 < L then u ⟨m + 1, hm1⟩ else u ⟨0, hL⟩) =
          true := by
        have h1 := hedge ⟨m, hm_lt⟩
        by_cases hm1 : m + 1 < L
        · simp only [hm1, ↓reduceDIte]
          have hnx : cycNext hL ⟨m, hm_lt⟩ = ⟨m + 1, hm1⟩ := by
            apply Fin.ext; simp [cycNext_val, Nat.mod_eq_of_lt hm1]
          rwa [hnx] at h1
        · simp only [hm1, ↓reduceDIte]
          have hlast : m + 1 = L := by omega
          have hnx : cycNext hL ⟨m, hm_lt⟩ = ⟨0, hL⟩ := by
            apply Fin.ext; simp [cycNext_val, hlast]
          rwa [hnx] at h1
      refine IsRevWalk.cons hwalk he_m ?_
      rw [hw_split] at hle ⊢
      cases hwm : wind (u ⟨m, hm_lt⟩) with
      | true =>
        simp only [hwm, ↓reduceIte] at hle
        simp only [↓reduceIte]
        have hprev0 : (∑ i ∈ Finset.range m,
            if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) = 0 := by omega
        simp [hprev0]
      | false =>
        simp
  have hw_eq : (∑ i ∈ Finset.range L,
      if hi : i < L then (if wind (u ⟨i, hi⟩) then 1 else 0) else 0) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc (∑ i : Fin L, if hi : i.1 < L then (if wind (u ⟨i.1, hi⟩) then 1 else 0) else 0)
        = ∑ i : Fin L, if wind (u i) then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
      _ = 1 := hwind
  have hc_eq : (∑ i ∈ Finset.range L, if hi : i < L then cost (u ⟨i, hi⟩) else 0) =
      ∑ i : Fin L, cost (u i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
  obtain ⟨rev, hlen, hwalk⟩ := hpref L le_rfl (by omega)
  simp only [lt_irrefl, ↓reduceDIte, hw_eq, decide_true, hc_eq] at hwalk
  exact ⟨rev, hlen, hwalk⟩

end Papers.arxiv_2305_03985
