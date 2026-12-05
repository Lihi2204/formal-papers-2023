module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointPathGraphPeelDef
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Phase B (`propagate`), Core Composition & Framing

Phase B (`propagate`) and top-level `Memory.Prog` subroutines (`pgPropRevStep`, `pgPropRevLoop`,
`pgPropBfsStep`, `pgPropPosStep`, `pgPropPosLoop`, `pgPropPathStep`, `pgPropPathLoop`, `pgCore`,
`pgComposedBody`, `pgComposedProg`), pure result bounds, `Basis.exact` realization (`work = 0`),
memory framing, frontier preservation, `ValidHistory` admissibility, per-step costs, and
operational evaluation lemmas for **Lemma 4.10** (`lemma:stPathGraphConstruction`,
`main.tex:1022-1036`) of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.pgPropRevStep`, `pgPropRevLoop`, `pgPropBfsStep`, `pgPropPosStep`,
  `pgPropPosLoop`, `pgPropPathStep`, `pgPropPathLoop`, `pgCore`, `pgComposedBody`,
  `pgComposedProg`.

## Main results

* `Papers.arxiv_2303_07290.pgCore_realizes`, `pgComposedBody_realizes`,
  `pgComposedProg_realizes`: uniform `Basis.exact` compilation (`work = 0`).
* `Papers.arxiv_2303_07290.validHistory_pgCore`: admissibility of `pgCore`.
* `Papers.arxiv_2303_07290.pgPropRevStep_eval`, `pgPropBfsStep_of_lt`, `pgPropPosStep_of_lt`,
  `pgPropPathStep_eval`, `pgCore_eval`, `pgComposedProg_run`: operational evaluation API.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### Part 1: Phase B (`propagate`) and Top-Level `Memory.Prog` Subroutines -/

/-- Phase B reverse-adjacency scan step during `propagate(P_i)` at target path vertex `v` and
timestamp `ts`: skips `usedArc[e] ≠ 0`, marks unvisited `w` with `ts`, emits `(w, v)` if
`onPath[w] ≠ 0`, and otherwise pushes `w` onto the non-path reverse-BFS queue. -/
@[expose] def pgPropRevStep (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let ((c, (ts, (v, _jEnd))), (j, (qT, npCount))) := d
  let e ← Memory.read (csrRevArcBase c.n + j)
  if e < c.m then
    let used ← Memory.read (pgUsedBase c + e)
    if used = 0 then
      let w ← Memory.read (csrArcSrcBase c.n c.m + e)
      if w < c.n then
        let vis ← Memory.read (pgVisBase c + w)
        if vis ≠ ts then
          Memory.write (pgVisBase c + w) ts
          let onP ← Memory.read (pgOnPathBase c + w)
          if onP ≠ 0 then
            if npCount < c.m * c.m then
              Memory.write (pgNpSrcBase c + npCount) w
              Memory.write (pgNpDstBase c + npCount) v
              pure (j + 1, (qT, npCount + 1))
            else
              pure (j + 1, (qT, npCount))
          else
            if qT < c.n then
              Memory.write (pgQBase c + qT) w
              pure (j + 1, (qT + 1, npCount))
            else
              pure (j + 1, (qT, npCount))
        else
          pure (j + 1, (qT, npCount))
      else
        pure (j + 1, (qT, npCount))
    else
      pure (j + 1, (qT, npCount))
  else
    pure (j + 1, (qT, npCount))

/-- Guarded Phase B reverse-adjacency scan loop over `[jStart, jEnd)`. -/
@[expose] def pgPropRevLoop (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((c, (ts, (v, jEnd))), (jStart, (qT, npCount))) := d
  if jStart ≤ jEnd ∧ jEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep
      (c, (ts, (v, jEnd))) jEnd (jStart, (qT, npCount))
  else
    pure (jEnd, (qT, npCount))

/-- Phase B non-path reverse-BFS vertex-pop step. -/
@[expose] def pgPropBfsStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let ((c, (ts, v)), (qH, (qT, npCount))) := d
  let x ← Memory.read (pgQBase c + qH)
  if x < c.n then
    let jStart ← Memory.read (csrRevOffBase c.n + x)
    let jEnd ← Memory.read (csrRevOffBase c.n + (x + 1))
    let r1 ← pgPropRevLoop ((c, (ts, (v, jEnd))), (jStart, (qT, npCount)))
    pure (qH + 1, r1.2)
  else
    pure (qH + 1, (qT, npCount))

/-- Phase B single path-vertex propagation step (`pos` scans `P_i` right-to-left). -/
@[expose] def pgPropPosStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) :
    Memory.Prog (ℕ × (ℕ × (ℕ × ℕ))) := do
  let ((c, (ts, _posEnd)), (pos, (qH, (qT, npCount)))) := d
  let v ← Memory.read (pgPathVertsBase c + pos)
  if v < c.n then
    let jStart ← Memory.read (csrRevOffBase c.n + v)
    let jEnd ← Memory.read (csrRevOffBase c.n + (v + 1))
    let r1 ← pgPropRevLoop ((c, (ts, (v, jEnd))), (jStart, (qT, npCount)))
    let r2 ← boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v)) c.n (qH, r1.2)
    pure (pos + 1, r2)
  else
    pure (pos + 1, (qH, (qT, npCount)))

/-- Guarded Phase B propagation loop over `[posStart, posEnd)` along one path `P_i`. -/
@[expose] def pgPropPosLoop (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × (ℕ × (ℕ × ℕ))) :=
  let ((c, (ts, posEnd)), (posStart, npCount)) := d
  if posStart ≤ posEnd ∧ posEnd ≤ 2 * c.m then
    boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep
      (c, (ts, posEnd)) (2 * c.m) (posStart, (0, (0, npCount)))
  else
    pure (posEnd, (0, (0, npCount)))

/-- Phase B outer path loop step (`i` runs over `0 .. numPaths - 1`, `ts = c.m + 2 + i`). -/
@[expose] def pgPropPathStep (d : (PGCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, _numPaths), (i, npCount)) := d
  let posStart ← Memory.read (pgPathOffBase c + i)
  let posEnd ← Memory.read (pgPathOffBase c + (i + 1))
  let r ← pgPropPosLoop ((c, (c.m + 2 + i, posEnd)), (posStart, npCount))
  pure (i + 1, r.2.2.2)

/-- Guarded Phase B outer path loop over `i ∈ [0, numPaths)`. -/
@[expose] def pgPropPathLoop (d : PGCtx × ℕ) : Memory.Prog (ℕ × ℕ) :=
  let (c, numPaths) := d
  if numPaths ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, numPaths) c.m (0, 0)
  else
    pure (numPaths, 0)

/-- Full Lemma 4.10 core construction: Phase A peels `λ` arc-disjoint simple `s`–`t` dipaths from
`sat[0..m-1]`, Phase B runs `propagate` right-to-left on each path, writes `npCount` to
`pgNpCountAddr c`, and returns `numPaths = λ`. -/
@[expose] def pgCore (c : PGCtx) : Memory.Prog ℕ := do
  Memory.write (pgPathOffBase c) 0
  let rA ← boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0)
  let numPaths := rA.1.1 - 1
  let rB ← pgPropPathLoop (c, numPaths)
  Memory.write (pgNpCountAddr c) rB.2
  pure numPaths

/-- Continuation after a unit-capacity max-flow subroutine returns `satBase`: allocates
`pgScratchSize n m` zeroed words via `Memory.allocDirty` and runs `pgCore`. -/
@[expose] def pgComposedBody (d : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((n, m, s, t), satBase) := d
  let scratchBase ← Memory.allocDirty (pgScratchSize n m)
  pgCore ⟨n, m, s, t, satBase, scratchBase⟩

/-- Modular Lemma 4.10 program composing any unit-capacity max-flow `Memory.Prog` with `pgCore`. -/
@[expose] def pgComposedProg (flowProg : Unit → Memory.Prog ℕ) (_ : Unit) : Memory.Prog ℕ := do
  let satBase ← flowProg ()
  let n ← Memory.read 1
  let m ← Memory.read 2
  let s ← Memory.read 3
  let t ← Memory.read 4
  pgComposedBody ((n, m, s, t), satBase)

/-! ### Part 2: Phase B Pure Result Bounds & `Basis.exact` Realization (`work = 0`) -/

theorem pgPropRevStep_res (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPropRevStep d)
    res.1 = d.2.1 + 1 ∧
    d.2.2.1 ≤ res.2.1 ∧
    d.2.2.2 ≤ res.2.2 ∧
    (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧
    (d.2.2.2 ≤ d.1.1.m * d.1.1.m → res.2.2 ≤ d.1.1.m * d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨j, ⟨qT, np⟩⟩⟩
  unfold pgPropRevStep; dsimp only; rw [clientResult_bind_read]
  set e := st.mem (csrRevArcBase c.n + j)
  by_cases he : e < c.m
  · rw [ite_eq_left he, clientResult_bind_read]
    by_cases hused : st.mem (pgUsedBase c + e) = 0
    · rw [ite_eq_left hused, clientResult_bind_read]
      set w := st.mem (csrArcSrcBase c.n c.m + e)
      by_cases hw : w < c.n
      · rw [ite_eq_left hw, clientResult_bind_read]
        by_cases hvis : st.mem (pgVisBase c + w) ≠ ts
        · rw [ite_eq_left hvis, clientResult_bind_write, clientResult_bind_read]
          set st1 : Memory.State := ⟨Function.update st.mem (pgVisBase c + w) ts, st.frontier⟩
          by_cases hon : st1.mem (pgOnPathBase c + w) ≠ 0
          · rw [ite_eq_left hon]
            by_cases hnp : np < c.m * c.m
            · rw [ite_eq_left hnp, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure]
              dsimp only; exact ⟨rfl, le_rfl, Nat.le_succ _, id, fun _ => by omega⟩
            · rw [ite_eq_right hnp, clientResult_pure]
              dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩
          · rw [ite_eq_right hon]
            by_cases hq : qT < c.n
            · rw [ite_eq_left hq, clientResult_bind_write, clientResult_pure]
              dsimp only; exact ⟨rfl, Nat.le_succ _, le_rfl, fun _ => by omega, id⟩
            · rw [ite_eq_right hq, clientResult_pure]
              dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩
        · rw [ite_eq_right hvis, clientResult_pure]
          dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩
      · rw [ite_eq_right hw, clientResult_pure]
        dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩
    · rw [ite_eq_right hused, clientResult_pure]
      dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩
  · rw [ite_eq_right he, clientResult_pure]
    dsimp only; exact ⟨rfl, le_rfl, le_rfl, id, id⟩

theorem pgPropRevLoop_res (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPropRevLoop d)
    d.2.2.1 ≤ res.2.1 ∧
    d.2.2.2 ≤ res.2.2 ∧
    (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧
    (d.2.2.2 ≤ d.1.1.m * d.1.1.m → res.2.2 ≤ d.1.1.m * d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨jS, ⟨qT, np⟩⟩⟩
  unfold pgPropRevLoop; dsimp only; split_ifs
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v, jE))) (fun a _ => qT ≤ a.2.1)
        (fun a s ha _ => ha.trans (pgPropRevStep_res ((c, (ts, (v, jE))), a) s).2.1)
        jE (jS, (qT, np)) st le_rfl
    · exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v, jE))) (fun a _ => np ≤ a.2.2)
        (fun a s ha _ => ha.trans (pgPropRevStep_res ((c, (ts, (v, jE))), a) s).2.2.1)
        jE (jS, (qT, np)) st le_rfl
    · intro hq
      exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v, jE))) (fun a _ => a.2.1 ≤ c.n)
        (fun a s ha _ => (pgPropRevStep_res ((c, (ts, (v, jE))), a) s).2.2.2.1 ha)
        jE (jS, (qT, np)) st hq
    · intro hnp
      exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v, jE))) (fun a _ => a.2.2 ≤ c.m * c.m)
        (fun a s ha _ => (pgPropRevStep_res ((c, (ts, (v, jE))), a) s).2.2.2.2 ha)
        jE (jS, (qT, np)) st hnp
  · rw [clientResult_pure]; exact ⟨le_rfl, le_rfl, id, id⟩

theorem pgPropBfsStep_res (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPropBfsStep d)
    res.1 = d.2.1 + 1 ∧
    d.2.2.1 ≤ res.2.1 ∧
    d.2.2.2 ≤ res.2.2 ∧
    (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧
    (d.2.2.2 ≤ d.1.1.m * d.1.1.m → res.2.2 ≤ d.1.1.m * d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨ts, v⟩⟩, ⟨qH, ⟨qT, np⟩⟩⟩
  unfold pgPropBfsStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
    have hr := pgPropRevLoop_res
      ((c, (ts, (v, st.mem (csrRevOffBase c.n + (st.mem (pgQBase c + qH) + 1))))),
        (st.mem (csrRevOffBase c.n + st.mem (pgQBase c + qH)), (qT, np))) st
    dsimp only at hr ⊢
    exact ⟨rfl, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · rw [clientResult_pure]; exact ⟨rfl, le_rfl, le_rfl, id, id⟩

theorem pgPropPosStep_res (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPropPosStep d)
    res.1 = d.2.1 + 1 ∧
    (d.2.2.1 ≤ d.2.2.2.1 → res.2.1 ≤ res.2.2.1) ∧
    (d.2.2.2.1 ≤ d.1.1.n → res.2.2.1 ≤ d.1.1.n) ∧
    (d.2.2.2.2 ≤ d.1.1.m * d.1.1.m → res.2.2.2 ≤ d.1.1.m * d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨pos, ⟨qH, ⟨qT, np⟩⟩⟩⟩
  unfold pgPropPosStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_bind,
      clientResult_pure]
    set v := st.mem (pgPathVertsBase c + pos)
    set dRev : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) :=
      ((c, (ts, (v, st.mem (csrRevOffBase c.n + (v + 1))))),
        (st.mem (csrRevOffBase c.n + v), (qT, np)))
    have hr := pgPropRevLoop_res dRev st
    dsimp only [dRev] at hr
    refine ⟨rfl, fun hqh => ?_, fun hq => ?_, fun hnp => ?_⟩
    · exact boundedWhile_invariant_of (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v))
        (fun a _ => a.1 ≤ a.2.1)
        (fun a s _ hlt => by
          have hb := pgPropBfsStep_res ((c, (ts, v)), a) s
          dsimp only at hlt hb ⊢; omega)
        c.n (qH, ((Memory.spec 0).clientResult st (pgPropRevLoop dRev)).2)
        ((Memory.spec 0).clientState st (pgPropRevLoop dRev))
        (by dsimp only; exact hqh.trans hr.1)
    · exact boundedWhile_invariant_of (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v))
        (fun a _ => a.2.1 ≤ c.n)
        (fun a s ha _ => (pgPropBfsStep_res ((c, (ts, v)), a) s).2.2.2.1 ha)
        c.n (qH, ((Memory.spec 0).clientResult st (pgPropRevLoop dRev)).2)
        ((Memory.spec 0).clientState st (pgPropRevLoop dRev))
        (by dsimp only; exact hr.2.2.1 hq)
    · exact boundedWhile_invariant_of (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v))
        (fun a _ => a.2.2 ≤ c.m * c.m)
        (fun a s ha _ => (pgPropBfsStep_res ((c, (ts, v)), a) s).2.2.2.2 ha)
        c.n (qH, ((Memory.spec 0).clientResult st (pgPropRevLoop dRev)).2)
        ((Memory.spec 0).clientState st (pgPropRevLoop dRev))
        (by dsimp only; exact hr.2.2.2 hnp)
  · rw [clientResult_pure]; exact ⟨rfl, id, id, id⟩

theorem pgPropPosLoop_res (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.m * d.1.1.m →
      ((Memory.spec 0).clientResult st (pgPropPosLoop d)).2.2.2 ≤ d.1.1.m * d.1.1.m := by
  rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨posS, np⟩⟩
  unfold pgPropPosLoop; dsimp only; split_ifs
  · intro hnp
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) pgPropPosStep (c, (ts, posE))
      (fun a _ => a.2.2.2 ≤ c.m * c.m)
      (fun a s ha _ => (pgPropPosStep_res ((c, (ts, posE)), a) s).2.2.2 ha)
      (2 * c.m) (posS, (0, (0, np))) st hnp
  · rw [clientResult_pure]; exact id

theorem pgPropPathStep_res (d : (PGCtx × ℕ) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPropPathStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.m * d.1.1.m → res.2 ≤ d.1.1.m * d.1.1.m) := by
  rcases d with ⟨⟨c, nP⟩, ⟨i, np⟩⟩
  unfold pgPropPathStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
  exact ⟨rfl, fun hnp => pgPropPosLoop_res _ st hnp⟩

private theorem pgPropRevStep_realizes :
    Realizes .exact pgPropRevStep
      (WordEncoding.encode (α := (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, (ts, (v, jEnd))), (j, (qT, npCount))) := d
        PGCtxFits w c ∧ j < jEnd ∧ jEnd ≤ c.m ∧ qT ≤ c.n ∧
          npCount ≤ c.m * c.m ∧ v < c.n ∧ ts ≤ 2 * c.m + 2)
      (fun _ _ => 0) := by
  unfold pgPropRevStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨j, ⟨qT, np⟩⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hj, hjE, hq, hnp, hv, hts⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgCtx_addrs, pgSize_addrs, csrRev_addrs, csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h3.of_le (by omega)

private theorem pgPropRevLoop_realizes :
    Realizes .exact pgPropRevLoop
      (WordEncoding.encode (α := (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, (ts, (v, _jEnd))), (_jStart, (qT, npCount))) := d
        PGCtxFits w c ∧ qT ≤ c.n ∧ npCount ≤ c.m * c.m ∧ v < c.n ∧ ts ≤ 2 * c.m + 2)
      (fun _ _ => 0) := by
  unfold pgPropRevLoop
  realize [pgPropRevStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨jS, ⟨qT, np⟩⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, hq, hnp, hv_lt, hts⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × (ℕ × ℕ)) _ => a.1 ≤ jE ∧ a.2.1 ≤ c.n ∧ a.2.2 ≤ c.m * c.m)
    (fun a _ => jE - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s' ha hg _ => ?_) ⟨by dsimp only at *; omega, hq, hnp⟩ (by dsimp only; omega) hv
  have hres := pgPropRevStep_res ((c, (ts, (v, jE))), a) s'
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, by dsimp only at *; omega, ha.2.1, ha.2.2, hv_lt, hts⟩,
    ⟨by omega, hres.2.2.2.1 ha.2.1, hres.2.2.2.2 ha.2.2⟩, by omega⟩

private theorem pgPropBfsStep_realizes :
    Realizes .exact pgPropBfsStep
      (WordEncoding.encode (α := (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, (ts, v)), (qH, (qT, npCount))) := d
        PGCtxFits w c ∧ qH < qT ∧ qT ≤ c.n ∧ npCount ≤ c.m * c.m ∧ v < c.n ∧ ts ≤ 2 * c.m + 2)
      (fun _ _ => 0) := by
  unfold pgPropBfsStep
  realize [pgPropRevLoop_realizes]
  all_goals
    rcases d with ⟨⟨c, ⟨ts, v⟩⟩, ⟨qH, ⟨qT, np⟩⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hqh, hqt, hnp, hv_lt, hts⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgCtx_addrs, pgSize_addrs, csrRev_addrs] at *
    first
    | exact ⟨h1, h2, h3⟩
    | exact h1.of_le (by omega)
    | exact h3.of_le (by omega)
    | omega

private theorem pgPropPosStep_realizes :
    Realizes .exact pgPropPosStep
      (WordEncoding.encode (α := (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun w d _ =>
        let ((c, (ts, posEnd)), (pos, (qH, (qT, npCount)))) := d
        PGCtxFits w c ∧ pos < posEnd ∧ posEnd ≤ 2 * c.m ∧
          qH ≤ qT ∧ qT ≤ c.n ∧ npCount ≤ c.m * c.m ∧ ts ≤ 2 * c.m + 2)
      (fun _ _ => 0) := by
  unfold pgPropPosStep
  realize [pgPropRevLoop_realizes, pgPropBfsStep_realizes]
  all_goals
    rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨pos, ⟨qH, ⟨qT, np⟩⟩⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hpos, hposE, hqh, hqt, hnp, hts⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgCtx_addrs, pgSize_addrs, csrRev_addrs] at *
    try exact ⟨h1, h2, h3⟩
    try exact h1.of_le (by omega)
    try exact h3.of_le (by omega)
    try omega
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × (ℕ × ℕ)) _ => a.2.1 ≤ c.n ∧ a.2.2 ≤ c.m * c.m)
    (fun a _ => c.n - a.1)
    (fun a _ ha hz => by omega)
    (fun a s' ha hg _ => ?_)
    ⟨(pgPropRevLoop_res _ s).2.2.1 hqt, (pgPropRevLoop_res _ s).2.2.2 hnp⟩ (by dsimp only; omega) hv
  have hres := pgPropBfsStep_res ((c, (ts, s.mem (c.scratchBase + 4 + 2 * c.m + 5 * c.n + pos))), a)
    s'
  dsimp only at hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, ha.1, ha.2, by omega, hts⟩,
    ⟨hres.2.2.2.1 ha.1, hres.2.2.2.2 ha.2⟩, by omega⟩

private theorem pgPropPosLoop_realizes :
    Realizes .exact pgPropPosLoop
      (WordEncoding.encode (α := (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun w d _ =>
        let ((c, (ts, _posEnd)), (_posStart, npCount)) := d
        PGCtxFits w c ∧ npCount ≤ c.m * c.m ∧ ts ≤ 2 * c.m + 2)
      (fun _ _ => 0) := by
  unfold pgPropPosLoop
  realize [pgPropPosStep_realizes]
  all_goals
    rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨posS, np⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hnp, hts⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgSize_addrs] at *
    try exact h3.of_le (by omega)
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × (ℕ × (ℕ × ℕ))) _ =>
      a.1 ≤ posE ∧ a.2.1 ≤ a.2.2.1 ∧ a.2.2.1 ≤ c.n ∧ a.2.2.2 ≤ c.m * c.m)
    (fun a _ => posE - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s' ha hg _ => ?_) ⟨by omega, le_rfl, Nat.zero_le _, hnp⟩ (by dsimp only; omega) hv
  have hres := pgPropPosStep_res ((c, (ts, posE)), a) s'
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, by omega, ha.2.1, ha.2.2.1, ha.2.2.2, hts⟩,
    ⟨by omega, hres.2.1 ha.2.1, hres.2.2.1 ha.2.2.1, hres.2.2.2 ha.2.2.2⟩, by omega⟩

private theorem pgPropPathStep_realizes :
    Realizes .exact pgPropPathStep
      (WordEncoding.encode (α := (PGCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, numPaths), (i, npCount)) := d
        PGCtxFits w c ∧ i < numPaths ∧ numPaths ≤ c.m ∧ npCount ≤ c.m * c.m)
      (fun _ _ => 0) := by
  unfold pgPropPathStep
  realize [pgPropPosLoop_realizes]
  all_goals
    rcases d with ⟨⟨c, nP⟩, ⟨i, np⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hi, hnP, hnp⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgCtx_addrs, pgSize_addrs] at *
    first
    | exact ⟨h1, h2, h3⟩
    | exact h3.of_le (by omega)
    | omega

private theorem pgPropPathLoop_realizes :
    Realizes .exact pgPropPathLoop
      (WordEncoding.encode (α := PGCtx × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => PGCtxFits w d.1)
      (fun _ _ => 0) := by
  unfold pgPropPathLoop
  realize [pgPropPathStep_realizes]
  intro hv
  rcases d with ⟨c, nP⟩
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only [Prod.fst, Prod.snd] at *
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ nP ∧ a.2 ≤ c.m * c.m)
    (fun a _ => nP - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s' ha hg _ => ?_) ⟨Nat.zero_le _, Nat.zero_le _⟩ (by dsimp only; omega) hv
  have hres := pgPropPathStep_res ((c, nP), a) s'
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, by omega, ha.2⟩, ⟨by omega, hres.2 ha.2⟩, by omega⟩

/-- `pgCore` compiles uniformly to a `Basis.exact` Word-RAM subroutine (`work = 0`). -/
theorem pgCore_realizes :
    Realizes .exact pgCore (WordEncoding.encode (α := PGCtx)) (WordEncoding.encode (α := ℕ))
      (fun w c _ => PGCtxFits w c) (fun _ _ => 0) := by
  unfold pgCore
  realize [pgPeelOuterStep_realizes, pgPropPathLoop_realizes]
  all_goals
    obtain ⟨h1, h2, h3⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    simp only [pgCtx_addrs, pgSize_addrs] at *
    try exact ⟨h1, h2, h3⟩
    try exact h3.of_le (by omega)
  · intro hv
    refine whileSafe_of_measure _ _ _ _ _
      (fun (a : (ℕ × ℕ) × ℕ) _ => a.1.1 ≤ d.m + 1 ∧ a.2 ≤ 2 * d.m + 1)
      (fun a _ => if a.1.2 = 0 then 0 else d.m + 2 - a.1.1)
      (fun a _ ha hz => by split_ifs at hz with h0 <;> omega)
      (fun a s' ha hg _ => ?_) ⟨by dsimp only; omega, by dsimp only; omega⟩
      (by dsimp only; split_ifs <;> omega) hv
    have hres := pgPeelOuterStep_res (d, a) s'
    dsimp only at hg hres ⊢
    rcases hres.1 with ⟨hr1, hact0⟩ | ⟨hlt, hr1, hact1⟩
    · refine ⟨⟨⟨h1, h2, h3⟩, ha.1, ha.2⟩, ⟨by omega, hres.2 ha.2⟩, ?_⟩
      simp only [hact0, hg, ↓reduceIte]; omega
    · refine ⟨⟨⟨h1, h2, h3⟩, ha.1, ha.2⟩, ⟨by omega, hres.2 ha.2⟩, ?_⟩
      split_ifs <;> omega
  · exact boundedWhile_invariant_of (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep d
      (fun a _ => 1 ≤ a.1.1)
      (fun a s' ha _ => by
        have hres := pgPeelOuterStep_res (d, a) s'
        dsimp only at hres ⊢
        rcases hres.1 with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega)
      (d.m + 1) ((1, 1), 0) _ (by dsimp only; omega)

/-- `pgComposedBody` compiles uniformly to a `Basis.exact` Word-RAM subroutine (`work = 0`). -/
theorem pgComposedBody_realizes :
    Realizes .exact pgComposedBody (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((n, m, _s, _t), satBase) := d
        Fits w (s.frontier + pgScratchSize n m + 4) ∧
        Fits w (7 + 2 * n + 3 * m + 2) ∧
        Fits w (satBase + m + 1))
      (fun _ _ => 0) := by
  unfold pgComposedBody
  realize [pgCore_realizes]
  all_goals
    rcases d with ⟨⟨n, m, sv, tv⟩, satBase⟩
    obtain ⟨hf, hcsr, hsat⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    try rw [pgCtxFits_iff]
    dsimp -failIfUnchanged only at *
    simp only [pgSize_addrs] at *
    first
    | exact ⟨hcsr.of_le (by omega), hsat.of_le (by omega), hf.of_le (by omega)⟩
    | exact hf.of_le (by omega)

/-- `pgComposedProg flowProg` compiles uniformly to a `Basis.exact` Word-RAM program (`work = 0`)
for any `Basis.exact`-realized max-flow subroutine `flowProg`. -/
theorem pgComposedProg_realizes (flowProg : Unit → Memory.Prog ℕ)
    (P_flow : ℕ → Unit → Memory.State → Prop)
    (hFlowReal : Realizes .exact flowProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) P_flow (fun _ _ => 0)) :
    Realizes .exact (pgComposedProg flowProg)
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        P_flow w () s ∧
        let satBase := (Memory.spec 0).clientResult s (flowProg ())
        let s1 := (Memory.spec 0).clientState s (flowProg ())
        let n := s1.mem 1
        let m := s1.mem 2
        Fits w (s1.frontier + pgScratchSize n m + 4) ∧
        Fits w (7 + 2 * n + 3 * m + 2) ∧
        Fits w (satBase + m + 1))
      (fun _ _ => 0) := by
  unfold pgComposedProg
  realize [hFlowReal, pgComposedBody_realizes]
  all_goals
    obtain ⟨hpf, hf1, hf2, hf3⟩ := h
    first
    | exact hpf
    | exact hf1.of_le (by omega)
    | exact hf2.of_le (by omega)
    | exact hf3.of_le (by omega)

/-! ### Part 3: Phase B Memory Framing, Frontier Preservation, Admissibility & Costs -/

theorem preservesAt_pgPropRevStep {c : PGCtx} {ts v jE j qT np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropRevStep ((c, (ts, (v, jE))), (j, (qT, np)))) := fun s => by
  unfold pgPropRevStep
  simp only [pgCtx_addrs, pgSize_addrs] at ha ⊢
  rw [clientState_bind_read]
  set e := s.mem (csrRevArcBase c.n + j)
  by_cases he : e < c.m
  · rw [ite_eq_left he, clientState_bind_read]
    by_cases hused : s.mem (c.scratchBase + 1 + e) = 0
    · rw [ite_eq_left hused, clientState_bind_read]
      set w := s.mem (csrArcSrcBase c.n c.m + e)
      by_cases hw : w < c.n
      · rw [ite_eq_left hw, clientState_bind_read]
        by_cases hvis : s.mem (c.scratchBase + 1 + c.m + c.n + w) ≠ ts
        · rw [ite_eq_left hvis, clientState_bind_write, clientState_bind_read]
          set s1 : Memory.State :=
            ⟨Function.update s.mem (c.scratchBase + 1 + c.m + c.n + w) ts, s.frontier⟩
          have hs1 : s1.mem a = s.mem a := Function.update_of_ne (by omega) _ _
          by_cases hon : s1.mem (c.scratchBase + 1 + c.m + w) ≠ 0
          · rw [ite_eq_left hon]
            by_cases hnp : np < c.m * c.m
            · rw [ite_eq_left hnp, clientState_bind_write, clientState_bind_write,
                clientState_pure]
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hs1]
            · rw [ite_eq_right hnp, clientState_pure]; exact hs1
          · rw [ite_eq_right hon]
            by_cases hq : qT < c.n
            · rw [ite_eq_left hq, clientState_bind_write, clientState_pure]
              dsimp only; rw [Function.update_of_ne (by omega), hs1]
            · rw [ite_eq_right hq, clientState_pure]; exact hs1
        · rw [ite_eq_right hvis, clientState_pure]
      · rw [ite_eq_right hw, clientState_pure]
    · rw [ite_eq_right hused, clientState_pure]
  · rw [ite_eq_right he, clientState_pure]

theorem preservesAt_pgPropRevLoop {c : PGCtx} {ts v jE jS qT np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropRevLoop ((c, (ts, (v, jE))), (jS, (qT, np)))) := fun s => by
  unfold pgPropRevLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPropRevStep ha) _ _ s
  · rfl

theorem preservesAt_pgPropBfsStep {c : PGCtx} {ts v qH qT np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropBfsStep ((c, (ts, v)), (qH, (qT, np)))) := fun s => by
  unfold pgPropBfsStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact preservesAt_pgPropRevLoop ha s
  · rfl

theorem preservesAt_pgPropPosStep {c : PGCtx} {ts posE pos qH qT np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropPosStep ((c, (ts, posE)), (pos, (qH, (qT, np))))) := fun s => by
  unfold pgPropPosStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_bind,
      clientState_pure]
    exact (preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPropBfsStep ha) _ _ _).trans
      (preservesAt_pgPropRevLoop ha s)
  · rfl

theorem preservesAt_pgPropPosLoop {c : PGCtx} {ts posE posS np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropPosLoop ((c, (ts, posE)), (posS, np))) := fun s => by
  unfold pgPropPosLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPropPosStep ha) _ _ s
  · rfl

theorem preservesAt_pgPropPathStep {c : PGCtx} {nP i np a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropPathStep ((c, nP), (i, np))) := fun s => by
  unfold pgPropPathStep
  rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
  exact preservesAt_pgPropPosLoop ha s

theorem preservesAt_pgPropPathLoop {c : PGCtx} {nP a : ℕ}
    (ha : a < pgVisBase c ∨
      (c.scratchBase + 2 + c.m + 3 * c.n ≤ a ∧ a < pgNpSrcBase c) ∨
      c.scratchBase + pgScratchSize c.n c.m ≤ a) :
    PreservesAt a (pgPropPathLoop (c, nP)) := fun s => by
  unfold pgPropPathLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPropPathStep ha) _ _ s
  · rfl

theorem frontier_pgPropRevStep (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropRevStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨j, ⟨qT, np⟩⟩⟩
  unfold pgPropRevStep; dsimp only; rw [clientState_bind_read]
  set e := s.mem (csrRevArcBase c.n + j)
  by_cases he : e < c.m
  · rw [ite_eq_left he, clientState_bind_read]
    by_cases hused : s.mem (pgUsedBase c + e) = 0
    · rw [ite_eq_left hused, clientState_bind_read]
      set w := s.mem (csrArcSrcBase c.n c.m + e)
      by_cases hw : w < c.n
      · rw [ite_eq_left hw, clientState_bind_read]
        by_cases hvis : s.mem (pgVisBase c + w) ≠ ts
        · rw [ite_eq_left hvis, clientState_bind_write, clientState_bind_read]
          set s1 : Memory.State := ⟨Function.update s.mem (pgVisBase c + w) ts, s.frontier⟩
          by_cases hon : s1.mem (pgOnPathBase c + w) ≠ 0
          · rw [ite_eq_left hon]
            by_cases hnp : np < c.m * c.m
            · rw [ite_eq_left hnp, clientState_bind_write, clientState_bind_write,
                clientState_pure]
            · rw [ite_eq_right hnp, clientState_pure]
          · rw [ite_eq_right hon]
            by_cases hq : qT < c.n
            · rw [ite_eq_left hq, clientState_bind_write, clientState_pure]
            · rw [ite_eq_right hq, clientState_pure]
        · rw [ite_eq_right hvis, clientState_pure]
      · rw [ite_eq_right hw, clientState_pure]
    · rw [ite_eq_right hused, clientState_pure]
  · rw [ite_eq_right he, clientState_pure]

theorem frontier_pgPropRevLoop (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropRevLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨jS, ⟨qT, np⟩⟩⟩
  unfold pgPropRevLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_pgPropRevStep _) _ _ s
  · rfl

theorem frontier_pgPropBfsStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropBfsStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨ts, v⟩⟩, ⟨qH, ⟨qT, np⟩⟩⟩
  unfold pgPropBfsStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact frontier_pgPropRevLoop _ s
  · rfl

theorem frontier_pgPropPosStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropPosStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨pos, ⟨qH, ⟨qT, np⟩⟩⟩⟩
  unfold pgPropPosStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_bind,
      clientState_pure]
    exact (frontier_boundedWhile _ _ _ (fun _ => frontier_pgPropBfsStep _) _ _ _).trans
      (frontier_pgPropRevLoop _ s)
  · rfl

theorem frontier_pgPropPosLoop (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropPosLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨ts, posE⟩⟩, ⟨posS, np⟩⟩
  unfold pgPropPosLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_pgPropPosStep _) _ _ s
  · rfl

theorem frontier_pgPropPathStep (d : (PGCtx × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropPathStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, nP⟩, ⟨i, np⟩⟩
  unfold pgPropPathStep
  rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
  exact frontier_pgPropPosLoop _ s

theorem frontier_pgPropPathLoop (d : PGCtx × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPropPathLoop d)).frontier = s.frontier := by
  rcases d with ⟨c, nP⟩
  unfold pgPropPathLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_pgPropPathStep _) _ _ s
  · rfl

/-- Admissibility (`ValidHistory`) of `pgCore c` under `PGLayout` and `PGCtxFits`. -/
theorem validHistory_pgCore {w : ℕ} {c : PGCtx} {st : Memory.State}
    (hlay : PGLayout c st.frontier) (hfits : PGCtxFits w c) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (pgCore c)) := by
  have hlay0 := hlay
  have hfits0 := hfits
  obtain ⟨hsat, hscr, hfr⟩ := hlay
  obtain ⟨hf1, hf2, hf3⟩ := hfits
  simp only [pgSize_addrs] at hfr hf3
  have hv_prev : ∀ ts v jE j qT np (s : Memory.State),
      st.frontier ≤ s.frontier → j < c.m → ts ≤ 2 * c.m + 2 → v < c.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropRevStep ((c, (ts, (v, jE))), (j, (qT, np))))) := by
    intro ts v jE j qT np s hsfr hj hts hv_lt
    unfold pgPropRevStep
    simp only [pgCtx_addrs, csrRev_addrs, csrArc_addrs]
    refine validHistory_read_bind (by omega) ?_
    set e := s.mem (7 + 2 * c.n + j)
    by_cases he : e < c.m
    · rw [ite_eq_left he]
      refine validHistory_read_bind (by omega) ?_
      by_cases hused : s.mem (c.scratchBase + 1 + e) = 0
      · rw [ite_eq_left hused]
        refine validHistory_read_bind (by omega) ?_
        set u := s.mem (7 + 2 * c.n + c.m + e)
        by_cases hu : u < c.n
        · rw [ite_eq_left hu]
          refine validHistory_read_bind (by omega) ?_
          by_cases hvis : s.mem (c.scratchBase + 1 + c.m + c.n + u) ≠ ts
          · rw [ite_eq_left hvis]
            refine validHistory_write_bind (by omega) (hf3.of_le (by omega))
              (validHistory_read_bind (by dsimp only; omega) ?_)
            set s1 : Memory.State :=
              ⟨Function.update s.mem (c.scratchBase + 1 + c.m + c.n + u) ts, s.frontier⟩
            by_cases hon : s1.mem (c.scratchBase + 1 + c.m + u) ≠ 0
            · rw [ite_eq_left hon]
              by_cases hnp : np < c.m * c.m
              · rw [ite_eq_left hnp]
                exact validHistory_write_bind (by dsimp only [s1]; omega) (hf3.of_le (by omega))
                  (validHistory_write_bind (by dsimp only [s1]; omega) (hf3.of_le (by omega))
                    (validHistory_pure _ _ _))
              · rw [ite_eq_right hnp]; exact validHistory_pure _ _ _
            · rw [ite_eq_right hon]
              by_cases hq : qT < c.n
              · rw [ite_eq_left hq]
                exact validHistory_write_bind (by dsimp only [s1]; omega) (hf3.of_le (by omega))
                  (validHistory_pure _ _ _)
              · rw [ite_eq_right hq]; exact validHistory_pure _ _ _
          · rw [ite_eq_right hvis]; exact validHistory_pure _ _ _
        · rw [ite_eq_right hu]; exact validHistory_pure _ _ _
      · rw [ite_eq_right hused]; exact validHistory_pure _ _ _
    · rw [ite_eq_right he]; exact validHistory_pure _ _ _
  have hv_prevL : ∀ ts v jE jS qT np (s : Memory.State),
      st.frontier ≤ s.frontier → ts ≤ 2 * c.m + 2 → v < c.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropRevLoop ((c, (ts, (v, jE))), (jS, (qT, np))))) := by
    intro ts v jE jS qT np s hsfr hts hv_lt
    unfold pgPropRevLoop; dsimp only; split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t hft hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hv_prev ts v jE a.1 a.2.1 a.2.2 t hft (by omega) hts hv_lt,
            by rw [frontier_pgPropRevStep]; exact hft⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hv_pbfs2 : ∀ ts v qH qT np (s : Memory.State),
      st.frontier ≤ s.frontier → qH < qT → qT ≤ c.n → ts ≤ 2 * c.m + 2 → v < c.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropBfsStep ((c, (ts, v)), (qH, (qT, np))))) := by
    intro ts v qH qT np s hsfr hqH hqT hts hv_lt
    unfold pgPropBfsStep; simp only [pgCtx_addrs, csrRev_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      exact validHistory_bind_step (hv_prevL ts v _ _ _ _ s hsfr hts hv_lt)
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  have hv_ppos : ∀ ts posE pos qH qT np (s : Memory.State),
      st.frontier ≤ s.frontier → pos < 2 * c.m → qT ≤ c.n → ts ≤ 2 * c.m + 2 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (pgPropPosStep ((c, (ts, posE)), (pos, (qH, (qT, np)))))) := by
    intro ts posE pos qH qT np s hsfr hpos hqT hts
    unfold pgPropPosStep; simp only [pgCtx_addrs, csrRev_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs with hv_lt
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      set v := s.mem (c.scratchBase + 4 + 2 * c.m + 5 * c.n + pos)
      set dRev : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) :=
        ((c, (ts, (v, s.mem (6 + c.n + (v + 1))))), (s.mem (6 + c.n + v), (qT, np)))
      refine validHistory_bind_step (hv_prevL ts v _ _ _ _ s hsfr hts hv_lt) ?_
      have hfr1 : st.frontier ≤ ((Memory.spec 0).clientState s (pgPropRevLoop dRev)).frontier := by
        rw [frontier_pgPropRevLoop]; exact hsfr
      have hq1 : ((Memory.spec 0).clientResult s (pgPropRevLoop dRev)).2.1 ≤ c.n :=
        (pgPropRevLoop_res dRev s).2.2.1 hqT
      refine validHistory_bind_step (validHistory_boundedWhile_of _ _ _
          (fun a t => st.frontier ≤ t.frontier ∧ a.2.1 ≤ c.n)
          (fun a t ⟨hft, haq⟩ hg => ⟨hv_pbfs2 ts v a.1 a.2.1 a.2.2 t hft hg haq hts hv_lt,
            by rw [frontier_pgPropBfsStep]; exact hft,
            (pgPropBfsStep_res ((c, (ts, v)), a) t).2.2.2.1 haq⟩)
          c.n _ _ ⟨hfr1, hq1⟩) (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  have hv_pposL : ∀ ts posE posS np (s : Memory.State),
      st.frontier ≤ s.frontier → ts ≤ 2 * c.m + 2 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropPosLoop ((c, (ts, posE)), (posS, np)))) := by
    intro ts posE posS np s hsfr hts
    unfold pgPropPosLoop; dsimp only; split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _
        (fun a t => st.frontier ≤ t.frontier ∧ a.2.2.1 ≤ c.n)
        (fun a t ⟨hft, haq⟩ hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hv_ppos ts posE a.1 a.2.1 a.2.2.1 a.2.2.2 t hft (by omega) haq hts,
            by rw [frontier_pgPropPosStep]; exact hft, (pgPropPosStep_res _ t).2.2.1 haq⟩)
        (2 * c.m) _ s ⟨hsfr, Nat.zero_le _⟩
    · exact validHistory_pure _ _ _
  have hv_ppath : ∀ nP i np (s : Memory.State),
      st.frontier ≤ s.frontier → i < nP → nP ≤ c.m →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropPathStep ((c, nP), (i, np)))) := by
    intro nP i np s hsfr hi hnP
    unfold pgPropPathStep; simp only [pgCtx_addrs]
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    exact validHistory_bind_step (hv_pposL (c.m + 2 + i) _ _ _ s hsfr (by omega))
      (validHistory_pure _ _ _)
  have hv_ppathL : ∀ nP (s : Memory.State), st.frontier ≤ s.frontier →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPropPathLoop (c, nP))) := by
    intro nP s hsfr
    unfold pgPropPathLoop; dsimp only; split_ifs with hnP
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t hft hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hv_ppath nP a.1 a.2 t hft hg hnP, by rw [frontier_pgPropPathStep]; exact hft⟩)
        c.m (0, 0) s hsfr
    · exact validHistory_pure _ _ _
  unfold pgCore; simp only [pgCtx_addrs]
  refine validHistory_write_bind (by omega) (hf3.of_le (by omega)) ?_
  set s0 : Memory.State :=
    ⟨Function.update st.mem (c.scratchBase + 2 + c.m + 5 * c.n) 0, st.frontier⟩
  refine validHistory_bind_step (validHistory_boundedWhile_of _ _ _
      (fun a t => st.frontier ≤ t.frontier ∧ a.1.1 ≤ c.m + 1 ∧ a.2 ≤ 2 * c.m + 1)
      (fun a t ⟨hft, har, hap⟩ _ => by
        have hres := pgPeelOuterStep_res (c, a) t
        dsimp only [Prod.fst, Prod.snd] at hres ⊢
        refine ⟨validHistory_pgPeelOuterStep hlay0 hfits0 hft har hap,
          by rw [frontier_pgPeelOuterStep]; exact hft, ?_, hres.2 hap⟩
        rcases hres.1 with ⟨h1, _⟩ | ⟨hlt, h1, _⟩ <;> omega)
      (c.m + 1) ((1, 1), 0) s0 ⟨le_rfl, by dsimp only; omega, by dsimp only; omega⟩) ?_
  set s1 := (Memory.spec 0).clientState s0
    (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0))
  set nP := ((Memory.spec 0).clientResult s0
    (boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0))).1.1 - 1
  have hfr1 : st.frontier ≤ s1.frontier := by
    rw [frontier_boundedWhile _ _ _ (fun _ => frontier_pgPeelOuterStep _)]
  refine validHistory_bind_step (hv_ppathL nP s1 hfr1) ?_
  have hfr2 : st.frontier ≤ ((Memory.spec 0).clientState s1 (pgPropPathLoop (c, nP))).frontier := by
    rw [frontier_pgPropPathLoop]; exact hfr1
  have hnp_le : ((Memory.spec 0).clientResult s1 (pgPropPathLoop (c, nP))).2 ≤ c.m * c.m := by
    unfold pgPropPathLoop; dsimp only; split_ifs
    · exact boundedWhile_invariant_of (fun d a => a.1 < d.2) pgPropPathStep (c, nP)
        (fun a _ => a.2 ≤ c.m * c.m)
        (fun a s ha _ => (pgPropPathStep_res ((c, nP), a) s).2 ha)
        c.m (0, 0) s1 (Nat.zero_le _)
    · rw [clientResult_pure]; exact Nat.zero_le _
  exact validHistory_write_bind (by omega) (hf3.of_le (by omega)) (validHistory_pure _ _ _)

theorem memoryCost_pgPropRevStep_le (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)))
    (st : Memory.State) :
    memoryCost (pgPropRevStep d) st ≤ 8 := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨j, ⟨qT, np⟩⟩⟩
  unfold pgPropRevStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  set e := st.mem (csrRevArcBase c.n + j)
  by_cases he : e < c.m
  · rw [ite_eq_left he, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    by_cases hused : st.mem (pgUsedBase c + e) = 0
    · rw [ite_eq_left hused, memoryCost_bind', memoryCost_read, clientState_read,
        clientResult_read]
      set u := st.mem (csrArcSrcBase c.n c.m + e)
      by_cases hu : u < c.n
      · rw [ite_eq_left hu, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        by_cases hvis : st.mem (pgVisBase c + u) ≠ ts
        · rw [ite_eq_left hvis, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          set s1 : Memory.State := ⟨Function.update st.mem (pgVisBase c + u) ts, st.frontier⟩
          by_cases hon : s1.mem (pgOnPathBase c + u) ≠ 0
          · rw [ite_eq_left hon]
            by_cases hnp : np < c.m * c.m
            · rw [ite_eq_left hnp, memoryCost_bind', memoryCost_write, memoryCost_bind',
                memoryCost_write, memoryCost_pure]
            · rw [ite_eq_right hnp, memoryCost_pure]; omega
          · rw [ite_eq_right hon]
            by_cases hq : qT < c.n
            · rw [ite_eq_left hq, memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · rw [ite_eq_right hq, memoryCost_pure]; omega
        · rw [ite_eq_right hvis, memoryCost_pure]; omega
      · rw [ite_eq_right hu, memoryCost_pure]; omega
    · rw [ite_eq_right hused, memoryCost_pure]; omega
  · rw [ite_eq_right he, memoryCost_pure]; omega

theorem memoryCost_pgPropRevLoop_le (d : (PGCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)))
    (st : Memory.State) :
    memoryCost (pgPropRevLoop d) st ≤ 8 * (d.1.2.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨ts, ⟨v, jE⟩⟩⟩, ⟨jS, ⟨qT, np⟩⟩⟩
  unfold pgPropRevLoop; dsimp only; split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : PGCtx × (ℕ × (ℕ × ℕ)) => p.2.2.2) 8
      pgPropRevStep (c, (ts, (v, jE)))
      (fun a s _ => ⟨(pgPropRevStep_res ((c, (ts, (v, jE))), a) s).1,
        memoryCost_pgPropRevStep_le _ s⟩)
      jE (jS, (qT, np)) st
  · simp

/-! ### Part 4: Phase B and Top-Level Operational Evaluation API -/

theorem pgPropRevLoop_of_bounds {c : PGCtx} {ts v jS jE qT np : ℕ} (h : jS ≤ jE ∧ jE ≤ c.m) :
    pgPropRevLoop ((c, (ts, (v, jE))), (jS, (qT, np))) =
      boundedWhile (fun d a => a.1 < d.2.2.2) pgPropRevStep
        (c, (ts, (v, jE))) jE (jS, (qT, np)) := by
  unfold pgPropRevLoop; exact ite_eq_left h

theorem pgPropPosLoop_of_bounds {c : PGCtx} {ts posS posE np : ℕ}
    (h : posS ≤ posE ∧ posE ≤ 2 * c.m) :
    pgPropPosLoop ((c, (ts, posE)), (posS, np)) =
      boundedWhile (fun d a => a.1 < d.2.2) pgPropPosStep
        (c, (ts, posE)) (2 * c.m) (posS, (0, (0, np))) := by
  unfold pgPropPosLoop; exact ite_eq_left h

theorem pgPropPathLoop_of_le {c : PGCtx} {nP : ℕ} (h : nP ≤ c.m) :
    pgPropPathLoop (c, nP) =
      boundedWhile (fun d a => a.1 < d.2) pgPropPathStep (c, nP) c.m (0, 0) := by
  unfold pgPropPathLoop; exact ite_eq_left h

/-- Operational transitions of `pgPropRevStep` in the unused-unvisited-onPath,
unused-unvisited-offPath, unused-visited, and used regimes. -/
theorem pgPropRevStep_eval {c : PGCtx} {ts v jE j qT np : ℕ} {st : Memory.State}
    (he : st.mem (csrRevArcBase c.n + j) < c.m) :
    let e := st.mem (csrRevArcBase c.n + j)
    let w := st.mem (csrArcSrcBase c.n c.m + e)
    let p := pgPropRevStep ((c, (ts, (v, jE))), (j, (qT, np)))
    let mem1 := Function.update st.mem (pgVisBase c + w) ts
    (st.mem (pgUsedBase c + e) = 0 → w < c.n → st.mem (pgVisBase c + w) ≠ ts →
      st.mem (pgOnPathBase c + w) ≠ 0 → np < c.m * c.m →
      (Memory.spec 0).clientResult st p = (j + 1, (qT, np + 1)) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update mem1 (pgNpSrcBase c + np) w)
          (pgNpDstBase c + np) v, st.frontier⟩) ∧
    (st.mem (pgUsedBase c + e) = 0 → w < c.n → st.mem (pgVisBase c + w) ≠ ts →
      st.mem (pgOnPathBase c + w) = 0 → qT < c.n →
      (Memory.spec 0).clientResult st p = (j + 1, (qT + 1, np)) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update mem1 (pgQBase c + qT) w, st.frontier⟩) ∧
    (st.mem (pgUsedBase c + e) = 0 → w < c.n → st.mem (pgVisBase c + w) = ts →
      (Memory.spec 0).clientResult st p = (j + 1, (qT, np)) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (pgUsedBase c + e) ≠ 0 →
      (Memory.spec 0).clientResult st p = (j + 1, (qT, np)) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold pgPropRevStep; dsimp only
  refine ⟨fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 => ?_, fun h1 => ?_⟩
  · have hne : pgOnPathBase c + st.mem (csrArcSrcBase c.n c.m + st.mem (csrRevArcBase c.n + j)) ≠
        pgVisBase c + st.mem (csrArcSrcBase c.n c.m + st.mem (csrRevArcBase c.n + j)) := by
      simp only [pgCtx_addrs]; omega
    rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h3,
      clientResult_bind_write, clientResult_bind_read,
      clientState_bind_write, clientState_bind_read]
    dsimp only
    rw [ite_eq_left (by rw [Function.update_of_ne hne]; exact h4), ite_eq_left h5,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · have hne : pgOnPathBase c + st.mem (csrArcSrcBase c.n c.m + st.mem (csrRevArcBase c.n + j)) ≠
        pgVisBase c + st.mem (csrArcSrcBase c.n c.m + st.mem (csrRevArcBase c.n + j)) := by
      simp only [pgCtx_addrs]; omega
    rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h3,
      clientResult_bind_write, clientResult_bind_read,
      clientState_bind_write, clientState_bind_read]
    dsimp only
    rw [ite_eq_right (by rw [Function.update_of_ne hne]; exact not_not.mpr h4), ite_eq_left h5,
      clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_right (not_not.mpr h3),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he,
      clientResult_bind_read, clientState_bind_read, ite_eq_right h1,
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem pgPropBfsStep_of_lt {c : PGCtx} {ts v qH qT np : ℕ} {st : Memory.State}
    (hx : st.mem (pgQBase c + qH) < c.n) :
    let x := st.mem (pgQBase c + qH)
    let rev := pgPropRevLoop ((c, (ts, (v, st.mem (csrRevOffBase c.n + (x + 1))))),
      (st.mem (csrRevOffBase c.n + x), (qT, np)))
    (Memory.spec 0).clientResult st (pgPropBfsStep ((c, (ts, v)), (qH, (qT, np)))) =
      (qH + 1, ((Memory.spec 0).clientResult st rev).2) ∧
    (Memory.spec 0).clientState st (pgPropBfsStep ((c, (ts, v)), (qH, (qT, np)))) =
      (Memory.spec 0).clientState st rev ∧
    memoryCost (pgPropBfsStep ((c, (ts, v)), (qH, (qT, np)))) st = 3 + memoryCost rev st := by
  unfold pgPropBfsStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, ite_eq_left hx,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem pgPropPosStep_of_lt {c : PGCtx} {ts posE pos qH qT np : ℕ} {st : Memory.State}
    (hv : st.mem (pgPathVertsBase c + pos) < c.n) :
    let v := st.mem (pgPathVertsBase c + pos)
    let rev := pgPropRevLoop ((c, (ts, (v, st.mem (csrRevOffBase c.n + (v + 1))))),
      (st.mem (csrRevOffBase c.n + v), (qT, np)))
    let r1 := (Memory.spec 0).clientResult st rev
    let st1 := (Memory.spec 0).clientState st rev
    let bfs := boundedWhile (fun _ a => a.1 < a.2.1) pgPropBfsStep (c, (ts, v)) c.n (qH, r1.2)
    (Memory.spec 0).clientResult st (pgPropPosStep ((c, (ts, posE)), (pos, (qH, (qT, np))))) =
      (pos + 1, (Memory.spec 0).clientResult st1 bfs) ∧
    (Memory.spec 0).clientState st (pgPropPosStep ((c, (ts, posE)), (pos, (qH, (qT, np))))) =
      (Memory.spec 0).clientState st1 bfs ∧
    memoryCost (pgPropPosStep ((c, (ts, posE)), (pos, (qH, (qT, np))))) st =
      3 + memoryCost rev st + memoryCost bfs st1 := by
  unfold pgPropPosStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, ite_eq_left hv,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_bind,
    clientResult_pure, clientState_bind_read, clientState_bind_read, clientState_bind,
    clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_bind', memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem pgPropPathStep_eval {c : PGCtx} {nP i np : ℕ} {st : Memory.State} :
    let posL := pgPropPosLoop ((c, (c.m + 2 + i, st.mem (pgPathOffBase c + (i + 1)))),
      (st.mem (pgPathOffBase c + i), np))
    (Memory.spec 0).clientResult st (pgPropPathStep ((c, nP), (i, np))) =
      (i + 1, ((Memory.spec 0).clientResult st posL).2.2.2) ∧
    (Memory.spec 0).clientState st (pgPropPathStep ((c, nP), (i, np))) =
      (Memory.spec 0).clientState st posL ∧
    memoryCost (pgPropPathStep ((c, nP), (i, np))) st = 2 + memoryCost posL st := by
  unfold pgPropPathStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem pgCore_eval (c : PGCtx) (st : Memory.State) :
    let s0 : Memory.State := ⟨Function.update st.mem (pgPathOffBase c) 0, st.frontier⟩
    let progA := boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelOuterStep c (c.m + 1) ((1, 1), 0)
    let rA := (Memory.spec 0).clientResult s0 progA
    let s1 := (Memory.spec 0).clientState s0 progA
    let numPaths := rA.1.1 - 1
    let rB := (Memory.spec 0).clientResult s1 (pgPropPathLoop (c, numPaths))
    let s2 := (Memory.spec 0).clientState s1 (pgPropPathLoop (c, numPaths))
    (Memory.spec 0).clientResult st (pgCore c) = numPaths ∧
    (Memory.spec 0).clientState st (pgCore c) =
      ⟨Function.update s2.mem (pgNpCountAddr c) rB.2, s2.frontier⟩ ∧
    memoryCost (pgCore c) st =
      2 + memoryCost progA s0 + memoryCost (pgPropPathLoop (c, numPaths)) s1 := by
  unfold pgCore; dsimp only
  rw [clientResult_bind_write, clientResult_bind, clientResult_bind, clientResult_bind_write,
    clientResult_pure, clientState_bind_write, clientState_bind, clientState_bind,
    clientState_bind_write, clientState_pure,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem pgComposedProg_run {flowProg : Unit → Memory.Prog ℕ} {n m sv tv w : ℕ}
    {st0 : Memory.State}
    (h1 : ((Memory.spec 0).clientState st0 (flowProg ())).mem 1 = n)
    (h2 : ((Memory.spec 0).clientState st0 (flowProg ())).mem 2 = m)
    (h3 : ((Memory.spec 0).clientState st0 (flowProg ())).mem 3 = sv)
    (h4 : ((Memory.spec 0).clientState st0 (flowProg ())).mem 4 = tv) :
    let satBase := (Memory.spec 0).clientResult st0 (flowProg ())
    let st1 := (Memory.spec 0).clientState st0 (flowProg ())
    let c : PGCtx := ⟨n, m, sv, tv, satBase, st1.frontier⟩
    let stA : Memory.State := ⟨st1.mem, st1.frontier + pgScratchSize n m⟩
    (Memory.spec 0).clientResult st0 (pgComposedProg flowProg ()) =
      (Memory.spec 0).clientResult stA (pgCore c) ∧
    (Memory.spec 0).clientState st0 (pgComposedProg flowProg ()) =
      (Memory.spec 0).clientState stA (pgCore c) ∧
    memoryCost (pgComposedProg flowProg ()) st0 =
      memoryCost (flowProg ()) st0 + 5 + memoryCost (pgCore c) stA ∧
    ((Memory.spec w).ValidHistory st0 ((Memory.spec w).clientHistory st0 (flowProg ())) →
      4 < st1.frontier →
      Fits w (st1.frontier + pgScratchSize n m) →
      PGLayout c stA.frontier →
      PGCtxFits w c →
      (Memory.spec w).ValidHistory st0
        ((Memory.spec w).clientHistory st0 (pgComposedProg flowProg ()))) := by
  unfold pgComposedProg; dsimp only
  refine ⟨?_, ?_, ?_, fun hvhFlow hfr4 hfitA hlay hfits => ?_⟩
  · rw [clientResult_bind, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_read, h1, h2, h3, h4]
    unfold pgComposedBody
    rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
  · rw [clientState_bind, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, h1, h2, h3, h4]
    unfold pgComposedBody
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
  · rw [memoryCost_bind',
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, h1, h2, h3, h4]
    unfold pgComposedBody
    rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty]
    omega
  · refine validHistory_bind_step hvhFlow ?_
    refine validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) ?_)))
    rw [h1, h2, h3, h4]; unfold pgComposedBody
    refine validHistory_allocDirty_bind hfitA ?_
    exact validHistory_pgCore hlay hfits

end Papers.arxiv_2303_07290
