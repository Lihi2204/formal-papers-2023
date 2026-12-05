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

public import Papers.arxiv_2303_07290.DisjointMaxFlowProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Phase A (Path Peeling) Subroutines and Framing

Context layout (`PGCtx`, `PGCtxFits`, `PGLayout`, `pgScratchSize`, `pgWordBound`), Phase A
path-peeling `Memory.Prog` subroutines (`pgPeelFwdStep`, `pgPeelFwdLoop`, `pgPeelBfsStep`,
`pgPeelTraceStep`, `pgPeelTraceLoop`, `pgPeelOuterStep`), pure result bounds, `Basis.exact`
realization (`work = 0`), memory framing, admissibility, per-step memory cost bounds, and
operational evaluation lemmas for **Lemma 4.10** (`lemma:stPathGraphConstruction`,
`main.tex:1022-1036`) of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.PGCtx`, `PGCtxFits`, `PGLayout`, `pgScratchSize`, `pgWordBound`,
  `pgPeelFwdStep`, `pgPeelFwdLoop`, `pgPeelBfsStep`, `pgPeelTraceStep`, `pgPeelTraceLoop`,
  `pgPeelOuterStep`.

## Main results

* `Papers.arxiv_2303_07290.pgPeelOuterStep_realizes`: uniform `Basis.exact` compilation
  (`work = 0`).
* `Papers.arxiv_2303_07290.validHistory_pgPeelOuterStep`: admissibility of Phase A rounds.
* `Papers.arxiv_2303_07290.pgPeelFwdStep_eval`, `pgPeelBfsStep_of_lt`, `pgPeelTraceStep_eval`,
  `pgPeelOuterStep_eval`: operational evaluation API for Phase A verification.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### Part 1: Context, Layout Abbreviations, and Phase A Subroutines -/

/-- Memory layout context for the Lemma 4.10 path-graph construction (`pgCore`). -/
@[ext]
structure PGCtx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of directed arcs `m`. -/
  m : ℕ
  /-- Source vertex index `s < n`. -/
  s : ℕ
  /-- Sink vertex index `t < n`. -/
  t : ℕ
  /-- Base address of the read-only `m`-word maximum `0/1` flow array `sat[0..m-1]`. -/
  satBase : ℕ
  /-- Base address of the `pgScratchSize n m`-word zero-initialized scratch/output block. -/
  scratchBase : ℕ

/-- Equivalence between `PGCtx` and `(ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)` for Word-RAM encoding. -/
@[expose] def PGCtx.equiv : PGCtx ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) where
  toFun c := ((c.n, c.m, c.s), (c.t, c.satBase, c.scratchBase))
  invFun := fun ((n, m, s), (t, satBase, scratchBase)) => ⟨n, m, s, t, satBase, scratchBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PGCtx := .ofEquiv PGCtx.equiv

/-- Output cell storing `npCount` (number of emitted non-path shortcut arcs). -/
abbrev pgNpCountAddr (c : PGCtx) : ℕ := c.scratchBase

/-- Base address of `usedArc[0..m-1]` (indicator of peeled path arcs). -/
abbrev pgUsedBase (c : PGCtx) : ℕ := c.scratchBase + 1

/-- Base address of `onPath[0..n-1]` (indicator of vertices on at least one peeled path). -/
abbrev pgOnPathBase (c : PGCtx) : ℕ := c.scratchBase + 1 + c.m

/-- Base address of shared timestamp array `vis[0..n-1]` (`1..m+1` in A, `m+2..2m+1` in B). -/
abbrev pgVisBase (c : PGCtx) : ℕ := c.scratchBase + 1 + c.m + c.n

/-- Base address of shared BFS vertex queue `q[0..n]`. -/
abbrev pgQBase (c : PGCtx) : ℕ := c.scratchBase + 1 + c.m + 2 * c.n

/-- Base address of Phase A parent-vertex array `parV[0..n-1]`. -/
abbrev pgParVBase (c : PGCtx) : ℕ := c.scratchBase + 2 + c.m + 3 * c.n

/-- Base address of Phase A parent-arc array `parE[0..n-1]`. -/
abbrev pgParEBase (c : PGCtx) : ℕ := c.scratchBase + 2 + c.m + 4 * c.n

/-- Base address of output path-offset array `pathOff[0..m+1]`. -/
abbrev pgPathOffBase (c : PGCtx) : ℕ := c.scratchBase + 2 + c.m + 5 * c.n

/-- Base address of output reversed-path vertex buffer `pathVerts[0..2*m]`. -/
abbrev pgPathVertsBase (c : PGCtx) : ℕ := c.scratchBase + 4 + 2 * c.m + 5 * c.n

/-- Base address of output non-path arc source array `npSrc[0..m*m]`. -/
abbrev pgNpSrcBase (c : PGCtx) : ℕ := c.scratchBase + 5 + 4 * c.m + 5 * c.n

/-- Base address of output non-path arc target array `npDst[0..m*m]`. -/
abbrev pgNpDstBase (c : PGCtx) : ℕ := c.scratchBase + 6 + 4 * c.m + 5 * c.n + c.m * c.m

/-- Total scratch/output words allocated by `pgComposedBody`. -/
abbrev pgScratchSize (n m : ℕ) : ℕ := 5 * n + 4 * m + 2 * (m * m) + 7

/-- Word-size envelope covering CSR, `sat`, all scratch/output arrays, and timestamps `≤ 2m + 2`. -/
abbrev PGCtxFits (w : ℕ) (c : PGCtx) : Prop :=
  Fits w (7 + 2 * c.n + 3 * c.m + 2) ∧
  Fits w (c.satBase + c.m + 1) ∧
  Fits w (c.scratchBase + pgScratchSize c.n c.m + 4)

/-- Disjointness and frontier bound for `pgCore`. -/
abbrev PGLayout (c : PGCtx) (frontier : ℕ) : Prop :=
  7 + 2 * c.n + 3 * c.m ≤ c.satBase ∧
  c.satBase + c.m ≤ c.scratchBase ∧
  c.scratchBase + pgScratchSize c.n c.m ≤ frontier

/-- `O((n + m)^2)` word-size envelope (`w = O(log(n + m + 2))`) for concrete Lemma 4.10
(`unitMaxFlowProg` composed with `pgCore`). -/
abbrev pgWordBound (n m : ℕ) : ℕ := 12 * n + 9 * m + 2 * (m * m) + 20

/-- Phase A forward scan step along unused saturated arcs (`sat[e] ≠ 0 ∧ usedArc[e] = 0`). -/
@[expose] def pgPeelFwdStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, (round, _eEnd)), (e, qTail)) := d
  let f ← Memory.read (c.satBase + e)
  if f ≠ 0 then
    let used ← Memory.read (pgUsedBase c + e)
    if used = 0 then
      let v ← Memory.read (csrArcDstBase c.n c.m + e)
      if v < c.n then
        let vis ← Memory.read (pgVisBase c + v)
        if vis ≠ round ∧ qTail < c.n then
          let u ← Memory.read (csrArcSrcBase c.n c.m + e)
          if u < c.n then
            Memory.write (pgVisBase c + v) round
            Memory.write (pgQBase c + qTail) v
            Memory.write (pgParVBase c + v) u
            Memory.write (pgParEBase c + v) e
            pure (e + 1, qTail + 1)
          else
            pure (e + 1, qTail)
        else
          pure (e + 1, qTail)
      else
        pure (e + 1, qTail)
    else
      pure (e + 1, qTail)
  else
    pure (e + 1, qTail)

/-- Guarded Phase A forward scan loop over `[eStart, eEnd)`. -/
@[expose] def pgPeelFwdLoop (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((c, (round, eEnd)), (eStart, qTail)) := d
  if eStart ≤ eEnd ∧ eEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eEnd)) eEnd (eStart, qTail)
  else
    pure (eEnd, qTail)

/-- Phase A BFS vertex-pop step. -/
@[expose] def pgPeelBfsStep (d : (PGCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, round), (qHead, qTail)) := d
  let u ← Memory.read (pgQBase c + qHead)
  if u < c.n then
    let eStart ← Memory.read (csrFwdOffBase + u)
    let eEnd ← Memory.read (csrFwdOffBase + (u + 1))
    let r1 ← pgPeelFwdLoop ((c, (round, eEnd)), (eStart, qTail))
    pure (qHead + 1, r1.2)
  else
    pure (qHead + 1, qTail)

/-- Phase A backtrace step: writes `cur` to `pathVerts[pos]`, marks `onPath[cur] := 1`, and if
`cur ≠ s` marks `usedArc[parE[cur]] := 1` and advances to `parV[cur]`. -/
@[expose] def pgPeelTraceStep (d : PGCtx × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let (c, ((step, _active), (cur, pos))) := d
  let _ ← Memory.read 0
  if cur < c.n ∧ pos < 2 * c.m + 1 then
    Memory.write (pgPathVertsBase c + pos) cur
    Memory.write (pgOnPathBase c + cur) 1
    if cur ≠ c.s then
      let p ← Memory.read (pgParVBase c + cur)
      let e ← Memory.read (pgParEBase c + cur)
      if e < c.m then
        Memory.write (pgUsedBase c + e) 1
        if step + 1 < c.n then
          pure ((step + 1, 1), (p, pos + 1))
        else
          pure ((step + 1, 0), (p, pos + 1))
      else
        if step + 1 < c.n then
          pure ((step + 1, 1), (p, pos + 1))
        else
          pure ((step + 1, 0), (p, pos + 1))
    else
      pure ((step + 1, 0), (c.s, pos + 1))
  else
    pure ((step + 1, 0), (c.s, pos))

/-- Phase A backtrace loop from `c.t` to `c.s`, appending reversed path vertices from `pos`. -/
@[expose] def pgPeelTraceLoop (d : PGCtx × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let (c, pos) := d
  if 0 < c.n then
    boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c c.n ((0, 1), (c.t, pos))
  else
    pure ((0, 0), (c.s, pos))

/-- One Phase A path-peeling round (`state = ((round, active), pos)`). -/
@[expose] def pgPeelOuterStep (d : PGCtx × ((ℕ × ℕ) × ℕ)) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let (c, ((round, _active), pos)) := d
  let _ ← Memory.read 0
  if c.s < c.n ∧ c.t < c.n then
    Memory.write (pgVisBase c + c.s) round
    Memory.write (pgQBase c) c.s
    let _r ← boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) c.n (0, 1)
    let vt ← Memory.read (pgVisBase c + c.t)
    if vt = round then
      let tr ← pgPeelTraceLoop (c, pos)
      let pos' := tr.2.2
      if round ≤ c.m then
        Memory.write (pgPathOffBase c + round) pos'
        if round < c.m + 1 then
          pure ((round + 1, 1), pos')
        else
          pure ((round, 0), pos')
      else
        pure ((round, 0), pos')
    else
      pure ((round, 0), pos)
  else
    pure ((round, 0), pos)

/-! ### Part 2: Phase A Pure Result Bounds & `Basis.exact` Realization (`work = 0`) -/

theorem pgPeelFwdStep_res (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPeelFwdStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold pgPeelFwdStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]; split_ifs
        · rw [clientResult_bind_read]; split_ifs
          · rw [clientResult_bind_write, clientResult_bind_write,
              clientResult_bind_write, clientResult_bind_write, clientResult_pure]
            exact ⟨rfl, fun _ => by omega⟩
          · rw [clientResult_pure]; exact ⟨rfl, id⟩
        · rw [clientResult_pure]; exact ⟨rfl, id⟩
      · rw [clientResult_pure]; exact ⟨rfl, id⟩
    · rw [clientResult_pure]; exact ⟨rfl, id⟩
  · rw [clientResult_pure]; exact ⟨rfl, id⟩

theorem pgPeelFwdLoop_res (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.n → ((Memory.spec 0).clientResult st (pgPeelFwdLoop d)).2 ≤ d.1.1.n := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold pgPeelFwdLoop; dsimp only; split_ifs
  · intro hq
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (r, eE))
      (fun a _ => a.2 ≤ c.n) (fun a s ha _ => (pgPeelFwdStep_res ((c, (r, eE)), a) s).2 ha)
      eE (eS, qT) st hq
  · rw [clientResult_pure]; exact id

theorem pgPeelBfsStep_res (d : (PGCtx × ℕ) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPeelBfsStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
  unfold pgPeelBfsStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
    exact ⟨rfl, fun hq => pgPeelFwdLoop_res _ st hq⟩
  · rw [clientResult_pure]; exact ⟨rfl, id⟩

theorem pgPeelTraceStep_res (d : PGCtx × ((ℕ × ℕ) × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPeelTraceStep d)
    res.1.1 = d.2.1.1 + 1 ∧ (res.1.2 ≠ 0 → res.1.1 < d.1.n) ∧
    (d.2.2.2 ≤ 2 * d.1.m + 1 → res.2.2 ≤ 2 * d.1.m + 1) := by
  rcases d with ⟨c, ⟨⟨step, act⟩, ⟨cur, pos⟩⟩⟩
  unfold pgPeelTraceStep; dsimp only; rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
      clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, clientResult_pure]; dsimp only; exact ⟨rfl, by omega, by omega⟩
    · rw [clientResult_pure]; dsimp only; exact ⟨rfl, by omega, by omega⟩
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_read,
      clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, clientResult_pure]; dsimp only; exact ⟨rfl, by omega, by omega⟩
    · rw [clientResult_pure]; dsimp only; exact ⟨rfl, by omega, by omega⟩
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
    dsimp only; exact ⟨rfl, by omega, by omega⟩
  · rw [clientResult_pure]; dsimp only; exact ⟨rfl, by omega, id⟩

theorem pgPeelTraceLoop_res (d : PGCtx × ℕ) (st : Memory.State) :
    d.2 ≤ 2 * d.1.m + 1 →
      ((Memory.spec 0).clientResult st (pgPeelTraceLoop d)).2.2 ≤ 2 * d.1.m + 1 := by
  rcases d with ⟨c, pos⟩
  unfold pgPeelTraceLoop; dsimp only; split_ifs
  · intro hp
    exact boundedWhile_invariant_of (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c
      (fun a _ => a.2.2 ≤ 2 * c.m + 1)
      (fun a s ha _ => (pgPeelTraceStep_res (c, a) s).2.2 ha)
      c.n ((0, 1), (c.t, pos)) st hp
  · rw [clientResult_pure]; exact id

theorem pgPeelOuterStep_res (d : PGCtx × ((ℕ × ℕ) × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (pgPeelOuterStep d)
    ((res.1.1 = d.2.1.1 ∧ res.1.2 = 0) ∨
      (d.2.1.1 < d.1.m + 1 ∧ res.1.1 = d.2.1.1 + 1 ∧ res.1.2 = 1)) ∧
    (d.2.2 ≤ 2 * d.1.m + 1 → res.2 ≤ 2 * d.1.m + 1) := by
  rcases d with ⟨c, ⟨⟨r, act⟩, pos⟩⟩
  unfold pgPeelOuterStep; dsimp only; rw [clientResult_bind_read]
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst, clientResult_bind_write, clientResult_bind_write, clientResult_bind,
      clientResult_bind_read]
    set st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (pgVisBase c + c.s) r) (pgQBase c) c.s,
        st.frontier⟩
    set st1 := (Memory.spec 0).clientState st0
      (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r) c.n (0, 1))
    by_cases hvt : st1.mem (pgVisBase c + c.t) = r
    · rw [ite_eq_left hvt, clientResult_bind]
      have hpos' : pos ≤ 2 * c.m + 1 →
          ((Memory.spec 0).clientResult st1 (pgPeelTraceLoop (c, pos))).2.2 ≤ 2 * c.m + 1 :=
        pgPeelTraceLoop_res (c, pos) st1
      by_cases hrm : r ≤ c.m
      · rw [ite_eq_left hrm, clientResult_bind_write]
        by_cases hlt : r < c.m + 1
        · rw [ite_eq_left hlt, clientResult_pure]; exact ⟨Or.inr ⟨hlt, rfl, rfl⟩, hpos'⟩
        · rw [ite_eq_right hlt, clientResult_pure]; exact ⟨Or.inl ⟨rfl, rfl⟩, hpos'⟩
      · rw [ite_eq_right hrm, clientResult_pure]; exact ⟨Or.inl ⟨rfl, rfl⟩, hpos'⟩
    · rw [ite_eq_right hvt, clientResult_pure]; exact ⟨Or.inl ⟨rfl, rfl⟩, id⟩
  · rw [ite_eq_right hst, clientResult_pure]; exact ⟨Or.inl ⟨rfl, rfl⟩, id⟩

private theorem pgPeelFwdStep_realizes :
    Realizes .exact pgPeelFwdStep
      (WordEncoding.encode (α := (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, eEnd)), (e, qTail)) := d
        PGCtxFits w c ∧ e < eEnd ∧ eEnd ≤ c.m ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelFwdStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, he, heE, hq, hr⟩ := h
    dsimp -failIfUnchanged only [pgUsedBase, pgVisBase, pgQBase, pgParVBase, pgParEBase,
      pgScratchSize, Prod.fst, Prod.snd] at *
    try simp only [csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)
    | exact h3.of_le (by omega)

private theorem pgPeelFwdLoop_realizes :
    Realizes .exact pgPeelFwdLoop
      (WordEncoding.encode (α := (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, _eEnd)), (_eStart, qTail)) := d
        PGCtxFits w c ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelFwdLoop
  realize [pgPeelFwdStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, hq, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ eE ∧ a.2 ≤ c.n)
    (fun a _ => eE - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq⟩ (by dsimp only; omega) hv
  have hres := pgPeelFwdStep_res ((c, (r, eE)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, by dsimp only at *; omega, ha.2, hr⟩,
    ⟨by omega, hres.2 ha.2⟩, by omega⟩

private theorem pgPeelBfsStep_realizes :
    Realizes .exact pgPeelBfsStep
      (WordEncoding.encode (α := (PGCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, round), (qHead, qTail)) := d
        PGCtxFits w c ∧ qHead < qTail ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelBfsStep
  realize [pgPeelFwdLoop_realizes]
  all_goals
    rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hqh, hqt, hr⟩ := h
    dsimp -failIfUnchanged only [pgQBase, pgScratchSize, Prod.fst, Prod.snd] at *
    try simp only [csrFwdOff_addr] at *
    first
    | exact ⟨h1, h2, h3⟩
    | exact h1.of_le (by omega)
    | exact h3.of_le (by omega)
    | omega

private theorem pgPeelTraceStep_realizes :
    Realizes .exact pgPeelTraceStep
      (WordEncoding.encode (α := PGCtx × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        let (c, ((step, _act), (_cur, pos))) := d
        PGCtxFits w c ∧ step < c.n ∧ pos ≤ 2 * c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelTraceStep
  realize
  all_goals
    rcases d with ⟨c, ⟨⟨step, act⟩, ⟨cur, pos⟩⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hst, hpos⟩ := h
    dsimp -failIfUnchanged only [pgUsedBase, pgOnPathBase, pgParVBase, pgParEBase,
      pgPathVertsBase, pgScratchSize, Prod.fst, Prod.snd] at *
    first
    | exact h1.of_le (by omega)
    | exact h3.of_le (by omega)

private theorem pgPeelTraceLoop_realizes :
    Realizes .exact pgPeelTraceLoop
      (WordEncoding.encode (α := PGCtx × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        let (c, pos) := d
        PGCtxFits w c ∧ pos ≤ 2 * c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelTraceLoop
  realize [pgPeelTraceStep_realizes]
  all_goals
    rcases d with ⟨c, pos⟩
    obtain ⟨⟨h1, h2, h3⟩, hpos⟩ := h
    dsimp -failIfUnchanged only [pgScratchSize, Prod.fst, Prod.snd] at *
    try exact h3.of_le (by omega)
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : (ℕ × ℕ) × (ℕ × ℕ)) _ => (a.1.2 ≠ 0 → a.1.1 < c.n) ∧ a.2.2 ≤ 2 * c.m + 1)
    (fun a _ => if a.1.2 = 0 then 0 else c.n - a.1.1)
    (fun a _ ha hz => by split_ifs at hz with h0 <;> omega)
    (fun a s' ha hg _ => ?_) ⟨fun _ => by dsimp only; omega, hpos⟩
    (by dsimp only; split_ifs <;> omega) hv
  have hres := pgPeelTraceStep_res (c, a) s'
  dsimp only at hg hres ⊢
  refine ⟨⟨⟨h1, h2, h3⟩, ha.1 hg, ha.2⟩, ⟨hres.2.1, hres.2.2 ha.2⟩, ?_⟩
  split_ifs <;> (have := ha.1 hg; omega)

/-- `pgPeelOuterStep` compiles uniformly to a `Basis.exact` Word-RAM subroutine (`work = 0`). -/
theorem pgPeelOuterStep_realizes :
    Realizes .exact pgPeelOuterStep
      (WordEncoding.encode (α := PGCtx × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d _ =>
        let (c, ((round, _act), pos)) := d
        PGCtxFits w c ∧ round ≤ c.m + 1 ∧ pos ≤ 2 * c.m + 1)
      (fun _ _ => 0) := by
  unfold pgPeelOuterStep
  realize [pgPeelBfsStep_realizes, pgPeelTraceLoop_realizes]
  all_goals
    rcases d with ⟨c, ⟨⟨r, act⟩, pos⟩⟩
    obtain ⟨⟨h1, h2, h3⟩, hr, hpos⟩ := h
    dsimp -failIfUnchanged only [pgVisBase, pgQBase, pgPathOffBase, pgScratchSize,
      Prod.fst, Prod.snd] at *
    try exact ⟨h1, h2, h3⟩
    try exact h1.of_le (by omega)
    try exact h3.of_le (by omega)
    try omega
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.2 ≤ c.n)
    (fun a _ => c.n - a.1)
    (fun a _ ha hz => by omega)
    (fun a s' ha hg _ => ?_) (by dsimp only; omega) (by dsimp only; omega) hv
  have hres := pgPeelBfsStep_res ((c, r), a) s'
  dsimp only at hres ⊢
  exact ⟨⟨⟨h1, h2, h3⟩, hg, ha, hr⟩, hres.2 ha, by omega⟩

/-! ### Part 3: Phase A Memory Framing, Frontier Preservation, Admissibility & Costs -/

theorem preservesAt_pgPeelFwdStep {c : PGCtx} {r eE e qT a : ℕ}
    (ha : a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) :
    PreservesAt a (pgPeelFwdStep ((c, (r, eE)), (e, qT))) := fun s => by
  unfold pgPeelFwdStep
  dsimp only [pgUsedBase, pgVisBase, pgQBase, pgParVBase, pgParEBase] at ha ⊢
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]; split_ifs
        · rw [clientState_bind_read]; split_ifs
          · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_pure]
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem preservesAt_pgPeelFwdLoop {c : PGCtx} {r eE eS qT a : ℕ}
    (ha : a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) :
    PreservesAt a (pgPeelFwdLoop ((c, (r, eE)), (eS, qT))) := fun s => by
  unfold pgPeelFwdLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPeelFwdStep ha) _ _ s
  · rfl

theorem preservesAt_pgPeelBfsStep {c : PGCtx} {r qH qT a : ℕ}
    (ha : a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) :
    PreservesAt a (pgPeelBfsStep ((c, r), (qH, qT))) := fun s => by
  unfold pgPeelBfsStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact preservesAt_pgPeelFwdLoop ha s
  · rfl

theorem preservesAt_pgPeelTraceStep {c : PGCtx} {step act cur pos a : ℕ}
    (ha : a < pgUsedBase c ∨
      (pgVisBase c ≤ a ∧ a < pgPathVertsBase c + pos) ∨
      pgPathVertsBase c + (2 * c.m + 1) ≤ a) :
    PreservesAt a (pgPeelTraceStep (c, ((step, act), (cur, pos)))) := fun s => by
  unfold pgPeelTraceStep
  dsimp only [pgUsedBase, pgOnPathBase, pgVisBase, pgParVBase, pgParEBase,
    pgPathVertsBase] at ha ⊢
  rw [clientState_bind_read]
  by_cases hc : cur < c.n ∧ pos < 2 * c.m + 1
  · rw [ite_eq_left hc, clientState_bind_write, clientState_bind_write]
    set s1 : Memory.State :=
      ⟨Function.update (Function.update s.mem
        (c.scratchBase + 4 + 2 * c.m + 5 * c.n + pos) cur)
        (c.scratchBase + 1 + c.m + cur) 1, s.frontier⟩
    have hs1 : s1.mem a = s.mem a := by
      dsimp only [s1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    change ((Memory.spec 0).clientState s1
      (if cur ≠ c.s then do
        let p ← Memory.read (c.scratchBase + 2 + c.m + 3 * c.n + cur)
        let e ← Memory.read (c.scratchBase + 2 + c.m + 4 * c.n + cur)
        if e < c.m then do
          Memory.write (c.scratchBase + 1 + e) 1
          if step + 1 < c.n then pure ((step + 1, 1), (p, pos + 1))
          else pure ((step + 1, 0), (p, pos + 1))
        else
          if step + 1 < c.n then pure ((step + 1, 1), (p, pos + 1))
          else pure ((step + 1, 0), (p, pos + 1))
      else pure ((step + 1, 0), (c.s, pos + 1)))).mem a = s.mem a
    by_cases hcs : cur ≠ c.s
    · rw [ite_eq_left hcs, clientState_bind_read, clientState_bind_read]
      by_cases he : s1.mem (c.scratchBase + 2 + c.m + 4 * c.n + cur) < c.m
      · rw [ite_eq_left he, clientState_bind_write]
        by_cases hs : step + 1 < c.n
        · rw [ite_eq_left hs, clientState_pure]; dsimp only
          rw [Function.update_of_ne (by omega), hs1]
        · rw [ite_eq_right hs, clientState_pure]; dsimp only
          rw [Function.update_of_ne (by omega), hs1]
      · rw [ite_eq_right he]
        by_cases hs : step + 1 < c.n
        · rw [ite_eq_left hs, clientState_pure]; exact hs1
        · rw [ite_eq_right hs, clientState_pure]; exact hs1
    · rw [ite_eq_right hcs, clientState_pure]; exact hs1
  · rw [ite_eq_right hc, clientState_pure]

theorem frontier_pgPeelFwdStep (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelFwdStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold pgPeelFwdStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]; split_ifs
        · rw [clientState_bind_read]; split_ifs
          · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_pure]
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem frontier_pgPeelFwdLoop (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelFwdLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold pgPeelFwdLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_pgPeelFwdStep _) _ _ s
  · rfl

theorem frontier_pgPeelBfsStep (d : (PGCtx × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelBfsStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
  unfold pgPeelBfsStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact frontier_pgPeelFwdLoop _ s
  · rfl

theorem frontier_pgPeelTraceStep (d : PGCtx × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelTraceStep d)).frontier = s.frontier := by
  rcases d with ⟨c, ⟨⟨step, act⟩, ⟨cur, pos⟩⟩⟩
  unfold pgPeelTraceStep; dsimp only; rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_write, clientState_bind_write, clientState_bind_read,
      clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rw [clientState_pure]
  · rw [clientState_bind_write, clientState_bind_write, clientState_bind_read,
      clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rw [clientState_pure]
  · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
  · rw [clientState_pure]

theorem frontier_pgPeelTraceLoop (d : PGCtx × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelTraceLoop d)).frontier = s.frontier := by
  rcases d with ⟨c, pos⟩
  unfold pgPeelTraceLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_pgPeelTraceStep _) _ _ s
  · rfl

theorem frontier_pgPeelOuterStep (d : PGCtx × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (pgPeelOuterStep d)).frontier = s.frontier := by
  rcases d with ⟨c, ⟨⟨r, act⟩, pos⟩⟩
  unfold pgPeelOuterStep; dsimp only; rw [clientState_bind_read]
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst, clientState_bind_write, clientState_bind_write, clientState_bind,
      clientState_bind_read]
    set st0 : Memory.State :=
      ⟨Function.update (Function.update s.mem (pgVisBase c + c.s) r) (pgQBase c) c.s, s.frontier⟩
    have h1 := frontier_boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r)
      (fun _ => frontier_pgPeelBfsStep _) c.n (0, 1) st0
    set st1 := (Memory.spec 0).clientState st0
      (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r) c.n (0, 1))
    by_cases hvt : st1.mem (pgVisBase c + c.t) = r
    · rw [ite_eq_left hvt, clientState_bind]
      have h2 := frontier_pgPeelTraceLoop (c, pos) st1
      by_cases hrm : r ≤ c.m
      · rw [ite_eq_left hrm, clientState_bind_write]; split_ifs <;> exact h2.trans h1
      · rw [ite_eq_right hrm, clientState_pure]; exact h2.trans h1
    · rw [ite_eq_right hvt, clientState_pure]; exact h1
  · rw [ite_eq_right hst, clientState_pure]

/-- Admissibility (`ValidHistory`) of one Phase A peeling round `pgPeelOuterStep`. -/
theorem validHistory_pgPeelOuterStep {w : ℕ} {c : PGCtx} {st s : Memory.State}
    {a : (ℕ × ℕ) × ℕ} (hlay : PGLayout c st.frontier) (hfits : PGCtxFits w c)
    (hsfr : st.frontier ≤ s.frontier) (hr : a.1.1 ≤ c.m + 1) (hpos : a.2 ≤ 2 * c.m + 1) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (pgPeelOuterStep (c, a))) := by
  obtain ⟨hsat, hscr, hfr⟩ := hlay
  obtain ⟨hf1, hf2, hf3⟩ := hfits
  dsimp only [pgScratchSize] at hfr hf3
  have hv_pfwd : ∀ r eE e qT (s : Memory.State),
      st.frontier ≤ s.frontier → e < c.m → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPeelFwdStep ((c, (r, eE)), (e, qT)))) := by
    intro r eE e qT s hsfr he hr
    unfold pgPeelFwdStep
    dsimp only [pgUsedBase, pgVisBase, pgQBase, pgParVBase, pgParEBase]
    simp only [csrArc_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs
    · refine validHistory_read_bind (by omega) ?_
      split_ifs
      · refine validHistory_read_bind (by omega) ?_
        split_ifs
        · refine validHistory_read_bind (by omega) ?_
          split_ifs
          · refine validHistory_read_bind (by omega) ?_
            split_ifs
            · exact validHistory_write_bind (by omega) (hf3.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
                  (validHistory_pure _ _ _))))
            · exact validHistory_pure _ _ _
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  have hv_pfwdL : ∀ r eE eS qT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPeelFwdLoop ((c, (r, eE)), (eS, qT)))) := by
    intro r eE eS qT s hsfr hr
    unfold pgPeelFwdLoop; dsimp only; split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hv_pfwd r eE a.1 a.2 t ht (by omega) hr,
            by rw [frontier_pgPeelFwdStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hv_pbfs : ∀ r qH qT (s : Memory.State),
      st.frontier ≤ s.frontier → qH < qT → qT ≤ c.n → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPeelBfsStep ((c, r), (qH, qT)))) := by
    intro r qH qT s hsfr hqH hqT hr
    unfold pgPeelBfsStep; dsimp only [pgQBase]; simp only [csrFwdOff_addr]
    refine validHistory_read_bind (by omega) ?_
    split_ifs
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      exact validHistory_bind_step (hv_pfwdL r _ _ _ s hsfr hr) (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  have hv_ptrace : ∀ (a : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State),
      st.frontier ≤ s.frontier →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPeelTraceStep (c, a))) := by
    intro ⟨⟨step, act⟩, ⟨cur, pos⟩⟩ s hsfr
    unfold pgPeelTraceStep
    dsimp only [pgUsedBase, pgOnPathBase, pgParVBase, pgParEBase, pgPathVertsBase]
    refine validHistory_read_bind (by omega) ?_
    by_cases hc : cur < c.n ∧ pos < 2 * c.m + 1
    · rw [ite_eq_left hc]
      refine validHistory_write_bind (by omega) (hf3.of_le (by omega))
        (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega)) ?_)
      by_cases hcs : cur ≠ c.s
      · rw [ite_eq_left hcs]
        refine validHistory_read_bind (by dsimp only; omega)
          (validHistory_read_bind (by dsimp only; omega) ?_)
        by_cases he : (Function.update (Function.update s.mem
            (c.scratchBase + 4 + 2 * c.m + 5 * c.n + pos) cur)
            (c.scratchBase + 1 + c.m + cur) 1)
            (c.scratchBase + 2 + c.m + 4 * c.n + cur) < c.m
        · rw [ite_eq_left he]
          refine validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega)) ?_
          split_ifs <;> exact validHistory_pure _ _ _
        · rw [ite_eq_right he]; split_ifs <;> exact validHistory_pure _ _ _
      · rw [ite_eq_right hcs]; exact validHistory_pure _ _ _
    · rw [ite_eq_right hc]; exact validHistory_pure _ _ _
  have hv_ptraceL : ∀ pos (s : Memory.State), st.frontier ≤ s.frontier →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pgPeelTraceLoop (c, pos))) := by
    intro pos s hsfr
    unfold pgPeelTraceLoop; dsimp only; split_ifs
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t hft _ => ⟨hv_ptrace a t hft, by rw [frontier_pgPeelTraceStep]; exact hft⟩)
        c.n ((0, 1), (c.t, pos)) s hsfr
    · exact validHistory_pure _ _ _
  rcases a with ⟨⟨r, act⟩, pos⟩
  dsimp only at hr hpos
  unfold pgPeelOuterStep; dsimp only [pgVisBase, pgQBase, pgPathOffBase]
  refine validHistory_read_bind (by omega) ?_
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst]
    refine validHistory_write_bind (by omega) (hf3.of_le (by omega))
      (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega)) ?_)
    set s0 : Memory.State :=
      ⟨Function.update (Function.update s.mem (c.scratchBase + 1 + c.m + c.n + c.s) r)
        (c.scratchBase + 1 + c.m + 2 * c.n) c.s, s.frontier⟩
    have hbfsV : (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0
        (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r) c.n (0, 1))) :=
      validHistory_boundedWhile_of _ _ _ (fun a t => st.frontier ≤ t.frontier ∧ a.2 ≤ c.n)
        (fun a t ⟨hft, haq⟩ hg => ⟨hv_pbfs r a.1 a.2 t hft hg haq hr,
          by rw [frontier_pgPeelBfsStep]; exact hft, (pgPeelBfsStep_res ((c, r), a) t).2 haq⟩)
        c.n (0, 1) s0 ⟨hsfr, by dsimp only; omega⟩
    refine validHistory_bind_step hbfsV ?_
    set s1 := (Memory.spec 0).clientState s0
      (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r) c.n (0, 1))
    have hfr1 : st.frontier ≤ s1.frontier := by
      rw [frontier_boundedWhile _ _ _ (fun _ => frontier_pgPeelBfsStep _)]; exact hsfr
    refine validHistory_read_bind (by omega) ?_
    by_cases hvt : s1.mem (c.scratchBase + 1 + c.m + c.n + c.t) = r
    · rw [ite_eq_left hvt]
      refine validHistory_bind_step (hv_ptraceL pos s1 hfr1) ?_
      have hfr2 : st.frontier ≤
          ((Memory.spec 0).clientState s1 (pgPeelTraceLoop (c, pos))).frontier := by
        rw [frontier_pgPeelTraceLoop]; exact hfr1
      have hpos' : ((Memory.spec 0).clientResult s1 (pgPeelTraceLoop (c, pos))).2.2 ≤
          2 * c.m + 1 := pgPeelTraceLoop_res (c, pos) s1 hpos
      by_cases hrm : r ≤ c.m
      · rw [ite_eq_left hrm]
        refine validHistory_write_bind (by omega) (hf3.of_le (by omega)) ?_
        split_ifs <;> exact validHistory_pure _ _ _
      · rw [ite_eq_right hrm]; exact validHistory_pure _ _ _
    · rw [ite_eq_right hvt]; exact validHistory_pure _ _ _
  · rw [ite_eq_right hst]; exact validHistory_pure _ _ _

theorem memoryCost_pgPeelFwdStep_le (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (pgPeelFwdStep d) st ≤ 9 := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold pgPeelFwdStep
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
              memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
              memoryCost_pure]
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_pgPeelFwdLoop_le (d : (PGCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (pgPeelFwdLoop d) st ≤ 9 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold pgPeelFwdLoop; dsimp only; split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : PGCtx × (ℕ × ℕ) => p.2.2) 9
      pgPeelFwdStep (c, (r, eE))
      (fun a s _ => ⟨(pgPeelFwdStep_res ((c, (r, eE)), a) s).1, memoryCost_pgPeelFwdStep_le _ s⟩)
      eE (eS, qT) st
  · simp

theorem memoryCost_pgPeelTraceStep_le (d : PGCtx × ((ℕ × ℕ) × (ℕ × ℕ))) (st : Memory.State) :
    memoryCost (pgPeelTraceStep d) st ≤ 6 := by
  rcases d with ⟨c, ⟨⟨step, act⟩, ⟨cur, pos⟩⟩⟩
  unfold pgPeelTraceStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-! ### Part 4: Layout and Phase A Operational Evaluation API -/

/-- Explicit scratch/output base-address layout of `PGCtx`. -/
theorem pgCtx_addrs (c : PGCtx) :
    pgNpCountAddr c = c.scratchBase ∧
    pgUsedBase c = c.scratchBase + 1 ∧
    pgOnPathBase c = c.scratchBase + 1 + c.m ∧
    pgVisBase c = c.scratchBase + 1 + c.m + c.n ∧
    pgQBase c = c.scratchBase + 1 + c.m + 2 * c.n ∧
    pgParVBase c = c.scratchBase + 2 + c.m + 3 * c.n ∧
    pgParEBase c = c.scratchBase + 2 + c.m + 4 * c.n ∧
    pgPathOffBase c = c.scratchBase + 2 + c.m + 5 * c.n ∧
    pgPathVertsBase c = c.scratchBase + 4 + 2 * c.m + 5 * c.n ∧
    pgNpSrcBase c = c.scratchBase + 5 + 4 * c.m + 5 * c.n ∧
    pgNpDstBase c = c.scratchBase + 6 + 4 * c.m + 5 * c.n + c.m * c.m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit scratch-size and word-bound formulas for the Lemma 4.10 path-graph construction. -/
theorem pgSize_addrs (n m : ℕ) :
    pgScratchSize n m = 5 * n + 4 * m + 2 * (m * m) + 7 ∧
    pgWordBound n m = 12 * n + 9 * m + 2 * (m * m) + 20 :=
  ⟨rfl, rfl⟩

/-- Explicit component characterization of `PGCtxFits`. -/
theorem pgCtxFits_iff (w : ℕ) (c : PGCtx) :
    PGCtxFits w c ↔
      Fits w (7 + 2 * c.n + 3 * c.m + 2) ∧
      Fits w (c.satBase + c.m + 1) ∧
      Fits w (c.scratchBase + pgScratchSize c.n c.m + 4) :=
  Iff.rfl

theorem pgPeelFwdLoop_of_bounds {c : PGCtx} {r eS eE qT : ℕ} (h : eS ≤ eE ∧ eE ≤ c.m) :
    pgPeelFwdLoop ((c, (r, eE)), (eS, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (r, eE)) eE (eS, qT) := by
  unfold pgPeelFwdLoop; exact ite_eq_left h

theorem pgPeelTraceLoop_of_pos {c : PGCtx} {pos : ℕ} (hn : 0 < c.n) :
    pgPeelTraceLoop (c, pos) =
      boundedWhile (fun _ a => a.1.2 ≠ 0) pgPeelTraceStep c c.n ((0, 1), (c.t, pos)) := by
  unfold pgPeelTraceLoop; exact ite_eq_left hn

/-- Operational transitions of `pgPeelFwdStep` in the unused-unvisited, unused-visited, used, and
unsaturated regimes. -/
theorem pgPeelFwdStep_eval {c : PGCtx} {r eE e qT : ℕ} {st : Memory.State} :
    let v := st.mem (csrArcDstBase c.n c.m + e)
    let u := st.mem (csrArcSrcBase c.n c.m + e)
    let p := pgPeelFwdStep ((c, (r, eE)), (e, qT))
    (st.mem (c.satBase + e) ≠ 0 → st.mem (pgUsedBase c + e) = 0 → v < c.n →
      st.mem (pgVisBase c + v) ≠ r → qT < c.n → u < c.n →
      (Memory.spec 0).clientResult st p = (e + 1, qT + 1) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update (Function.update (Function.update st.mem
          (pgVisBase c + v) r) (pgQBase c + qT) v) (pgParVBase c + v) u)
          (pgParEBase c + v) e, st.frontier⟩) ∧
    (st.mem (c.satBase + e) ≠ 0 → st.mem (pgUsedBase c + e) = 0 → v < c.n →
      st.mem (pgVisBase c + v) = r →
      (Memory.spec 0).clientResult st p = (e + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) ≠ 0 → st.mem (pgUsedBase c + e) ≠ 0 →
      (Memory.spec 0).clientResult st p = (e + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) = 0 →
      (Memory.spec 0).clientResult st p = (e + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold pgPeelFwdStep; dsimp only
  refine ⟨fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h3,
      clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨h4, h5⟩,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h6,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h3,
      clientResult_bind_read, clientState_bind_read, ite_eq_right (fun h => h.1 h4),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left h1,
      clientResult_bind_read, clientState_bind_read, ite_eq_right h2,
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_right (not_not.mpr h1),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem pgPeelBfsStep_of_lt {c : PGCtx} {r qH qT : ℕ} {st : Memory.State}
    (hu : st.mem (pgQBase c + qH) < c.n) :
    let u := st.mem (pgQBase c + qH)
    let fwd := pgPeelFwdLoop ((c, (r, st.mem (csrFwdOffBase + (u + 1)))),
      (st.mem (csrFwdOffBase + u), qT))
    (Memory.spec 0).clientResult st (pgPeelBfsStep ((c, r), (qH, qT))) =
      (qH + 1, ((Memory.spec 0).clientResult st fwd).2) ∧
    (Memory.spec 0).clientState st (pgPeelBfsStep ((c, r), (qH, qT))) =
      (Memory.spec 0).clientState st fwd ∧
    memoryCost (pgPeelBfsStep ((c, r), (qH, qT))) st = 3 + memoryCost fwd st := by
  unfold pgPeelBfsStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, ite_eq_left hu,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem pgPeelTraceStep_eval {c : PGCtx} {step act cur pos : ℕ} {st : Memory.State}
    (hc : cur < c.n ∧ pos < 2 * c.m + 1) :
    let mem1 := Function.update (Function.update st.mem (pgPathVertsBase c + pos) cur)
      (pgOnPathBase c + cur) 1
    let p := mem1 (pgParVBase c + cur)
    let e := mem1 (pgParEBase c + cur)
    (cur = c.s →
      (Memory.spec 0).clientResult st (pgPeelTraceStep (c, ((step, act), (cur, pos)))) =
        ((step + 1, 0), (c.s, pos + 1)) ∧
      (Memory.spec 0).clientState st (pgPeelTraceStep (c, ((step, act), (cur, pos)))) =
        ⟨mem1, st.frontier⟩) ∧
    (cur ≠ c.s → e < c.m → step + 1 < c.n →
      (Memory.spec 0).clientResult st (pgPeelTraceStep (c, ((step, act), (cur, pos)))) =
        ((step + 1, 1), (p, pos + 1)) ∧
      (Memory.spec 0).clientState st (pgPeelTraceStep (c, ((step, act), (cur, pos)))) =
        ⟨Function.update mem1 (pgUsedBase c + e) 1, st.frontier⟩) := by
  dsimp only; unfold pgPeelTraceStep; dsimp only
  refine ⟨fun hcs => ?_, fun hcs he hs => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc,
      clientResult_bind_write, clientResult_bind_write,
      clientState_bind_write, clientState_bind_write,
      ite_eq_right (not_not.mpr hcs), clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc,
      clientResult_bind_write, clientResult_bind_write,
      clientState_bind_write, clientState_bind_write, ite_eq_left hcs,
      clientResult_bind_read, clientResult_bind_read,
      clientState_bind_read, clientState_bind_read]
    dsimp only
    rw [ite_eq_left he, clientResult_bind_write, clientState_bind_write,
      ite_eq_left hs, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem pgPeelOuterStep_eval {c : PGCtx} {r act pos : ℕ} {st : Memory.State}
    (hst : c.s < c.n ∧ c.t < c.n) :
    let st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (pgVisBase c + c.s) r) (pgQBase c) c.s, st.frontier⟩
    let bfs := boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, r) c.n (0, 1)
    let st1 := (Memory.spec 0).clientState st0 bfs
    let tr := (Memory.spec 0).clientResult st1 (pgPeelTraceLoop (c, pos))
    let st2 := (Memory.spec 0).clientState st1 (pgPeelTraceLoop (c, pos))
    memoryCost (pgPeelOuterStep (c, ((r, act), pos))) st =
      4 + memoryCost bfs st0 +
        (if st1.mem (pgVisBase c + c.t) = r then
          memoryCost (pgPeelTraceLoop (c, pos)) st1 + (if r ≤ c.m then 1 else 0)
        else 0) ∧
    (st1.mem (pgVisBase c + c.t) = r → r ≤ c.m →
      (Memory.spec 0).clientResult st (pgPeelOuterStep (c, ((r, act), pos))) =
        ((r + 1, 1), tr.2.2) ∧
      (Memory.spec 0).clientState st (pgPeelOuterStep (c, ((r, act), pos))) =
        ⟨Function.update st2.mem (pgPathOffBase c + r) tr.2.2, st2.frontier⟩) ∧
    (st1.mem (pgVisBase c + c.t) ≠ r →
      (Memory.spec 0).clientResult st (pgPeelOuterStep (c, ((r, act), pos))) = ((r, 0), pos) ∧
      (Memory.spec 0).clientState st (pgPeelOuterStep (c, ((r, act), pos))) = st1) := by
  unfold pgPeelOuterStep; dsimp only
  refine ⟨?_, fun hvt hrm => ?_, fun hvt => ?_⟩
  · rw [memoryCost_bind', memoryCost_read, clientState_read, ite_eq_left hst,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    dsimp only
    split_ifs
    · rw [memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hst,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind, clientResult_bind_read,
      clientState_bind_write, clientState_bind_write, clientState_bind, clientState_bind_read,
      ite_eq_left hvt, clientResult_bind, clientState_bind, ite_eq_left hrm,
      clientResult_bind_write, clientState_bind_write,
      ite_eq_left (by omega : r < c.m + 1), clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hst,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind, clientResult_bind_read,
      clientState_bind_write, clientState_bind_write, clientState_bind, clientState_bind_read,
      ite_eq_right hvt, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

end Papers.arxiv_2303_07290
