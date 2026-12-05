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

public import Papers.arxiv_2303_07290.DisjointSweepDef
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# CSR Unit-Capacity Max-Flow Word-RAM Subroutines, Realization, Framing, and Admissibility

`Memory.Prog` definitions, `Basis.exact` compilation (`Realizes .exact` with zero local work),
memory framing (`PreservesAt`), frontier preservation, `ValidHistory`, and per-step cost bounds for
the `O(m * (λ + 1) + 1)` timestamped-BFS CSR unit-capacity Ford–Fulkerson algorithm
(`unitMaxFlowProg`), used to establish concrete Corollary 4.11 and Theorem 1.2 (`thm:3`) of Mark de
Berg, Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.MFCtx`, `MFCtxFits`, `MFLayout`, `disjointWordBound`,
  `unitMaxFlowCore`, `unitMaxFlowBody`, `unitMaxFlowProg`.

## Main results

* `Papers.arxiv_2303_07290.unitMaxFlowProg_realizes`: uniform `Basis.exact` realization
  (`work = 0`).
* `Papers.arxiv_2303_07290.preservesAt_unitMaxFlowCore`, `validHistory_unitMaxFlowCore`: framing
  and admissibility.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### Part 1: Context, Layout Abbreviations, and `Memory.Prog` Subroutines -/

/-- Memory layout context for CSR unit-capacity BFS Ford–Fulkerson (`unitMaxFlowCore`). -/
@[ext]
structure MFCtx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of directed arcs `m`. -/
  m : ℕ
  /-- Source vertex index `s < n`. -/
  s : ℕ
  /-- Sink vertex index `t < n`. -/
  t : ℕ
  /-- Base address of the `(m + 5 * n + 1)`-word scratch block starting with `sat[0..m-1]`. -/
  satBase : ℕ

/-- Equivalence between `MFCtx` and `(ℕ × ℕ) × (ℕ × ℕ × ℕ)` for Word-RAM encoding. -/
@[expose] def MFCtx.equiv : MFCtx ≃ (ℕ × ℕ) × (ℕ × ℕ × ℕ) where
  toFun c := ((c.n, c.m), (c.s, c.t, c.satBase))
  invFun := fun ((n, m), (s, t, satBase)) => ⟨n, m, s, t, satBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MFCtx := .ofEquiv MFCtx.equiv

/-- Base address of `sat[0..m-1]`. -/
abbrev mfSatBase (c : MFCtx) : ℕ := c.satBase

/-- Base address of timestamp array `vis[0..n-1]`. -/
abbrev mfVisBase (c : MFCtx) : ℕ := c.satBase + c.m

/-- Base address of BFS vertex queue `q[0..n]`. -/
abbrev mfQBase (c : MFCtx) : ℕ := c.satBase + c.m + c.n

/-- Base address of BFS parent-vertex array `parV[0..n-1]`. -/
abbrev mfParVBase (c : MFCtx) : ℕ := c.satBase + c.m + 2 * c.n + 1

/-- Base address of BFS parent-arc array `parE[0..n-1]`. -/
abbrev mfParEBase (c : MFCtx) : ℕ := c.satBase + c.m + 3 * c.n + 1

/-- Base address of BFS parent-direction array `parDir[0..n-1]`. -/
abbrev mfParDirBase (c : MFCtx) : ℕ := c.satBase + c.m + 4 * c.n + 1

/-- Total scratch words allocated by `unitMaxFlowBody` (`m + 5 * n + 1`). -/
abbrev mfScratchSize (n m : ℕ) : ℕ := m + 5 * n + 1

/-- Word-size envelope covering CSR arrays, scratch arrays, and round counter `≤ m + 1`. -/
abbrev MFCtxFits (w : ℕ) (c : MFCtx) : Prop :=
  Fits w (7 + 2 * c.n + 3 * c.m + 2) ∧
  Fits w (c.satBase + c.m + 5 * c.n + 3)

/-- Scratch layout disjointness and frontier bound for `unitMaxFlowCore`. -/
abbrev MFLayout (c : MFCtx) (frontier : ℕ) : Prop :=
  7 + 2 * c.n + 3 * c.m ≤ c.satBase ∧
  c.satBase + c.m + 5 * c.n + 1 ≤ frontier

/-- `O(n + m)` word-size envelope for the complete end-to-end disjoint min-cuts solver
(`unitMaxFlowProg` followed by `sweepProg`). -/
abbrev disjointWordBound (n m : ℕ) : ℕ := 9 * n + 5 * m + 16

/-- Forward residual-adjacency scan step during BFS augmenting-path search. -/
@[expose] def mfFwdStep (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, (round, _eEnd)), (e, qTail)) := d
  let f ← Memory.read (mfSatBase c + e)
  if f = 0 then
    let v ← Memory.read (csrArcDstBase c.n c.m + e)
    if v < c.n then
      let vis ← Memory.read (mfVisBase c + v)
      if vis ≠ round ∧ qTail < c.n then
        let u ← Memory.read (csrArcSrcBase c.n c.m + e)
        if u < c.n then
          Memory.write (mfVisBase c + v) round
          Memory.write (mfQBase c + qTail) v
          Memory.write (mfParVBase c + v) u
          Memory.write (mfParEBase c + v) e
          Memory.write (mfParDirBase c + v) 1
          pure (e + 1, qTail + 1)
        else
          pure (e + 1, qTail)
      else
        pure (e + 1, qTail)
    else
      pure (e + 1, qTail)
  else
    pure (e + 1, qTail)

/-- Guarded forward residual scan over `[eStart, eEnd)`. -/
@[expose] def mfFwdLoop (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((c, (round, eEnd)), (eStart, qTail)) := d
  if eStart ≤ eEnd ∧ eEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) mfFwdStep (c, (round, eEnd)) eEnd (eStart, qTail)
  else
    pure (eEnd, qTail)

/-- Reverse residual-adjacency scan step during BFS augmenting-path search. -/
@[expose] def mfRevStep (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, (round, _jEnd)), (j, qTail)) := d
  let e ← Memory.read (csrRevArcBase c.n + j)
  if e < c.m then
    let f ← Memory.read (mfSatBase c + e)
    if f ≠ 0 then
      let w ← Memory.read (csrArcSrcBase c.n c.m + e)
      if w < c.n then
        let vis ← Memory.read (mfVisBase c + w)
        if vis ≠ round ∧ qTail < c.n then
          let u ← Memory.read (csrArcDstBase c.n c.m + e)
          if u < c.n then
            Memory.write (mfVisBase c + w) round
            Memory.write (mfQBase c + qTail) w
            Memory.write (mfParVBase c + w) u
            Memory.write (mfParEBase c + w) e
            Memory.write (mfParDirBase c + w) 0
            pure (j + 1, qTail + 1)
          else
            pure (j + 1, qTail)
        else
          pure (j + 1, qTail)
      else
        pure (j + 1, qTail)
    else
      pure (j + 1, qTail)
  else
    pure (j + 1, qTail)

/-- Guarded reverse residual scan over `[jStart, jEnd)`. -/
@[expose] def mfRevLoop (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((c, (round, jEnd)), (jStart, qTail)) := d
  if jStart ≤ jEnd ∧ jEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) mfRevStep (c, (round, jEnd)) jEnd (jStart, qTail)
  else
    pure (jEnd, qTail)

/-- One BFS vertex-pop step during round `round`. -/
@[expose] def mfBfsStep (d : (MFCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, round), (qHead, qTail)) := d
  let u ← Memory.read (mfQBase c + qHead)
  if u < c.n then
    let eStart ← Memory.read (csrFwdOffBase + u)
    let eEnd ← Memory.read (csrFwdOffBase + (u + 1))
    let r1 ← mfFwdLoop ((c, (round, eEnd)), (eStart, qTail))
    let jStart ← Memory.read (csrRevOffBase c.n + u)
    let jEnd ← Memory.read (csrRevOffBase c.n + (u + 1))
    let r2 ← mfRevLoop ((c, (round, jEnd)), (jStart, r1.2))
    pure (qHead + 1, r2.2)
  else
    pure (qHead + 1, qTail)

/-- One backtrace augmentation step along the BFS parent tree (`state = ((step, active), cur)`). -/
@[expose] def mfAugStep (d : MFCtx × ((ℕ × ℕ) × ℕ)) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let (c, ((step, _active), cur)) := d
  let _ ← Memory.read 0
  if cur < c.n then
    let p ← Memory.read (mfParVBase c + cur)
    let e ← Memory.read (mfParEBase c + cur)
    let dir ← Memory.read (mfParDirBase c + cur)
    if e < c.m then
      if dir ≠ 0 then
        Memory.write (mfSatBase c + e) 1
        if step + 1 < c.n ∧ p ≠ c.s then
          pure ((step + 1, 1), p)
        else
          pure ((step + 1, 0), p)
      else
        Memory.write (mfSatBase c + e) 0
        if step + 1 < c.n ∧ p ≠ c.s then
          pure ((step + 1, 1), p)
        else
          pure ((step + 1, 0), p)
    else
      if step + 1 < c.n ∧ p ≠ c.s then
        pure ((step + 1, 1), p)
      else
        pure ((step + 1, 0), p)
  else
    pure ((step + 1, 0), c.s)

/-- Guarded backtrace loop along the BFS parent tree from `c.t` to `c.s`. -/
@[expose] def mfAugLoop (c : MFCtx) : Memory.Prog ((ℕ × ℕ) × ℕ) :=
  if c.t ≠ c.s then
    boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c c.n ((0, 1), c.t)
  else
    pure ((0, 0), c.s)

/-- One Ford–Fulkerson augmenting round with timestamp `round`. -/
@[expose] def mfOuterStep (d : MFCtx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (round, _active)) := d
  let _ ← Memory.read 0
  if c.s < c.n ∧ c.t < c.n then
    Memory.write (mfVisBase c + c.s) round
    Memory.write (mfQBase c) c.s
    let _r ← boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) c.n (0, 1)
    let vt ← Memory.read (mfVisBase c + c.t)
    if vt = round then
      let _cur ← mfAugLoop c
      if round < c.m + 1 then
        pure (round + 1, 1)
      else
        pure (round, 0)
    else
      pure (round, 0)
  else
    pure (round, 0)

/-- Core CSR unit-capacity Ford–Fulkerson loop returning `c.satBase`. -/
@[expose] def unitMaxFlowCore (c : MFCtx) : Memory.Prog ℕ := do
  let _ ← boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c (c.m + 1) (1, 1)
  pure c.satBase

/-- Allocates fresh `(m + 5 * n + 1)`-word scratch via `Memory.allocDirty` and computes a maximum
`0/1` flow in `sat[0..m-1]`. -/
@[expose] def unitMaxFlowBody (d : ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (n, m, s, t) := d
  let satBase ← Memory.allocDirty (mfScratchSize n m)
  unitMaxFlowCore ⟨n, m, s, t, satBase⟩

/-- Standalone CSR unit-capacity maximum-flow program on `encodeCSRDigraph G s t`, returning
`satBase`. -/
@[expose] def unitMaxFlowProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m ← Memory.read 2
  let s ← Memory.read 3
  let t ← Memory.read 4
  unitMaxFlowBody (n, m, s, t)

/-! ### Part 2: Pure Result Bounds & `Basis.exact` Realization (`work = 0`) -/

theorem mfFwdStep_res (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (mfFwdStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold mfFwdStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
          exact ⟨rfl, fun _ => by omega⟩
        · rw [clientResult_pure]; exact ⟨rfl, id⟩
      · rw [clientResult_pure]; exact ⟨rfl, id⟩
    · rw [clientResult_pure]; exact ⟨rfl, id⟩
  · rw [clientResult_pure]; exact ⟨rfl, id⟩

theorem mfRevStep_res (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (mfRevStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩
  unfold mfRevStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]; split_ifs
        · rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientResult_bind_write,
              clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
              clientResult_pure]
            exact ⟨rfl, fun _ => by omega⟩
          · rw [clientResult_pure]; exact ⟨rfl, id⟩
        · rw [clientResult_pure]; exact ⟨rfl, id⟩
      · rw [clientResult_pure]; exact ⟨rfl, id⟩
    · rw [clientResult_pure]; exact ⟨rfl, id⟩
  · rw [clientResult_pure]; exact ⟨rfl, id⟩

theorem mfFwdLoop_res (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.n → ((Memory.spec 0).clientResult st (mfFwdLoop d)).2 ≤ d.1.1.n := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold mfFwdLoop; dsimp only
  split_ifs
  · intro hq
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) mfFwdStep (c, (r, eE))
      (fun a _ => a.2 ≤ c.n) (fun a s ha _ => (mfFwdStep_res ((c, (r, eE)), a) s).2 ha)
      eE (eS, qT) st hq
  · rw [clientResult_pure]; exact id

theorem mfRevLoop_res (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.n → ((Memory.spec 0).clientResult st (mfRevLoop d)).2 ≤ d.1.1.n := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  unfold mfRevLoop; dsimp only
  split_ifs
  · intro hq
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) mfRevStep (c, (r, jE))
      (fun a _ => a.2 ≤ c.n) (fun a s ha _ => (mfRevStep_res ((c, (r, jE)), a) s).2 ha)
      jE (jS, qT) st hq
  · rw [clientResult_pure]; exact id

theorem mfBfsStep_res (d : (MFCtx × ℕ) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (mfBfsStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
  unfold mfBfsStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
    exact ⟨rfl, fun hq => mfRevLoop_res _ _ (mfFwdLoop_res _ st hq)⟩
  · rw [clientResult_pure]; exact ⟨rfl, id⟩

theorem mfAugStep_res (d : MFCtx × ((ℕ × ℕ) × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (mfAugStep d)
    res.1.1 = d.2.1.1 + 1 ∧ (res.1.2 ≠ 0 → res.1.1 < d.1.n) := by
  rcases d with ⟨c, ⟨⟨step, act⟩, cur⟩⟩
  unfold mfAugStep; dsimp only; rw [clientResult_bind_read]
  by_cases hcur : cur < c.n
  · rw [ite_eq_left hcur, clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
    by_cases he : st.mem (mfParEBase c + cur) < c.m
    · rw [ite_eq_left he]
      by_cases hd : st.mem (mfParDirBase c + cur) ≠ 0
      · rw [ite_eq_left hd, clientResult_bind_write]
        by_cases hnext : step + 1 < c.n ∧ st.mem (mfParVBase c + cur) ≠ c.s
        · rw [ite_eq_left hnext, clientResult_pure]; exact ⟨rfl, fun _ => hnext.1⟩
        · rw [ite_eq_right hnext, clientResult_pure]; exact ⟨rfl, fun h => absurd rfl h⟩
      · rw [ite_eq_right hd, clientResult_bind_write]
        by_cases hnext : step + 1 < c.n ∧ st.mem (mfParVBase c + cur) ≠ c.s
        · rw [ite_eq_left hnext, clientResult_pure]; exact ⟨rfl, fun _ => hnext.1⟩
        · rw [ite_eq_right hnext, clientResult_pure]; exact ⟨rfl, fun h => absurd rfl h⟩
    · rw [ite_eq_right he]
      by_cases hnext : step + 1 < c.n ∧ st.mem (mfParVBase c + cur) ≠ c.s
      · rw [ite_eq_left hnext, clientResult_pure]; exact ⟨rfl, fun _ => hnext.1⟩
      · rw [ite_eq_right hnext, clientResult_pure]; exact ⟨rfl, fun h => absurd rfl h⟩
  · rw [ite_eq_right hcur, clientResult_pure]
    exact ⟨rfl, fun h => absurd rfl h⟩

theorem mfOuterStep_res (d : MFCtx × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (mfOuterStep d)
    (res.1 = d.2.1 ∧ res.2 = 0) ∨ (d.2.1 < d.1.m + 1 ∧ res.1 = d.2.1 + 1 ∧ res.2 = 1) := by
  rcases d with ⟨c, ⟨r, act⟩⟩
  unfold mfOuterStep; dsimp only
  rw [clientResult_bind_read]
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst, clientResult_bind_write, clientResult_bind_write, clientResult_bind,
      clientResult_bind_read]
    by_cases hvt : ((Memory.spec 0).clientState
        ⟨Function.update (Function.update st.mem (mfVisBase c + c.s) r) (mfQBase c) c.s,
          st.frontier⟩
        (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))).mem
        (mfVisBase c + c.t) = r
    · rw [ite_eq_left hvt, clientResult_bind]
      by_cases hlt : r < c.m + 1
      · rw [ite_eq_left hlt, clientResult_pure]; exact Or.inr ⟨hlt, rfl, rfl⟩
      · rw [ite_eq_right hlt, clientResult_pure]; exact Or.inl ⟨rfl, rfl⟩
    · rw [ite_eq_right hvt, clientResult_pure]; exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hst, clientResult_pure]; exact Or.inl ⟨rfl, rfl⟩

private theorem mfFwdStep_realizes :
    Realizes .exact mfFwdStep
      (WordEncoding.encode (α := (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, eEnd)), (e, qTail)) := d
        MFCtxFits w c ∧ e < eEnd ∧ eEnd ≤ c.m ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfFwdStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
    obtain ⟨⟨h1, h2⟩, he, heE, hq, hr⟩ := h
    dsimp -failIfUnchanged only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
      mfParDirBase, Prod.fst, Prod.snd] at *
    try simp only [csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)

private theorem mfFwdLoop_realizes :
    Realizes .exact mfFwdLoop
      (WordEncoding.encode (α := (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, _eEnd)), (_eStart, qTail)) := d
        MFCtxFits w c ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfFwdLoop
  realize [mfFwdStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  obtain ⟨⟨h1, h2⟩, hq, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ eE ∧ a.2 ≤ c.n)
    (fun a _ => eE - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq⟩ (by dsimp only; omega) hv
  have hres := mfFwdStep_res ((c, (r, eE)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2⟩, hg, by dsimp only at *; omega, ha.2, hr⟩, ⟨by omega, hres.2 ha.2⟩, by omega⟩

private theorem mfRevStep_realizes :
    Realizes .exact mfRevStep
      (WordEncoding.encode (α := (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, jEnd)), (j, qTail)) := d
        MFCtxFits w c ∧ j < jEnd ∧ jEnd ≤ c.m ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfRevStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩
    obtain ⟨⟨h1, h2⟩, hj, hjE, hq, hr⟩ := h
    dsimp -failIfUnchanged only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
      mfParDirBase, Prod.fst, Prod.snd] at *
    try simp only [csrRev_addrs, csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)

private theorem mfRevLoop_realizes :
    Realizes .exact mfRevLoop
      (WordEncoding.encode (α := (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, _jEnd)), (_jStart, qTail)) := d
        MFCtxFits w c ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfRevLoop
  realize [mfRevStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  obtain ⟨⟨h1, h2⟩, hq, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ jE ∧ a.2 ≤ c.n)
    (fun a _ => jE - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq⟩ (by dsimp only; omega) hv
  have hres := mfRevStep_res ((c, (r, jE)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2⟩, hg, by dsimp only at *; omega, ha.2, hr⟩, ⟨by omega, hres.2 ha.2⟩, by omega⟩

private theorem mfBfsStep_realizes :
    Realizes .exact mfBfsStep
      (WordEncoding.encode (α := (MFCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, round), (qHead, qTail)) := d
        MFCtxFits w c ∧ qHead < qTail ∧ qTail ≤ c.n ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfBfsStep
  realize [mfFwdLoop_realizes, mfRevLoop_realizes]
  all_goals
    rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
    obtain ⟨⟨h1, h2⟩, hqh, hqt, hr⟩ := h
    dsimp -failIfUnchanged only [mfQBase, Prod.fst, Prod.snd] at *
    try simp only [csrFwdOff_addr, csrRev_addrs] at *
    first
    | exact ⟨h1, h2⟩
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)
    | exact mfFwdLoop_res _ s hqt
    | omega

private theorem mfAugStep_realizes :
    Realizes .exact mfAugStep
      (WordEncoding.encode (α := MFCtx × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d _ =>
        let (c, ((step, _act), _cur)) := d
        MFCtxFits w c ∧ step < c.n)
      (fun _ _ => 0) := by
  unfold mfAugStep
  realize
  all_goals
    rcases d with ⟨c, ⟨⟨step, act⟩, cur⟩⟩
    obtain ⟨⟨h1, h2⟩, hst⟩ := h
    dsimp -failIfUnchanged only [mfSatBase, mfParVBase, mfParEBase, mfParDirBase,
      Prod.fst, Prod.snd] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)

private theorem mfAugLoop_realizes :
    Realizes .exact mfAugLoop
      (WordEncoding.encode (α := MFCtx))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w c _ => MFCtxFits w c ∧ c.s < c.n ∧ c.t < c.n)
      (fun _ _ => 0) := by
  unfold mfAugLoop
  realize [mfAugStep_realizes]
  all_goals
    obtain ⟨⟨h1, h2⟩, hs, ht⟩ := h
    try exact h2.of_le (by omega)
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : (ℕ × ℕ) × ℕ) _ => a.1.2 ≠ 0 → a.1.1 < d.n)
    (fun a _ => if a.1.2 = 0 then 0 else d.n - a.1.1)
    (fun a _ ha hz => by dsimp only at *; split_ifs at hz with h0 <;> omega)
    (fun a s' ha hg _ => ?_) (fun _ => by dsimp only; omega)
    (by dsimp only; split_ifs <;> omega) hv
  have hres := mfAugStep_res (d, a) s'
  dsimp only at hg hres ⊢
  refine ⟨⟨⟨h1, h2⟩, ha hg⟩, hres.2, ?_⟩
  split_ifs <;> (have := ha hg; omega)

private theorem mfOuterStep_realizes :
    Realizes .exact mfOuterStep
      (WordEncoding.encode (α := MFCtx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (c, (round, _active)) := d
        MFCtxFits w c ∧ round ≤ c.m + 1)
      (fun _ _ => 0) := by
  unfold mfOuterStep
  realize [mfBfsStep_realizes, mfAugLoop_realizes]
  all_goals
    rcases d with ⟨c, ⟨r, act⟩⟩
    obtain ⟨⟨h1, h2⟩, hr⟩ := h
    dsimp -failIfUnchanged only [mfVisBase, mfQBase, Prod.fst, Prod.snd] at *
    try exact ⟨h1, h2⟩
    try exact h1.of_le (by omega)
    try exact h2.of_le (by omega)
    try omega
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.2 ≤ c.n)
    (fun a _ => c.n - a.1)
    (fun a _ ha hz => by omega)
    (fun a s' ha hg _ => ?_) (by dsimp only; omega) (by dsimp only; omega) hv
  have hres := mfBfsStep_res ((c, r), a) s'
  dsimp only at hres ⊢
  exact ⟨⟨⟨h1, h2⟩, hg, ha, hr⟩, hres.2 ha, by omega⟩

/-- `unitMaxFlowCore` compiles uniformly to a `Basis.exact` Word-RAM subroutine (`work = 0`). -/
theorem unitMaxFlowCore_realizes :
    Realizes .exact unitMaxFlowCore (WordEncoding.encode (α := MFCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => MFCtxFits w c) (fun _ _ => 0) := by
  unfold unitMaxFlowCore
  realize [mfOuterStep_realizes]
  all_goals
    obtain ⟨h1, h2⟩ := h
    try exact h2.of_le (by omega)
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ d.m + 1)
    (fun a _ => if a.2 = 0 then 0 else d.m + 2 - a.1)
    (fun a _ ha hz => by dsimp only at *; split_ifs at hz with h0 <;> omega)
    (fun a s' ha hg _ => ?_) (by dsimp only; omega) (by dsimp only; split_ifs <;> omega) hv
  have hres := mfOuterStep_res (d, a) s'
  dsimp only at hg hres ⊢
  rcases hres with ⟨hr1, hact0⟩ | ⟨hlt, hr1, hact1⟩
  · refine ⟨⟨⟨h1, h2⟩, ha⟩, by omega, ?_⟩
    simp only [hact0, hg, ↓reduceIte]; omega
  · refine ⟨⟨⟨h1, h2⟩, ha⟩, by omega, ?_⟩
    split_ifs <;> omega

theorem unitMaxFlowBody_realizes :
    Realizes .exact unitMaxFlowBody (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (n, m, _s, _t) := d
        Fits w (s.frontier + mfScratchSize n m + 2) ∧
        Fits w (7 + 2 * n + 3 * m + 2))
      (fun _ _ => 0) := by
  unfold unitMaxFlowBody
  realize [unitMaxFlowCore_realizes]
  all_goals
    rcases d with ⟨n, m, sv, tv⟩
    obtain ⟨hf, hcsr⟩ := h
    dsimp -failIfUnchanged only [MFCtxFits, mfScratchSize, Prod.fst, Prod.snd] at *
    first
    | exact ⟨hcsr.of_le (by omega), hf.of_le (by omega)⟩
    | exact hf.of_le (by omega)
    | exact hcsr.of_le (by omega)

/-- `unitMaxFlowProg` compiles uniformly to a `Basis.exact` Word-RAM subroutine (`work = 0`). -/
theorem unitMaxFlowProg_realizes :
    Realizes .exact unitMaxFlowProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        Fits w (s.frontier + mfScratchSize (s.mem 1) (s.mem 2) + 2) ∧
        Fits w (7 + 2 * s.mem 1 + 3 * s.mem 2 + 2))
      (fun _ _ => 0) := by
  unfold unitMaxFlowProg
  realize [unitMaxFlowBody_realizes]
  all_goals
    obtain ⟨hf, hcsr⟩ := h
    dsimp -failIfUnchanged only [mfScratchSize] at *
    first
    | exact hf.of_le (by omega)
    | exact hcsr.of_le (by omega)

/-! ### Part 3: Memory Framing, Frontier Preservation, Admissibility, and Per-Step Costs -/

theorem preservesAt_mfFwdStep {c : MFCtx} {r eE e qT a : ℕ}
    (ha : a < mfVisBase c ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfFwdStep ((c, (r, eE)), (e, qT))) := fun s => by
  unfold mfFwdStep; dsimp only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
    mfParDirBase] at ha ⊢
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_pure]
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · rfl
      · rfl
    · rfl
  · rfl

theorem preservesAt_mfFwdLoop {c : MFCtx} {r eE eS qT a : ℕ}
    (ha : a < mfVisBase c ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfFwdLoop ((c, (r, eE)), (eS, qT))) := fun s => by
  unfold mfFwdLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_mfFwdStep ha) _ _ s
  · rfl

theorem preservesAt_mfRevStep {c : MFCtx} {r jE j qT a : ℕ}
    (ha : a < mfVisBase c ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfRevStep ((c, (r, jE)), (j, qT))) := fun s => by
  unfold mfRevStep; dsimp only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
    mfParDirBase] at ha ⊢
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]; split_ifs
        · rw [clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_pure]
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem preservesAt_mfRevLoop {c : MFCtx} {r jE jS qT a : ℕ}
    (ha : a < mfVisBase c ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfRevLoop ((c, (r, jE)), (jS, qT))) := fun s => by
  unfold mfRevLoop; dsimp only; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_mfRevStep ha) _ _ s
  · rfl

theorem preservesAt_mfBfsStep {c : MFCtx} {r qH qT a : ℕ}
    (ha : a < mfVisBase c ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfBfsStep ((c, r), (qH, qT))) := fun s => by
  unfold mfBfsStep; rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind,
      clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact (preservesAt_mfRevLoop ha _).trans (preservesAt_mfFwdLoop ha s)
  · rfl

theorem preservesAt_mfAugStep {c : MFCtx} {step act cur a : ℕ}
    (ha : a < c.satBase ∨ c.satBase + c.m ≤ a) :
    PreservesAt a (mfAugStep (c, ((step, act), cur))) := fun s => by
  unfold mfAugStep; dsimp only [mfSatBase]; rw [clientState_bind_read]
  by_cases hcur : cur < c.n
  · rw [ite_eq_left hcur, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    by_cases he : s.mem (mfParEBase c + cur) < c.m
    · rw [ite_eq_left he]
      by_cases hd : s.mem (mfParDirBase c + cur) ≠ 0
      · rw [ite_eq_left hd, clientState_bind_write]
        split_ifs <;> exact Function.update_of_ne (by omega) _ _
      · rw [ite_eq_right hd, clientState_bind_write]
        split_ifs <;> exact Function.update_of_ne (by omega) _ _
    · rw [ite_eq_right he]; split_ifs <;> rfl
  · rw [ite_eq_right hcur, clientState_pure]

theorem preservesAt_mfAugLoop {c : MFCtx} {a : ℕ}
    (ha : a < c.satBase ∨ c.satBase + c.m ≤ a) :
    PreservesAt a (mfAugLoop c) := fun s => by
  unfold mfAugLoop; split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_mfAugStep ha) _ _ s
  · rfl

theorem preservesAt_mfOuterStep {c : MFCtx} {x : ℕ × ℕ} {a : ℕ}
    (ha : a < c.satBase ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (mfOuterStep (c, x)) := fun st => by
  rcases x with ⟨r, act⟩
  unfold mfOuterStep; dsimp only; rw [clientState_bind_read]
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst, clientState_bind_write, clientState_bind_write, clientState_bind,
      clientState_bind_read]
    set st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (mfVisBase c + c.s) r) (mfQBase c) c.s, st.frontier⟩
    have h0 : st0.mem a = st.mem a := by
      dsimp only [st0, mfVisBase, mfQBase]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hbfs := preservesAt_boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) a
      (fun _ => preservesAt_mfBfsStep (by unfold mfVisBase; omega)) c.n (0, 1) st0
    by_cases hvt : ((Memory.spec 0).clientState st0
        (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))).mem
        (mfVisBase c + c.t) = r
    · rw [ite_eq_left hvt, clientState_bind]
      have haug := preservesAt_mfAugLoop (c := c) (a := a) (by omega)
        ((Memory.spec 0).clientState st0
          (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1)))
      split_ifs <;> exact haug.trans (hbfs.trans h0)
    · rw [ite_eq_right hvt, clientState_pure]; exact hbfs.trans h0
  · rw [ite_eq_right hst, clientState_pure]

theorem preservesAt_unitMaxFlowCore {c : MFCtx} {a : ℕ}
    (ha : a < c.satBase ∨ c.satBase + c.m + 5 * c.n + 1 ≤ a) :
    PreservesAt a (unitMaxFlowCore c) := fun s => by
  unfold unitMaxFlowCore; rw [clientState_bind, clientState_pure]
  exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_mfOuterStep ha) _ _ s

theorem frontier_mfFwdStep (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfFwdStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold mfFwdStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]; split_ifs
        · rw [clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_pure]
        · rfl
      · rfl
    · rfl
  · rfl

theorem frontier_mfRevStep (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfRevStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩
  unfold mfRevStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]; split_ifs
        · rw [clientState_bind_read]; split_ifs
          · rw [clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_pure]
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem frontier_mfFwdLoop (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfFwdLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold mfFwdLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_mfFwdStep _) _ _ s
  · rfl

theorem frontier_mfRevLoop (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfRevLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  unfold mfRevLoop; dsimp only; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_mfRevStep _) _ _ s
  · rfl

theorem frontier_mfBfsStep (d : (MFCtx × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfBfsStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, r⟩, ⟨qH, qT⟩⟩
  unfold mfBfsStep; rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind,
      clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact (frontier_mfRevLoop _ _).trans (frontier_mfFwdLoop _ s)
  · rfl

theorem frontier_mfAugStep (d : MFCtx × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfAugStep d)).frontier = s.frontier := by
  rcases d with ⟨c, ⟨⟨step, act⟩, cur⟩⟩
  unfold mfAugStep; dsimp only; rw [clientState_bind_read]
  by_cases hcur : cur < c.n
  · rw [ite_eq_left hcur, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    by_cases he : s.mem (mfParEBase c + cur) < c.m
    · rw [ite_eq_left he]
      by_cases hd : s.mem (mfParDirBase c + cur) ≠ 0
      · rw [ite_eq_left hd, clientState_bind_write]; split_ifs <;> rfl
      · rw [ite_eq_right hd, clientState_bind_write]; split_ifs <;> rfl
    · rw [ite_eq_right he]; split_ifs <;> rfl
  · rw [ite_eq_right hcur, clientState_pure]

theorem frontier_mfAugLoop (c : MFCtx) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfAugLoop c)).frontier = s.frontier := by
  unfold mfAugLoop; split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_mfAugStep _) _ _ s
  · rfl

theorem frontier_mfOuterStep (d : MFCtx × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (mfOuterStep d)).frontier = s.frontier := by
  rcases d with ⟨c, ⟨r, act⟩⟩
  unfold mfOuterStep; dsimp only; rw [clientState_bind_read]
  by_cases hst : c.s < c.n ∧ c.t < c.n
  · rw [ite_eq_left hst, clientState_bind_write, clientState_bind_write, clientState_bind,
      clientState_bind_read]
    set st0 : Memory.State :=
      ⟨Function.update (Function.update s.mem (mfVisBase c + c.s) r) (mfQBase c) c.s, s.frontier⟩
    have h1 := frontier_boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r)
      (fun _ => frontier_mfBfsStep _) c.n (0, 1) st0
    by_cases hvt : ((Memory.spec 0).clientState st0
        (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))).mem
        (mfVisBase c + c.t) = r
    · rw [ite_eq_left hvt, clientState_bind]
      have h2 := frontier_mfAugLoop c ((Memory.spec 0).clientState st0
        (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1)))
      split_ifs <;> exact h2.trans h1
    · rw [ite_eq_right hvt, clientState_pure]; exact h1
  · rw [ite_eq_right hst, clientState_pure]

theorem frontier_unitMaxFlowCore (c : MFCtx) (s : Memory.State) :
    ((Memory.spec 0).clientState s (unitMaxFlowCore c)).frontier = s.frontier := by
  unfold unitMaxFlowCore; rw [clientState_bind, clientState_pure]
  exact frontier_boundedWhile _ _ _ (fun _ => frontier_mfOuterStep _) _ _ s

/-- Admissibility (`ValidHistory`) of `unitMaxFlowCore c` whenever `MFLayout c st.frontier` and
`MFCtxFits w c`. -/
theorem validHistory_unitMaxFlowCore {w : ℕ} {c : MFCtx} {st : Memory.State}
    (hlay : MFLayout c st.frontier) (hfits : MFCtxFits w c) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (unitMaxFlowCore c)) := by
  obtain ⟨hsat, hfr⟩ := hlay
  obtain ⟨hf1, hf2⟩ := hfits
  have hvalid_fwd : ∀ r eE e qT (s : Memory.State),
      st.frontier ≤ s.frontier → e < c.m → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (mfFwdStep ((c, (r, eE)), (e, qT)))) := by
    intro r eE e qT s hsfr he hr
    unfold mfFwdStep; dsimp only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
      mfParDirBase]
    simp only [csrArc_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs
    · refine validHistory_read_bind (by omega) ?_
      split_ifs
      · refine validHistory_read_bind (by omega) ?_
        split_ifs
        · refine validHistory_read_bind (by omega) ?_
          split_ifs
          · exact validHistory_write_bind (by omega) (hf2.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
                (validHistory_pure _ _ _)))))
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  have hvalid_fwdLoop : ∀ r eE eS qT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (mfFwdLoop ((c, (r, eE)), (eS, qT)))) := by
    intro r eE eS qT s hsfr hr
    unfold mfFwdLoop; dsimp only; split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hvalid_fwd r eE a.1 a.2 t ht (by omega) hr,
            by rw [frontier_mfFwdStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hvalid_rev : ∀ r jE j qT (s : Memory.State),
      st.frontier ≤ s.frontier → j < c.m → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (mfRevStep ((c, (r, jE)), (j, qT)))) := by
    intro r jE j qT s hsfr hj hr
    unfold mfRevStep; dsimp only [mfSatBase, mfVisBase, mfQBase, mfParVBase, mfParEBase,
      mfParDirBase]
    simp only [csrRev_addrs, csrArc_addrs]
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
            · exact validHistory_write_bind (by omega) (hf2.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega))
                  (validHistory_pure _ _ _)))))
            · exact validHistory_pure _ _ _
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  have hvalid_revLoop : ∀ r jE jS qT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (mfRevLoop ((c, (r, jE)), (jS, qT)))) := by
    intro r jE jS qT s hsfr hr
    unfold mfRevLoop; dsimp only; split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hvalid_rev r jE a.1 a.2 t ht (by omega) hr,
            by rw [frontier_mfRevStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hvalid_bfs : ∀ r qH qT (s : Memory.State),
      st.frontier ≤ s.frontier → qH < qT → qT ≤ c.n → r ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (mfBfsStep ((c, r), (qH, qT)))) := by
    intro r qH qT s hsfr hqH hqT hr
    unfold mfBfsStep; dsimp only [mfQBase]; simp only [csrFwdOff_addr, csrRev_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs with hu
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      refine validHistory_bind_step (hvalid_fwdLoop r _ _ _ s hsfr hr) ?_
      have hfr1 : st.frontier ≤ ((Memory.spec 0).clientState s (mfFwdLoop
          ((c, (r, s.mem (5 + (s.mem (c.satBase + c.m + c.n + qH) + 1)))),
            (s.mem (5 + s.mem (c.satBase + c.m + c.n + qH)), qT)))).frontier := by
        rw [frontier_mfFwdLoop]; exact hsfr
      refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      exact validHistory_bind_step (hvalid_revLoop r _ _ _ _ hfr1 hr) (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  have hvalid_aug : ∀ (a : (ℕ × ℕ) × ℕ) (s : Memory.State),
      st.frontier ≤ s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mfAugStep (c, a))) := by
    intro ⟨⟨step, act⟩, cur⟩ s hsfr
    unfold mfAugStep; dsimp only [mfSatBase, mfParVBase, mfParEBase, mfParDirBase]
    refine validHistory_read_bind (by omega) ?_
    by_cases hcur : cur < c.n
    · rw [ite_eq_left hcur]
      refine validHistory_read_bind (by omega)
        (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
      by_cases he : s.mem (c.satBase + c.m + 3 * c.n + 1 + cur) < c.m
      · rw [ite_eq_left he]
        by_cases hd : s.mem (c.satBase + c.m + 4 * c.n + 1 + cur) ≠ 0
        · rw [ite_eq_left hd]
          refine validHistory_write_bind (by omega) (hf2.of_le (by omega)) ?_
          split_ifs <;> exact validHistory_pure _ _ _
        · rw [ite_eq_right hd]
          refine validHistory_write_bind (by omega) (hf2.of_le (by omega)) ?_
          split_ifs <;> exact validHistory_pure _ _ _
      · rw [ite_eq_right he]; split_ifs <;> exact validHistory_pure _ _ _
    · rw [ite_eq_right hcur]; exact validHistory_pure _ _ _
  have hvalid_augLoop : ∀ (s : Memory.State), st.frontier ≤ s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mfAugLoop c)) := by
    intro s hsfr
    unfold mfAugLoop; split_ifs
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t hft _ => ⟨hvalid_aug a t hft, by rw [frontier_mfAugStep]; exact hft⟩)
        c.n ((0, 1), c.t) s hsfr
    · exact validHistory_pure _ _ _
  have hvalid_outer : ∀ x (s : Memory.State),
      st.frontier ≤ s.frontier → x.1 ≤ c.m + 1 →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mfOuterStep (c, x))) := by
    intro ⟨r, act⟩ s hsfr hr
    unfold mfOuterStep; dsimp only [mfVisBase, mfQBase]
    refine validHistory_read_bind (by omega) ?_
    by_cases hst : c.s < c.n ∧ c.t < c.n
    · rw [ite_eq_left hst]
      refine validHistory_write_bind (by omega) (hf2.of_le (by omega))
        (validHistory_write_bind (by dsimp only; omega) (hf2.of_le (by omega)) ?_)
      set s0 : Memory.State :=
        ⟨Function.update (Function.update s.mem (c.satBase + c.m + c.s) r)
          (c.satBase + c.m + c.n) c.s, s.frontier⟩
      have hbfsV : (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0
          (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))) :=
        validHistory_boundedWhile_of _ _ _ (fun a t => st.frontier ≤ t.frontier ∧ a.2 ≤ c.n)
          (fun a t ⟨hft, haq⟩ hg => ⟨hvalid_bfs r a.1 a.2 t hft hg haq hr,
            by rw [frontier_mfBfsStep]; exact hft, (mfBfsStep_res ((c, r), a) t).2 haq⟩)
          c.n (0, 1) s0 ⟨hsfr, by dsimp only; omega⟩
      refine validHistory_bind_step hbfsV ?_
      have hfr1 : st.frontier ≤ ((Memory.spec 0).clientState s0
          (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))).frontier := by
        rw [frontier_boundedWhile _ _ _ (fun _ => frontier_mfBfsStep _)]; exact hsfr
      refine validHistory_read_bind (by omega) ?_
      by_cases hvt : ((Memory.spec 0).clientState s0
          (boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1))).mem
          (c.satBase + c.m + c.t) = r
      · rw [ite_eq_left hvt]
        refine validHistory_bind_step (hvalid_augLoop _ hfr1) ?_
        split_ifs <;> exact validHistory_pure _ _ _
      · rw [ite_eq_right hvt]; exact validHistory_pure _ _ _
    · rw [ite_eq_right hst]; exact validHistory_pure _ _ _
  unfold unitMaxFlowCore
  refine validHistory_bind_step (validHistory_boundedWhile_of _ _ _
      (fun a t => st.frontier ≤ t.frontier ∧ a.1 ≤ c.m + 1)
      (fun a t ⟨hft, har⟩ _ => by
        have hres := mfOuterStep_res (c, a) t
        dsimp only [Prod.fst, Prod.snd] at hres ⊢
        refine ⟨hvalid_outer a t hft har, by rw [frontier_mfOuterStep]; exact hft, ?_⟩
        rcases hres with ⟨h1, _⟩ | ⟨hlt, h1, _⟩ <;> omega)
      (c.m + 1) (1, 1) st ⟨le_rfl, by dsimp only; omega⟩) (validHistory_pure _ _ _)

theorem memoryCost_mfFwdStep_le (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (mfFwdStep d) st ≤ 9 := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, qT⟩⟩
  unfold mfFwdStep
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_mfRevStep_le (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (mfRevStep d) st ≤ 10 := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩
  unfold mfRevStep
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
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_mfFwdLoop_le (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (mfFwdLoop d) st ≤ 9 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, qT⟩⟩
  unfold mfFwdLoop; dsimp only; split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : MFCtx × (ℕ × ℕ) => p.2.2) 9
      mfFwdStep (c, (r, eE))
      (fun a s _ => ⟨(mfFwdStep_res ((c, (r, eE)), a) s).1, memoryCost_mfFwdStep_le _ s⟩)
      eE (eS, qT) st
  · simp

theorem memoryCost_mfRevLoop_le (d : (MFCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    memoryCost (mfRevLoop d) st ≤ 10 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  unfold mfRevLoop; dsimp only; split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : MFCtx × (ℕ × ℕ) => p.2.2) 10
      mfRevStep (c, (r, jE))
      (fun a s _ => ⟨(mfRevStep_res ((c, (r, jE)), a) s).1, memoryCost_mfRevStep_le _ s⟩)
      jE (jS, qT) st
  · simp

theorem memoryCost_mfAugStep_le (d : MFCtx × ((ℕ × ℕ) × ℕ)) (st : Memory.State) :
    memoryCost (mfAugStep d) st ≤ 5 := by
  rcases d with ⟨c, ⟨⟨step, act⟩, cur⟩⟩
  unfold mfAugStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  by_cases hcur : cur < c.n
  · rw [ite_eq_left hcur, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    by_cases he : st.mem (mfParEBase c + cur) < c.m
    · rw [ite_eq_left he]
      by_cases hd : st.mem (mfParDirBase c + cur) ≠ 0
      · rw [ite_eq_left hd, memoryCost_bind', memoryCost_write]
        split_ifs <;> rw [memoryCost_pure]
      · rw [ite_eq_right hd, memoryCost_bind', memoryCost_write]
        split_ifs <;> rw [memoryCost_pure]
    · rw [ite_eq_right he]; split_ifs <;> (rw [memoryCost_pure]; omega)
  · rw [ite_eq_right hcur, memoryCost_pure]; omega

/-! ### Part 5: Layout & Operational Semantics API -/

/-- Explicit base-address formulas for `MFCtx` scratch arrays. -/
theorem mfCtx_addrs (c : MFCtx) :
    mfSatBase c = c.satBase ∧
    mfVisBase c = c.satBase + c.m ∧
    mfQBase c = c.satBase + c.m + c.n ∧
    mfParVBase c = c.satBase + c.m + 2 * c.n + 1 ∧
    mfParEBase c = c.satBase + c.m + 3 * c.n + 1 ∧
    mfParDirBase c = c.satBase + c.m + 4 * c.n + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit scratch-size and word-bound formulas for the unit max-flow solver. -/
theorem mfSize_addrs (n m : ℕ) :
    mfScratchSize n m = m + 5 * n + 1 ∧
    disjointWordBound n m = 9 * n + 5 * m + 16 :=
  ⟨rfl, rfl⟩

theorem mfFwdLoop_of_bounds {c : MFCtx} {r eS eE qT : ℕ} (h : eS ≤ eE ∧ eE ≤ c.m) :
    mfFwdLoop ((c, (r, eE)), (eS, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) mfFwdStep (c, (r, eE)) eE (eS, qT) := by
  unfold mfFwdLoop; exact ite_eq_left h

theorem mfRevLoop_of_bounds {c : MFCtx} {r jS jE qT : ℕ} (h : jS ≤ jE ∧ jE ≤ c.m) :
    mfRevLoop ((c, (r, jE)), (jS, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) mfRevStep (c, (r, jE)) jE (jS, qT) := by
  unfold mfRevLoop; exact ite_eq_left h

theorem mfAugLoop_of_ne {c : MFCtx} (hts : c.t ≠ c.s) :
    mfAugLoop c = boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c c.n ((0, 1), c.t) := by
  unfold mfAugLoop; exact ite_eq_left hts

/-- Operational transitions of `mfFwdStep` in the unsaturated-unvisited, unsaturated-visited, and
saturated regimes. -/
theorem mfFwdStep_eval {c : MFCtx} {r eE e qT : ℕ} {st : Memory.State} :
    let v := st.mem (csrArcDstBase c.n c.m + e)
    let u := st.mem (csrArcSrcBase c.n c.m + e)
    let p := mfFwdStep ((c, (r, eE)), (e, qT))
    (st.mem (c.satBase + e) = 0 → v < c.n → st.mem (mfVisBase c + v) ≠ r → qT < c.n → u < c.n →
      (Memory.spec 0).clientResult st p = (e + 1, qT + 1) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update st.mem
          (mfVisBase c + v) r) (mfQBase c + qT) v) (mfParVBase c + v) u)
          (mfParEBase c + v) e) (mfParDirBase c + v) 1, st.frontier⟩) ∧
    (st.mem (c.satBase + e) = 0 → v < c.n → st.mem (mfVisBase c + v) = r →
      (Memory.spec 0).clientResult st p = (e + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) ≠ 0 →
      (Memory.spec 0).clientResult st p = (e + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold mfFwdStep; dsimp only [mfSatBase]
  refine ⟨fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 => ?_, fun h1 => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left h1, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h2, clientResult_bind_read, clientState_bind_read,
      ite_eq_left ⟨h3, h4⟩, clientResult_bind_read, clientState_bind_read, ite_eq_left h5,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left h1, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h2, clientResult_bind_read, clientState_bind_read,
      ite_eq_right (fun h => h.1 h3), clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_right h1,
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational transitions of `mfRevStep` in the saturated-unvisited, saturated-visited, and
unsaturated regimes. -/
theorem mfRevStep_eval {c : MFCtx} {r jE j qT : ℕ} {st : Memory.State}
    (he : st.mem (csrRevArcBase c.n + j) < c.m) :
    let e := st.mem (csrRevArcBase c.n + j)
    let w := st.mem (csrArcSrcBase c.n c.m + e)
    let u := st.mem (csrArcDstBase c.n c.m + e)
    let p := mfRevStep ((c, (r, jE)), (j, qT))
    (st.mem (c.satBase + e) ≠ 0 → w < c.n → st.mem (mfVisBase c + w) ≠ r → qT < c.n → u < c.n →
      (Memory.spec 0).clientResult st p = (j + 1, qT + 1) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update st.mem
          (mfVisBase c + w) r) (mfQBase c + qT) w) (mfParVBase c + w) u)
          (mfParEBase c + w) e) (mfParDirBase c + w) 0, st.frontier⟩) ∧
    (st.mem (c.satBase + e) ≠ 0 → w < c.n → st.mem (mfVisBase c + w) = r →
      (Memory.spec 0).clientResult st p = (j + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) = 0 →
      (Memory.spec 0).clientResult st p = (j + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold mfRevStep; dsimp only [mfSatBase]
  refine ⟨fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 => ?_, fun h1 => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
      ite_eq_left h2, clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨h3, h4⟩,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h5,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
      ite_eq_left h2, clientResult_bind_read, clientState_bind_read,
      ite_eq_right (fun h => h.1 h3), clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_right (not_not.mpr h1),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem mfBfsStep_of_lt {c : MFCtx} {r qH qT : ℕ} {st : Memory.State}
    (hu : st.mem (mfQBase c + qH) < c.n) :
    let u := st.mem (mfQBase c + qH)
    let fwd := mfFwdLoop ((c, (r, st.mem (csrFwdOffBase + (u + 1)))),
      (st.mem (csrFwdOffBase + u), qT))
    let r1 := (Memory.spec 0).clientResult st fwd
    let st1 := (Memory.spec 0).clientState st fwd
    let rev := mfRevLoop ((c, (r, st1.mem (csrRevOffBase c.n + (u + 1)))),
      (st1.mem (csrRevOffBase c.n + u), r1.2))
    (Memory.spec 0).clientResult st (mfBfsStep ((c, r), (qH, qT))) =
      (qH + 1, ((Memory.spec 0).clientResult st1 rev).2) ∧
    (Memory.spec 0).clientState st (mfBfsStep ((c, r), (qH, qT))) =
      (Memory.spec 0).clientState st1 rev ∧
    memoryCost (mfBfsStep ((c, r), (qH, qT))) st =
      5 + memoryCost fwd st + memoryCost rev st1 := by
  unfold mfBfsStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, ite_eq_left hu,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_pure]; exact ⟨rfl, rfl, by omega⟩

theorem mfAugStep_of_valid {c : MFCtx} {step act cur : ℕ} {st : Memory.State}
    (hcur : cur < c.n) (he : st.mem (mfParEBase c + cur) < c.m) :
    let pv := st.mem (mfParVBase c + cur)
    let pe := st.mem (mfParEBase c + cur)
    let pd := st.mem (mfParDirBase c + cur)
    let val := if pd ≠ 0 then 1 else 0
    let act' := if step + 1 < c.n ∧ pv ≠ c.s then 1 else 0
    (Memory.spec 0).clientResult st (mfAugStep (c, ((step, act), cur))) = ((step + 1, act'), pv) ∧
    (Memory.spec 0).clientState st (mfAugStep (c, ((step, act), cur))) =
      ⟨Function.update st.mem (c.satBase + pe) val, st.frontier⟩ := by
  unfold mfAugStep; dsimp only [mfSatBase]
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hcur,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientState_bind_read, clientState_bind_read, clientState_bind_read, ite_eq_left he]
  by_cases hd : st.mem (mfParDirBase c + cur) ≠ 0
  · rw [ite_eq_left hd, ite_eq_left hd, clientResult_bind_write, clientState_bind_write]
    split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩)
  · rw [ite_eq_right hd, ite_eq_right hd, clientResult_bind_write, clientState_bind_write]
    split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩)

theorem mfOuterStep_eval {c : MFCtx} {r act : ℕ} {st : Memory.State}
    (hst : c.s < c.n ∧ c.t < c.n) :
    let st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (mfVisBase c + c.s) r) (mfQBase c) c.s, st.frontier⟩
    let bfs := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, r) c.n (0, 1)
    let st1 := (Memory.spec 0).clientState st0 bfs
    memoryCost (mfOuterStep (c, (r, act))) st =
      4 + memoryCost bfs st0 +
        (if st1.mem (mfVisBase c + c.t) = r then memoryCost (mfAugLoop c) st1 else 0) ∧
    (st1.mem (mfVisBase c + c.t) = r → r < c.m + 1 →
      (Memory.spec 0).clientResult st (mfOuterStep (c, (r, act))) = (r + 1, 1) ∧
      (Memory.spec 0).clientState st (mfOuterStep (c, (r, act))) =
        (Memory.spec 0).clientState st1 (mfAugLoop c)) ∧
    (st1.mem (mfVisBase c + c.t) ≠ r →
      (Memory.spec 0).clientResult st (mfOuterStep (c, (r, act))) = (r, 0) ∧
      (Memory.spec 0).clientState st (mfOuterStep (c, (r, act))) = st1) := by
  unfold mfOuterStep; dsimp only
  refine ⟨?_, fun hvt hlt => ?_, fun hvt => ?_⟩
  · rw [memoryCost_bind', memoryCost_read, clientState_read, ite_eq_left hst,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    dsimp only
    split_ifs
    · rw [memoryCost_bind', memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hst,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind, clientResult_bind_read,
      clientState_bind_write, clientState_bind_write, clientState_bind, clientState_bind_read,
      ite_eq_left hvt, clientResult_bind, clientState_bind, ite_eq_left hlt,
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hst,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind, clientResult_bind_read,
      clientState_bind_write, clientState_bind_write, clientState_bind, clientState_bind_read,
      ite_eq_right hvt, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

theorem unitMaxFlowCore_eval (c : MFCtx) (st : Memory.State) :
    let loop := boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c (c.m + 1) (1, 1)
    (Memory.spec 0).clientResult st (unitMaxFlowCore c) = c.satBase ∧
    (Memory.spec 0).clientState st (unitMaxFlowCore c) = (Memory.spec 0).clientState st loop ∧
    memoryCost (unitMaxFlowCore c) st = memoryCost loop st := by
  unfold unitMaxFlowCore
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_pure]
  exact ⟨rfl, rfl, by omega⟩

theorem unitMaxFlowProg_run {n m sv tv w : ℕ} {st : Memory.State}
    (h1 : st.mem 1 = n) (h2 : st.mem 2 = m) (h3 : st.mem 3 = sv) (h4 : st.mem 4 = tv)
    (hfr : st.frontier = 7 + 2 * n + 3 * m) :
    let c : MFCtx := ⟨n, m, sv, tv, 7 + 2 * n + 3 * m⟩
    let stA : Memory.State := ⟨st.mem, (7 + 2 * n + 3 * m) + mfScratchSize n m⟩
    (Memory.spec 0).clientResult st (unitMaxFlowProg ()) =
      (Memory.spec 0).clientResult stA (unitMaxFlowCore c) ∧
    (Memory.spec 0).clientState st (unitMaxFlowProg ()) =
      (Memory.spec 0).clientState stA (unitMaxFlowCore c) ∧
    memoryCost (unitMaxFlowProg ()) st = 5 + memoryCost (unitMaxFlowCore c) stA ∧
    (Fits w ((7 + 2 * n + 3 * m) + mfScratchSize n m) → MFLayout c stA.frontier → MFCtxFits w c →
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st (unitMaxFlowProg ()))) := by
  unfold unitMaxFlowProg; dsimp only
  refine ⟨?_, ?_, ?_, fun hfitA hlay hfits => ?_⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, h1, h2, h3, h4]; unfold unitMaxFlowBody
    rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty, hfr]
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, h1, h2, h3, h4]; unfold unitMaxFlowBody
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty, hfr]
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, h1, h2, h3, h4]
    unfold unitMaxFlowBody
    rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, hfr]; omega
  · have h4_lt : 4 < st.frontier := by rw [hfr]; omega
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)))
    rw [h1, h2, h3, h4]; unfold unitMaxFlowBody
    refine validHistory_allocDirty_bind (by rw [hfr]; exact hfitA) ?_
    rw [hfr]; exact validHistory_unitMaxFlowCore hlay hfits

end Papers.arxiv_2303_07290
