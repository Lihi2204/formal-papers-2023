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

public import Papers.arxiv_2303_07290.DisjointCSR
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Single-Pass Sweeping Word-RAM Subroutines, Realization, Framing, and Admissibility

`Memory.Prog` definitions, `Basis.exact` compilation (`Realizes .exact` with zero local work),
memory framing (`PreservesAt`), frontier preservation, and `ValidHistory` proofs for the
single-pass `O(m + 1)` residual-closure sweeping algorithm (`sweepProg`) of Section 4 of Mark de
Berg, Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.SweepCtx`, `SweepCtxFits`, `SweepLayout`, `sweepProg`,
  `sweepStandaloneProg`, `sweepStandaloneLayerBase`, `sweepWordBound`.

## Main results

* `Papers.arxiv_2303_07290.sweepProg_realizes`,
  `Papers.arxiv_2303_07290.sweepStandaloneProg_realizes`: `Basis.exact` realization with zero
  local work.
* `Papers.arxiv_2303_07290.preservesAt_sweepProg`, `validHistory_sweepProg`: memory framing and
  admissibility.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### Part 1: Sweeping Context and `Memory.Prog` Subroutines -/

/-- Memory layout context for the CSR residual-closure sweeping algorithm (`sweepProg`). -/
@[ext]
structure SweepCtx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of directed arcs `m`. -/
  m : ℕ
  /-- Source vertex index `s < n`. -/
  s : ℕ
  /-- Sink vertex index `t < n`. -/
  t : ℕ
  /-- Base address of the `m`-word `0/1` max-flow array `sat[0..m-1]`. -/
  satBase : ℕ
  /-- Base address of the `n`-word output array `layer[0..n-1]`. -/
  layerBase : ℕ
  /-- Base address of the `(n + 1)`-word BFS vertex queue `q[0..n]`. -/
  qBase : ℕ
  /-- Base address of the `(m + 1)`-word saturated-arc queue `cand[0..m]`. -/
  candBase : ℕ

/-- Equivalence between `SweepCtx` and an 8-tuple of `ℕ` for Word-RAM encoding. -/
@[expose] def SweepCtx.equiv :
    SweepCtx ≃ (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) where
  toFun c := ((c.n, c.m, c.s, c.t), (c.satBase, c.layerBase, c.qBase, c.candBase))
  invFun := fun ((n, m, s, t), (satBase, layerBase, qBase, candBase)) =>
    ⟨n, m, s, t, satBase, layerBase, qBase, candBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SweepCtx := .ofEquiv SweepCtx.equiv

/-- Word-size envelope covering all CSR addresses, scratch arrays, and loop counters of
`sweepProg`. -/
abbrev SweepCtxFits (w : ℕ) (c : SweepCtx) : Prop :=
  Fits w (7 + 2 * c.n + 3 * c.m + 2) ∧
  Fits w (c.satBase + c.m + 1) ∧
  Fits w (c.layerBase + c.n + 1) ∧
  Fits w (c.qBase + c.n + 2) ∧
  Fits w (c.candBase + c.m + 2)

/-- Disjointness and frontier-bounds invariant for `SweepCtx` scratch memory. -/
abbrev SweepLayout (c : SweepCtx) (frontier : ℕ) : Prop :=
  7 + 2 * c.n + 3 * c.m ≤ c.satBase ∧
  c.satBase + c.m ≤ c.layerBase ∧
  c.qBase = c.layerBase + c.n ∧
  c.candBase = c.layerBase + 2 * c.n + 1 ∧
  c.layerBase + 2 * c.n + c.m + 2 ≤ frontier

/-- Output `layer[0..n-1]` base address for the standalone Claim 4.3 program on
`encodeCSRWithFlow`. -/
abbrev sweepStandaloneLayerBase (n m : ℕ) : ℕ := 7 + 2 * n + 4 * m

/-- `O(n + m)` word-size envelope (`w = O(log(n + m + 2))`) for the standalone sweeping solver. -/
abbrev sweepWordBound (n m : ℕ) : ℕ := 4 * n + 5 * m + 12

/-- Forward adjacency scan step for one popped vertex during round `round`. -/
@[expose] def sweepFwdStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let ((c, (round, _eEnd)), (e, (qTail, candTail))) := d
  let f ← Memory.read (c.satBase + e)
  let v ← Memory.read (csrArcDstBase c.n c.m + e)
  if f = 0 then
    if v < c.n then
      let lv ← Memory.read (c.layerBase + v)
      if lv = 0 ∧ qTail < c.n then
        Memory.write (c.layerBase + v) round
        Memory.write (c.qBase + qTail) v
        pure (e + 1, (qTail + 1, candTail))
      else
        pure (e + 1, (qTail, candTail))
    else
      pure (e + 1, (qTail, candTail))
  else
    if candTail < c.m then
      Memory.write (c.candBase + candTail) e
      pure (e + 1, (qTail, candTail + 1))
    else
      pure (e + 1, (qTail, candTail))

/-- Guarded forward scan loop over `[eStart, eEnd)`. -/
@[expose] def sweepFwdLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((c, (round, eEnd)), (eStart, (qTail, candTail))) := d
  if eStart ≤ eEnd ∧ eEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) sweepFwdStep
      (c, (round, eEnd)) eEnd (eStart, (qTail, candTail))
  else
    pure (eEnd, (qTail, candTail))

/-- Reverse adjacency scan step for one popped vertex during round `round`. -/
@[expose] def sweepRevStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, (round, _jEnd)), (j, qTail)) := d
  let e ← Memory.read (csrRevArcBase c.n + j)
  if e < c.m then
    let f ← Memory.read (c.satBase + e)
    if f ≠ 0 then
      let w ← Memory.read (csrArcSrcBase c.n c.m + e)
      if w < c.n then
        let lw ← Memory.read (c.layerBase + w)
        if lw = 0 ∧ qTail < c.n then
          Memory.write (c.layerBase + w) round
          Memory.write (c.qBase + qTail) w
          pure (j + 1, qTail + 1)
        else
          pure (j + 1, qTail)
      else
        pure (j + 1, qTail)
    else
      pure (j + 1, qTail)
  else
    pure (j + 1, qTail)

/-- Guarded reverse scan loop over `[jStart, jEnd)`. -/
@[expose] def sweepRevLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((c, (round, jEnd)), (jStart, qTail)) := d
  if jStart ≤ jEnd ∧ jEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) sweepRevStep
      (c, (round, jEnd)) jEnd (jStart, qTail)
  else
    pure (jEnd, qTail)

/-- One BFS pop step: dequeues `u = q[qHead]` and scans its forward and reverse ranges. -/
@[expose] def sweepBfsStep (d : (SweepCtx × ℕ) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let ((c, round), (qHead, (qTail, candTail))) := d
  let u ← Memory.read (c.qBase + qHead)
  if u < c.n then
    let eStart ← Memory.read (csrFwdOffBase + u)
    let eEnd ← Memory.read (csrFwdOffBase + (u + 1))
    let r1 ← sweepFwdLoop ((c, (round, eEnd)), (eStart, (qTail, candTail)))
    let jStart ← Memory.read (csrRevOffBase c.n + u)
    let jEnd ← Memory.read (csrRevOffBase c.n + (u + 1))
    let r2 ← sweepRevLoop ((c, (round, jEnd)), (jStart, r1.2.1))
    pure (qHead + 1, (r2.2, r1.2.2))
  else
    pure (qHead + 1, (qTail, candTail))

/-- Advance-cut scan step: inspects saturated arc `e = cand[candHead]` and pushes unvisited head
`v` into `q` with `layer[v] := round + 1`. -/
@[expose] def sweepCandStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, (round, _candEnd)), (candHead, qTail)) := d
  let e ← Memory.read (c.candBase + candHead)
  if e < c.m then
    let v ← Memory.read (csrArcDstBase c.n c.m + e)
    if v < c.n then
      let lv ← Memory.read (c.layerBase + v)
      if lv = 0 ∧ qTail < c.n then
        Memory.write (c.layerBase + v) (round + 1)
        Memory.write (c.qBase + qTail) v
        pure (candHead + 1, qTail + 1)
      else
        pure (candHead + 1, qTail)
    else
      pure (candHead + 1, qTail)
  else
    pure (candHead + 1, qTail)

/-- Guarded candidate-arc frontier scan loop over `[candHead, candEnd)`. -/
@[expose] def sweepCandLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((c, (round, candEnd)), (candHead, qTail)) := d
  if candHead ≤ candEnd ∧ candEnd ≤ c.m then
    boundedWhile (fun d a => a.1 < d.2.2) sweepCandStep
      (c, (round, candEnd)) candEnd (candHead, qTail)
  else
    pure (candEnd, qTail)

/-- One outer sweeping round: closes `q` under `resRelFlow`, checks whether `t` is reached, and
if not advances across the newly discovered saturated-arc frontier `cand[candHead .. candTail)`. -/
@[expose] def sweepOuterStep
    (d : SweepCtx × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) :
    Memory.Prog ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) := do
  let (c, ((round, _active), ((qHead, qTail), (candHead, candTail)))) := d
  let _ ← Memory.read 0
  let r1 ← boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep
    (c, round) c.n (qHead, (qTail, candTail))
  let qH := r1.1
  let qT := r1.2.1
  let cT := r1.2.2
  let lt ← Memory.read (c.layerBase + c.t)
  if lt = 0 ∧ round < c.n then
    let r2 ← sweepCandLoop ((c, (round, cT)), (candHead, qT))
    if qH < r2.2 then
      pure ((round + 1, 1), ((qH, r2.2), (r2.1, cT)))
    else
      pure ((round, 0), ((qH, r2.2), (r2.1, cT)))
  else
    pure ((round, 0), ((qH, qT), (candHead, cT)))

/-- Single-pass `O(m + 1)` residual-closure sweeping subroutine. -/
@[expose] def sweepProg (c : SweepCtx) : Memory.Prog ℕ := do
  if c.s < c.n ∧ c.t < c.n then
    Memory.write (c.layerBase + c.s) 1
    Memory.write c.qBase c.s
    let r ← boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep
      c (c.n + 1) ((1, 1), ((0, 1), (0, 0)))
    if 0 < r.1.1 then
      pure (r.1.1 - 1)
    else
      pure 0
  else
    pure 0

/-- Standalone sweeping body after reading `(n, m, s, t)` from `encodeCSRWithFlow`. -/
@[expose] def sweepStandaloneBody (d : ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (n, m, s, t) := d
  let satBase := csrInputSatBase n m
  let layerBase ← Memory.allocDirty (2 * n + m + 2)
  sweepProg ⟨n, m, s, t, satBase, layerBase, layerBase + n, layerBase + 2 * n + 1⟩

/-- Standalone Word-RAM sweeping program on `encodeCSRWithFlow G s t F`. -/
@[expose] def sweepStandaloneProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m ← Memory.read 2
  let s ← Memory.read 3
  let t ← Memory.read 4
  sweepStandaloneBody (n, m, s, t)

/-! ### Part 2: Pure Result Bounds & `Basis.exact` Realization (`work = 0`) -/

theorem sweepFwdStep_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepFwdStep d)
    res.1 = d.2.1 + 1 ∧
      (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧
      (d.2.2.2 ≤ d.1.1.m → res.2.2 ≤ d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨round, eEnd⟩⟩, ⟨e, ⟨qTail, candTail⟩⟩⟩
  unfold sweepFwdStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read]
  by_cases h1 : st.mem (c.satBase + e) = 0
  · rw [ite_eq_left h1]
    by_cases h2 : st.mem (csrArcDstBase c.n c.m + e) < c.n
    · rw [ite_eq_left h2, clientResult_bind_read]
      by_cases h3 : st.mem (c.layerBase + st.mem (csrArcDstBase c.n c.m + e)) = 0 ∧ qTail < c.n
      · rw [ite_eq_left h3, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        dsimp only
        exact ⟨rfl, fun _ => by omega, fun h => h⟩
      · rw [ite_eq_right h3, clientResult_pure]
        exact ⟨rfl, fun h => h, fun h => h⟩
    · rw [ite_eq_right h2, clientResult_pure]
      exact ⟨rfl, fun h => h, fun h => h⟩
  · rw [ite_eq_right h1]
    by_cases h4 : candTail < c.m
    · rw [ite_eq_left h4, clientResult_bind_write, clientResult_pure]
      dsimp only
      exact ⟨rfl, fun h => h, fun _ => by omega⟩
    · rw [ite_eq_right h4, clientResult_pure]
      exact ⟨rfl, fun h => h, fun h => h⟩

theorem sweepRevStep_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepRevStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, ⟨round, jEnd⟩⟩, ⟨j, qTail⟩⟩
  unfold sweepRevStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs with h1
  · rw [clientResult_bind_read]
    split_ifs with h2
    · rw [clientResult_bind_read]
      split_ifs with h3
      · rw [clientResult_bind_read]
        split_ifs with h4
        · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
          exact ⟨rfl, fun _ => by omega⟩
        · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
      · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
    · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
  · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩

theorem sweepCandStep_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepCandStep d)
    res.1 = d.2.1 + 1 ∧ (d.2.2 ≤ d.1.1.n → res.2 ≤ d.1.1.n) := by
  rcases d with ⟨⟨c, ⟨round, candEnd⟩⟩, ⟨candHead, qTail⟩⟩
  unfold sweepCandStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs with h1
  · rw [clientResult_bind_read]
    split_ifs with h2
    · rw [clientResult_bind_read]
      split_ifs with h3
      · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        exact ⟨rfl, fun _ => by omega⟩
      · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
    · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩
  · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩

theorem sweepFwdLoop_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepFwdLoop d)
    (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧ (d.2.2.2 ≤ d.1.1.m → res.2.2 ≤ d.1.1.m) := by
  rcases d with ⟨⟨c, ⟨round, eEnd⟩⟩, ⟨eStart, ⟨qTail, candTail⟩⟩⟩
  unfold sweepFwdLoop
  dsimp only
  split_ifs
  · refine ⟨fun hq => ?_, fun hc => ?_⟩
    · exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) sweepFwdStep (c, (round, eEnd))
        (fun a _ => a.2.1 ≤ c.n)
        (fun a s ha _ => (sweepFwdStep_res ((c, (round, eEnd)), a) s).2.1 ha)
        eEnd (eStart, (qTail, candTail)) st hq
    · exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) sweepFwdStep (c, (round, eEnd))
        (fun a _ => a.2.2 ≤ c.m)
        (fun a s ha _ => (sweepFwdStep_res ((c, (round, eEnd)), a) s).2.2 ha)
        eEnd (eStart, (qTail, candTail)) st hc
  · rw [clientResult_pure]; exact ⟨id, id⟩

theorem sweepRevLoop_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.n → ((Memory.spec 0).clientResult st (sweepRevLoop d)).2 ≤ d.1.1.n := by
  rcases d with ⟨⟨c, ⟨round, jEnd⟩⟩, ⟨jStart, qTail⟩⟩
  unfold sweepRevLoop
  dsimp only
  split_ifs
  · intro hq
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) sweepRevStep (c, (round, jEnd))
      (fun a _ => a.2 ≤ c.n) (fun a s ha _ => (sweepRevStep_res ((c, (round, jEnd)), a) s).2 ha)
      jEnd (jStart, qTail) st hq
  · rw [clientResult_pure]; exact id

theorem sweepCandLoop_res (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (st : Memory.State) :
    d.2.2 ≤ d.1.1.n → ((Memory.spec 0).clientResult st (sweepCandLoop d)).2 ≤ d.1.1.n := by
  rcases d with ⟨⟨c, ⟨round, candEnd⟩⟩, ⟨candHead, qTail⟩⟩
  unfold sweepCandLoop
  dsimp only
  split_ifs
  · intro hq
    exact boundedWhile_invariant_of (fun d a => a.1 < d.2.2) sweepCandStep (c, (round, candEnd))
      (fun a _ => a.2 ≤ c.n) (fun a s ha _ => (sweepCandStep_res ((c, (round, candEnd)), a) s).2 ha)
      candEnd (candHead, qTail) st hq
  · rw [clientResult_pure]; exact id

theorem sweepBfsStep_res (d : (SweepCtx × ℕ) × (ℕ × (ℕ × ℕ))) (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepBfsStep d)
    res.1 = d.2.1 + 1 ∧
      (d.2.2.1 ≤ d.1.1.n → res.2.1 ≤ d.1.1.n) ∧
      (d.2.2.2 ≤ d.1.1.m → res.2.2 ≤ d.1.1.m) := by
  rcases d with ⟨⟨c, round⟩, ⟨qHead, ⟨qTail, candTail⟩⟩⟩
  unfold sweepBfsStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs with hu
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
    have h1 := sweepFwdLoop_res
      ((c, (round, st.mem (csrFwdOffBase + (st.mem (c.qBase + qHead) + 1)))),
        (st.mem (csrFwdOffBase + st.mem (c.qBase + qHead)), (qTail, candTail))) st
    refine ⟨rfl, fun hq => sweepRevLoop_res _ _ (h1.1 hq), h1.2⟩
  · rw [clientResult_pure]; exact ⟨rfl, id, id⟩

theorem sweepOuterStep_res (d : SweepCtx × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (st : Memory.State) :
    let res := (Memory.spec 0).clientResult st (sweepOuterStep d)
    (d.2.2.1.2 ≤ d.1.n → res.2.1.2 ≤ d.1.n) ∧
    (d.2.2.2.2 ≤ d.1.m → res.2.2.2 ≤ d.1.m) ∧
    (res.1.1 = d.2.1.1 ∨ (d.2.1.1 < d.1.n ∧ res.1.1 = d.2.1.1 + 1)) ∧
    (res.1.2 = 0 ∨ (d.2.1.1 < d.1.n ∧ res.1.1 = d.2.1.1 + 1)) := by
  rcases d with ⟨c, ⟨⟨round, active⟩, ⟨⟨qHead, qTail⟩, ⟨candHead, candTail⟩⟩⟩⟩
  unfold sweepOuterStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind]
  set bfsProg := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) c.n
    (qHead, (qTail, candTail))
  have hbfs := boundedWhile_invariant_of (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round)
    (fun a _ => (qTail ≤ c.n → a.2.1 ≤ c.n) ∧ (candTail ≤ c.m → a.2.2 ≤ c.m))
    (fun a s ha _ => ⟨fun hq => (sweepBfsStep_res ((c, round), a) s).2.1 (ha.1 hq),
      fun hc => (sweepBfsStep_res ((c, round), a) s).2.2 (ha.2 hc)⟩)
    c.n (qHead, (qTail, candTail)) st ⟨id, id⟩
  rw [clientResult_bind_read]
  split_ifs with hlt
  · rw [clientResult_bind]
    have hcand : qTail ≤ c.n →
        ((Memory.spec 0).clientResult ((Memory.spec 0).clientState st bfsProg)
          (sweepCandLoop ((c, (round, ((Memory.spec 0).clientResult st bfsProg).2.2)),
            (candHead, ((Memory.spec 0).clientResult st bfsProg).2.1)))).2 ≤ c.n :=
      fun hq => sweepCandLoop_res
        ((c, (round, ((Memory.spec 0).clientResult st bfsProg).2.2)),
          (candHead, ((Memory.spec 0).clientResult st bfsProg).2.1)) _ (hbfs.1 hq)
    split_ifs
    · rw [clientResult_pure]
      exact ⟨hcand, hbfs.2, Or.inr ⟨hlt.2, rfl⟩, Or.inr ⟨hlt.2, rfl⟩⟩
    · rw [clientResult_pure]
      exact ⟨hcand, hbfs.2, Or.inl rfl, Or.inl rfl⟩
  · rw [clientResult_pure]
    exact ⟨hbfs.1, hbfs.2, Or.inl rfl, Or.inl rfl⟩

private theorem sweepFwdStep_realizes :
    Realizes .exact sweepFwdStep
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, (round, eEnd)), (e, (qTail, candTail))) := d
        SweepCtxFits w c ∧ e < eEnd ∧ eEnd ≤ c.m ∧ qTail ≤ c.n ∧ candTail ≤ c.m ∧
          round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepFwdStep
  realize
  all_goals
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, he, heEnd, hq, hc, hr⟩ := h
    try simp only [csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)
    | exact h3.of_le (by omega)
    | exact h4.of_le (by omega)
    | exact h5.of_le (by omega)

private theorem sweepFwdLoop_realizes :
    Realizes .exact sweepFwdLoop
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, (round, _eEnd)), (_eStart, (qTail, candTail))) := d
        SweepCtxFits w c ∧ qTail ≤ c.n ∧ candTail ≤ c.m ∧ round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepFwdLoop
  realize [sweepFwdStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨round, eEnd⟩⟩, ⟨eStart, ⟨qTail, candTail⟩⟩⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq, hc, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × (ℕ × ℕ)) _ => a.1 ≤ eEnd ∧ a.2.1 ≤ c.n ∧ a.2.2 ≤ c.m)
    (fun a _ => eEnd - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq, hc⟩ (by dsimp only; omega) hv
  have hres := sweepFwdStep_res ((c, (round, eEnd)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, hg, by dsimp only at *; omega, ha.2.1, ha.2.2, hr⟩,
    ⟨by omega, hres.2.1 ha.2.1, hres.2.2 ha.2.2⟩, by omega⟩

private theorem sweepRevStep_realizes :
    Realizes .exact sweepRevStep
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, jEnd)), (j, qTail)) := d
        SweepCtxFits w c ∧ j < jEnd ∧ jEnd ≤ c.m ∧ qTail ≤ c.n ∧ round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepRevStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨round, jEnd⟩⟩, ⟨j, qTail⟩⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hj, hjEnd, hq, hr⟩ := h
    try simp only [csrRev_addrs, csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)
    | exact h3.of_le (by omega)
    | exact h4.of_le (by omega)

private theorem sweepRevLoop_realizes :
    Realizes .exact sweepRevLoop
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, _jEnd)), (_jStart, qTail)) := d
        SweepCtxFits w c ∧ qTail ≤ c.n ∧ round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepRevLoop
  realize [sweepRevStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨round, jEnd⟩⟩, ⟨jStart, qTail⟩⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ jEnd ∧ a.2 ≤ c.n)
    (fun a _ => jEnd - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq⟩ (by dsimp only; omega) hv
  have hres := sweepRevStep_res ((c, (round, jEnd)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, hg, by dsimp only at *; omega, ha.2, hr⟩,
    ⟨by omega, hres.2 ha.2⟩, by omega⟩

private theorem sweepCandStep_realizes :
    Realizes .exact sweepCandStep
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, candEnd)), (candHead, qTail)) := d
        SweepCtxFits w c ∧ candHead < candEnd ∧ candEnd ≤ c.m ∧ qTail ≤ c.n ∧ round ≤ c.n)
      (fun _ _ => 0) := by
  unfold sweepCandStep
  realize
  all_goals
    rcases d with ⟨⟨c, ⟨round, candEnd⟩⟩, ⟨candHead, qTail⟩⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hch, hce, hq, hr⟩ := h
    simp only [csrArc_addrs] at *
    first
    | exact h1.of_le (by omega)
    | exact h3.of_le (by omega)
    | exact h4.of_le (by omega)
    | exact h5.of_le (by omega)

private theorem sweepCandLoop_realizes :
    Realizes .exact sweepCandLoop
      (WordEncoding.encode (α := (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((c, (round, _candEnd)), (_candHead, qTail)) := d
        SweepCtxFits w c ∧ qTail ≤ c.n ∧ round ≤ c.n)
      (fun _ _ => 0) := by
  unfold sweepCandLoop
  realize [sweepCandStep_realizes]
  intro hv
  rcases d with ⟨⟨c, ⟨round, candEnd⟩⟩, ⟨candHead, qTail⟩⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq, hr⟩ := h
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : ℕ × ℕ) _ => a.1 ≤ candEnd ∧ a.2 ≤ c.n)
    (fun a _ => candEnd - a.1)
    (fun a _ _ hz => by dsimp only at *; omega)
    (fun a s ha hg _ => ?_) ⟨by dsimp only at *; omega, hq⟩ (by dsimp only; omega) hv
  have hres := sweepCandStep_res ((c, (round, candEnd)), a) s
  dsimp only at hg hres ⊢
  exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, hg, by dsimp only at *; omega, ha.2, hr⟩,
    ⟨by omega, hres.2 ha.2⟩, by omega⟩

private theorem sweepBfsStep_realizes :
    Realizes .exact sweepBfsStep
      (WordEncoding.encode (α := (SweepCtx × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        let ((c, round), (qHead, (qTail, candTail))) := d
        SweepCtxFits w c ∧ qHead < qTail ∧ qTail ≤ c.n ∧ candTail ≤ c.m ∧ round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepBfsStep
  realize [sweepFwdLoop_realizes, sweepRevLoop_realizes]
  all_goals
    rcases d with ⟨⟨c, round⟩, ⟨qHead, ⟨qTail, candTail⟩⟩⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hqh, hqt, hct, hr⟩ := h
    simp only [csrFwdOff_addr, csrRev_addrs] at *
    first
    | exact ⟨h1, h2, h3, h4, h5⟩
    | exact h1.of_le (by omega)
    | exact h4.of_le (by omega)
    | exact (sweepFwdLoop_res _ s).1 hqt
    | omega

private theorem sweepOuterStep_realizes :
    Realizes .exact sweepOuterStep
      (WordEncoding.encode (α := SweepCtx × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (fun w d _ =>
        let (c, ((round, _active), ((_qHead, qTail), (_candHead, candTail)))) := d
        SweepCtxFits w c ∧ c.t < c.n ∧ qTail ≤ c.n ∧ candTail ≤ c.m ∧ round ≤ c.n + 1)
      (fun _ _ => 0) := by
  unfold sweepOuterStep
  realize [sweepBfsStep_realizes, sweepCandLoop_realizes]
  all_goals
    rcases d with ⟨c, ⟨⟨round, active⟩, ⟨⟨qHead, qTail⟩, ⟨candHead, candTail⟩⟩⟩⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, ht, hqt, hct, hr⟩ := h
    dsimp -failIfUnchanged only [Prod.fst, Prod.snd] at *
    try exact ⟨h1, h2, h3, h4, h5⟩
    try exact h1.of_le (by omega)
    try exact h3.of_le (by omega)
    try omega
  · intro hv
    refine whileSafe_of_measure _ _ _ _ _
      (fun (a : ℕ × (ℕ × ℕ)) _ => a.2.1 ≤ c.n ∧ a.2.2 ≤ c.m)
      (fun a _ => c.n - a.1)
      (fun a _ ha hz => by omega)
      (fun a s' ha hg _ => ?_) ⟨hqt, hct⟩ (by dsimp only; omega) hv
    have hres := sweepBfsStep_res ((c, round), a) s'
    dsimp only at hres ⊢
    exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, hg, ha.1, ha.2, hr⟩,
      ⟨hres.2.1 ha.1, hres.2.2 ha.2⟩, by omega⟩
  · exact (boundedWhile_invariant_of (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round)
      (fun a _ => a.2.1 ≤ c.n ∧ a.2.2 ≤ c.m)
      (fun a s' ha _ => ⟨(sweepBfsStep_res ((c, round), a) s').2.1 ha.1,
        (sweepBfsStep_res ((c, round), a) s').2.2 ha.2⟩)
      c.n (qHead, (qTail, candTail)) s ⟨hqt, hct⟩).1

/-- `sweepProg` compiles uniformly to a `Basis.exact` Word-RAM subroutine with zero local work. -/
theorem sweepProg_realizes :
    Realizes .exact sweepProg (WordEncoding.encode (α := SweepCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => SweepCtxFits w c) (fun _ _ => 0) := by
  unfold sweepProg
  realize [sweepOuterStep_realizes]
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    try exact h1.of_le (by omega)
    try exact h3.of_le (by omega)
    try omega
  intro hv
  refine whileSafe_of_measure _ _ _ _ _
    (fun (a : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) _ =>
      a.2.1.2 ≤ d.n ∧ a.2.2.2 ≤ d.m ∧ a.1.1 ≤ d.n + 1 ∧ (a.1.2 ≠ 0 → a.1.1 ≤ d.n))
    (fun a _ => if a.1.2 = 0 then 0 else d.n + 1 - a.1.1)
    (fun a _ ha hz => by dsimp only at *; split_ifs at hz with h0 <;> omega)
    (fun a s' ha hg _ => ?_)
    ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    (by dsimp only; split_ifs <;> omega) hv
  have hres := sweepOuterStep_res (d, a) s'
  dsimp only at hg hres ⊢
  refine ⟨⟨⟨h1, h2, h3, h4, h5⟩, by omega, ha.1, ha.2.1, ha.2.2.1⟩,
    ⟨hres.1 ha.1, hres.2.1 ha.2.1, ?_, ?_⟩, ?_⟩
  · rcases hres.2.2.1 with hsame | ⟨hlt, hinc⟩ <;> omega
  · intro hact'
    rcases hres.2.2.2 with h0 | ⟨hlt, hinc⟩
    · exact absurd h0 hact'
    · omega
  · rcases hres.2.2.2 with h0 | ⟨hlt, hinc⟩
    · simp only [h0, ↓reduceIte, hg]; omega
    · split_ifs <;> omega

theorem sweepStandaloneBody_realizes :
    Realizes .exact sweepStandaloneBody (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (n, m, _s, _t) := d
        Fits w (s.frontier + (2 * n + m + 2) + 2) ∧
        Fits w (7 + 2 * n + 4 * m + 2))
      (fun _ _ => 0) := by
  unfold sweepStandaloneBody
  realize [sweepProg_realizes]
  all_goals
    rcases d with ⟨n, m, sv, tv⟩
    obtain ⟨hf, hm⟩ := h
    dsimp -failIfUnchanged only [SweepCtxFits, Prod.fst, Prod.snd] at *
    try simp only [csrArc_addrs] at *
    first
    | exact ⟨hm.of_le (by omega), hm.of_le (by omega), hf.of_le (by omega),
        hf.of_le (by omega), hf.of_le (by omega)⟩
    | exact hf.of_le (by omega)
    | exact hm.of_le (by omega)

theorem sweepStandaloneProg_realizes :
    Realizes .exact sweepStandaloneProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        Fits w (s.frontier + (2 * s.mem 1 + s.mem 2 + 2) + 2) ∧
        Fits w (7 + 2 * s.mem 1 + 4 * s.mem 2 + 2))
      (fun _ _ => 0) := by
  unfold sweepStandaloneProg
  realize [sweepStandaloneBody_realizes]
  all_goals
    obtain ⟨hf, hm⟩ := h
    first
    | exact hf.of_le (by omega)
    | exact hm.of_le (by omega)

/-! ### Part 3: Memory Framing, Frontier Preservation, Admissibility, and Per-Step Costs -/

theorem preservesAt_boundedWhile {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ) (addr : ℕ)
    (hbody : ∀ x, PreservesAt addr (body (d, x))) (n : ℕ) (x : σ) :
    PreservesAt addr (boundedWhile guard body d n x) := fun s => by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    unfold boundedWhile
    split_ifs
    · rw [clientState_bind]
      exact (ih _ _).trans (hbody x s)
    · rfl

theorem frontier_boundedWhile {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hbody : ∀ x s, ((Memory.spec 0).clientState s (body (d, x))).frontier = s.frontier)
    (n : ℕ) (x : σ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (boundedWhile guard body d n x)).frontier = s.frontier := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    unfold boundedWhile
    split_ifs
    · rw [clientState_bind]; exact (ih _ _).trans (hbody x s)
    · rfl

theorem preservesAt_sweepFwdStep {c : SweepCtx} {round eEnd e qT cT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n ∧ c.candBase = c.layerBase + 2 * c.n + 1)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepFwdStep ((c, (round, eEnd)), (e, (qT, cT)))) := fun s => by
  unfold sweepFwdStep
  rw [clientState_bind_read, clientState_bind_read]
  by_cases h1 : s.mem (c.satBase + e) = 0
  · rw [ite_eq_left h1]
    by_cases h2 : s.mem (csrArcDstBase c.n c.m + e) < c.n
    · rw [ite_eq_left h2, clientState_bind_read]
      split_ifs with h3
      · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]
    split_ifs with h4
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by omega) _ _
    · rfl

theorem preservesAt_sweepFwdLoop {c : SweepCtx} {round eEnd eStart qT cT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n ∧ c.candBase = c.layerBase + 2 * c.n + 1)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepFwdLoop ((c, (round, eEnd)), (eStart, (qT, cT)))) := fun s => by
  unfold sweepFwdLoop
  dsimp only
  split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_sweepFwdStep hlay ha) _ _ s
  · rfl

theorem preservesAt_sweepRevStep {c : SweepCtx} {round jEnd j qT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepRevStep ((c, (round, jEnd)), (j, qT))) := fun s => by
  unfold sweepRevStep
  rw [clientState_bind_read]
  split_ifs with h1
  · rw [clientState_bind_read]
    split_ifs with h2
    · rw [clientState_bind_read]
      split_ifs with h3
      · rw [clientState_bind_read]
        split_ifs with h4
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · rfl
      · rfl
    · rfl
  · rfl

theorem preservesAt_sweepRevLoop {c : SweepCtx} {round jEnd jStart qT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepRevLoop ((c, (round, jEnd)), (jStart, qT))) := fun s => by
  unfold sweepRevLoop
  dsimp only
  split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_sweepRevStep hlay ha) _ _ s
  · rfl

theorem preservesAt_sweepCandStep {c : SweepCtx} {round cEnd cH qT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepCandStep ((c, (round, cEnd)), (cH, qT))) := fun s => by
  unfold sweepCandStep
  rw [clientState_bind_read]
  split_ifs with h1
  · rw [clientState_bind_read]
    split_ifs with h2
    · rw [clientState_bind_read]
      split_ifs with h3
      · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rfl
    · rfl
  · rfl

theorem preservesAt_sweepCandLoop {c : SweepCtx} {round cEnd cH qT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepCandLoop ((c, (round, cEnd)), (cH, qT))) := fun s => by
  unfold sweepCandLoop
  dsimp only
  split_ifs
  · exact preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_sweepCandStep hlay ha) _ _ s
  · rfl

theorem preservesAt_sweepBfsStep {c : SweepCtx} {round qH qT cT a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n ∧ c.candBase = c.layerBase + 2 * c.n + 1)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepBfsStep ((c, round), (qH, (qT, cT)))) := fun s => by
  unfold sweepBfsStep
  rw [clientState_bind_read]
  split_ifs with hu
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind,
      clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact (preservesAt_sweepRevLoop hlay.1 ha _).trans (preservesAt_sweepFwdLoop hlay ha s)
  · rfl

theorem preservesAt_sweepOuterStep {c : SweepCtx} {x : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))} {a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n ∧ c.candBase = c.layerBase + 2 * c.n + 1)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepOuterStep (c, x)) := fun st => by
  rcases x with ⟨⟨round, active⟩, ⟨⟨qH, qT⟩, ⟨cH, cT⟩⟩⟩
  unfold sweepOuterStep
  rw [clientState_bind_read, clientState_bind]
  set bfs := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) c.n (qH, (qT, cT))
  have h1 := preservesAt_boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) a
    (fun _ => preservesAt_sweepBfsStep hlay ha) c.n (qH, (qT, cT)) st
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind]
    have h2 := preservesAt_sweepCandLoop (c := c) (round := round)
      (cEnd := ((Memory.spec 0).clientResult st bfs).2.2) (cH := cH)
      (qT := ((Memory.spec 0).clientResult st bfs).2.1) hlay.1 ha
      ((Memory.spec 0).clientState st bfs)
    split_ifs <;> exact h2.trans h1
  · exact h1

theorem preservesAt_sweepProg {c : SweepCtx} {a : ℕ}
    (hlay : c.qBase = c.layerBase + c.n ∧ c.candBase = c.layerBase + 2 * c.n + 1)
    (ha : a < c.layerBase ∨ c.layerBase + 2 * c.n + c.m + 2 ≤ a) :
    PreservesAt a (sweepProg c) := fun s => by
  unfold sweepProg
  split_ifs with hst
  · rw [clientState_bind_write, clientState_bind_write, clientState_bind]
    have h1 := preservesAt_boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep c a
      (fun _ => preservesAt_sweepOuterStep hlay ha) (c.n + 1) ((1, 1), ((0, 1), (0, 0)))
      ⟨Function.update (Function.update s.mem (c.layerBase + c.s) 1) c.qBase c.s, s.frontier⟩
    dsimp only at h1
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h1
    split_ifs <;> exact h1
  · rfl

theorem frontier_sweepFwdStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepFwdStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, ⟨qT, cT⟩⟩⟩
  unfold sweepFwdStep
  rw [clientState_bind_read, clientState_bind_read]
  by_cases h1 : s.mem (c.satBase + e) = 0
  · rw [ite_eq_left h1]
    by_cases h2 : s.mem (csrArcDstBase c.n c.m + e) < c.n
    · rw [ite_eq_left h2, clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      · rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rfl

theorem frontier_sweepRevStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepRevStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩
  unfold sweepRevStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
        · rfl
      · rfl
    · rfl
  · rfl

theorem frontier_sweepCandStep (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepCandStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, cE⟩⟩, ⟨cH, qT⟩⟩
  unfold sweepCandStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      · rfl
    · rfl
  · rfl

theorem frontier_sweepFwdLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepFwdLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, ⟨qT, cT⟩⟩⟩
  unfold sweepFwdLoop; dsimp only
  split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_sweepFwdStep _) _ _ s
  · rfl

theorem frontier_sweepRevLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepRevLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  unfold sweepRevLoop; dsimp only
  split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_sweepRevStep _) _ _ s
  · rfl

theorem frontier_sweepCandLoop (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepCandLoop d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, ⟨r, cE⟩⟩, ⟨cH, qT⟩⟩
  unfold sweepCandLoop; dsimp only
  split_ifs
  · exact frontier_boundedWhile _ _ _ (fun _ => frontier_sweepCandStep _) _ _ s
  · rfl

theorem frontier_sweepBfsStep (d : (SweepCtx × ℕ) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepBfsStep d)).frontier = s.frontier := by
  rcases d with ⟨⟨c, r⟩, ⟨qH, ⟨qT, cT⟩⟩⟩
  unfold sweepBfsStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind,
      clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure]
    exact (frontier_sweepRevLoop _ _).trans (frontier_sweepFwdLoop _ s)
  · rfl

theorem frontier_sweepOuterStep (d : SweepCtx × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (sweepOuterStep d)).frontier = s.frontier := by
  rcases d with ⟨c, ⟨⟨r, act⟩, ⟨⟨qH, qT⟩, ⟨cH, cT⟩⟩⟩⟩
  unfold sweepOuterStep
  rw [clientState_bind_read, clientState_bind]
  set bfs := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, r) c.n (qH, (qT, cT))
  have h1 := frontier_boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, r)
    (fun _ => frontier_sweepBfsStep _) c.n (qH, (qT, cT)) s
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind]
    have h2 := frontier_sweepCandLoop
      ((c, (r, ((Memory.spec 0).clientResult s bfs).2.2)),
        (cH, ((Memory.spec 0).clientResult s bfs).2.1))
      ((Memory.spec 0).clientState s bfs)
    split_ifs <;> exact h2.trans h1
  · exact h1

/-- State-and-value invariant `ValidHistory` rule for `boundedWhile`. -/
theorem validHistory_boundedWhile_of {δ σ : Type} {w : ℕ}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ) (I : σ → Memory.State → Prop)
    (hstep : ∀ a t, I a t → guard d a →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (d, a))) ∧
      I ((Memory.spec 0).clientResult t (body (d, a)))
        ((Memory.spec 0).clientState t (body (d, a))))
    (n : ℕ) (a : σ) (s : Memory.State) (hi : I a s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile guard body d n a)) := by
  induction n generalizing a s with
  | zero => exact validHistory_pure w s a
  | succ n ih =>
    unfold boundedWhile
    exact validHistory_ite
      (fun hg =>
        let ⟨hv, hi'⟩ := hstep a s hi hg
        validHistory_bind_step hv (ih _ _ hi'))
      (fun _ => validHistory_pure w s a)

/-- Admissibility (`ValidHistory`) of `sweepProg c` whenever `SweepLayout c st.frontier` and
`SweepCtxFits w c`. -/
theorem validHistory_sweepProg {w : ℕ} {c : SweepCtx} {st : Memory.State}
    (hlay : SweepLayout c st.frontier) (hfits : SweepCtxFits w c) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (sweepProg c)) := by
  obtain ⟨hsat, hls, hq, hc, hfr⟩ := hlay
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hfits
  have hvalid_fwd : ∀ r eE e qT cT (s : Memory.State),
      st.frontier ≤ s.frontier → e < c.m → r ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepFwdStep ((c, (r, eE)), (e, (qT, cT))))) := by
    intro r eE e qT cT s hsfr he hr
    unfold sweepFwdStep
    simp only [csrArc_addrs]
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    by_cases h1 : s.mem (c.satBase + e) = 0
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.mem (7 + 2 * c.n + 2 * c.m + e) < c.n
      · simp only [h2, ↓reduceIte]
        refine validHistory_read_bind (by omega) ?_
        by_cases h3 : s.mem (c.layerBase + s.mem (7 + 2 * c.n + 2 * c.m + e)) = 0 ∧ qT < c.n
        · rw [ite_eq_left h3]
          exact validHistory_write_bind (by omega) (hf3.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
              (validHistory_pure _ _ _))
        · rw [ite_eq_right h3]; exact validHistory_pure _ _ _
      · rw [ite_eq_right h2]; exact validHistory_pure _ _ _
    · rw [ite_eq_right h1]
      by_cases h4 : cT < c.m
      · rw [ite_eq_left h4]
        exact validHistory_write_bind (by omega) (hf2.of_le (by omega)) (validHistory_pure _ _ _)
      · rw [ite_eq_right h4]; exact validHistory_pure _ _ _
  have hvalid_fwdLoop : ∀ r eE eS qT cT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepFwdLoop ((c, (r, eE)), (eS, (qT, cT))))) := by
    intro r eE eS qT cT s hsfr hr
    unfold sweepFwdLoop; dsimp only
    split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hvalid_fwd r eE a.1 a.2.1 a.2.2 t ht (by omega) hr,
            by rw [frontier_sweepFwdStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hvalid_rev : ∀ r jE j qT (s : Memory.State),
      st.frontier ≤ s.frontier → j < c.m → r ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepRevStep ((c, (r, jE)), (j, qT)))) := by
    intro r jE j qT s hsfr hj hr
    unfold sweepRevStep
    simp only [csrRev_addrs, csrArc_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs with h1
    · refine validHistory_read_bind (by omega) ?_
      split_ifs with h2
      · refine validHistory_read_bind (by omega) ?_
        split_ifs with h3
        · refine validHistory_read_bind (by omega) ?_
          split_ifs with h4
          · exact validHistory_write_bind (by omega) (hf3.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
                (validHistory_pure _ _ _))
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  have hvalid_revLoop : ∀ r jE jS qT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepRevLoop ((c, (r, jE)), (jS, qT)))) := by
    intro r jE jS qT s hsfr hr
    unfold sweepRevLoop; dsimp only
    split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hvalid_rev r jE a.1 a.2 t ht (by omega) hr,
            by rw [frontier_sweepRevStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hvalid_cand : ∀ r cE cH qT (s : Memory.State),
      st.frontier ≤ s.frontier → cH < c.m → r ≤ c.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepCandStep ((c, (r, cE)), (cH, qT)))) := by
    intro r cE cH qT s hsfr hcH hr
    unfold sweepCandStep
    simp only [csrArc_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs with h1
    · refine validHistory_read_bind (by omega) ?_
      split_ifs with h2
      · refine validHistory_read_bind (by omega) ?_
        split_ifs with h3
        · exact validHistory_write_bind (by omega) (hf3.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega))
              (validHistory_pure _ _ _))
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  have hvalid_candLoop : ∀ r cE cH qT (s : Memory.State),
      st.frontier ≤ s.frontier → r ≤ c.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepCandLoop ((c, (r, cE)), (cH, qT)))) := by
    intro r cE cH qT s hsfr hr
    unfold sweepCandLoop; dsimp only
    split_ifs with hcond
    · exact validHistory_boundedWhile_of _ _ _ (fun _ t => st.frontier ≤ t.frontier)
        (fun a t ht hg => by
          dsimp only [Prod.fst, Prod.snd] at hg
          exact ⟨hvalid_cand r cE a.1 a.2 t ht (by omega) hr,
            by rw [frontier_sweepCandStep]; exact ht⟩) _ _ _ hsfr
    · exact validHistory_pure _ _ _
  have hvalid_bfs : ∀ r qH qT cT (s : Memory.State),
      st.frontier ≤ s.frontier → qH < qT → qT ≤ c.n → r ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepBfsStep ((c, r), (qH, (qT, cT))))) := by
    intro r qH qT cT s hsfr hqH hqT hr
    unfold sweepBfsStep
    simp only [csrFwdOff_addr, csrRev_addrs]
    refine validHistory_read_bind (by omega) ?_
    split_ifs with hu
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      refine validHistory_bind_step (hvalid_fwdLoop r _ _ _ _ s hsfr hr) ?_
      have hfr1 : st.frontier ≤ ((Memory.spec 0).clientState s (sweepFwdLoop
          ((c, (r, s.mem (5 + (s.mem (c.qBase + qH) + 1)))),
            (s.mem (5 + s.mem (c.qBase + qH)), (qT, cT))))).frontier := by
        rw [frontier_sweepFwdLoop]; exact hsfr
      refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      exact validHistory_bind_step (hvalid_revLoop r _ _ _ _ hfr1 hr) (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  have hvalid_outer : ∀ x (s : Memory.State),
      c.t < c.n → st.frontier ≤ s.frontier → x.2.1.2 ≤ c.n → x.1.1 ≤ c.n + 1 →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sweepOuterStep (c, x))) := by
    intro ⟨⟨r, act⟩, ⟨⟨qH, qT⟩, ⟨cH, cT⟩⟩⟩ s ht hsfr hqT hr
    unfold sweepOuterStep
    refine validHistory_read_bind (by omega) ?_
    have hbfsV : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
        (boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, r) c.n (qH, (qT, cT)))) :=
      validHistory_boundedWhile_of _ _ _ (fun a t => st.frontier ≤ t.frontier ∧ a.2.1 ≤ c.n)
        (fun a t ⟨hft, haq⟩ hg => ⟨hvalid_bfs r a.1 a.2.1 a.2.2 t hft hg haq hr,
          by rw [frontier_sweepBfsStep]; exact hft, (sweepBfsStep_res ((c, r), a) t).2.1 haq⟩)
        c.n (qH, (qT, cT)) s ⟨hsfr, hqT⟩
    refine validHistory_bind_step hbfsV ?_
    have hfr1 : st.frontier ≤ ((Memory.spec 0).clientState s (boundedWhile (fun _ a => a.1 < a.2.1)
        sweepBfsStep (c, r) c.n (qH, (qT, cT)))).frontier := by
      rw [frontier_boundedWhile _ _ _ (fun _ => frontier_sweepBfsStep _)]; exact hsfr
    refine validHistory_read_bind (by omega) ?_
    split_ifs with hlt
    · refine validHistory_bind_step (hvalid_candLoop r _ _ _ _ hfr1 (by omega)) ?_
      split_ifs <;> exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  unfold sweepProg
  split_ifs with hst
  · refine validHistory_write_bind (by omega) (hf3.of_le (by omega))
      (validHistory_write_bind (by dsimp only; omega) (hf3.of_le (by omega)) ?_)
    have hloopV : (Memory.spec w).ValidHistory
        ⟨Function.update (Function.update st.mem (c.layerBase + c.s) 1) c.qBase c.s, st.frontier⟩
        ((Memory.spec w).clientHistory _ (boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep
          c (c.n + 1) ((1, 1), ((0, 1), (0, 0))))) :=
      validHistory_boundedWhile_of _ _ _
        (fun a t => st.frontier ≤ t.frontier ∧ a.2.1.2 ≤ c.n ∧ a.1.1 ≤ c.n + 1)
        (fun a t ⟨hft, haq, har⟩ _ => by
          have hres := sweepOuterStep_res (c, a) t
          dsimp only [Prod.fst, Prod.snd] at hres ⊢
          refine ⟨hvalid_outer a t hst.2 hft haq har,
            by rw [frontier_sweepOuterStep]; exact hft, hres.1 haq, ?_⟩
          rcases hres.2.2.1 with hsame | ⟨hlt, hinc⟩ <;> omega)
        (c.n + 1) ((1, 1), ((0, 1), (0, 0))) _
        ⟨le_rfl, by dsimp only [Prod.fst, Prod.snd]; omega,
          by dsimp only [Prod.fst, Prod.snd]; omega⟩
    refine validHistory_bind_step hloopV ?_
    split_ifs <;> exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

/-- Per-step `memoryCost` bounds for the inner sweeping subroutines. -/
theorem memoryCost_sweepFwdStep_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)))
    (st : Memory.State) : memoryCost (sweepFwdStep d) st ≤ 5 := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨e, ⟨qT, cT⟩⟩⟩; unfold sweepFwdStep
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  by_cases h1 : st.mem (c.satBase + e) = 0
  · rw [ite_eq_left h1]
    by_cases h2 : st.mem (csrArcDstBase c.n c.m + e) < c.n
    · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read]
      split_ifs <;> simp only [memoryCost_bind', memoryCost_write, memoryCost_pure] <;> omega
    · rw [ite_eq_right h2, memoryCost_pure]; omega
  · rw [ite_eq_right h1]
    split_ifs <;> simp only [memoryCost_bind', memoryCost_write, memoryCost_pure] <;> omega

theorem memoryCost_sweepRevStep_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : Memory.State) : memoryCost (sweepRevStep d) st ≤ 6 := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨j, qT⟩⟩; unfold sweepRevStep
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]; split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]; split_ifs
      · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> simp only [memoryCost_bind', memoryCost_write, memoryCost_pure] <;> omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_sweepCandStep_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : Memory.State) : memoryCost (sweepCandStep d) st ≤ 5 := by
  rcases d with ⟨⟨c, ⟨r, cE⟩⟩, ⟨cH, qT⟩⟩; unfold sweepCandStep
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]; split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      split_ifs <;> simp only [memoryCost_bind', memoryCost_write, memoryCost_pure] <;> omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Generic linear `memoryCost` bound for a countdown `boundedWhile` loop (`idx a < bound d`). -/
theorem memoryCost_boundedWhile_range_le {δ σ : Type}
    (idx : σ → ℕ) (bound : δ → ℕ) (K : ℕ)
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hstep : ∀ a s, idx a < bound d →
      idx ((Memory.spec 0).clientResult s (body (d, a))) = idx a + 1 ∧
      memoryCost (body (d, a)) s ≤ K)
    (fuel : ℕ) (a : σ) (s : Memory.State) :
    memoryCost (boundedWhile (fun d x => idx x < bound d) body d fuel a) s ≤
      K * (bound d - idx a) := by
  induction fuel generalizing a s with
  | zero => simp [boundedWhile]
  | succ fuel ih =>
    unfold boundedWhile
    split_ifs with hlt
    · rw [memoryCost_bind']
      obtain ⟨hinc, hcost⟩ := hstep a s hlt
      have hih := ih ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a)))
      rw [hinc] at hih
      have hsub : bound d - idx a = (bound d - (idx a + 1)) + 1 := by omega
      rw [hsub, Nat.mul_succ]
      omega
    · simp

theorem memoryCost_sweepFwdLoop_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)))
    (st : Memory.State) :
    memoryCost (sweepFwdLoop d) st ≤ 5 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, eE⟩⟩, ⟨eS, ⟨qT, cT⟩⟩⟩
  unfold sweepFwdLoop; dsimp only
  split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2) 5
      sweepFwdStep (c, (r, eE))
      (fun a s _ => ⟨(sweepFwdStep_res ((c, (r, eE)), a) s).1, memoryCost_sweepFwdStep_le _ s⟩)
      eE (eS, (qT, cT)) st
  · simp

theorem memoryCost_sweepRevLoop_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : Memory.State) :
    memoryCost (sweepRevLoop d) st ≤ 6 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, jE⟩⟩, ⟨jS, qT⟩⟩
  unfold sweepRevLoop; dsimp only
  split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2) 6
      sweepRevStep (c, (r, jE))
      (fun a s _ => ⟨(sweepRevStep_res ((c, (r, jE)), a) s).1, memoryCost_sweepRevStep_le _ s⟩)
      jE (jS, qT) st
  · simp

theorem memoryCost_sweepCandLoop_le (d : (SweepCtx × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : Memory.State) :
    memoryCost (sweepCandLoop d) st ≤ 5 * (d.1.2.2 - d.2.1) := by
  rcases d with ⟨⟨c, ⟨r, cE⟩⟩, ⟨cH, qT⟩⟩
  unfold sweepCandLoop; dsimp only
  split_ifs
  · exact memoryCost_boundedWhile_range_le Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2) 5
      sweepCandStep (c, (r, cE))
      (fun a s _ => ⟨(sweepCandStep_res ((c, (r, cE)), a) s).1, memoryCost_sweepCandStep_le _ s⟩)
      cE (cH, qT) st
  · simp

/-! ### Part 5: Layout & Operational Semantics API -/

/-- Explicit standalone layer-base and word-bound formulas for the sweeping algorithm. -/
theorem sweepLayout_addrs (n m : ℕ) :
    sweepStandaloneLayerBase n m = 7 + 2 * n + 4 * m ∧
    sweepWordBound n m = 4 * n + 5 * m + 12 :=
  ⟨rfl, rfl⟩

/-- Characterization of `SweepCtxFits`. -/
theorem sweepCtxFits_iff {w : ℕ} {c : SweepCtx} :
    SweepCtxFits w c ↔
      Fits w (7 + 2 * c.n + 3 * c.m + 2) ∧ Fits w (c.satBase + c.m + 1) ∧
      Fits w (c.layerBase + c.n + 1) ∧ Fits w (c.qBase + c.n + 2) ∧
      Fits w (c.candBase + c.m + 2) :=
  Iff.rfl

theorem sweepFwdLoop_of_bounds {c : SweepCtx} {r eS eE qT cT : ℕ} (h : eS ≤ eE ∧ eE ≤ c.m) :
    sweepFwdLoop ((c, (r, eE)), (eS, (qT, cT))) =
      boundedWhile (fun d a => a.1 < d.2.2) sweepFwdStep (c, (r, eE)) eE (eS, (qT, cT)) := by
  unfold sweepFwdLoop; exact ite_eq_left h

theorem sweepRevLoop_of_bounds {c : SweepCtx} {r jS jE qT : ℕ} (h : jS ≤ jE ∧ jE ≤ c.m) :
    sweepRevLoop ((c, (r, jE)), (jS, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) sweepRevStep (c, (r, jE)) jE (jS, qT) := by
  unfold sweepRevLoop; exact ite_eq_left h

theorem sweepCandLoop_of_bounds {c : SweepCtx} {r cH cE qT : ℕ} (h : cH ≤ cE ∧ cE ≤ c.m) :
    sweepCandLoop ((c, (r, cE)), (cH, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) sweepCandStep (c, (r, cE)) cE (cH, qT) := by
  unfold sweepCandLoop; exact ite_eq_left h

/-- Operational transitions of `sweepFwdStep` in the unsaturated-new, unsaturated-seen, and
saturated-push regimes. -/
theorem sweepFwdStep_eval {c : SweepCtx} {r eE e qT cT : ℕ} {st : Memory.State} :
    let v := st.mem (csrArcDstBase c.n c.m + e)
    let p := sweepFwdStep ((c, (r, eE)), (e, (qT, cT)))
    (st.mem (c.satBase + e) = 0 → v < c.n → st.mem (c.layerBase + v) = 0 → qT < c.n →
      (Memory.spec 0).clientResult st p = (e + 1, (qT + 1, cT)) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update st.mem (c.layerBase + v) r) (c.qBase + qT) v,
          st.frontier⟩) ∧
    (st.mem (c.satBase + e) = 0 → v < c.n → st.mem (c.layerBase + v) ≠ 0 →
      (Memory.spec 0).clientResult st p = (e + 1, (qT, cT)) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) ≠ 0 → cT < c.m →
      (Memory.spec 0).clientResult st p = (e + 1, (qT, cT + 1)) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update st.mem (c.candBase + cT) e, st.frontier⟩) := by
  dsimp only; unfold sweepFwdStep; dsimp only
  refine ⟨fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 => ?_⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
      clientState_bind_read, ite_eq_left h1, ite_eq_left h2, clientResult_bind_read,
      clientState_bind_read, ite_eq_left ⟨h3, h4⟩, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure, clientState_bind_write,
      clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
      clientState_bind_read, ite_eq_left h1, ite_eq_left h2, clientResult_bind_read,
      clientState_bind_read, ite_eq_right (fun h => h3 h.1),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
      clientState_bind_read, ite_eq_right h1, ite_eq_left h2, clientResult_bind_write,
      clientResult_pure, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational transitions of `sweepRevStep` in the saturated-new, saturated-seen, and
unsaturated regimes. -/
theorem sweepRevStep_eval {c : SweepCtx} {r jE j qT : ℕ} {st : Memory.State}
    (he : st.mem (csrRevArcBase c.n + j) < c.m) :
    let e := st.mem (csrRevArcBase c.n + j)
    let w := st.mem (csrArcSrcBase c.n c.m + e)
    let p := sweepRevStep ((c, (r, jE)), (j, qT))
    (st.mem (c.satBase + e) ≠ 0 → w < c.n → st.mem (c.layerBase + w) = 0 → qT < c.n →
      (Memory.spec 0).clientResult st p = (j + 1, qT + 1) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update st.mem (c.layerBase + w) r) (c.qBase + qT) w,
          st.frontier⟩) ∧
    (st.mem (c.satBase + e) ≠ 0 → w < c.n → st.mem (c.layerBase + w) ≠ 0 →
      (Memory.spec 0).clientResult st p = (j + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) ∧
    (st.mem (c.satBase + e) = 0 →
      (Memory.spec 0).clientResult st p = (j + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold sweepRevStep; dsimp only
  refine ⟨fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 => ?_, fun h1 => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
      ite_eq_left h2, clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨h3, h4⟩,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
      ite_eq_left h2, clientResult_bind_read, clientState_bind_read,
      ite_eq_right (fun h => h3 h.1), clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_right (not_not.mpr h1),
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational transitions of `sweepCandStep` in the unmarked and already-marked regimes. -/
theorem sweepCandStep_eval {c : SweepCtx} {r cE cH qT : ℕ} {st : Memory.State}
    (he : st.mem (c.candBase + cH) < c.m)
    (hv : st.mem (csrArcDstBase c.n c.m + st.mem (c.candBase + cH)) < c.n) :
    let v := st.mem (csrArcDstBase c.n c.m + st.mem (c.candBase + cH))
    let p := sweepCandStep ((c, (r, cE)), (cH, qT))
    (st.mem (c.layerBase + v) = 0 → qT < c.n →
      (Memory.spec 0).clientResult st p = (cH + 1, qT + 1) ∧
      (Memory.spec 0).clientState st p =
        ⟨Function.update (Function.update st.mem (c.layerBase + v) (r + 1)) (c.qBase + qT) v,
          st.frontier⟩) ∧
    (st.mem (c.layerBase + v) ≠ 0 →
      (Memory.spec 0).clientResult st p = (cH + 1, qT) ∧
      (Memory.spec 0).clientState st p = st) := by
  dsimp only; unfold sweepCandStep; dsimp only
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left hv, clientResult_bind_read, clientState_bind_read,
      ite_eq_left ⟨h1, h2⟩, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientState_bind_read, ite_eq_left he, clientResult_bind_read,
      clientState_bind_read, ite_eq_left hv, clientResult_bind_read, clientState_bind_read,
      ite_eq_right (fun h => h1 h.1), clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem sweepBfsStep_of_lt {c : SweepCtx} {r qH qT cT : ℕ} {st : Memory.State}
    (hu : st.mem (c.qBase + qH) < c.n) :
    let u := st.mem (c.qBase + qH)
    let fwd := sweepFwdLoop ((c, (r, st.mem (csrFwdOffBase + (u + 1)))),
      (st.mem (csrFwdOffBase + u), (qT, cT)))
    let r1 := (Memory.spec 0).clientResult st fwd
    let st1 := (Memory.spec 0).clientState st fwd
    let rev := sweepRevLoop ((c, (r, st1.mem (csrRevOffBase c.n + (u + 1)))),
      (st1.mem (csrRevOffBase c.n + u), r1.2.1))
    (Memory.spec 0).clientState st (sweepBfsStep ((c, r), (qH, (qT, cT)))) =
      (Memory.spec 0).clientState st1 rev ∧
    (Memory.spec 0).clientResult st (sweepBfsStep ((c, r), (qH, (qT, cT)))) =
      (qH + 1, (((Memory.spec 0).clientResult st1 rev).2, r1.2.2)) ∧
    memoryCost (sweepBfsStep ((c, r), (qH, (qT, cT)))) st =
      5 + memoryCost fwd st + memoryCost rev st1 := by
  unfold sweepBfsStep; dsimp only
  rw [clientState_bind_read, clientResult_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, ite_eq_left hu,
    clientState_bind_read, clientState_bind_read, clientState_bind,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
    memoryCost_bind', memoryCost_pure]; exact ⟨rfl, rfl, by omega⟩

theorem sweepOuterStep_eval {c : SweepCtx} {r act qH qT cH cT : ℕ} {st : Memory.State} :
    let bfs := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, r) c.n (qH, (qT, cT))
    let r1 := (Memory.spec 0).clientResult st bfs
    let st1 := (Memory.spec 0).clientState st bfs
    let cand := sweepCandLoop ((c, (r, r1.2.2)), (cH, r1.2.1))
    let r2 := (Memory.spec 0).clientResult st1 cand
    let st2 := (Memory.spec 0).clientState st1 cand
    let d := (c, ((r, act), ((qH, qT), (cH, cT))))
    memoryCost (sweepOuterStep d) st =
      1 + memoryCost bfs st + 1 +
        (if st1.mem (c.layerBase + c.t) = 0 ∧ r < c.n then memoryCost cand st1 else 0) ∧
    (st1.mem (c.layerBase + c.t) = 0 ∧ r < c.n → r1.1 < r2.2 →
      (Memory.spec 0).clientResult st (sweepOuterStep d) =
        ((r + 1, 1), ((r1.1, r2.2), (r2.1, r1.2.2))) ∧
      (Memory.spec 0).clientState st (sweepOuterStep d) = st2) ∧
    (¬(st1.mem (c.layerBase + c.t) = 0 ∧ r < c.n) →
      (Memory.spec 0).clientResult st (sweepOuterStep d) =
        ((r, 0), ((r1.1, r1.2.1), (cH, r1.2.2))) ∧
      (Memory.spec 0).clientState st (sweepOuterStep d) = st1) := by
  unfold sweepOuterStep; dsimp only
  refine ⟨?_, fun hc hq => ?_, fun hc => ?_⟩
  · rw [memoryCost_bind', memoryCost_read, clientState_read,
      memoryCost_bind', memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs
    · rw [memoryCost_bind']; split_ifs <;> (rw [memoryCost_pure]; omega)
    · rw [memoryCost_pure]; omega
  · rw [clientResult_bind_read, clientResult_bind, clientResult_bind_read,
      clientState_bind_read, clientState_bind, clientState_bind_read,
      ite_eq_left hc, clientResult_bind, clientState_bind,
      ite_eq_left hq, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [clientResult_bind_read, clientResult_bind, clientResult_bind_read,
      clientState_bind_read, clientState_bind, clientState_bind_read,
      ite_eq_right hc, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem sweepProg_of_lt {c : SweepCtx} {st : Memory.State} (hst : c.s < c.n ∧ c.t < c.n) :
    let st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (c.layerBase + c.s) 1) c.qBase c.s, st.frontier⟩
    let loop := boundedWhile (fun _ a => a.1.2 ≠ 0) sweepOuterStep
      c (c.n + 1) ((1, 1), ((0, 1), (0, 0)))
    let r := (Memory.spec 0).clientResult st0 loop
    (Memory.spec 0).clientResult st (sweepProg c) = (if 0 < r.1.1 then r.1.1 - 1 else 0) ∧
    (Memory.spec 0).clientState st (sweepProg c) = (Memory.spec 0).clientState st0 loop ∧
    memoryCost (sweepProg c) st = 2 + memoryCost loop st0 := by
  dsimp only; unfold sweepProg
  rw [ite_eq_left hst, clientResult_bind_write, clientResult_bind_write, clientResult_bind,
    clientState_bind_write, clientState_bind_write, clientState_bind, memoryCost_bind',
    memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind']
  split_ifs <;> rw [clientResult_pure, clientState_pure, memoryCost_pure] <;>
    exact ⟨rfl, rfl, by dsimp only; omega⟩

theorem sweepStandaloneProg_run {n m sv tv w : ℕ} {st : Memory.State}
    (h1 : st.mem 1 = n) (h2 : st.mem 2 = m) (h3 : st.mem 3 = sv) (h4 : st.mem 4 = tv)
    (hfr : st.frontier = sweepStandaloneLayerBase n m) :
    let lb := sweepStandaloneLayerBase n m
    let c : SweepCtx := ⟨n, m, sv, tv, csrInputSatBase n m, lb, lb + n, lb + 2 * n + 1⟩
    let stA : Memory.State := ⟨st.mem, lb + (2 * n + m + 2)⟩
    (Memory.spec 0).clientResult st (sweepStandaloneProg ()) =
      (Memory.spec 0).clientResult stA (sweepProg c) ∧
    (Memory.spec 0).clientState st (sweepStandaloneProg ()) =
      (Memory.spec 0).clientState stA (sweepProg c) ∧
    memoryCost (sweepStandaloneProg ()) st = 5 + memoryCost (sweepProg c) stA ∧
    (Fits w (lb + (2 * n + m + 2)) → SweepLayout c stA.frontier → SweepCtxFits w c →
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st (sweepStandaloneProg ()))) := by
  unfold sweepStandaloneProg; dsimp only
  refine ⟨?_, ?_, ?_, fun hfitA hlay hfits => ?_⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, h1, h2, h3, h4]; unfold sweepStandaloneBody
    rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty, hfr]
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, h1, h2, h3, h4]; unfold sweepStandaloneBody
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty, hfr]
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, h1, h2, h3, h4]
    unfold sweepStandaloneBody
    rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, hfr]; omega
  · have h4_lt : 4 < st.frontier := by rw [hfr]; simp only [sweepLayout_addrs]; omega
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)))
    rw [h1, h2, h3, h4]; unfold sweepStandaloneBody
    refine validHistory_allocDirty_bind (by rw [hfr]; exact hfitA) ?_
    rw [hfr]; exact validHistory_sweepProg hlay hfits

end Papers.arxiv_2303_07290
