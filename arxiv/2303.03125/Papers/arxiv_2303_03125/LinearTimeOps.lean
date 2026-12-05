module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Tactic.Realize

/-!
# Section 4 Word RAM Layout and Primitive Data-Structure Operations

This module defines the Word RAM memory layout (`WramCtx`) and the primitive `Memory.Prog`
operations for the $O(m)$-time array-and-linked-list implementation in Section 4 of Liao–Lu
(`arXiv:2303.03125`, `main.tex:573-613`): `fillRange`, `insertHalfEdgeProg`, `initGraphProg`,
`findRootProg`, `unlinkHalfEdgeProg`, `adjUnlinkStep`, `adjUnlinkLoop`, and `addVertexProg`,
together with their exact-basis Word RAM realization certificates, admissibility (`ValidHistory`),
frame (`PreservesAt`), and `memoryCost` bounds.

## Main definitions

* `Papers.arxiv_2303_03125.WramCtx`: memory-layout context `(n, m, sb)` with `WordEncoding`.
* `Papers.arxiv_2303_03125.scratchSize`, `WramCtxFits`, `WramCtxReady`: scratch-space size
  `16 + 8 * n + 14 * m` and word-width/frontier preconditions.
* `Papers.arxiv_2303_03125.fillRange`, `insertHalfEdgeProg`, `initEdgeStep`, `initGraphProg`,
  `findRootProg`, `unlinkHalfEdgeProg`, `adjUnlinkStep`, `adjUnlinkLoop`, `addVertexProg`:
  primitive subroutines.
* `Papers.arxiv_2303_03125.AdjChainTerminates`, `AllAdjTerminate`, `StaticAddr`, `ImmutableAddr`:
  static adjacency-list termination and address-frame predicates.

## Main results

* `Papers.arxiv_2303_03125.initGraphProg_realizes`, `findRootProg_realizes`,
  `unlinkHalfEdgeProg_realizes`, `adjUnlinkLoop_realizes`, `addVertexProg_realizes`: exact-basis
  Word RAM realizations with zero residual local work.
* `Papers.arxiv_2303_03125.validHistory_initGraphProg`, `validHistory_findRootProg`,
  `validHistory_unlinkHalfEdgeProg`, `validHistory_addVertexProg`: memory-admissibility proofs.
-/

public section

namespace Papers.arxiv_2303_03125

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 1. Memory Layout and Context -/

/-- Memory-layout context for the Section 4 Word RAM algorithm: vertex count `n`, edge count `m`,
and base address `sb` of the allocated scratch block. -/
@[ext]
structure WramCtx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of undirected edges `m`. -/
  m : ℕ
  /-- Base address of the scratch block (`3 + 2 * m ≤ sb`). -/
  sb : ℕ

/-- Equivalence between `WramCtx` and its three `ℕ` fields for `WordEncoding`. -/
@[expose] def WramCtx.equiv : WramCtx ≃ ℕ × ℕ × ℕ where
  toFun c := (c.n, c.m, c.sb)
  invFun := fun (n, m, sb) => ⟨n, m, sb⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding WramCtx := .ofEquiv WramCtx.equiv

/-- Total scratch words allocated by `mlstProg`: a `16`-word header holding the `5` queue pointers
(padded so all small layout constants fit), `8` vertex arrays of size `n`, and `7` half-edge arrays
of size `2 * m`. -/
abbrev scratchSize (n m : ℕ) : ℕ := 16 + 8 * n + 14 * m

/-- Address of the first endpoint `u_e` of input edge `e` in `State.init` memory. -/
abbrev edgeUAddr (e : ℕ) : ℕ := 3 + 2 * e
/-- Address of the second endpoint `v_e` of input edge `e` in `State.init` memory. -/
abbrev edgeVAddr (e : ℕ) : ℕ := 4 + 2 * e

/-- Queue-pointer cell for `W2` head index. -/
abbrev w2HeadAddr (c : WramCtx) : ℕ := c.sb
/-- Queue-pointer cell for `W2` tail index. -/
abbrev w2TailAddr (c : WramCtx) : ℕ := c.sb + 1
/-- Queue-pointer cell for `W1` head index. -/
abbrev w1HeadAddr (c : WramCtx) : ℕ := c.sb + 2
/-- Queue-pointer cell for `W1` tail index. -/
abbrev w1TailAddr (c : WramCtx) : ℕ := c.sb + 3
/-- Stack-pointer cell for `W0` top index (length of `W0`). -/
abbrev w0TopAddr (c : WramCtx) : ℕ := c.sb + 4

/-- Output parent array `parent[v]` (`v < n`). -/
abbrev parentAddr (c : WramCtx) (v : ℕ) : ℕ := c.sb + 16 + v
/-- Membership flag `inT[v] ∈ {0, 1}` (`v < n`). -/
abbrev inTAddr (c : WramCtx) (v : ℕ) : ℕ := c.sb + 16 + c.n + v
/-- Static adjacency-list head `adjHead[v]` (`v < n`). -/
abbrev adjHeadAddr (c : WramCtx) (v : ℕ) : ℕ := c.sb + 16 + 2 * c.n + v
/-- Dynamic unspanned-neighbor doubly-linked list head `uHead[v]` (`v < n`). -/
abbrev uHeadAddr (c : WramCtx) (v : ℕ) : ℕ := c.sb + 16 + 3 * c.n + v
/-- Dynamic unspanned-neighbor count `uDeg[v]` (`v < n`). -/
abbrev uDegAddr (c : WramCtx) (v : ℕ) : ℕ := c.sb + 16 + 4 * c.n + v
/-- Array backing queue `W2` (`i < n`). -/
abbrev w2ArrAddr (c : WramCtx) (i : ℕ) : ℕ := c.sb + 16 + 5 * c.n + i
/-- Array backing queue `W1` (`i < n`). -/
abbrev w1ArrAddr (c : WramCtx) (i : ℕ) : ℕ := c.sb + 16 + 6 * c.n + i
/-- Array backing stack `W0` (`i < n`). -/
abbrev w0ArrAddr (c : WramCtx) (i : ℕ) : ℕ := c.sb + 16 + 7 * c.n + i

/-- Owner vertex `heOwner[h]` of half-edge `h` (`h < 2 * m`). -/
abbrev heOwnerAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + h
/-- Target vertex `heTarget[h]` of half-edge `h` (`h < 2 * m`). -/
abbrev heTargetAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 2 * c.m + h
/-- Twin half-edge `heTwin[h]` of half-edge `h` (`h < 2 * m`). -/
abbrev heTwinAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 4 * c.m + h
/-- Static adjacency-list next pointer `adjNext[h]` (`h < 2 * m`). -/
abbrev adjNextAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 6 * c.m + h
/-- Dynamic doubly-linked list previous pointer `uPrev[h]` (`h < 2 * m`). -/
abbrev uPrevAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 8 * c.m + h
/-- Dynamic doubly-linked list next pointer `uNext[h]` (`h < 2 * m`). -/
abbrev uNextAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 10 * c.m + h
/-- Dynamic membership flag `inU[h] ∈ {0, 1}` (`h < 2 * m`). -/
abbrev inUAddr (c : WramCtx) (h : ℕ) : ℕ := c.sb + 16 + 8 * c.n + 12 * c.m + h

/-- Layout and word-fit precondition for `WramCtx`. -/
abbrev WramCtxFits (w : ℕ) (c : WramCtx) : Prop :=
  3 + 2 * c.m ≤ c.sb ∧ Fits w (c.sb + scratchSize c.n c.m)

/-- Full memory-admissibility precondition for subroutines operating on `c`. -/
abbrev WramCtxReady (w : ℕ) (c : WramCtx) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ c.sb + scratchSize c.n c.m ≤ s.frontier ∧ WramCtxFits w c

/-- Exact offset identities for the scratch-block size and the `5` queue-header cells. -/
theorem headerAddr_offsets (c : WramCtx) :
    w2HeadAddr c = c.sb ∧
    w2TailAddr c = c.sb + 1 ∧
    w1HeadAddr c = c.sb + 2 ∧
    w1TailAddr c = c.sb + 3 ∧
    w0TopAddr c = c.sb + 4 ∧
    scratchSize c.n c.m = 16 + 8 * c.n + 14 * c.m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact offset identity for `scratchSize` on arbitrary dimensions `(n, m)`. -/
theorem scratchSize_eq_add (n m : ℕ) : scratchSize n m = 16 + 8 * n + 14 * m :=
  rfl

/-- Exact offset identities for the input edge-endpoint cells. -/
theorem edgeAddr_offsets (e : ℕ) : edgeUAddr e = 3 + 2 * e ∧ edgeVAddr e = 4 + 2 * e :=
  ⟨rfl, rfl⟩

/-- Exact offset identities for the `8` vertex-indexed arrays in scratch memory. -/
theorem vertexAddr_offsets (c : WramCtx) (v : ℕ) :
    parentAddr c v = c.sb + 16 + v ∧
    inTAddr c v = c.sb + 16 + c.n + v ∧
    adjHeadAddr c v = c.sb + 16 + 2 * c.n + v ∧
    uHeadAddr c v = c.sb + 16 + 3 * c.n + v ∧
    uDegAddr c v = c.sb + 16 + 4 * c.n + v ∧
    w2ArrAddr c v = c.sb + 16 + 5 * c.n + v ∧
    w1ArrAddr c v = c.sb + 16 + 6 * c.n + v ∧
    w0ArrAddr c v = c.sb + 16 + 7 * c.n + v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact offset identities for the `7` half-edge-indexed arrays in scratch memory. -/
theorem halfEdgeAddr_offsets (c : WramCtx) (h : ℕ) :
    heOwnerAddr c h = c.sb + 16 + 8 * c.n + h ∧
    heTargetAddr c h = c.sb + 16 + 8 * c.n + 2 * c.m + h ∧
    heTwinAddr c h = c.sb + 16 + 8 * c.n + 4 * c.m + h ∧
    adjNextAddr c h = c.sb + 16 + 8 * c.n + 6 * c.m + h ∧
    uPrevAddr c h = c.sb + 16 + 8 * c.n + 8 * c.m + h ∧
    uNextAddr c h = c.sb + 16 + 8 * c.n + 10 * c.m + h ∧
    inUAddr c h = c.sb + 16 + 8 * c.n + 12 * c.m + h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Characterization of `WramCtxFits w c`. -/
theorem wramCtxFits_iff (w : ℕ) (c : WramCtx) :
    WramCtxFits w c ↔ 3 + 2 * c.m ≤ c.sb ∧ Fits w (c.sb + (16 + 8 * c.n + 14 * c.m)) :=
  Iff.rfl

/-! ### 2. Primitive Range Fill -/

/-- One step of `fillRange`: write `val` at `base + idx`. -/
@[expose] def fillStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1.1 + d.2) d.1.2
  pure (d.2 + 1)

/-- Write `val` to the `len` consecutive cells `[base, base + len)`. -/
@[expose] def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1.1 + d.2)) (fun _ _ => 0) := by
  unfold fillRange
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, hfit⟩
  dsimp only [fillStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

theorem preservesAt_fillRange {a base val len : ℕ}
    (hout : a < base ∨ base + len ≤ a) : PreservesAt a (fillRange ((base, val), len)) := fun s => by
  unfold fillRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillStep (base, val) len 0)).mem a = s.mem a
  refine (iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ => ?_) ⟨Nat.zero_add _, rfl⟩).2
  unfold fillStep
  simp only [client_simps]
  exact ⟨by omega, (Function.update_of_ne (by omega) _ t.mem).trans hmem⟩

theorem fillRange_spec (base val len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    (∀ i < len, s'.mem (base + i) = val) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  refine ⟨fun i hi => ?_, fun a ha => preservesAt_fillRange ha s⟩
  unfold fillRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillStep (base, val) len 0)).mem (base + i) = val
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ ∀ j < idx, t.mem (base + j) = val)
    (fun rem idx t ⟨hsum, hprev⟩ => by
      unfold fillStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun j hj => ?_⟩
      rcases eq_or_ne j idx with rfl | hne
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact hprev j (by omega))
    (n := len) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact hinv.2 i (by omega)

theorem memoryCost_fillRange_le (base val len : ℕ) (s : Memory.State) :
    memoryCost (fillRange ((base, val), len)) s ≤ len := by
  unfold fillRange
  exact (memoryCost_bind_le (memoryCost_iterate_le_of fillStep 1 (base, val)
    (fun _ _ => le_rfl) len 0 s) fun _ t => (memoryCost_pure () t).le).trans (by omega)

theorem validHistory_fillRange {w : ℕ} (base val len : ℕ) {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hend : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((base, val), len))) := by
  unfold fillRange
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := fun t => Memory.WellFormed w t ∧ base + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hend⟩)
    (validHistory_pure _ _ _)
  · unfold fillStep
    exact validHistory_write_bind (by have := ht.2; dsimp only; omega) hval
      (validHistory_pure _ _ _)
  · unfold fillStep; simp only [client_simps]

/-! ### 3. Graph Initialization (`initGraphProg`) and Root Discovery (`findRootProg`) -/

/-- Insert half-edge `h` from `u` to `v` with twin `tw` into static `adj[u]` and dynamic `U[u]`. -/
@[expose] def insertHalfEdgeProg (d : WramCtx × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog Unit := do
  let (c, ((h, u), (v, tw))) := d
  let nil := 2 * c.m
  if h < nil ∧ u < c.n ∧ v < c.n ∧ tw < nil then
    Memory.write (heOwnerAddr c h) u
    Memory.write (heTargetAddr c h) v
    Memory.write (heTwinAddr c h) tw
    let oldAdj ← Memory.read (adjHeadAddr c u)
    Memory.write (adjNextAddr c h) oldAdj
    Memory.write (adjHeadAddr c u) h
    let oldU ← Memory.read (uHeadAddr c u)
    Memory.write (uPrevAddr c h) nil
    Memory.write (uNextAddr c h) oldU
    let _ ← (if oldU < nil then Memory.write (uPrevAddr c oldU) h else pure ())
    Memory.write (uHeadAddr c u) h
    Memory.write (inUAddr c h) 1
    let deg ← Memory.read (uDegAddr c u)
    if deg < nil then
      Memory.write (uDegAddr c u) (deg + 1)
    else
      pure ()
  else
    pure ()

theorem insertHalfEdgeProg_realizes :
    Realizes .exact insertHalfEdgeProg
      (WordEncoding.encode (α := WramCtx × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WramCtxFits w d.1) (fun _ _ => 0) := by
  unfold insertHalfEdgeProg
  realize
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    exact h.2.of_le (by omega)

theorem memoryCost_insertHalfEdgeProg_le (d : WramCtx × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (insertHalfEdgeProg d) s ≤ 15 := by
  rcases d with ⟨c, ⟨h, u⟩, ⟨v, tw⟩⟩
  unfold insertHalfEdgeProg
  dsimp only
  split_ifs
  · refine memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
      memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
      memoryCost_write_bind_le fun _ _ =>
      (memoryCost_bind_le (memoryCost_ite_le (memoryCost_write _ _ _).le
        ((memoryCost_pure () _).le.trans (by omega))) fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (memoryCost_write _ _ _).le
          ((memoryCost_pure () _).le.trans (by omega))).trans (by omega)
  · simp

theorem validHistory_insertHalfEdgeProg {w : ℕ} {d : WramCtx × ((ℕ × ℕ) × (ℕ × ℕ))}
    {s : Memory.State} (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (insertHalfEdgeProg d)) := by
  rcases d with ⟨c, ⟨h, u⟩, ⟨v, tw⟩⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  dsimp only [scratchSize] at hfr hfit
  unfold insertHalfEdgeProg
  dsimp only
  refine validHistory_ite (fun ⟨hh, hu, hv, htw⟩ => ?_) (fun _ => validHistory_pure _ _ _)
  have hf_u : Fits w u := hfit.of_le (by omega)
  have hf_v : Fits w v := hfit.of_le (by omega)
  have hf_h : Fits w h := hfit.of_le (by omega)
  have hf_tw : Fits w tw := hfit.of_le (by omega)
  have hf_nil : Fits w (2 * c.m) := hfit.of_le (by omega)
  have hf_1 : Fits w 1 := hfit.of_le (by omega)
  have hwf_st : ∀ (m : ℕ → ℕ), Memory.WellFormed w ⟨m, s.frontier⟩ →
      ∀ (a val : ℕ), a < s.frontier → Fits w val →
      Memory.WellFormed w ⟨Function.update m a val, s.frontier⟩ :=
    fun _ hm a val ha hval => hm.step (o := .write a val) ⟨ha, hval⟩
  have hwf1 := hwf_st s.mem hwf (heOwnerAddr c h) u (by dsimp only [heOwnerAddr]; omega) hf_u
  have hwf2 := hwf_st _ hwf1 (heTargetAddr c h) v (by dsimp only [heTargetAddr]; omega) hf_v
  have hwf3 := hwf_st _ hwf2 (heTwinAddr c h) tw (by dsimp only [heTwinAddr]; omega) hf_tw
  have hf_oldAdj := hwf3.mem_fits (adjHeadAddr c u)
  have hwf4 := hwf_st _ hwf3 (adjNextAddr c h) _ (by dsimp only [adjNextAddr]; omega) hf_oldAdj
  have hwf5 := hwf_st _ hwf4 (adjHeadAddr c u) h (by dsimp only [adjHeadAddr]; omega) hf_h
  have hf_oldU := hwf5.mem_fits (uHeadAddr c u)
  have hwf6 := hwf_st _ hwf5 (uPrevAddr c h) (2 * c.m) (by dsimp only [uPrevAddr]; omega) hf_nil
  have hwf7 := hwf_st _ hwf6 (uNextAddr c h) _ (by dsimp only [uNextAddr]; omega) hf_oldU
  have hbind : ∀ {α β : Type} {t : Memory.State} {p : Memory.Prog α} {q : α → Memory.Prog β},
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) →
      (t.frontier ≤ ((Memory.spec 0).clientState t p).frontier →
        (Memory.spec w).ValidHistory ((Memory.spec 0).clientState t p)
          ((Memory.spec w).clientHistory ((Memory.spec 0).clientState t p)
            (q ((Memory.spec 0).clientResult t p)))) →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (p >>= q)) :=
    fun hp hq => validHistory_bind_step hp (hq (Memory.frontier_le_clientState (w := 0) _ _))
  refine validHistory_write_bind (by dsimp only [heOwnerAddr]; omega) hf_u <|
    validHistory_write_bind (by dsimp only [heTargetAddr]; omega) hf_v <|
    validHistory_write_bind (by dsimp only [heTwinAddr]; omega) hf_tw <|
    validHistory_read_bind (by dsimp only [adjHeadAddr]; omega) <|
    validHistory_write_bind (by dsimp only [adjNextAddr]; omega) hf_oldAdj <|
    validHistory_write_bind (by dsimp only [adjHeadAddr]; omega) hf_h <|
    validHistory_read_bind (by dsimp only [uHeadAddr]; omega) <|
    validHistory_write_bind (by dsimp only [uPrevAddr]; omega) hf_nil <|
    validHistory_write_bind (by dsimp only [uNextAddr]; omega) hf_oldU <|
    hbind (validHistory_ite
      (fun hold => validHistory_write (by dsimp only [uPrevAddr] at hold ⊢; omega) hf_h)
      (fun _ => validHistory_pure _ _ _)) fun hfr' =>
    validHistory_write_bind (by dsimp only [uHeadAddr] at hfr' ⊢; omega) hf_h <|
    validHistory_write_bind (by dsimp only [inUAddr] at hfr' ⊢; omega) hf_1 <|
    validHistory_read_bind (by dsimp only [uDegAddr] at hfr' ⊢; omega) <|
    validHistory_ite (fun hdeg => validHistory_write (by dsimp only [uDegAddr] at hfr' ⊢; omega)
      (hfit.of_le (by omega))) (fun _ => validHistory_pure _ _ _)

/-- One iteration of the edge-insertion loop: read edge `e = (u, v)` and insert both half-edges. -/
@[expose] def initEdgeStep (d : WramCtx × ℕ) : Memory.Prog ℕ := do
  let (c, e) := d
  let u ← Memory.read (edgeUAddr e)
  let v ← Memory.read (edgeVAddr e)
  if e < c.m ∧ u < c.n ∧ v < c.n then
    insertHalfEdgeProg (c, ((2 * e, u), (v, 2 * e + 1)))
    insertHalfEdgeProg (c, ((2 * e + 1, v), (u, 2 * e)))
    pure (e + 1)
  else
    pure (e + 1)

theorem initEdgeStep_realizes :
    Realizes .exact initEdgeStep (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => WramCtxFits w d.1 ∧ d.2 < d.1.m) (fun _ _ => 0) := by
  unfold initEdgeStep
  realize [insertHalfEdgeProg_realizes]
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    first | exact h.1 | exact h.1.2.of_le (by omega)

theorem memoryCost_initEdgeStep_le (d : WramCtx × ℕ) (s : Memory.State) :
    memoryCost (initEdgeStep d) s ≤ 32 := by
  rcases d with ⟨c, e⟩
  unfold initEdgeStep
  dsimp only
  refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ => ?_
  refine (memoryCost_ite_le (k := 30) ?_ ((memoryCost_pure _ _).le.trans (Nat.zero_le 30))).trans
    (by omega)
  exact (memoryCost_bind_le (memoryCost_insertHalfEdgeProg_le _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_insertHalfEdgeProg_le _ _) fun _ _ =>
    (memoryCost_pure _ _).le).trans (by omega)

theorem validHistory_initEdgeStep {w : ℕ} {d : WramCtx × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) (he : d.2 < d.1.m) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (initEdgeStep d)) := by
  rcases d with ⟨c, e⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  unfold initEdgeStep
  dsimp only [scratchSize, edgeUAddr, edgeVAddr] at hfr hfit he ⊢
  refine validHistory_read_bind (by omega) <| validHistory_read_bind (by omega) <|
    validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  have h1 := validHistory_insertHalfEdgeProg (d := (c, ((2 * e, s.mem (edgeUAddr e)),
    (s.mem (edgeVAddr e), 2 * e + 1)))) ⟨hwf, hfr, hsb, hfit⟩
  refine validHistory_bind_step h1 ?_
  have hr1 : WramCtxReady w c _ :=
    ⟨wellFormed_clientState hwf h1,
      hfr.trans (Memory.frontier_le_clientState (w := 0) _ _), hsb, hfit⟩
  exact validHistory_bind_step (validHistory_insertHalfEdgeProg hr1) (validHistory_pure _ _ _)

/-- Initialize all scratch arrays and populate static `adj` and dynamic `U` lists from input. -/
@[expose] def initGraphProg (c : WramCtx) : Memory.Prog Unit := do
  fillRange ((c.sb, 0), 5)
  fillRange ((parentAddr c 0, 0), c.n)
  fillRange ((inTAddr c 0, 0), c.n)
  fillRange ((adjHeadAddr c 0, 2 * c.m), c.n)
  fillRange ((uHeadAddr c 0, 2 * c.m), c.n)
  fillRange ((uDegAddr c 0, 0), c.n)
  let _ ← iterate initEdgeStep c c.m 0
  pure ()

theorem initGraphProg_realizes :
    Realizes .exact initGraphProg (WordEncoding.encode (α := WramCtx))
      (WordEncoding.encode (α := Unit))
      (fun w c _ => WramCtxFits w c) (fun _ _ => 0) := by
  unfold initGraphProg
  realize [fillRange_realizes, initEdgeStep_realizes]
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    try exact h.2.of_le (by omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (idx : ℕ) _ => idx + rem = d.m ∧ WramCtxFits w d) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  refine ⟨⟨hfit, by dsimp only; omega⟩, ?_, hfit⟩
  unfold initEdgeStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite]
  split_ifs
  · rw [clientResult_bind, clientResult_bind, clientResult_pure]; omega
  · rw [clientResult_pure]; omega

theorem memoryCost_initGraphProg_le (c : WramCtx) (s : Memory.State) :
    memoryCost (initGraphProg c) s ≤ 5 + 5 * c.n + 32 * c.m := by
  unfold initGraphProg
  refine (memoryCost_bind_le (memoryCost_fillRange_le _ _ _ s) fun _ _ =>
    memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_fillRange_le _ _ _ _) fun _ _ =>
    memoryCost_bind_le (memoryCost_iterate_le_of initEdgeStep 32 c
      (fun _ _ => memoryCost_initEdgeStep_le _ _) c.m 0 _) fun _ _ =>
    (memoryCost_pure () _).le).trans (by omega)

theorem validHistory_initGraphProg {w : ℕ} {c : WramCtx} {s : Memory.State}
    (hr : WramCtxReady w c s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (initGraphProg c)) := by
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  have hinv0 : (fun t : Memory.State =>
      Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) s := ⟨hwf, hfr⟩
  unfold initGraphProg
  have h1 := validHistory_fillRange c.sb 0 5 hinv0.1
    (by have := hinv0.2; dsimp only [scratchSize] at this; omega) (fits_zero w)
  refine validHistory_bind_step h1 ?_
  have hinv1 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv0 h1
  have h2 := validHistory_fillRange (parentAddr c 0) 0 c.n hinv1.1
    (by have := hinv1.2; dsimp only [scratchSize, parentAddr] at this ⊢; omega) (fits_zero w)
  refine validHistory_bind_step h2 ?_
  have hinv2 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv1 h2
  have h3 := validHistory_fillRange (inTAddr c 0) 0 c.n hinv2.1
    (by have := hinv2.2; dsimp only [scratchSize, inTAddr] at this ⊢; omega) (fits_zero w)
  refine validHistory_bind_step h3 ?_
  have hinv3 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv2 h3
  have h4 := validHistory_fillRange (adjHeadAddr c 0) (2 * c.m) c.n hinv3.1
    (by have := hinv3.2; dsimp only [scratchSize, adjHeadAddr] at this ⊢; omega)
    (hfit.of_le (by dsimp only [scratchSize]; omega))
  refine validHistory_bind_step h4 ?_
  have hinv4 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv3 h4
  have h5 := validHistory_fillRange (uHeadAddr c 0) (2 * c.m) c.n hinv4.1
    (by have := hinv4.2; dsimp only [scratchSize, uHeadAddr] at this ⊢; omega)
    (hfit.of_le (by dsimp only [scratchSize]; omega))
  refine validHistory_bind_step h5 ?_
  have hinv5 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv4 h5
  have h6 := validHistory_fillRange (uDegAddr c 0) 0 c.n hinv5.1
    (by have := hinv5.2; dsimp only [scratchSize, uDegAddr] at this ⊢; omega) (fits_zero w)
  refine validHistory_bind_step h6 ?_
  have hinv6 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv5 h6
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier)
      c.m 0 (fun idx hidx t ht =>
        ⟨validHistory_initEdgeStep ⟨ht.1, ht.2, hsb, hfit⟩ (by omega : idx < c.m), ?_⟩)
      hinv6)
    (validHistory_pure _ _ _)
  unfold initEdgeStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite]
  split_ifs
  · rw [clientResult_bind, clientResult_bind, clientResult_pure]
  · rw [clientResult_pure]

/-- One step of `findRootProg`: inspect vertex `v` and record the first vertex with `uDeg ≥ 2`. -/
@[expose] def findRootStep (d : WramCtx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (v, best)) := d
  let _ ← Memory.read 0
  if v < c.n then
    let deg ← Memory.read (uDegAddr c v)
    if 2 ≤ deg ∧ best = c.n then
      pure (v + 1, v)
    else
      pure (v + 1, best)
  else
    pure (v + 1, best)

/-- Scan `0 .. n - 1` and return the smallest vertex `v` with `uDeg[v] ≥ 2`, or `n` if none. -/
@[expose] def findRootProg (c : WramCtx) : Memory.Prog ℕ := do
  let r ← iterate findRootStep c c.n (0, c.n)
  pure r.2

theorem findRootStep_realizes :
    Realizes .exact findRootStep (WordEncoding.encode (α := WramCtx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => WramCtxFits w d.1 ∧ d.2.1 < d.1.n) (fun _ _ => 0) := by
  unfold findRootStep
  realize
  all_goals
    rcases d with ⟨c, v, best⟩
    dsimp only [WramCtxFits, scratchSize, uDegAddr] at *
    exact h.1.2.of_le (by omega)

theorem findRootProg_realizes :
    Realizes .exact findRootProg (WordEncoding.encode (α := WramCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => WramCtxFits w c) (fun _ _ => 0) := by
  unfold findRootProg
  realize [findRootStep_realizes]
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (vb : ℕ × ℕ) _ => vb.1 + rem = d.n ∧ WramCtxFits w d) ?_ ⟨Nat.zero_add _, h⟩
  intro rem vb t ⟨hsum, hfit⟩
  refine ⟨⟨hfit, by dsimp only; omega⟩, ?_, hfit⟩
  unfold findRootStep
  dsimp only
  rw [clientResult_bind_read, prog_clientResult_ite]
  split_ifs
  · rw [clientResult_bind_read, prog_clientResult_ite]
    split_ifs <;> rw [clientResult_pure] <;> dsimp only <;> omega
  · rw [clientResult_pure]; dsimp only; omega

theorem memoryCost_findRootProg_le (c : WramCtx) (s : Memory.State) :
    memoryCost (findRootProg c) s ≤ 2 * c.n := by
  unfold findRootProg
  have hstep : ∀ (vb : ℕ × ℕ) (t : Memory.State), memoryCost (findRootStep (c, vb)) t ≤ 2 := by
    intro vb t
    unfold findRootStep
    dsimp only
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
      (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (memoryCost_pure _ _).le
        (memoryCost_pure _ _).le) ((memoryCost_pure _ _).le.trans (by omega))
  exact (memoryCost_bind_le (memoryCost_iterate_le_of findRootStep 2 c hstep c.n (0, c.n) s)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

theorem clientState_findRootProg (c : WramCtx) (s : Memory.State) :
    (Memory.spec 0).clientState s (findRootProg c) = s := by
  unfold findRootProg
  rw [clientState_bind, clientState_iterate_eq_of findRootStep c (fun vb t => by
    unfold findRootStep
    dsimp only
    rw [clientState_bind_read, prog_clientState_ite]
    split_ifs
    · rw [clientState_bind_read, prog_clientState_ite]; split_ifs <;> rfl
    · rfl), clientState_pure]

theorem validHistory_findRootProg {w : ℕ} {c : WramCtx} {s : Memory.State}
    (hr : WramCtxReady w c s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (findRootProg c)) := by
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  unfold findRootProg
  refine validHistory_bind_step
    (validHistory_iterate_inv
      (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier)
      findRootStep c (fun vb t ht => ?_) c.n (0, c.n) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  unfold findRootStep
  dsimp only
  have htf := ht.2
  dsimp only [scratchSize] at htf
  refine validHistory_read_bind (by omega) <|
    validHistory_ite (fun hv => validHistory_read_bind (by dsimp only [uDegAddr]; omega) <|
      validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
      (fun _ => validHistory_pure _ _ _)

/-! ### 4. Dynamic Unlink (`unlinkHalfEdgeProg`) and Vertex Addition (`addVertexProg`) -/

/-- Remove half-edge `h` from its owner's doubly-linked unspanned-neighbor list `U` in `O(1)` time.
-/
@[expose] def unlinkHalfEdgeProg (d : WramCtx × ℕ) : Memory.Prog Unit := do
  let (c, h) := d
  let nil := 2 * c.m
  if h < nil then
    let flag ← Memory.read (inUAddr c h)
    if flag = 1 then
      Memory.write (inUAddr c h) 0
      let w ← Memory.read (heOwnerAddr c h)
      let pr ← Memory.read (uPrevAddr c h)
      let nx ← Memory.read (uNextAddr c h)
      let _ ← (if pr < nil then
          Memory.write (uNextAddr c pr) nx
        else if w < c.n then
          Memory.write (uHeadAddr c w) nx
        else pure ())
      let _ ← (if nx < nil then Memory.write (uPrevAddr c nx) pr else pure ())
      if w < c.n then
        let deg ← Memory.read (uDegAddr c w)
        if 0 < deg then
          Memory.write (uDegAddr c w) (deg - 1)
        else
          pure ()
      else
        pure ()
    else
      pure ()
  else
    pure ()

theorem unlinkHalfEdgeProg_realizes :
    Realizes .exact unlinkHalfEdgeProg (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WramCtxFits w d.1) (fun _ _ => 0) := by
  unfold unlinkHalfEdgeProg
  realize
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    first | exact h.2.of_le (by omega) | omega

theorem memoryCost_unlinkHalfEdgeProg_le (d : WramCtx × ℕ) (s : Memory.State) :
    memoryCost (unlinkHalfEdgeProg d) s ≤ 11 := by
  rcases d with ⟨c, h⟩
  unfold unlinkHalfEdgeProg
  dsimp only
  refine (memoryCost_ite_le (k := 11) ?_ ((memoryCost_pure () _).le.trans (Nat.zero_le 11))).trans
    le_rfl
  refine memoryCost_read_bind_le fun _ _ =>
    memoryCost_ite_le (k := 10) ?_ ((memoryCost_pure () _).le.trans (Nat.zero_le 10))
  refine memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
    memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ => ?_
  refine (memoryCost_bind_le (memoryCost_ite_le (k := 1) (memoryCost_write _ _ _).le
      (memoryCost_ite_le (k := 1) (memoryCost_write _ _ _).le
        ((memoryCost_pure () _).le.trans (Nat.zero_le 1)))) fun _ _ =>
    memoryCost_bind_le (memoryCost_ite_le (k := 1) (memoryCost_write _ _ _).le
      ((memoryCost_pure () _).le.trans (Nat.zero_le 1))) fun _ _ =>
    memoryCost_ite_le (k := 2) (memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 1) (memoryCost_write _ _ _).le
        ((memoryCost_pure () _).le.trans (Nat.zero_le 1)))
      ((memoryCost_pure () _).le.trans (Nat.zero_le 2))).trans (by omega)

theorem validHistory_unlinkHalfEdgeProg {w : ℕ} {d : WramCtx × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (unlinkHalfEdgeProg d)) := by
  rcases d with ⟨c, h⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  unfold unlinkHalfEdgeProg
  dsimp only
  refine validHistory_ite (fun hh => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by dsimp only [scratchSize, inUAddr] at hfr ⊢; omega) <|
    validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  have hinv1 : Memory.WellFormed w ⟨Function.update s.mem (inUAddr c h) 0, s.frontier⟩ ∧
      c.sb + scratchSize c.n c.m ≤
        (⟨Function.update s.mem (inUAddr c h) 0, s.frontier⟩ : Memory.State).frontier :=
    ⟨hwf.step (o := .write _ _)
      ⟨by dsimp only [scratchSize, inUAddr] at hfr ⊢; omega, fits_zero w⟩, hfr⟩
  refine validHistory_write_bind (by dsimp only [scratchSize, inUAddr] at hfr ⊢; omega)
    (fits_zero w) <|
    validHistory_read_bind (by dsimp only [scratchSize, heOwnerAddr] at hfr ⊢; omega) <|
    validHistory_read_bind (by dsimp only [scratchSize, uPrevAddr] at hfr ⊢; omega) <|
    validHistory_read_bind (by dsimp only [scratchSize, uNextAddr] at hfr ⊢; omega) ?_
  have hpr_fit : Fits w (Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h)) :=
    hinv1.1.mem_fits _
  have hnx_fit : Fits w (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h)) :=
    hinv1.1.mem_fits _
  let s1 : Memory.State := ⟨Function.update s.mem (inUAddr c h) 0, s.frontier⟩
  let p1 : Memory.Prog Unit :=
    if Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h) < 2 * c.m then
      Memory.write (uNextAddr c (Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h)))
        (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h))
    else if Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h) < c.n then
      Memory.write (uHeadAddr c (Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h)))
        (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h))
    else pure ()
  have hstep1 : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 p1) :=
    validHistory_ite
      (fun hpr => validHistory_write (by dsimp only [s1, scratchSize, uNextAddr] at hfr ⊢; omega)
        hnx_fit)
      fun _ => validHistory_ite
        (fun hw => validHistory_write (by dsimp only [s1, scratchSize, uHeadAddr] at hfr ⊢; omega)
          hnx_fit)
        fun _ => validHistory_pure _ _ _
  refine validHistory_bind_step hstep1 ?_
  have hinv2 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv1 hstep1
  let s2 : Memory.State := (Memory.spec 0).clientState s1 p1
  let p2 : Memory.Prog Unit :=
    if Function.update s.mem (inUAddr c h) 0 (uNextAddr c h) < 2 * c.m then
      Memory.write (uPrevAddr c (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h)))
        (Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h))
    else pure ()
  have hstep2 : (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 p2) :=
    validHistory_ite
      (fun hnx => validHistory_write
        (by have := hinv2.2; dsimp only [s1, s2, p1, scratchSize, uPrevAddr] at this hnx ⊢; omega)
        hpr_fit)
      fun _ => validHistory_pure _ _ _
  refine validHistory_bind_step hstep2 ?_
  have hinv3 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv2 hstep2
  refine validHistory_ite
    (fun hw => validHistory_read_bind
      (by
        have := hinv3.2
        dsimp only [s1, s2, p1, p2, scratchSize, uDegAddr] at this hw ⊢
        omega) <|
      validHistory_ite
        (fun hdeg => validHistory_write
          (by
            have := hinv3.2
            dsimp only [s1, s2, p1, p2, scratchSize, uDegAddr] at this hw ⊢
            omega)
          ((hinv3.1.mem_fits _).of_le (Nat.sub_le _ _)))
        (fun _ => validHistory_pure _ _ _))
    (fun _ => validHistory_pure _ _ _)

/-- Static addresses that `unlinkHalfEdgeProg` never modifies (anything outside `uHead`, `uDeg`,
`uPrev`, `uNext`, `inU`). -/
abbrev StaticAddr (c : WramCtx) (a : ℕ) : Prop :=
  a < uHeadAddr c 0 ∨
    (w2ArrAddr c 0 ≤ a ∧ a < uPrevAddr c 0) ∨
    c.sb + scratchSize c.n c.m ≤ a

theorem preservesAt_unlinkHalfEdgeProg {a : ℕ} {c : WramCtx} {h : ℕ} (ha : StaticAddr c a) :
    PreservesAt a (unlinkHalfEdgeProg (c, h)) := fun s => by
  unfold unlinkHalfEdgeProg
  dsimp only [StaticAddr, scratchSize, uHeadAddr, w2ArrAddr, uPrevAddr] at ha ⊢
  rw [prog_clientState_ite]
  split_ifs with hh
  · rw [clientState_bind_read, prog_clientState_ite]
    split_ifs with hf
    · rw [clientState_bind_write, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, clientState_bind, clientState_bind]
      have hne_inU : a ≠ inUAddr c h := by
        dsimp only [inUAddr]; rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega
      have h1 : ∀ t : Memory.State,
          ((Memory.spec 0).clientState t
            (if Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h) < 2 * c.m then
              Memory.write (uNextAddr c (Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h)))
                (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h))
            else if Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h) < c.n then
              Memory.write (uHeadAddr c (Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h)))
                (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h))
            else pure ())).mem a = t.mem a := by
        intro t
        rw [prog_clientState_ite]
        split_ifs with hpr hw
        · exact Function.update_of_ne
            (by dsimp only [uNextAddr]; rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega) _ _
        · exact Function.update_of_ne
            (by dsimp only [uHeadAddr]; rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega) _ _
        · rfl
      have h2 : ∀ t : Memory.State,
          ((Memory.spec 0).clientState t
            (if Function.update s.mem (inUAddr c h) 0 (uNextAddr c h) < 2 * c.m then
              Memory.write (uPrevAddr c (Function.update s.mem (inUAddr c h) 0 (uNextAddr c h)))
                (Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h))
            else pure ())).mem a = t.mem a := by
        intro t
        rw [prog_clientState_ite]
        split_ifs with hnx
        · exact Function.update_of_ne
            (by dsimp only [uPrevAddr]; rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega) _ _
        · rfl
      have h3 : ∀ t : Memory.State,
          ((Memory.spec 0).clientState t
            (if Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h) < c.n then do
              let deg ← Memory.read
                (uDegAddr c (Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h)))
              if 0 < deg then
                Memory.write
                  (uDegAddr c (Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h))) (deg - 1)
              else pure ()
            else pure ())).mem a = t.mem a := by
        intro t
        rw [prog_clientState_ite]
        split_ifs with hw
        · rw [clientState_bind_read, prog_clientState_ite]
          split_ifs
          · exact Function.update_of_ne
              (by dsimp only [uDegAddr]; rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega) _ _
          · rfl
        · rfl
      rw [h3, h2, h1]
      exact Function.update_of_ne hne_inU _ _
    · rfl
  · rfl

/-- One step traversing a vertex's static adjacency list and unlinking each twin half-edge. -/
@[expose] def adjUnlinkStep (d : WramCtx × ℕ) : Memory.Prog ℕ := do
  let (c, cur) := d
  let nil := 2 * c.m
  if cur < nil then
    let tw ← Memory.read (heTwinAddr c cur)
    unlinkHalfEdgeProg (c, tw)
    Memory.read (adjNextAddr c cur)
  else
    let _ ← Memory.read 0
    pure nil

theorem one_le_memoryCost_adjUnlinkStep (d : WramCtx × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (adjUnlinkStep d) s := by
  rcases d with ⟨c, cur⟩
  unfold adjUnlinkStep
  dsimp only
  rw [memoryCost_ite]
  split_ifs
  · rw [memoryCost_bind']; simp
  · rw [memoryCost_bind']; simp

theorem memoryCost_adjUnlinkStep_le (d : WramCtx × ℕ) (s : Memory.State) :
    memoryCost (adjUnlinkStep d) s ≤ 13 := by
  rcases d with ⟨c, cur⟩
  unfold adjUnlinkStep
  dsimp only
  refine memoryCost_ite_le ?_ ?_
  · refine memoryCost_read_bind_le fun _ _ =>
      (memoryCost_bind_le (memoryCost_unlinkHalfEdgeProg_le _ _) fun _ _ =>
        (memoryCost_read _ _).le).trans (by omega)
  · exact memoryCost_read_bind_le fun _ _ => (memoryCost_pure _ _).le.trans (by omega)

theorem adjUnlinkStep_realizes :
    Realizes .exact adjUnlinkStep (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => WramCtxFits w d.1) (fun _ _ => 0) := by
  unfold adjUnlinkStep
  realize [unlinkHalfEdgeProg_realizes]
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    first | exact h | exact h.2.of_le (by omega)

theorem validHistory_adjUnlinkStep {w : ℕ} {d : WramCtx × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (adjUnlinkStep d)) := by
  rcases d with ⟨c, cur⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  have hinv0 : Memory.WellFormed w s ∧ c.sb + scratchSize c.n c.m ≤ s.frontier := ⟨hwf, hfr⟩
  unfold adjUnlinkStep
  dsimp only
  refine validHistory_ite (fun hcur => ?_)
    (fun _ => validHistory_read_bind
      (by have := hinv0.2; dsimp only [scratchSize] at this; omega) (validHistory_pure _ _ _))
  refine validHistory_read_bind
    (by have := hinv0.2; dsimp only [scratchSize, heTwinAddr] at this ⊢; omega) ?_
  have hu := validHistory_unlinkHalfEdgeProg (d := (c, s.mem (heTwinAddr c cur)))
    ⟨hinv0.1, hinv0.2, hsb, hfit⟩
  refine validHistory_bind_step hu ?_
  have hinv1 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv0 hu
  exact validHistory_read
    (by have := hinv1.2; dsimp only [scratchSize, adjNextAddr] at this ⊢; omega)

theorem preservesAt_adjUnlinkStep {a : ℕ} {c : WramCtx} {cur : ℕ} (ha : StaticAddr c a) :
    PreservesAt a (adjUnlinkStep (c, cur)) := fun s => by
  unfold adjUnlinkStep
  dsimp only
  rw [prog_clientState_ite]
  split_ifs
  · rw [clientState_bind_read, clientState_bind, clientState_read]
    exact preservesAt_unlinkHalfEdgeProg ha s
  · rw [clientState_bind_read, clientState_pure]

/-- Following `adjNext` from `cur` terminates (`≥ 2 * c.m`) within `k` steps. -/
@[expose] def AdjChainTerminates (c : WramCtx) (s : Memory.State) : ℕ → ℕ → Prop
  | 0, cur => ¬(cur < 2 * c.m)
  | k + 1, cur => cur < 2 * c.m → AdjChainTerminates c s k (s.mem (adjNextAddr c cur))

/-- Every vertex's static adjacency list terminates within `2 * c.m` steps. -/
abbrev AllAdjTerminate (c : WramCtx) (s : Memory.State) : Prop :=
  ∀ v < c.n, AdjChainTerminates c s (2 * c.m) (s.mem (adjHeadAddr c v))

theorem adjChainTerminates_congr {c : WramCtx} {s s' : Memory.State}
    (h : ∀ h < 2 * c.m, s'.mem (adjNextAddr c h) = s.mem (adjNextAddr c h)) :
    ∀ k cur, AdjChainTerminates c s k cur → AdjChainTerminates c s' k cur
  | 0, _, hk => hk
  | k + 1, cur, hk => fun hcur => by
    rw [h cur hcur]
    exact adjChainTerminates_congr h k _ (hk hcur)

theorem allAdjTerminate_congr {c : WramCtx} {s s' : Memory.State}
    (hhead : ∀ v < c.n, s'.mem (adjHeadAddr c v) = s.mem (adjHeadAddr c v))
    (hnext : ∀ h < 2 * c.m, s'.mem (adjNextAddr c h) = s.mem (adjNextAddr c h))
    (hall : AllAdjTerminate c s) : AllAdjTerminate c s' := fun v hv => by
  rw [hhead v hv]
  exact adjChainTerminates_congr hnext (2 * c.m) _ (hall v hv)

private theorem whileSafe_adjUnlink {w : ℕ} {c : WramCtx} {s : Memory.State}
    (hfit : WramCtxFits w c) :
    ∀ k cur, AdjChainTerminates c s k cur →
      whileSafe (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m) adjUnlinkStep
        (fun w _ _ => WramCtxFits w c) w c k cur s
  | 0, _, hk => hk
  | k + 1, cur, hk => by
    unfold whileSafe
    split_ifs with hcur
    · refine ⟨hfit, ?_⟩
      have hres : (Memory.spec 0).clientResult s (adjUnlinkStep (c, cur)) =
          s.mem (adjNextAddr c cur) := by
        unfold adjUnlinkStep
        dsimp only
        rw [ite_eq_left hcur, clientResult_bind_read, clientResult_bind, clientResult_read]
        exact preservesAt_unlinkHalfEdgeProg
          (Or.inr (Or.inl ⟨by dsimp only [w2ArrAddr, adjNextAddr]; omega,
            by dsimp only [adjNextAddr, uPrevAddr]; omega⟩)) s
      rw [hres]
      have hnext : ∀ h < 2 * c.m,
          ((Memory.spec 0).clientState s (adjUnlinkStep (c, cur))).mem (adjNextAddr c h) =
            s.mem (adjNextAddr c h) := fun h hh =>
        preservesAt_adjUnlinkStep
          (Or.inr (Or.inl ⟨by dsimp only [w2ArrAddr, adjNextAddr]; omega,
            by dsimp only [adjNextAddr, uPrevAddr]; omega⟩)) s
      exact whileSafe_adjUnlink hfit k _ (adjChainTerminates_congr hnext k _ (hk hcur))

/-- Standalone adjacency-list unlink loop starting at half-edge `head`. -/
@[expose] def adjUnlinkLoop (d : WramCtx × ℕ) : Memory.Prog Unit := do
  let (c, head) := d
  let _ ← boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
    adjUnlinkStep c (2 * c.m) head
  pure ()

theorem adjUnlinkLoop_realizes :
    Realizes .exact adjUnlinkLoop (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1 ∧ AdjChainTerminates d.1 s (2 * d.1.m) d.2)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact adjUnlinkLoop (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1 ∧ AdjChainTerminates d.1 s (2 * d.1.m) d.2)
      (fun d s => whileWork (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
        adjUnlinkStep (fun _ _ => 0) d.1 (2 * d.1.m) d.2 s) := by
    unfold adjUnlinkLoop
    realize [adjUnlinkStep_realizes]
    · dsimp only [WramCtxFits, scratchSize] at *; exact h.1.2.of_le (by omega)
    · dsimp only [WramCtxFits, scratchSize] at *; exact h.1.2.of_le (by omega)
    · intro _; exact whileSafe_adjUnlink h.1 (2 * d.1.m) d.2 h.2
  exact hraw.mono_mul 1 fun d s => by
    have hw := whileWork_zero_le (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m) adjUnlinkStep
      one_le_memoryCost_adjUnlinkStep d.1 (2 * d.1.m) d.2 s
    have hmc : memoryCost (adjUnlinkLoop d) s =
        memoryCost (boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
          adjUnlinkStep d.1 (2 * d.1.m) d.2) s := by
      unfold adjUnlinkLoop; rw [memoryCost_bind', memoryCost_pure]; omega
    rw [hmc]; omega

/-- Add vertex `v` to `T` with parent `p`, optionally enqueue `v` into `W2` (`pushW2 = 1`),
and remove `v` from `U_w` for every neighbor `w` of `v`. -/
@[expose] def addVertexProg (d : WramCtx × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit := do
  let (c, ((v, p), pushW2)) := d
  if v < c.n ∧ p < c.n then
    Memory.write (inTAddr c v) 1
    Memory.write (parentAddr c v) p
    let _ ← (if pushW2 = 1 then do
        let t ← Memory.read (w2TailAddr c)
        if t < c.n then do
          Memory.write (w2ArrAddr c t) v
          Memory.write (w2TailAddr c) (t + 1)
        else pure ()
      else pure ())
    let head ← Memory.read (adjHeadAddr c v)
    adjUnlinkLoop (c, head)
  else
    pure ()

theorem addVertexProg_realizes :
    Realizes .exact addVertexProg (WordEncoding.encode (α := WramCtx × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1 ∧ AllAdjTerminate d.1 s) (fun _ _ => 0) := by
  unfold addVertexProg
  realize [adjUnlinkLoop_realizes]
  all_goals
    dsimp only [WramCtxFits, scratchSize] at *
    try exact h.1
    try exact h.1.2.of_le (by omega)
  rcases d with ⟨c, ⟨v, p⟩, pushW2⟩
  dsimp only at *
  have hpres : ∀ a, (adjHeadAddr c 0 ≤ a ∧ a < uHeadAddr c 0) ∨
      (heOwnerAddr c 0 ≤ a ∧ a < uPrevAddr c 0) →
      ((Memory.spec 0).clientState
        ⟨Function.update (Function.update s.mem (inTAddr c v) 1) (parentAddr c v) p, s.frontier⟩
        (if pushW2 = 1 then do
          let t ← Memory.read (w2TailAddr c)
          if t < c.n then do
            Memory.write (w2ArrAddr c t) v
            Memory.write (w2TailAddr c) (t + 1)
          else pure ()
        else pure ())).mem a = s.mem a := by
    intro a ha
    dsimp only [adjHeadAddr, uHeadAddr, heOwnerAddr, uPrevAddr] at ha
    rw [prog_clientState_ite]
    split_ifs
    · rw [clientState_bind_read, prog_clientState_ite]
      split_ifs with ht
      · rw [clientState_bind_write, clientState_write]
        dsimp only [w2TailAddr, w2ArrAddr, parentAddr, inTAddr] at ht ⊢
        set idx := Function.update (Function.update s.mem (c.sb + 16 + c.n + v) 1)
          (c.sb + 16 + v) p (c.sb + 1)
        rw [Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
          Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
          Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
          Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)]
      · rw [clientState_pure]
        dsimp only [parentAddr, inTAddr]
        rw [Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
          Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)]
    · rw [clientState_pure]
      dsimp only [parentAddr, inTAddr]
      rw [Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega),
        Function.update_of_ne (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)]
  have hall' : AllAdjTerminate c _ := allAdjTerminate_congr
    (fun u hu => hpres _ (Or.inl ⟨by dsimp only [adjHeadAddr]; omega,
      by dsimp only [adjHeadAddr, uHeadAddr]; omega⟩))
    (fun k hk => hpres _ (Or.inr ⟨by dsimp only [heOwnerAddr, adjNextAddr]; omega,
      by dsimp only [adjNextAddr, uPrevAddr]; omega⟩)) h.2
  exact hall' v ‹_›

theorem validHistory_addVertexProg {w : ℕ} {d : WramCtx × ((ℕ × ℕ) × ℕ)} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (addVertexProg d)) := by
  rcases d with ⟨c, ⟨v, p⟩, pushW2⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  unfold addVertexProg
  dsimp only
  refine validHistory_ite (fun ⟨hv, hp⟩ => ?_) (fun _ => validHistory_pure _ _ _)
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [scratchSize]; omega)
  have hfp : Fits w p := hfit.of_le (by dsimp only [scratchSize]; omega)
  have hfv : Fits w v := hfit.of_le (by dsimp only [scratchSize]; omega)
  have hwf_st : ∀ (m : ℕ → ℕ), Memory.WellFormed w ⟨m, s.frontier⟩ →
      ∀ (a val : ℕ), a < s.frontier → Fits w val →
      Memory.WellFormed w ⟨Function.update m a val, s.frontier⟩ :=
    fun _ hm a val ha hval => hm.step (o := .write a val) ⟨ha, hval⟩
  have hwf0 := hwf_st s.mem hwf (inTAddr c v) 1
    (by dsimp only [scratchSize, inTAddr] at hfr ⊢; omega) hf1
  have hwf1 := hwf_st _ hwf0 (parentAddr c v) p
    (by dsimp only [scratchSize, parentAddr] at hfr ⊢; omega) hfp
  have hinv1 : Memory.WellFormed w
      ⟨Function.update (Function.update s.mem (inTAddr c v) 1) (parentAddr c v) p, s.frontier⟩ ∧
      c.sb + scratchSize c.n c.m ≤
        (⟨Function.update (Function.update s.mem (inTAddr c v) 1) (parentAddr c v) p,
          s.frontier⟩ : Memory.State).frontier := ⟨hwf1, hfr⟩
  refine validHistory_write_bind (by dsimp only [scratchSize, inTAddr] at hfr ⊢; omega) hf1 <|
    validHistory_write_bind (by dsimp only [scratchSize, parentAddr] at hfr ⊢; omega) hfp ?_
  have hpush : (Memory.spec w).ValidHistory
      ⟨Function.update (Function.update s.mem (inTAddr c v) 1) (parentAddr c v) p, s.frontier⟩
      ((Memory.spec w).clientHistory _
        (if pushW2 = 1 then do
          let t ← Memory.read (w2TailAddr c)
          if t < c.n then do
            Memory.write (w2ArrAddr c t) v
            Memory.write (w2TailAddr c) (t + 1)
          else pure ()
        else pure ())) :=
    validHistory_ite
      (fun _ => validHistory_read_bind (by dsimp only [scratchSize, w2TailAddr] at hfr ⊢; omega) <|
        validHistory_ite
          (fun ht => validHistory_write_bind
            (by dsimp only [scratchSize, w2ArrAddr] at hfr ht ⊢; omega) hfv <|
            validHistory_write (by dsimp only [scratchSize, w2TailAddr] at hfr ht ⊢; omega)
              (hfit.of_le (by dsimp only [scratchSize] at ht ⊢; omega)))
          (fun _ => validHistory_pure _ _ _))
      (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step hpush ?_
  have hinv2 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv1 hpush
  refine validHistory_read_bind
    (by have := hinv2.2; dsimp only [scratchSize, adjHeadAddr] at this ⊢; omega) <|
    validHistory_bind_step
      (validHistory_boundedWhile_inv
        (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier)
        (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m) adjUnlinkStep c
        (fun cur t ht _ => validHistory_adjUnlinkStep ⟨ht.1, ht.2, hsb, hfit⟩)
        (2 * c.m) _ hinv2)
      (validHistory_pure _ _ _)

/-- Addresses untouched by `addVertexProg`, `expandProg`, and `mainStepProg`: input words, static
`adj`/`he` arrays, and memory beyond the scratch block. -/
abbrev ImmutableAddr (c : WramCtx) (a : ℕ) : Prop :=
  a < c.sb ∨
    (adjHeadAddr c 0 ≤ a ∧ a < uHeadAddr c 0) ∨
    (heOwnerAddr c 0 ≤ a ∧ a < uPrevAddr c 0) ∨
    c.sb + scratchSize c.n c.m ≤ a

theorem ImmutableAddr.toStaticAddr {c : WramCtx} {a : ℕ} (ha : ImmutableAddr c a) :
    StaticAddr c a := by
  dsimp only [ImmutableAddr, StaticAddr, scratchSize, adjHeadAddr, uHeadAddr, w2ArrAddr,
    heOwnerAddr, uPrevAddr] at ha ⊢
  rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact Or.inl (by omega)
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inr (Or.inr h)

theorem preservesAt_addVertexProg {a : ℕ} {d : WramCtx × ((ℕ × ℕ) × ℕ)}
    (ha : ImmutableAddr d.1 a) : PreservesAt a (addVertexProg d) := fun s => by
  rcases d with ⟨c, ⟨v, p⟩, pushW2⟩
  unfold addVertexProg
  dsimp only
  rw [prog_clientState_ite]
  by_cases hvp : v < c.n ∧ p < c.n
  · rw [ite_eq_left hvp]
    rcases hvp with ⟨hv, hp⟩
    rw [clientState_bind_write, clientState_bind_write, clientState_bind, clientState_bind_read]
    unfold adjUnlinkLoop
    dsimp only
    rw [clientState_bind, clientState_pure]
    have hbw : ∀ t : Memory.State,
        ((Memory.spec 0).clientState t
          (boundedWhile (fun c cur => cur < 2 * c.m) adjUnlinkStep c (2 * c.m)
            (t.mem (adjHeadAddr c v)))).mem a = t.mem a := fun t =>
      boundedWhile_invariant_of (fun c cur => cur < 2 * c.m) adjUnlinkStep c
        (fun _ u => u.mem a = t.mem a)
        (fun cur u hu _ => (preservesAt_adjUnlinkStep ha.toStaticAddr u).trans hu)
        (2 * c.m) _ t rfl
    rw [hbw]
    have ha' := ha
    dsimp only [ImmutableAddr, scratchSize, adjHeadAddr, uHeadAddr, heOwnerAddr, uPrevAddr] at ha'
    have hpush : ∀ t : Memory.State,
        ((Memory.spec 0).clientState t
          (if pushW2 = 1 then do
            let idx ← Memory.read (w2TailAddr c)
            if idx < c.n then do
              Memory.write (w2ArrAddr c idx) v
              Memory.write (w2TailAddr c) (idx + 1)
            else pure ()
          else pure ())).mem a = t.mem a := by
      intro t
      rw [prog_clientState_ite]
      split_ifs
      · rw [clientState_bind_read, prog_clientState_ite]
        split_ifs with ht
        · rw [clientState_bind_write, clientState_write]
          dsimp only [w2TailAddr, w2ArrAddr] at ht ⊢
          rw [Function.update_of_ne (by rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega),
            Function.update_of_ne (by rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega)]
        · rfl
      · rfl
    rw [hpush]
    dsimp only [parentAddr, inTAddr]
    rw [Function.update_of_ne (by rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega),
      Function.update_of_ne (by rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega)]
  · rw [ite_eq_right hvp]; rfl

theorem allAdjTerminate_addVertexProg {d : WramCtx × ((ℕ × ℕ) × ℕ)} {s : Memory.State}
    (hall : AllAdjTerminate d.1 s) :
    AllAdjTerminate d.1 ((Memory.spec 0).clientState s (addVertexProg d)) :=
  allAdjTerminate_congr
    (fun v hv => preservesAt_addVertexProg
      (Or.inr (Or.inl ⟨by dsimp only [adjHeadAddr]; omega,
        by dsimp only [adjHeadAddr, uHeadAddr]; omega⟩)) s)
    (fun h hh => preservesAt_addVertexProg
      (Or.inr (Or.inr (Or.inl ⟨by dsimp only [heOwnerAddr, adjNextAddr]; omega,
        by dsimp only [adjNextAddr, uPrevAddr]; omega⟩))) s) hall

/-! ### 8. Semantic Evaluation Lemmas for Low-Level Subroutines -/

/-- Address-region characterization of `ImmutableAddr c a`. -/
theorem immutableAddr_iff (c : WramCtx) (a : ℕ) :
    ImmutableAddr c a ↔
      a < c.sb ∨
      (c.sb + 16 + 2 * c.n ≤ a ∧ a < c.sb + 16 + 3 * c.n) ∨
      (c.sb + 16 + 8 * c.n ≤ a ∧ a < c.sb + 16 + 8 * c.n + 8 * c.m) ∨
      c.sb + 16 + 8 * c.n + 14 * c.m ≤ a := by
  dsimp only [ImmutableAddr, scratchSize, adjHeadAddr, uHeadAddr, heOwnerAddr, uPrevAddr]
  constructor <;> (rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h) <;> omega)

/-- Exact memory update performed by `insertHalfEdgeProg` on valid half-edge indices. -/
theorem clientState_insertHalfEdgeProg_mem {c : WramCtx} {k u v tw : ℕ} {s : Memory.State}
    (hk : k < 2 * c.m) (hu : u < c.n) (hv : v < c.n) (htw : tw < 2 * c.m)
    (hdeg : s.mem (uDegAddr c u) < 2 * c.m) (a : ℕ) :
    ((Memory.spec 0).clientState s (insertHalfEdgeProg (c, ((k, u), (v, tw))))).mem a =
      if a = uDegAddr c u then s.mem (uDegAddr c u) + 1
      else if a = inUAddr c k then 1
      else if a = uHeadAddr c u then k
      else if s.mem (uHeadAddr c u) < 2 * c.m ∧ a = uPrevAddr c (s.mem (uHeadAddr c u)) then k
      else if a = uNextAddr c k then s.mem (uHeadAddr c u)
      else if a = uPrevAddr c k then 2 * c.m
      else if a = adjHeadAddr c u then k
      else if a = adjNextAddr c k then s.mem (adjHeadAddr c u)
      else if a = heTwinAddr c k then tw
      else if a = heTargetAddr c k then v
      else if a = heOwnerAddr c k then u
      else s.mem a := by
  dsimp only [insertHalfEdgeProg]
  rw [prog_clientState_ite, ite_eq_left ⟨hk, hu, hv, htw⟩,
    clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_bind_read]
  dsimp only
  rw [Function.update_of_ne (by dsimp only [adjHeadAddr, heTwinAddr]; omega),
    Function.update_of_ne (by dsimp only [adjHeadAddr, heTargetAddr]; omega),
    Function.update_of_ne (by dsimp only [adjHeadAddr, heOwnerAddr]; omega)]
  rw [clientState_bind_write, clientState_bind_write, clientState_bind_read]
  dsimp only
  have holdU_eq :
      (Function.update (Function.update (Function.update (Function.update (Function.update
        s.mem (heOwnerAddr c k) u) (heTargetAddr c k) v) (heTwinAddr c k) tw)
        (adjNextAddr c k) (s.mem (adjHeadAddr c u))) (adjHeadAddr c u) k)
        (uHeadAddr c u) = s.mem (uHeadAddr c u) := by
    rw [Function.update_of_ne (by dsimp only [uHeadAddr, adjHeadAddr]; omega),
      Function.update_of_ne (by dsimp only [uHeadAddr, adjNextAddr]; omega),
      Function.update_of_ne (by dsimp only [uHeadAddr, heTwinAddr]; omega),
      Function.update_of_ne (by dsimp only [uHeadAddr, heTargetAddr]; omega),
      Function.update_of_ne (by dsimp only [uHeadAddr, heOwnerAddr]; omega)]
  simp only [holdU_eq]
  rw [clientState_bind_write, clientState_bind_write, clientState_bind, prog_clientState_ite]
  by_cases hold : s.mem (uHeadAddr c u) < 2 * c.m
  · rw [ite_eq_left hold, clientState_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_read]
    dsimp only
    have hdeg_r :
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
            s.mem (heOwnerAddr c k) u) (heTargetAddr c k) v) (heTwinAddr c k) tw)
            (adjNextAddr c k) (s.mem (adjHeadAddr c u))) (adjHeadAddr c u) k)
            (uPrevAddr c k) (2 * c.m)) (uNextAddr c k) (s.mem (uHeadAddr c u)))
            (uPrevAddr c (s.mem (uHeadAddr c u))) k) (uHeadAddr c u) k)
            (inUAddr c k) 1) (uDegAddr c u) = s.mem (uDegAddr c u) := by
      repeat (rw [Function.update_of_ne (by
        dsimp only [uDegAddr, inUAddr, uHeadAddr, uPrevAddr, uNextAddr, adjHeadAddr, adjNextAddr,
          heTwinAddr, heTargetAddr, heOwnerAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg, clientState_write]
    simp only [Function.update_apply, hold, true_and]
  · rw [ite_eq_right hold, clientState_pure, clientState_bind_write, clientState_bind_write,
      clientState_bind_read]
    dsimp only
    have hdeg_r :
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update
            s.mem (heOwnerAddr c k) u) (heTargetAddr c k) v) (heTwinAddr c k) tw)
            (adjNextAddr c k) (s.mem (adjHeadAddr c u))) (adjHeadAddr c u) k)
            (uPrevAddr c k) (2 * c.m)) (uNextAddr c k) (s.mem (uHeadAddr c u)))
            (uHeadAddr c u) k) (inUAddr c k) 1) (uDegAddr c u) = s.mem (uDegAddr c u) := by
      repeat (rw [Function.update_of_ne (by
        dsimp only [uDegAddr, inUAddr, uHeadAddr, uPrevAddr, uNextAddr, adjHeadAddr, adjNextAddr,
          heTwinAddr, heTargetAddr, heOwnerAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg, clientState_write]
    simp only [Function.update_apply, hold, false_and, ↓reduceIte]

/-- Result of `initEdgeStep (c, e)` is always `e + 1`. -/
theorem clientResult_initEdgeStep (c : WramCtx) (e : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (initEdgeStep (c, e)) = e + 1 := by
  unfold initEdgeStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite]
  split_ifs
  · rw [clientResult_bind, clientResult_bind, clientResult_pure]
  · rw [clientResult_pure]

/-- State transition of `initEdgeStep (c, e)` when the endpoints `(u, v)` lie in `Fin c.n`. -/
theorem clientState_initEdgeStep_of_lt {c : WramCtx} {e u v : ℕ} {s : Memory.State}
    (he : e < c.m) (hu : s.mem (edgeUAddr e) = u) (hv : s.mem (edgeVAddr e) = v)
    (hu_lt : u < c.n) (hv_lt : v < c.n) :
    (Memory.spec 0).clientState s (initEdgeStep (c, e)) =
      (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (insertHalfEdgeProg (c, ((2 * e, u), (v, 2 * e + 1)))))
        (insertHalfEdgeProg (c, ((2 * e + 1, v), (u, 2 * e)))) := by
  unfold initEdgeStep; dsimp only
  rw [clientState_bind_read, clientState_bind_read, hu, hv, prog_clientState_ite,
    ite_eq_left ⟨he, hu_lt, hv_lt⟩, clientState_bind, clientState_bind, clientState_pure]

/-- Staged state decomposition of `initGraphProg c`. -/
theorem clientState_initGraphProg (c : WramCtx) (s : Memory.State) :
    let sA := (Memory.spec 0).clientState s (fillRange ((c.sb, 0), 5))
    let sB := (Memory.spec 0).clientState sA (fillRange ((parentAddr c 0, 0), c.n))
    let sC := (Memory.spec 0).clientState sB (fillRange ((inTAddr c 0, 0), c.n))
    let sD := (Memory.spec 0).clientState sC (fillRange ((adjHeadAddr c 0, 2 * c.m), c.n))
    let sE := (Memory.spec 0).clientState sD (fillRange ((uHeadAddr c 0, 2 * c.m), c.n))
    let sF := (Memory.spec 0).clientState sE (fillRange ((uDegAddr c 0, 0), c.n))
    (Memory.spec 0).clientState s (initGraphProg c) =
      (Memory.spec 0).clientState sF (iterate initEdgeStep c c.m 0) := by
  unfold initGraphProg
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_bind, clientState_bind, clientState_pure]

/-- Result decomposition of `findRootProg c`. -/
theorem clientResult_findRootProg (c : WramCtx) (s : Memory.State) :
    (Memory.spec 0).clientResult s (findRootProg c) =
      ((Memory.spec 0).clientResult s (iterate findRootStep c c.n (0, c.n))).2 := by
  unfold findRootProg
  rw [clientResult_bind, clientResult_pure]

/-- `findRootStep` leaves memory unchanged when `vb.1 < c.n`. -/
theorem clientState_findRootStep_of_lt {c : WramCtx} {vb : ℕ × ℕ} {s : Memory.State}
    (hv : vb.1 < c.n) :
    (Memory.spec 0).clientState s (findRootStep (c, vb)) = s := by
  unfold findRootStep; dsimp only
  rw [clientState_bind_read, prog_clientState_ite, ite_eq_left hv,
    clientState_bind_read, prog_clientState_ite]
  split_ifs <;> rfl

/-- Result of `findRootStep (c, vb)` when `vb.1 < c.n`. -/
theorem clientResult_findRootStep_of_lt {c : WramCtx} {vb : ℕ × ℕ} {s : Memory.State}
    (hv : vb.1 < c.n) :
    (Memory.spec 0).clientResult s (findRootStep (c, vb)) =
      if 2 ≤ s.mem (uDegAddr c vb.1) ∧ vb.2 = c.n then (vb.1 + 1, vb.1) else (vb.1 + 1, vb.2) := by
  unfold findRootStep; dsimp only
  rw [clientResult_bind_read, prog_clientResult_ite, ite_eq_left hv,
    clientResult_bind_read, prog_clientResult_ite]
  simp only [clientResult_pure]

/-- `unlinkHalfEdgeProg` is a no-op when `inU[h] = 0`. -/
theorem clientState_unlinkHalfEdgeProg_of_zero {c : WramCtx} {h : ℕ} {s : Memory.State}
    (hh : h < 2 * c.m) (h0 : s.mem (inUAddr c h) = 0) :
    (Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, h)) = s := by
  unfold unlinkHalfEdgeProg; dsimp only
  rw [prog_clientState_ite, ite_eq_left hh, clientState_bind_read, h0,
    prog_clientState_ite, ite_eq_right (by decide : (0 : ℕ) ≠ 1), clientState_pure]

/-- Exact memory update of `unlinkHalfEdgeProg (c, h)` when `inU[h] = 1` and `uDeg[w] > 0`. -/
theorem clientState_unlinkHalfEdgeProg_mem {c : WramCtx} {h w : ℕ} {s : Memory.State}
    (hh : h < 2 * c.m) (h1 : s.mem (inUAddr c h) = 1) (hw : s.mem (heOwnerAddr c h) = w)
    (hw_lt : w < c.n) (hdeg_pos : 0 < s.mem (uDegAddr c w)) (a : ℕ) :
    let pr := s.mem (uPrevAddr c h)
    let nx := s.mem (uNextAddr c h)
    ((Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, h))).mem a =
      if a = uDegAddr c w then s.mem (uDegAddr c w) - 1
      else if nx < 2 * c.m ∧ a = uPrevAddr c nx then pr
      else if pr < 2 * c.m ∧ a = uNextAddr c pr then nx
      else if ¬(pr < 2 * c.m) ∧ a = uHeadAddr c w then nx
      else if a = inUAddr c h then 0
      else s.mem a := by
  intro pr nx
  dsimp only [unlinkHalfEdgeProg]
  rw [prog_clientState_ite, ite_eq_left hh, clientState_bind_read, h1,
    prog_clientState_ite, ite_eq_left rfl, clientState_bind_write, clientState_bind_read,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_bind]
  dsimp only
  have hu_w : Function.update s.mem (inUAddr c h) 0 (heOwnerAddr c h) = w := by
    rw [Function.update_of_ne (by dsimp only [heOwnerAddr, inUAddr]; omega)]; exact hw
  have hu_pr : Function.update s.mem (inUAddr c h) 0 (uPrevAddr c h) = pr :=
    Function.update_of_ne (by dsimp only [uPrevAddr, inUAddr]; omega) _ _
  have hu_nx : Function.update s.mem (inUAddr c h) 0 (uNextAddr c h) = nx :=
    Function.update_of_ne (by dsimp only [uNextAddr, inUAddr]; omega) _ _
  simp only [hu_w, hu_pr, hu_nx]
  by_cases hpr_lt : pr < 2 * c.m <;> by_cases hnx_lt : nx < 2 * c.m
  · rw [prog_clientState_ite, ite_eq_left hw_lt, prog_clientState_ite, ite_eq_left hnx_lt,
      prog_clientState_ite, ite_eq_left hpr_lt, clientState_write, clientState_write,
      clientState_bind_read]
    dsimp only
    have hdeg_r : Function.update (Function.update (Function.update s.mem (inUAddr c h) 0)
        (uNextAddr c pr) nx) (uPrevAddr c nx) pr (uDegAddr c w) = s.mem (uDegAddr c w) := by
      repeat (rw [Function.update_of_ne (by
        dsimp only [uDegAddr, uPrevAddr, uNextAddr, inUAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg_pos, clientState_write]
    simp only [Function.update_apply, hpr_lt, hnx_lt, not_true_eq_false, false_and, true_and,
      ↓reduceIte]
  · rw [prog_clientState_ite, ite_eq_left hw_lt, prog_clientState_ite, ite_eq_right hnx_lt,
      prog_clientState_ite, ite_eq_left hpr_lt, clientState_write, clientState_pure,
      clientState_bind_read]
    dsimp only
    have hdeg_r : Function.update (Function.update s.mem (inUAddr c h) 0)
        (uNextAddr c pr) nx (uDegAddr c w) = s.mem (uDegAddr c w) := by
      repeat (rw [Function.update_of_ne (by dsimp only [uDegAddr, uNextAddr, inUAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg_pos, clientState_write]
    simp only [Function.update_apply, hpr_lt, hnx_lt, not_true_eq_false, false_and, true_and,
      ↓reduceIte]
  · rw [prog_clientState_ite, ite_eq_left hw_lt, prog_clientState_ite, ite_eq_left hnx_lt,
      prog_clientState_ite, ite_eq_right hpr_lt, prog_clientState_ite, ite_eq_left hw_lt,
      clientState_write, clientState_write, clientState_bind_read]
    dsimp only
    have hdeg_r : Function.update (Function.update (Function.update s.mem (inUAddr c h) 0)
        (uHeadAddr c w) nx) (uPrevAddr c nx) pr (uDegAddr c w) = s.mem (uDegAddr c w) := by
      repeat (rw [Function.update_of_ne (by
        dsimp only [uDegAddr, uPrevAddr, uHeadAddr, inUAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg_pos, clientState_write]
    simp only [Function.update_apply, hpr_lt, hnx_lt, not_false_eq_true, false_and, true_and,
      ↓reduceIte]
  · rw [prog_clientState_ite, ite_eq_left hw_lt, prog_clientState_ite, ite_eq_right hnx_lt,
      prog_clientState_ite, ite_eq_right hpr_lt, prog_clientState_ite, ite_eq_left hw_lt,
      clientState_write, clientState_pure, clientState_bind_read]
    dsimp only
    have hdeg_r : Function.update (Function.update s.mem (inUAddr c h) 0)
        (uHeadAddr c w) nx (uDegAddr c w) = s.mem (uDegAddr c w) := by
      repeat (rw [Function.update_of_ne (by dsimp only [uDegAddr, uHeadAddr, inUAddr]; omega)])
    simp only [hdeg_r]
    rw [prog_clientState_ite, ite_eq_left hdeg_pos, clientState_write]
    simp only [Function.update_apply, hpr_lt, hnx_lt, not_false_eq_true, false_and, true_and,
      ↓reduceIte]

/-- State transition of `adjUnlinkStep (c, e)` when `e < 2 * c.m`. -/
theorem clientState_adjUnlinkStep_of_lt {c : WramCtx} {e : ℕ} {s : Memory.State}
    (he : e < 2 * c.m) :
    (Memory.spec 0).clientState s (adjUnlinkStep (c, e)) =
      (Memory.spec 0).clientState s (unlinkHalfEdgeProg (c, s.mem (heTwinAddr c e))) := by
  unfold adjUnlinkStep; dsimp only
  rw [ite_eq_left he, clientState_bind_read, clientState_bind, clientState_read]

/-- Result of `adjUnlinkStep (c, e)` is `s.mem (adjNextAddr c e)` when `e < 2 * c.m`. -/
theorem clientResult_adjUnlinkStep_of_lt {c : WramCtx} {e : ℕ} {s : Memory.State}
    (he : e < 2 * c.m) :
    (Memory.spec 0).clientResult s (adjUnlinkStep (c, e)) = s.mem (adjNextAddr c e) := by
  unfold adjUnlinkStep; dsimp only
  rw [ite_eq_left he, clientResult_bind_read, clientResult_bind, clientResult_read]
  exact preservesAt_unlinkHalfEdgeProg
    (Or.inr (Or.inl ⟨by dsimp only [w2ArrAddr, adjNextAddr]; omega,
      by dsimp only [adjNextAddr, uPrevAddr]; omega⟩)) s

/-- Decomposition of `addVertexProg` into its pre-loop writes and `adjUnlinkStep` loop. -/
theorem addVertexProg_eq_pre_loop {c : WramCtx} {v p pushW2 : ℕ}
    (hv : v < c.n) (hp : p < c.n) :
    addVertexProg (c, ((v, p), pushW2)) = (do
      (do
        Memory.write (inTAddr c v) 1
        Memory.write (parentAddr c v) p
        if pushW2 = 1 then
          let t ← Memory.read (w2TailAddr c)
          if t < c.n then
            Memory.write (w2ArrAddr c t) v
            Memory.write (w2TailAddr c) (t + 1)
          else pure ()
        else pure ())
      let head ← Memory.read (adjHeadAddr c v)
      let _ ← boundedWhile (fun (c : WramCtx) (cur : ℕ) => cur < 2 * c.m)
        adjUnlinkStep c (2 * c.m) head
      pure ()) := by
  unfold addVertexProg adjUnlinkLoop; dsimp only
  rw [ite_eq_left ⟨hv, hp⟩]
  simp [bind_assoc]

end Papers.arxiv_2303_03125
