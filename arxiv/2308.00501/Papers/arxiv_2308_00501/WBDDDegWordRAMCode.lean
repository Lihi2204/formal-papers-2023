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

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2308_00501.WBDDDegLinearPotential

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Word-RAM Program & Subroutines for Linear-Time Lemma 16 (`WBDDDegWordRAMCode`)

Defines the uniform `Code .standard 32` Word-RAM implementation `wbddDegCode` / `wbddDegProgram`
of the Rules 2–5 worklist kernel from `WBDDDegLinearCore`, together with memory layout `StateAt`
and specifications for initialization (`initCode_spec`) and the graph-scan subroutines
(`findAliveNeighborCode_spec`, `pushAliveNeighborsCode_spec`).

## Main definitions

* `Papers.«arxiv-2308.00501».WBDDStaticRegs`, `StateAt`
* `Papers.«arxiv-2308.00501».pushAliveNeighborsCode`, `findAliveNeighborCode`, `initCode`,
  `mainLoopAfter2Code`, `mainLoopBody`, `mainLoopCode`, `finishCode`, `wbddDegCode`
* `Papers.«arxiv-2308.00501».wbddDegOutput`, `wbddDegTermState`, `wbddDegResult`, `wbddDegProgram`

## Main results

* `Papers.«arxiv-2308.00501».findAliveNeighborCode_spec`
* `Papers.«arxiv-2308.00501».pushAliveNeighborsCode_spec`
* `Papers.«arxiv-2308.00501».initCode_spec`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open Cslib.WordRAM
open SimpleGraph

/-! ### Register allocation and scratch memory layout -/

namespace WBDDDegReg

/-- Constant `0`. -/
abbrev cZero : Fin 32 := ⟨0, by decide⟩
/-- Constant `1`. -/
abbrev cOne : Fin 32 := ⟨1, by decide⟩
/-- Constant `2`. -/
abbrev cTwo : Fin 32 := ⟨2, by decide⟩
/-- Constant `3`. -/
abbrev cThree : Fin 32 := ⟨3, by decide⟩
/-- Constant `4`. -/
abbrev cFour : Fin 32 := ⟨4, by decide⟩
/-- Constant `5`. -/
abbrev cFive : Fin 32 := ⟨5, by decide⟩
/-- Vertex count `n`. -/
abbrev nReg : Fin 32 := ⟨6, by decide⟩
/-- Threshold `r`. -/
abbrev rReg : Fin 32 := ⟨7, by decide⟩
/-- Directed arc count `mDir = 2 * m`. -/
abbrev mDirReg : Fin 32 := ⟨8, by decide⟩
/-- Base address of CSR offset array (`4`). -/
abbrev offB : Fin 32 := ⟨9, by decide⟩
/-- Base address of CSR edge targets (`5 + 2 * n`). -/
abbrev edgeB : Fin 32 := ⟨10, by decide⟩
/-- Base address of output buffer (`5 + 2 * n + mDir`). -/
abbrev outB : Fin 32 := ⟨11, by decide⟩
/-- Base address of `alive` array (`outB + 3`). -/
abbrev aliveB : Fin 32 := ⟨12, by decide⟩
/-- Base address of `wt` array (`aliveB + n`). -/
abbrev wtB : Fin 32 := ⟨13, by decide⟩
/-- Base address of `deg` array (`wtB + n`). -/
abbrev degB : Fin 32 := ⟨14, by decide⟩
/-- Base address of `inQ` array (`degB + n`). -/
abbrev inQB : Fin 32 := ⟨15, by decide⟩
/-- Base address of `queue` array (`inQB + n`). -/
abbrev qB : Fin 32 := ⟨16, by decide⟩
/-- Base address of initial weight array (`5 + n`). -/
abbrev wtInitB : Fin 32 := ⟨17, by decide⟩
/-- Current deletion budget `k`. -/
abbrev kReg : Fin 32 := ⟨18, by decide⟩
/-- Feasibility flag `ok ∈ {0, 1}`. -/
abbrev okReg : Fin 32 := ⟨19, by decide⟩
/-- Queue head cursor. -/
abbrev qHead : Fin 32 := ⟨20, by decide⟩
/-- Queue tail cursor. -/
abbrev qTail : Fin 32 := ⟨21, by decide⟩
/-- Popped vertex `v`. -/
abbrev vReg : Fin 32 := ⟨22, by decide⟩
/-- Unique alive neighbor `u`. -/
abbrev uReg : Fin 32 := ⟨23, by decide⟩
/-- Degree temporary `d`. -/
abbrev dReg : Fin 32 := ⟨24, by decide⟩
/-- Weight temporary `wv`. -/
abbrev wvReg : Fin 32 := ⟨25, by decide⟩
/-- Edge cursor `j`. -/
abbrev jReg : Fin 32 := ⟨26, by decide⟩
/-- Edge range end `jEnd`. -/
abbrev jEndReg : Fin 32 := ⟨27, by decide⟩
/-- Vertex argument `z` for `pushAliveNeighborsCode`. -/
abbrev zReg : Fin 32 := ⟨28, by decide⟩
/-- Scratch temporary 1. -/
abbrev tmp1 : Fin 32 := ⟨29, by decide⟩
/-- Scratch temporary 2. -/
abbrev tmp2 : Fin 32 := ⟨30, by decide⟩
/-- Address scratch register. -/
abbrev addr : Fin 32 := ⟨31, by decide⟩

end WBDDDegReg

open WBDDDegReg

/-- Output buffer base address above `G.encode`: `5 + 2 * G.n + G.mDir`. -/
@[expose] def kOutAddr (G : WBDDCSRInstance) : ℕ := 5 + 2 * G.n + G.mDir
/-- `alive` array base address. -/
@[expose] def kAliveAddr (G : WBDDCSRInstance) : ℕ := kOutAddr G + 3
/-- `wt` array base address. -/
@[expose] def kWtAddr (G : WBDDCSRInstance) : ℕ := kAliveAddr G + G.n
/-- `deg` array base address. -/
@[expose] def kDegAddr (G : WBDDCSRInstance) : ℕ := kWtAddr G + G.n
/-- `inQ` array base address. -/
@[expose] def kInQAddr (G : WBDDCSRInstance) : ℕ := kDegAddr G + G.n
/-- `queue` array base address. -/
@[expose] def kQAddr (G : WBDDCSRInstance) : ℕ := kInQAddr G + G.n
/-- First address past the scratch layout. -/
@[expose] def kEndAddr (G : WBDDCSRInstance) : ℕ := kQAddr G + G.n + G.mDir

theorem kOutAddr_eq (G : WBDDCSRInstance) : kOutAddr G = 5 + 2 * G.n + G.mDir := rfl
theorem kAliveAddr_eq (G : WBDDCSRInstance) : kAliveAddr G = kOutAddr G + 3 := rfl
theorem kWtAddr_eq (G : WBDDCSRInstance) : kWtAddr G = kAliveAddr G + G.n := rfl
theorem kDegAddr_eq (G : WBDDCSRInstance) : kDegAddr G = kWtAddr G + G.n := rfl
theorem kInQAddr_eq (G : WBDDCSRInstance) : kInQAddr G = kDegAddr G + G.n := rfl
theorem kQAddr_eq (G : WBDDCSRInstance) : kQAddr G = kInQAddr G + G.n := rfl
theorem kEndAddr_eq (G : WBDDCSRInstance) : kEndAddr G = kQAddr G + G.n + G.mDir := rfl

/-- Static register invariant (`regs 0..17`) for `wbddDegCode`. -/
structure WBDDStaticRegs (G : WBDDCSRInstance) (x : Data 32) : Prop where
  c0 : x.regs cZero = 0
  c1 : x.regs cOne = 1
  c2 : x.regs cTwo = 2
  c3 : x.regs cThree = 3
  c4 : x.regs cFour = 4
  c5 : x.regs cFive = 5
  hn : x.regs nReg = G.n
  hr : x.regs rReg = G.r
  hm : x.regs mDirReg = G.mDir
  hoff : x.regs offB = 4
  hedge : x.regs edgeB = 5 + 2 * G.n
  hout : x.regs outB = kOutAddr G
  halive : x.regs aliveB = kAliveAddr G
  hwt : x.regs wtB = kWtAddr G
  hdeg : x.regs degB = kDegAddr G
  hinq : x.regs inQB = kInQAddr G
  hq : x.regs qB = kQAddr G
  hwtInit : x.regs wtInitB = 5 + G.n

theorem staticRegs_of_frame {G : WBDDCSRInstance} {x y : Data 32}
    (hx : WBDDStaticRegs G x) (hfr : ∀ r : Fin 32, r.val < 18 → y.regs r = x.regs r) :
    WBDDStaticRegs G y :=
  ⟨by rw [hfr _ (by decide)]; exact hx.c0,
   by rw [hfr _ (by decide)]; exact hx.c1,
   by rw [hfr _ (by decide)]; exact hx.c2,
   by rw [hfr _ (by decide)]; exact hx.c3,
   by rw [hfr _ (by decide)]; exact hx.c4,
   by rw [hfr _ (by decide)]; exact hx.c5,
   by rw [hfr _ (by decide)]; exact hx.hn,
   by rw [hfr _ (by decide)]; exact hx.hr,
   by rw [hfr _ (by decide)]; exact hx.hm,
   by rw [hfr _ (by decide)]; exact hx.hoff,
   by rw [hfr _ (by decide)]; exact hx.hedge,
   by rw [hfr _ (by decide)]; exact hx.hout,
   by rw [hfr _ (by decide)]; exact hx.halive,
   by rw [hfr _ (by decide)]; exact hx.hwt,
   by rw [hfr _ (by decide)]; exact hx.hdeg,
   by rw [hfr _ (by decide)]; exact hx.hinq,
   by rw [hfr _ (by decide)]; exact hx.hq,
   by rw [hfr _ (by decide)]; exact hx.hwtInit⟩

/-- Full Word-RAM memory and register representation of a worklist state `s : WState G.n`
with queue head index `qh`. -/
structure StateAt (G : WBDDCSRInstance) (s : WState G.n) (qh : ℕ) (x : Data 32) : Prop where
  regs : WBDDStaticRegs G x
  hk : x.regs kReg = s.k
  hok : x.regs okReg = if s.ok then 1 else 0
  hqh : x.regs qHead = qh
  hqt : x.regs qTail = qh + s.queue.length
  hcap : qh + s.queue.length +
    (∑ v : Fin G.n, if s.alive v then (G.adj v).length else 0) ≤ G.n + G.mDir
  hcsr : CSRAt G.adj 4 (5 + 2 * G.n) x.mem
  hal : ∀ v : Fin G.n, x.mem (kAliveAddr G + v.val) = if s.alive v then 1 else 0
  hdg : ∀ v : Fin G.n, x.mem (kDegAddr G + v.val) = s.deg v
  hwt : ∀ v : Fin G.n, x.mem (kWtAddr G + v.val) = s.wt v
  hiq : ∀ v : Fin G.n, x.mem (kInQAddr G + v.val) = if s.inQ v then 1 else 0
  hqu : ∀ i (hi : i < s.queue.length),
    x.mem (kQAddr G + qh + i) = (s.queue[i]).val

lemma adj_length_le_n (G : WBDDCSRInstance) (v : Fin G.n) :
    (G.adj v).length ≤ G.n := by
  have h := (G.adj_nodup v).length_le_card
  simpa using h

lemma csrAt_of_above {G : WBDDCSRInstance} {mem₁ mem₂ : ℕ → ℕ}
    (h : CSRAt G.adj 4 (5 + 2 * G.n) mem₁)
    (hunchanged : ∀ a, a < kOutAddr G → mem₂ a = mem₁ a) :
    CSRAt G.adj 4 (5 + 2 * G.n) mem₂ := by
  refine ⟨fun u hu => (hunchanged (4 + u) (by unfold kOutAddr; omega)).trans (h.1 u hu),
    fun u k hk => ?_⟩
  have h1 := csrOffset_succ G.adj u.isLt
  simp only [Fin.eta] at h1
  have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
  have hm : csrOffset G.adj G.n = G.mDir := G.mDir_eq.symm
  rw [hunchanged (5 + 2 * G.n + csrOffset G.adj u.val + k) (by unfold kOutAddr; omega)]
  exact h.2 u k hk

/-! ### Word-RAM subroutines and main program -/

/-- Scan `G.adj[zReg]`, decrementing `deg[w]` for alive neighbors `w` and enqueueing `w` if
`inQ[w] = 0`. -/
def pushAliveNeighborsCode : Code .standard 32 := ram[
  addr ← offB + zReg; jReg ← *addr;
  addr ← addr + cOne; jEndReg ← *addr;
  while jReg < jEndReg do [
    addr ← edgeB + jReg; tmp1 ← *addr;
    addr ← aliveB + tmp1; tmp2 ← *addr;
    if tmp2 = cOne then [
      addr ← degB + tmp1; tmp2 ← *addr;
      tmp2 ← tmp2 - cOne; *addr ← tmp2;
      addr ← inQB + tmp1; tmp2 ← *addr;
      if tmp2 = cZero then [
        *addr ← cOne;
        addr ← qB + qTail; *addr ← tmp1;
        qTail ← qTail + cOne ]
      else [ jReg ← jReg ] ]
    else [ jReg ← jReg ];
    jReg ← jReg + cOne ] ]

/-- Scan `G.adj[vReg]`, recording the last alive neighbor in `uReg` (initialized to `0`). -/
def findAliveNeighborCode : Code .standard 32 := ram[
  uReg ← cZero;
  addr ← offB + vReg; jReg ← *addr;
  addr ← addr + cOne; jEndReg ← *addr;
  while jReg < jEndReg do [
    addr ← edgeB + jReg; tmp1 ← *addr;
    addr ← aliveB + tmp1; tmp2 ← *addr;
    if tmp2 = cOne then [ uReg ← tmp1 ] else [ uReg ← uReg ];
    jReg ← jReg + cOne ] ]

/-- Setup constants, input parameters, and scratch array base addresses. -/
def initSetupCode : Code .standard 32 := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4; cFive ← #5;
  nReg ← *cOne; kReg ← *cTwo; rReg ← *cThree;
  offB ← cFour;
  addr ← offB + nReg; mDirReg ← *addr;
  edgeB ← cFive + nReg; edgeB ← edgeB + nReg;
  outB ← edgeB + mDirReg;
  aliveB ← outB + cThree;
  wtB ← aliveB + nReg;
  degB ← wtB + nReg;
  inQB ← degB + nReg;
  qB ← inQB + nReg;
  wtInitB ← cFive + nReg;
  okReg ← cOne;
  qHead ← cZero;
  qTail ← nReg;
  vReg ← cZero ]

/-- Initialize arrays for vertex `vReg`: `alive[v]=1`, `inQ[v]=1`, `q[v]=v`,
`wt[v]=wtInit[v]`, `deg[v]=off[v+1]-off[v]`. -/
def initLoopBody : Code .standard 32 := ram[
  addr ← aliveB + vReg; *addr ← cOne;
  addr ← inQB + vReg; *addr ← cOne;
  addr ← qB + vReg; *addr ← vReg;
  addr ← wtInitB + vReg; tmp1 ← *addr;
  addr ← wtB + vReg; *addr ← tmp1;
  addr ← offB + vReg; tmp1 ← *addr;
  addr ← addr + cOne; tmp2 ← *addr;
  tmp1 ← tmp2 - tmp1;
  addr ← degB + vReg; *addr ← tmp1;
  vReg ← vReg + cOne ]

/-- Full initialization of `StateAt G (wInit G) 0`. -/
def initCode : Code .standard 32 :=
  initSetupCode.seq (.loop (.lt vReg nReg) initLoopBody)

/-- Rule 3/4/5 dispatch after Rule 2 weight clamping on an alive vertex `vReg`. -/
def mainLoopAfter2Code : Code .standard 32 := ram[
  if rReg < wvReg then [
    if kReg = cZero then [
      okReg ← cZero;
      qHead ← qTail ]
    else [
      kReg ← kReg - cOne;
      addr ← aliveB + vReg; *addr ← cZero;
      zReg ← vReg;
      ⟪pushAliveNeighborsCode⟫ ] ]
  else [
    if dReg = cZero then [
      addr ← aliveB + vReg; *addr ← cZero ]
    else [
      if dReg = cOne then [
        if wvReg < rReg then [
          ⟪findAliveNeighborCode⟫;
          addr ← aliveB + vReg; *addr ← cZero;
          addr ← degB + uReg; tmp1 ← *addr; tmp1 ← tmp1 - cOne; *addr ← tmp1;
          addr ← wtB + uReg; tmp1 ← *addr; tmp1 ← tmp1 + cOne; *addr ← tmp1;
          addr ← inQB + uReg; tmp1 ← *addr;
          if tmp1 = cZero then [
            *addr ← cOne;
            addr ← qB + qTail; *addr ← uReg;
            qTail ← qTail + cOne ]
          else [ qHead ← qHead ] ]
        else [
          if kReg = cZero then [
            okReg ← cZero;
            qHead ← qTail ]
          else [
            ⟪findAliveNeighborCode⟫;
            addr ← aliveB + vReg; *addr ← cZero;
            kReg ← kReg - cOne;
            addr ← aliveB + uReg; *addr ← cZero;
            zReg ← uReg;
            ⟪pushAliveNeighborsCode⟫ ] ] ]
      else [ qHead ← qHead ] ] ] ]

/-- Single worklist step matching `wStep` from `WBDDDegLinearCore`. -/
def mainLoopBody : Code .standard 32 := ram[
  addr ← qB + qHead; vReg ← *addr;
  qHead ← qHead + cOne;
  addr ← aliveB + vReg; tmp1 ← *addr;
  if tmp1 = cZero then [
    qHead ← qHead ]
  else [
    addr ← inQB + vReg; *addr ← cZero;
    addr ← degB + vReg; dReg ← *addr;
    addr ← wtB + vReg; wvReg ← *addr;
    tmp1 ← dReg + wvReg;
    if tmp1 < rReg then [
      wvReg ← rReg - dReg;
      *addr ← wvReg ]
    else [ wvReg ← wvReg ];
    ⟪mainLoopAfter2Code⟫ ] ]

theorem mainLoopAfter2Code_def : mainLoopAfter2Code = ram[
  if rReg < wvReg then [
    if kReg = cZero then [
      okReg ← cZero;
      qHead ← qTail ]
    else [
      kReg ← kReg - cOne;
      addr ← aliveB + vReg; *addr ← cZero;
      zReg ← vReg;
      ⟪pushAliveNeighborsCode⟫ ] ]
  else [
    if dReg = cZero then [
      addr ← aliveB + vReg; *addr ← cZero ]
    else [
      if dReg = cOne then [
        if wvReg < rReg then [
          ⟪findAliveNeighborCode⟫;
          addr ← aliveB + vReg; *addr ← cZero;
          addr ← degB + uReg; tmp1 ← *addr; tmp1 ← tmp1 - cOne; *addr ← tmp1;
          addr ← wtB + uReg; tmp1 ← *addr; tmp1 ← tmp1 + cOne; *addr ← tmp1;
          addr ← inQB + uReg; tmp1 ← *addr;
          if tmp1 = cZero then [
            *addr ← cOne;
            addr ← qB + qTail; *addr ← uReg;
            qTail ← qTail + cOne ]
          else [ qHead ← qHead ] ]
        else [
          if kReg = cZero then [
            okReg ← cZero;
            qHead ← qTail ]
          else [
            ⟪findAliveNeighborCode⟫;
            addr ← aliveB + vReg; *addr ← cZero;
            kReg ← kReg - cOne;
            addr ← aliveB + uReg; *addr ← cZero;
            zReg ← uReg;
            ⟪pushAliveNeighborsCode⟫ ] ] ]
      else [ qHead ← qHead ] ] ] ] := by
  unfold mainLoopAfter2Code
  rfl

theorem mainLoopBody_def : mainLoopBody = ram[
  addr ← qB + qHead; vReg ← *addr;
  qHead ← qHead + cOne;
  addr ← aliveB + vReg; tmp1 ← *addr;
  if tmp1 = cZero then [
    qHead ← qHead ]
  else [
    addr ← inQB + vReg; *addr ← cZero;
    addr ← degB + vReg; dReg ← *addr;
    addr ← wtB + vReg; wvReg ← *addr;
    tmp1 ← dReg + wvReg;
    if tmp1 < rReg then [
      wvReg ← rReg - dReg;
      *addr ← wvReg ]
    else [ wvReg ← wvReg ];
    ⟪mainLoopAfter2Code⟫ ] ] := by
  unfold mainLoopBody
  rfl

/-- Exhaustive worklist loop. -/
def mainLoopCode : Code .standard 32 :=
  .loop (.lt qHead qTail) mainLoopBody

theorem mainLoopCode_def : mainLoopCode = .loop (.lt qHead qTail) mainLoopBody := by
  unfold mainLoopCode; rfl

/-- Write output header `[2 * n + 2, ok, k']` at `outB` so `outputList` yields
`[ok, k'] ++ alive ++ wt`. -/
def finishCode : Code .standard 32 := ram[
  tmp1 ← cTwo * nReg; tmp1 ← tmp1 + cTwo;
  *outB ← tmp1;
  addr ← outB + cOne; *addr ← okReg;
  addr ← addr + cOne; *addr ← kReg ]

theorem finishCode_def : finishCode = ram[
  tmp1 ← cTwo * nReg; tmp1 ← tmp1 + cTwo;
  *outB ← tmp1;
  addr ← outB + cOne; *addr ← okReg;
  addr ← addr + cOne; *addr ← kReg ] := by
  unfold finishCode
  rfl

/-- Complete `O(n + m)` Word-RAM code for Lemma 16 (`lm:wbdd_deg_rules`). -/
def wbddDegCode : Code .standard 32 :=
  initCode.seq (mainLoopCode.seq finishCode)

theorem wbddDegCode_def : wbddDegCode = initCode.seq (mainLoopCode.seq finishCode) := by
  unfold wbddDegCode; rfl

/-- Canonical output list `[ok, k'] ++ alive ++ wt` for a worklist state `s`. -/
@[expose] def wbddDegOutput (G : WBDDCSRInstance) (s : WState G.n) : List ℕ :=
  (if s.ok then 1 else 0) :: s.k ::
    ((List.finRange G.n).map (fun v => if s.alive v then 1 else 0) ++
     (List.finRange G.n).map s.wt)

theorem wbddDegOutput_eq (G : WBDDCSRInstance) (s : WState G.n) :
    wbddDegOutput G s =
      (if s.ok then 1 else 0) :: s.k ::
        ((List.finRange G.n).map (fun v => if s.alive v then 1 else 0) ++
         (List.finRange G.n).map s.wt) := rfl

/-- Canonical terminal worklist state after `G.n + G.mDir` steps of `wStep`. -/
def wbddDegTermState (G : WBDDCSRInstance) : WState G.n :=
  (wStep G)^[G.n + G.mDir] (wInit G)

theorem wbddDegTermState_eq (G : WBDDCSRInstance) :
    wbddDegTermState G = (wStep G)^[G.n + G.mDir] (wInit G) := by
  unfold wbddDegTermState; rfl

/-- Canonical output list `[ok, k'] ++ alive ++ wt` for `wbddDegProgram`. -/
@[expose] def wbddDegResult (G : WBDDCSRInstance) : List ℕ :=
  wbddDegOutput G (wbddDegTermState G)

/-- Flat Word-RAM program returning `wbddDegResult` at `outB`. -/
def wbddDegProgram : Program .standard 32 :=
  wbddDegCode.program outB

theorem wbddDegProgram_def : wbddDegProgram = wbddDegCode.program outB := by
  unfold wbddDegProgram; rfl

/-- `wbddDegCode` does not read the word width. -/
theorem not_readsWidth_wbddDegCode : ¬ wbddDegCode.ReadsWidth := by
  decide +kernel

/-- `wbddDegCode` is `rand`-free. -/
theorem isRandFree_wbddDegCode : wbddDegCode.IsRandFree := by
  decide +kernel

/-- `wbddDegProgram` does not read the word width. -/
theorem not_readsWidth_wbddDegProgram : ¬ wbddDegProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := wbddDegCode) not_readsWidth_wbddDegCode outB

/-- `wbddDegProgram` is `rand`-free. -/
theorem isRandFree_wbddDegProgram : wbddDegProgram.IsRandFree :=
  Code.isRandFree_program.2 isRandFree_wbddDegCode

/-! ### Subroutine specifications -/

private theorem findAliveNeighborLoop_spec (G : WBDDCSRInstance) {w : ℕ}
    (hfit : Fits w G.wordBound) (v : Fin G.n) (al : Fin G.n → Bool) :
    ∀ (es : List (Fin G.n)) (idx : ℕ) (acc : Fin G.n) (x : Data 32)
      (hlen : idx + es.length = (G.adj v).length),
      (∀ q (hq : q < es.length), es[q] = (G.adj v)[idx + q]'(by omega)) →
      WBDDStaticRegs G x →
      CSRAt G.adj 4 (5 + 2 * G.n) x.mem →
      (∀ z : Fin G.n, x.mem (kAliveAddr G + z.val) = if al z then 1 else 0) →
      x.regs uReg = acc.val →
      x.regs jReg = csrOffset G.adj v.val + idx →
      x.regs jEndReg = csrOffset G.adj (v.val + 1) →
      ∃ y,
        ExecWithin w
          (.loop (.lt jReg jEndReg)
            (ram[
              addr ← edgeB + jReg; tmp1 ← *addr;
              addr ← aliveB + tmp1; tmp2 ← *addr;
              if tmp2 = cOne then [ uReg ← tmp1 ] else [ uReg ← uReg ];
              jReg ← jReg + cOne ]))
          x y (10 * es.length + 2) ∧
        y.regs uReg = (findAliveNeighbor es al acc).val ∧
        y.mem = x.mem ∧
        (∀ r : Fin 32, r.val < 23 → y.regs r = x.regs r) := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  intro es
  induction es with
  | nil =>
    intro idx acc x hlen _ hregs _ _ hu hj hje
    have hoff := csrOffset_succ G.adj v.isLt
    simp only [Fin.eta] at hoff
    simp only [List.length_nil, add_zero] at hlen
    have hj_ge : ¬ x.regs jReg < x.regs jEndReg := by omega
    refine ⟨x, ExecWithin.loop_exit (by simp [hj_ge]), ?_, rfl, fun _ _ => rfl⟩
    rw [findAliveNeighbor_nil]; exact hu
  | cons a rest ih =>
    intro idx acc x hlen hes hregs hcsr hal hu hj hje
    have hoff := csrOffset_succ G.adj v.isLt
    simp only [Fin.eta] at hoff
    simp only [List.length_cons] at hlen
    have hidx_lt : idx < (G.adj v).length := by omega
    have ha_eq : (G.adj v)[idx]'hidx_lt = a := by
      have := hes 0 (by simp)
      simpa using this.symm
    have hj_lt : csrOffset G.adj v.val + idx < csrOffset G.adj (v.val + 1) := by omega
    have hj_le_m : csrOffset G.adj v.val + idx + 1 ≤ G.mDir := by
      have hm := csrOffset_mono G.adj (by have := v.isLt; omega : v.val + 1 ≤ G.n)
      have hm0 : csrOffset G.adj G.n = G.mDir := G.mDir_eq.symm
      omega
    have hedge_val : x.mem (5 + 2 * G.n + (csrOffset G.adj v.val + idx)) = a.val := by
      rw [show 5 + 2 * G.n + (csrOffset G.adj v.val + idx) =
        5 + 2 * G.n + csrOffset G.adj v.val + idx by omega, hcsr.2 v idx hidx_lt, ha_eq]
    have ha_lt := a.isLt
    have hal_a := hal a
    have hfit_al_a : Fits w (kAliveAddr G + a.val) :=
      hfit_bound.of_le (by simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
    set body : Code .standard 32 := ram[
      addr ← edgeB + jReg; tmp1 ← *addr;
      addr ← aliveB + tmp1; tmp2 ← *addr;
      if tmp2 = cOne then [ uReg ← tmp1 ] else [ uReg ← uReg ];
      jReg ← jReg + cOne ]
    have hstep : ∃ x₁, ExecWithin w body x x₁ 8 ∧
        x₁.regs uReg = (if al a then a else acc).val ∧
        x₁.regs jReg = csrOffset G.adj v.val + (idx + 1) ∧
        x₁.regs jEndReg = csrOffset G.adj (v.val + 1) ∧
        x₁.mem = x.mem ∧
        (∀ r : Fin 32, r.val < 23 → x₁.regs r = x.regs r) := by
      unfold body
      wram_exec [hregs.c1, hregs.hedge, hregs.halive, hregs.hm, hregs.hn,
        hj, hje, hedge_val, hal_a, hu]
      · refine ⟨?_, by wram_simp [hj]; omega, by wram_simp [hje], rfl, fun r hr => by wram_simp⟩
        by_cases ha : al a = true
        · wram_simp [ha]
        · have hfa : al a = false := Bool.eq_false_iff.mpr ha
          simp [hfa] at hc
      · refine ⟨?_, by wram_simp [hj]; omega, by wram_simp [hje], rfl, fun r hr => by wram_simp⟩
        by_cases ha : al a = true
        · simp [ha] at hc
        · have hfa : al a = false := Bool.eq_false_iff.mpr ha
          simp [hfa]
    obtain ⟨x₁, hex₁, hu₁, hj₁, hje₁, hmem₁, hfr₁⟩ := hstep
    have hregs₁ : WBDDStaticRegs G x₁ :=
      staticRegs_of_frame hregs (fun r hr => hfr₁ r (by omega))
    have hcsr₁ : CSRAt G.adj 4 (5 + 2 * G.n) x₁.mem := hmem₁ ▸ hcsr
    have hal₁ : ∀ z : Fin G.n, x₁.mem (kAliveAddr G + z.val) = if al z then 1 else 0 :=
      fun z => hmem₁ ▸ hal z
    have hrest := ih (idx + 1) (if al a then a else acc) x₁ (by omega)
      (fun q hq => by
        have := hes (q + 1) (by simpa using Nat.add_lt_add_right hq 1)
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using this)
      hregs₁ hcsr₁ hal₁ hu₁ hj₁ hje₁
    obtain ⟨y, hex₂, huy, hmemy, hfry⟩ := hrest
    refine ⟨y, ?_, ?_, hmem₁ ▸ hmemy, fun r hr => (hfry r hr).trans (hfr₁ r hr)⟩
    · have hcond : Cond.Holds (.lt jReg jEndReg) x := by simp [hj, hje, hj_lt]
      exact (ExecWithin.loop_iter hcond hex₁ hex₂).mono (by simp; omega)
    · rw [findAliveNeighbor_cons]; exact huy

theorem findAliveNeighborCode_spec (G : WBDDCSRInstance) {w : ℕ}
    (hfit : Fits w G.wordBound) (v : Fin G.n) (al : Fin G.n → Bool) {x : Data 32}
    (hregs : WBDDStaticRegs G x) (hcsr : CSRAt G.adj 4 (5 + 2 * G.n) x.mem)
    (hal : ∀ z : Fin G.n, x.mem (kAliveAddr G + z.val) = if al z then 1 else 0)
    (hv : x.regs vReg = v.val) :
    ∃ y, ExecWithin w findAliveNeighborCode x y (10 * (G.adj v).length + 7) ∧
      y.regs uReg = (findAliveNeighbor (G.adj v) al ⟨0, v.pos⟩).val ∧
      y.mem = x.mem ∧
      (∀ r : Fin 32, r.val < 23 → y.regs r = x.regs r) := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hv_lt := v.isLt
  have hoff0 : x.mem (4 + v.val) = csrOffset G.adj v.val := hcsr.1 v.val (by omega)
  have hoff1 : x.mem (4 + v.val + 1) = csrOffset G.adj (v.val + 1) := by
    simpa [Nat.add_assoc] using hcsr.1 (v.val + 1) (by omega)
  have hmc0 : csrOffset G.adj v.val ≤ G.mDir :=
    G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
  have hmc1 : csrOffset G.adj (v.val + 1) ≤ G.mDir :=
    G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
  unfold findAliveNeighborCode
  wram_exec [hregs.c0, hregs.c1, hregs.hoff, hregs.hn, hv, hoff0, hoff1]
  refine WP.name fun x₀ hx₀ => ?_
  have hregs₁ : WBDDStaticRegs G x₀ :=
    staticRegs_of_frame hregs (fun r hr => by rw [hx₀]; wram_simp)
  have hcsr₁ : CSRAt G.adj 4 (5 + 2 * G.n) x₀.mem := hx₀ ▸ hcsr
  have hal₁ : ∀ z : Fin G.n, x₀.mem (kAliveAddr G + z.val) = if al z then 1 else 0 :=
    fun z => hx₀ ▸ hal z
  have hloop := findAliveNeighborLoop_spec G hfit v al (G.adj v) 0 ⟨0, v.pos⟩ x₀ (by simp)
    (fun q hq => by simp) hregs₁ hcsr₁ hal₁
    (by rw [hx₀]; wram_simp) (by rw [hx₀]; wram_simp [hoff0]) (by rw [hx₀]; wram_simp [hoff1])
  obtain ⟨y, hexy, huy, hmemy, hfry⟩ := hloop
  refine WP.of_execWithin hexy ⟨by omega, huy, ?_, fun r hr => ?_⟩
  · rw [hmemy, hx₀]; wram_simp
  · rw [hfry r hr, hx₀]; wram_simp

private lemma pushAliveNeighborsLoop_spec (G : WBDDCSRInstance) {w : ℕ}
    (hfit : Fits w G.wordBound) (z : Fin G.n) :
    ∀ (es : List (Fin G.n)) (idx : ℕ) (st : WState G.n) (qh : ℕ) (x : Data 32)
      (hlen : idx + es.length = (G.adj z).length),
      (∀ q (hq : q < es.length), es[q] = (G.adj z)[idx + q]'(by omega)) →
      es.Nodup →
      (∀ u ∈ es, st.alive u = true → 1 ≤ st.deg u) →
      (∀ u, st.deg u ≤ G.n) →
      qh + st.queue.length + es.length +
        (∑ u : Fin G.n, if st.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir →
      StateAt G st qh x →
      x.regs jReg = csrOffset G.adj z.val + idx →
      x.regs jEndReg = csrOffset G.adj (z.val + 1) →
      ∃ y,
        let st' := pushAliveNeighbors es st
        ExecWithin w
          (.loop (.lt jReg jEndReg)
            (ram[
              addr ← edgeB + jReg; tmp1 ← *addr;
              addr ← aliveB + tmp1; tmp2 ← *addr;
              if tmp2 = cOne then [
                addr ← degB + tmp1; tmp2 ← *addr;
                tmp2 ← tmp2 - cOne; *addr ← tmp2;
                addr ← inQB + tmp1; tmp2 ← *addr;
                if tmp2 = cZero then [
                  *addr ← cOne;
                  addr ← qB + qTail; *addr ← tmp1;
                  qTail ← qTail + cOne ]
                else [ jReg ← jReg ] ]
              else [ jReg ← jReg ];
              jReg ← jReg + cOne ]))
          x y (20 * es.length + 2) ∧
        StateAt G st' qh y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  intro es
  induction es with
  | nil =>
    intro idx st qh x hlen _ _ _ _ _ hst hj hje
    have hoff := csrOffset_succ G.adj z.isLt
    simp only [Fin.eta] at hoff
    simp only [List.length_nil, add_zero] at hlen
    have hj_ge : ¬ x.regs jReg < x.regs jEndReg := by omega
    refine ⟨x, ExecWithin.loop_exit (by simp [hj_ge]), ?_⟩
    rw [pushAliveNeighbors_nil]; exact hst
  | cons a rest ih =>
    intro idx st qh x hlen hes hnd hdeg_pos hdeg_le hcap hst hj hje
    have hoff := csrOffset_succ G.adj z.isLt
    simp only [Fin.eta] at hoff
    simp only [List.length_cons] at hlen hnd hcap
    have hidx_lt : idx < (G.adj z).length := by omega
    have ha_eq : (G.adj z)[idx]'hidx_lt = a := by
      have := hes 0 (by simp)
      simpa using this.symm
    have hj_lt : csrOffset G.adj z.val + idx < csrOffset G.adj (z.val + 1) := by omega
    have hj_le_m : csrOffset G.adj z.val + idx + 1 ≤ G.mDir := by
      have hm := csrOffset_mono G.adj (by have := z.isLt; omega : z.val + 1 ≤ G.n)
      have hm0 : csrOffset G.adj G.n = G.mDir := G.mDir_eq.symm
      omega
    have hedge_val : x.mem (5 + 2 * G.n + (csrOffset G.adj z.val + idx)) = a.val := by
      rw [show 5 + 2 * G.n + (csrOffset G.adj z.val + idx) =
        5 + 2 * G.n + csrOffset G.adj z.val + idx by omega, hst.hcsr.2 z idx hidx_lt, ha_eq]
    have ha_lt := a.isLt
    have hal_a := hst.hal a
    have hdg_a := hst.hdg a
    have hiq_a := hst.hiq a
    have hdeg_le_a := hdeg_le a
    have hqt_bound : qh + st.queue.length + 1 ≤ G.n + G.mDir := by omega
    have hfit_al_a : Fits w (kAliveAddr G + a.val) :=
      hfit_bound.of_le (by simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
    have hfit_deg_a : Fits w (kDegAddr G + a.val) :=
      hfit_bound.of_le (by
        simp only [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
    have hfit_iq_a : Fits w (kInQAddr G + a.val) :=
      hfit_bound.of_le (by
        simp only [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
    have hfit_q_len : Fits w (kQAddr G + (qh + st.queue.length)) :=
      hfit_bound.of_le (by
        simp only [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]
        omega)
    let st1 : WState G.n :=
      if st.alive a then
        let st' := { st with deg := Function.update st.deg a (st.deg a - 1) }
        if st'.inQ a then st'
        else { st' with inQ := Function.update st'.inQ a true, queue := st'.queue ++ [a] }
      else st
    have hst1_cap : qh + st1.queue.length + rest.length +
        (∑ u : Fin G.n, if st1.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir := by
      dsimp only [st1]
      split_ifs
      · dsimp only; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · omega
    set body : Code .standard 32 := ram[
      addr ← edgeB + jReg; tmp1 ← *addr;
      addr ← aliveB + tmp1; tmp2 ← *addr;
      if tmp2 = cOne then [
        addr ← degB + tmp1; tmp2 ← *addr;
        tmp2 ← tmp2 - cOne; *addr ← tmp2;
        addr ← inQB + tmp1; tmp2 ← *addr;
        if tmp2 = cZero then [
          *addr ← cOne;
          addr ← qB + qTail; *addr ← tmp1;
          qTail ← qTail + cOne ]
        else [ jReg ← jReg ] ]
      else [ jReg ← jReg ];
      jReg ← jReg + cOne ]
    have hstep : ∃ x₁, ExecWithin w body x x₁ 18 ∧
        StateAt G st1 qh x₁ ∧
        x₁.regs jReg = csrOffset G.adj z.val + (idx + 1) ∧
        x₁.regs jEndReg = csrOffset G.adj (z.val + 1) := by
      have hregs := hst.regs
      by_cases ha_al : st.alive a = true
      · have hpos_a : 1 ≤ st.deg a := hdeg_pos a List.mem_cons_self ha_al
        have hne_deg_iq : kInQAddr G + a.val ≠ kDegAddr G + a.val := by
          rw [kInQAddr_eq]; omega
        by_cases ha_iq : st.inQ a = true
        · have hst1_eq : st1 = { st with deg := Function.update st.deg a (st.deg a - 1) } := by
            simp [st1, ha_al, ha_iq]
          unfold body
          wram_exec [hregs.c0, hregs.c1, hregs.hedge, hregs.halive, hregs.hdeg, hregs.hinq,
            hregs.hq, hregs.hn, hregs.hm, hst.hqt, hj, hje, hedge_val, hal_a, hdg_a, hiq_a,
            hne_deg_iq, ha_al, ha_iq]
          refine ⟨?_, by wram_simp [hj]; omega, by wram_simp [hje]⟩
          rw [hst1_eq]
          refine ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
            by wram_simp [hst.hk], by wram_simp [hst.hok], by wram_simp [hst.hqh],
            by wram_simp [hst.hqt], ?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_,
            fun u => ?_, fun i hi => ?_⟩
          · have := hst1_cap; rw [hst1_eq] at this; dsimp only at this ⊢; omega
          · refine csrAt_of_above hst.hcsr fun b hb => ?_
            have hne : b ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
            wram_simp [hne]
          · have hne : kAliveAddr G + u.val ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq, kWtAddr_eq]; omega
            wram_simp [hne, hst.hal u]
          · by_cases hua : u = a
            · subst hua; wram_simp [Function.update_self]
            · have hne : kDegAddr G + u.val ≠ kDegAddr G + a.val := by
                intro h; apply hua; exact Fin.ext (by omega)
              wram_simp [hne, Function.update_of_ne hua, hst.hdg u]
          · have hne : kWtAddr G + u.val ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq]; omega
            wram_simp [hne, hst.hwt u]
          · have hne : kInQAddr G + u.val ≠ kDegAddr G + a.val := by
              rw [kInQAddr_eq]; omega
            wram_simp [hne, hst.hiq u]
          · have hne : kQAddr G + qh + i ≠ kDegAddr G + a.val := by
              rw [kQAddr_eq, kInQAddr_eq]; omega
            wram_simp [hne, hst.hqu i hi]
        · have ha_iqf : st.inQ a = false := Bool.eq_false_iff.mpr ha_iq
          have hst1_eq : st1 =
              { st with deg := Function.update st.deg a (st.deg a - 1),
                        inQ := Function.update st.inQ a true,
                        queue := st.queue ++ [a] } := by
            simp [st1, ha_al, ha_iqf]
          unfold body
          wram_exec [hregs.c0, hregs.c1, hregs.hedge, hregs.halive, hregs.hdeg, hregs.hinq,
            hregs.hq, hregs.hn, hregs.hm, hst.hqt, hj, hje, hedge_val, hal_a, hdg_a, hiq_a,
            hne_deg_iq, ha_al, ha_iqf]
          refine ⟨?_, by wram_simp [hj]; omega, by wram_simp [hje]⟩
          rw [hst1_eq]
          refine ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
            by wram_simp [hst.hk], by wram_simp [hst.hok], by wram_simp [hst.hqh],
            by wram_simp [hst.hqt, List.length_append, List.length_singleton]; omega,
            ?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun i hi => ?_⟩
          · have := hst1_cap
            rw [hst1_eq] at this
            dsimp only at this ⊢
            simp only [List.length_append, List.length_singleton] at this ⊢
            omega
          · refine csrAt_of_above hst.hcsr fun b hb => ?_
            have hne1 : b ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
            have hne2 : b ≠ kInQAddr G + a.val := by
              rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
            have hne3 : b ≠ kQAddr G + (qh + st.queue.length) := by
              rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
            wram_simp [hne1, hne2, hne3]
          · have hne1 : kAliveAddr G + u.val ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq, kWtAddr_eq]; omega
            have hne2 : kAliveAddr G + u.val ≠ kInQAddr G + a.val := by
              rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
            have hne3 : kAliveAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
              rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
            wram_simp [hne1, hne2, hne3, hst.hal u]
          · by_cases hua : u = a
            · subst hua
              have hne2 : kDegAddr G + u.val ≠ kInQAddr G + u.val := by
                rw [kInQAddr_eq]; omega
              have hne3 : kDegAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
                rw [kQAddr_eq, kInQAddr_eq]; omega
              wram_simp [hne2, hne3, Function.update_self]
            · have hne1 : kDegAddr G + u.val ≠ kDegAddr G + a.val := by
                intro h; apply hua; exact Fin.ext (by omega)
              have hne2 : kDegAddr G + u.val ≠ kInQAddr G + a.val := by
                rw [kInQAddr_eq]; omega
              have hne3 : kDegAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
                rw [kQAddr_eq, kInQAddr_eq]; omega
              wram_simp [hne1, hne2, hne3, Function.update_of_ne hua, hst.hdg u]
          · have hne1 : kWtAddr G + u.val ≠ kDegAddr G + a.val := by
              rw [kDegAddr_eq]; omega
            have hne2 : kWtAddr G + u.val ≠ kInQAddr G + a.val := by
              rw [kInQAddr_eq, kDegAddr_eq]; omega
            have hne3 : kWtAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
              rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
            wram_simp [hne1, hne2, hne3, hst.hwt u]
          · by_cases hua : u = a
            · subst hua
              have hne1 : kInQAddr G + u.val ≠ kDegAddr G + u.val := by
                rw [kInQAddr_eq]; omega
              have hne3 : kInQAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
                rw [kQAddr_eq]; omega
              wram_simp [hne1, hne3, Function.update_self]
            · have hne1 : kInQAddr G + u.val ≠ kDegAddr G + a.val := by
                rw [kInQAddr_eq]; omega
              have hne2 : kInQAddr G + u.val ≠ kInQAddr G + a.val := by
                intro h; apply hua; exact Fin.ext (by omega)
              have hne3 : kInQAddr G + u.val ≠ kQAddr G + (qh + st.queue.length) := by
                rw [kQAddr_eq]; omega
              wram_simp [hne1, hne2, hne3, Function.update_of_ne hua, hst.hiq u]
          · simp only [List.length_append, List.length_singleton] at hi
            by_cases hilt : i < st.queue.length
            · have hne1 : kQAddr G + qh + i ≠ kDegAddr G + a.val := by
                rw [kQAddr_eq, kInQAddr_eq]; omega
              have hne2 : kQAddr G + qh + i ≠ kInQAddr G + a.val := by
                rw [kQAddr_eq]; omega
              have hne3 : kQAddr G + qh + i ≠ kQAddr G + (qh + st.queue.length) := by omega
              rw [List.getElem_append_left hilt]
              wram_simp [hne1, hne2, hne3, hst.hqu i hilt]
            · have hi_eq : i = st.queue.length := by omega
              subst hi_eq
              have haddr :
                  kQAddr G + qh + st.queue.length = kQAddr G + (qh + st.queue.length) := by
                omega
              rw [List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self, List.getElem_singleton]
              wram_simp [haddr]
      · have ha_alf : st.alive a = false := Bool.eq_false_iff.mpr ha_al
        have hst1_eq : st1 = st := by simp [st1, ha_alf]
        unfold body
        wram_exec [hregs.c1, hregs.hedge, hregs.halive, hregs.hm, hregs.hn,
          hj, hje, hedge_val, hal_a, ha_alf]
        refine ⟨?_, by wram_simp [hj]; omega, by wram_simp [hje]⟩
        rw [hst1_eq]
        refine ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
          by wram_simp [hst.hk], by wram_simp [hst.hok], by wram_simp [hst.hqh],
          by wram_simp [hst.hqt], hst.hcap, hst.hcsr, hst.hal, hst.hdg, hst.hwt,
          hst.hiq, hst.hqu⟩
    obtain ⟨x₁, hex₁, hst₁, hj₁, hje₁⟩ := hstep
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hdeg_pos_rest : ∀ u ∈ rest, st1.alive u = true → 1 ≤ st1.deg u := by
      intro u hu hual
      have hua : u ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hu)
      dsimp only [st1] at hual ⊢
      split_ifs at hual ⊢
      · simp only [Function.update_of_ne hua]
        exact hdeg_pos u (List.mem_cons_of_mem _ hu) hual
      · simp only [Function.update_of_ne hua]
        exact hdeg_pos u (List.mem_cons_of_mem _ hu) hual
      · exact hdeg_pos u (List.mem_cons_of_mem _ hu) hual
    have hdeg_le_rest : ∀ u, st1.deg u ≤ G.n := by
      intro u
      dsimp only [st1]
      split_ifs
      · by_cases hua : u = a
        · subst hua; simp only [Function.update_self]; have := hdeg_le u; omega
        · simp only [Function.update_of_ne hua]; exact hdeg_le u
      · by_cases hua : u = a
        · subst hua; simp only [Function.update_self]; have := hdeg_le u; omega
        · simp only [Function.update_of_ne hua]; exact hdeg_le u
      · exact hdeg_le u
    have hrest := ih (idx + 1) st1 qh x₁ (by omega)
      (fun q hq => by
        have := hes (q + 1) (by simpa using Nat.add_lt_add_right hq 1)
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using this)
      hnd_rest hdeg_pos_rest hdeg_le_rest hst1_cap hst₁ hj₁ hje₁
    obtain ⟨y, hex₂, hsty⟩ := hrest
    refine ⟨y, ?_, ?_⟩
    · have hcond : Cond.Holds (.lt jReg jEndReg) x := by simp [hj, hje, hj_lt]
      exact (ExecWithin.loop_iter hcond hex₁ hex₂).mono (by simp; omega)
    · have hst'_eq : pushAliveNeighbors (a :: rest) st = pushAliveNeighbors rest st1 :=
        pushAliveNeighbors_cons a rest st
      simpa [hst'_eq] using hsty

theorem pushAliveNeighborsCode_spec (G : WBDDCSRInstance) {w : ℕ}
    (hfit : Fits w G.wordBound) (z : Fin G.n) (st : WState G.n) (qh : ℕ) {x : Data 32}
    (hz : x.regs zReg = z.val)
    (hdeg_pos : ∀ u ∈ G.adj z, st.alive u = true → 1 ≤ st.deg u)
    (hdeg_le : ∀ u, st.deg u ≤ G.n)
    (hcap : qh + st.queue.length + (G.adj z).length +
      (∑ u : Fin G.n, if st.alive u then (G.adj u).length else 0) ≤ G.n + G.mDir)
    (hst : StateAt G st qh x) :
    ∃ y, ExecWithin w pushAliveNeighborsCode x y (20 * (G.adj z).length + 6) ∧
      StateAt G (pushAliveNeighbors (G.adj z) st) qh y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hregs := hst.regs
  have hz_lt := z.isLt
  have hoff0 : x.mem (4 + z.val) = csrOffset G.adj z.val := hst.hcsr.1 z.val (by omega)
  have hoff1 : x.mem (4 + z.val + 1) = csrOffset G.adj (z.val + 1) := by
    simpa [Nat.add_assoc] using hst.hcsr.1 (z.val + 1) (by omega)
  have hmc0 : csrOffset G.adj z.val ≤ G.mDir :=
    G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
  have hmc1 : csrOffset G.adj (z.val + 1) ≤ G.mDir :=
    G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
  unfold pushAliveNeighborsCode
  wram_exec [hregs.c1, hregs.hoff, hregs.hn, hz, hoff0, hoff1]
  refine WP.name fun x₀ hx₀ => ?_
  have hst₁ : StateAt G st qh x₀ :=
    ⟨staticRegs_of_frame hregs (fun r hr => by rw [hx₀]; wram_simp),
     by rw [hx₀]; wram_simp [hst.hk], by rw [hx₀]; wram_simp [hst.hok],
     by rw [hx₀]; wram_simp [hst.hqh], by rw [hx₀]; wram_simp [hst.hqt],
     hst.hcap, hx₀ ▸ hst.hcsr, fun u => hx₀ ▸ hst.hal u, fun u => hx₀ ▸ hst.hdg u,
     fun u => hx₀ ▸ hst.hwt u, fun u => hx₀ ▸ hst.hiq u, fun i hi => hx₀ ▸ hst.hqu i hi⟩
  have hloop := pushAliveNeighborsLoop_spec G hfit z (G.adj z) 0 st qh x₀ (by simp)
    (fun q hq => by simp) (G.adj_nodup z) hdeg_pos hdeg_le hcap hst₁
    (by rw [hx₀]; wram_simp [hoff0]) (by rw [hx₀]; wram_simp [hoff1])
  obtain ⟨y, hexy, hsty⟩ := hloop
  exact WP.of_execWithin hexy ⟨by omega, hsty⟩

/-! ### Initialization specification -/

private lemma initLoop_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∀ (rem idx : ℕ) (x : Data 32),
      idx + rem = G.n →
      WBDDStaticRegs G x →
      x.regs kReg = G.k →
      x.regs okReg = 1 →
      x.regs qHead = 0 →
      x.regs qTail = G.n →
      x.regs vReg = idx →
      CSRAt G.adj 4 (5 + 2 * G.n) x.mem →
      (∀ v : Fin G.n, x.mem (5 + G.n + v.val) = G.weights v) →
      (∀ v : Fin G.n, v.val < idx →
        x.mem (kAliveAddr G + v.val) = 1 ∧
        x.mem (kInQAddr G + v.val) = 1 ∧
        x.mem (kQAddr G + v.val) = v.val ∧
        x.mem (kWtAddr G + v.val) = G.weights v ∧
        x.mem (kDegAddr G + v.val) = (G.adj v).length) →
      ∃ y,
        ExecWithin w (.loop (.lt vReg nReg) initLoopBody) x y (20 * rem + 2) ∧
        StateAt G (wInit G) 0 y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  intro rem
  induction rem with
  | zero =>
    intro idx x hsum hregs hk hok hqh hqt hv hcsr hwt0 hdone
    have hidx : idx = G.n := by omega
    have hnv : ¬ x.regs vReg < x.regs nReg := by rw [hv, hregs.hn]; omega
    refine ⟨x, ExecWithin.loop_exit (by simp [hnv]), ?_⟩
    refine ⟨hregs, by rw [wInit_k]; exact hk, by rw [wInit_ok]; simpa using hok, hqh,
      by rw [wInit_queue, List.length_finRange, Nat.zero_add]; exact hqt,
      by simp only [wInit_queue, wInit_alive, List.length_finRange, ↓reduceIte, G.mDir_eq_sum]
         omega,
      hcsr,
      fun v => by rw [wInit_alive]; simpa using (hdone v (hidx ▸ v.isLt)).1,
      fun v => by rw [wInit_deg]; exact (hdone v (hidx ▸ v.isLt)).2.2.2.2,
      fun v => by rw [wInit_wt]; exact (hdone v (hidx ▸ v.isLt)).2.2.2.1,
      fun v => by rw [wInit_inQ]; simpa using (hdone v (hidx ▸ v.isLt)).2.1,
      fun i hi => by
        have hi' : i < G.n := by simpa [wInit_queue] using hi
        simp only [wInit_queue, List.getElem_finRange, Fin.cast_mk]
        exact (hdone ⟨i, hi'⟩ (hidx ▸ hi')).2.2.1⟩
  | succ rem ih =>
    intro idx x hsum hregs hk hok hqh hqt hv hcsr hwt0 hdone
    have hidx_lt : idx < G.n := by omega
    let v : Fin G.n := ⟨idx, hidx_lt⟩
    have hv_wt := hwt0 v
    have hoff0 : x.mem (4 + idx) = csrOffset G.adj idx := hcsr.1 idx (by omega)
    have hoff1 : x.mem (4 + idx + 1) = csrOffset G.adj (idx + 1) := by
      simpa [Nat.add_assoc] using hcsr.1 (idx + 1) (by omega)
    have hsucc := csrOffset_succ G.adj hidx_lt
    have hmc0 : csrOffset G.adj idx ≤ G.mDir :=
      G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
    have hmc1 : csrOffset G.adj (idx + 1) ≤ G.mDir :=
      G.mDir_eq.symm ▸ csrOffset_mono G.adj (by omega)
    have hw_bound := G.weight_le_maxWeight v
    have hstep : ∃ x₁, ExecWithin w initLoopBody x x₁ 18 ∧
        WBDDStaticRegs G x₁ ∧
        x₁.regs kReg = G.k ∧
        x₁.regs okReg = 1 ∧
        x₁.regs qHead = 0 ∧
        x₁.regs qTail = G.n ∧
        x₁.regs vReg = idx + 1 ∧
        CSRAt G.adj 4 (5 + 2 * G.n) x₁.mem ∧
        (∀ u : Fin G.n, x₁.mem (5 + G.n + u.val) = G.weights u) ∧
        (∀ u : Fin G.n, u.val < idx + 1 →
          x₁.mem (kAliveAddr G + u.val) = 1 ∧
          x₁.mem (kInQAddr G + u.val) = 1 ∧
          x₁.mem (kQAddr G + u.val) = u.val ∧
          x₁.mem (kWtAddr G + u.val) = G.weights u ∧
          x₁.mem (kDegAddr G + u.val) = (G.adj u).length) := by
      have hfit1 : Fits w (kAliveAddr G + idx) :=
        hfit_bound.of_le (by simp only [kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit2 : Fits w (kInQAddr G + idx) :=
        hfit_bound.of_le (by
          simp only [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit3 : Fits w (kQAddr G + idx) :=
        hfit_bound.of_le (by
          simp only [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]
          omega)
      have hfit4 : Fits w (kWtAddr G + idx) :=
        hfit_bound.of_le (by simp only [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit5 : Fits w (kDegAddr G + idx) :=
        hfit_bound.of_le (by
          simp only [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega)
      have hfit_deg_diff : Fits w (csrOffset G.adj (idx + 1) - csrOffset G.adj idx) :=
        hfit_bound.of_le (by omega)
      have h5_1 : 5 + G.n + idx ≠ kAliveAddr G + idx := by
        rw [kAliveAddr_eq, kOutAddr_eq]; omega
      have h5_2 : 5 + G.n + idx ≠ kInQAddr G + idx := by
        rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h5_3 : 5 + G.n + idx ≠ kQAddr G + idx := by
        rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_0_1 : 4 + idx ≠ kAliveAddr G + idx := by
        rw [kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_0_2 : 4 + idx ≠ kInQAddr G + idx := by
        rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_0_3 : 4 + idx ≠ kQAddr G + idx := by
        rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_0_4 : 4 + idx ≠ kWtAddr G + idx := by
        rw [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_1_1 : 4 + idx + 1 ≠ kAliveAddr G + idx := by
        rw [kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_1_2 : 4 + idx + 1 ≠ kInQAddr G + idx := by
        rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_1_3 : 4 + idx + 1 ≠ kQAddr G + idx := by
        rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      have h4_1_4 : 4 + idx + 1 ≠ kWtAddr G + idx := by
        rw [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
      unfold initLoopBody
      wram_exec [hregs.c1, hregs.halive, hregs.hinq, hregs.hq, hregs.hwtInit, hregs.hwt,
        hregs.hoff, hregs.hdeg, hregs.hn, hregs.hm, hv, hv_wt, hoff0, hoff1,
        h5_1, h5_2, h5_3, h4_0_1, h4_0_2, h4_0_3, h4_0_4, h4_1_1, h4_1_2, h4_1_3, h4_1_4]
      refine ⟨staticRegs_of_frame hregs (fun r hr => by wram_simp),
        by wram_simp [hk], by wram_simp [hok], by wram_simp [hqh], by wram_simp [hqt],
        by wram_simp [hv], ?_, fun u => ?_, fun u hu => ?_⟩
      · refine csrAt_of_above hcsr fun b hb => ?_
        have h1 : b ≠ kAliveAddr G + idx := by rw [kAliveAddr_eq]; omega
        have h2 : b ≠ kInQAddr G + idx := by
          rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
        have h3 : b ≠ kQAddr G + idx := by
          rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
        have h4 : b ≠ kWtAddr G + idx := by rw [kWtAddr_eq, kAliveAddr_eq]; omega
        have h5 : b ≠ kDegAddr G + idx := by
          rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq]; omega
        wram_simp [h1, h2, h3, h4, h5]
      · have h1 : 5 + G.n + u.val ≠ kAliveAddr G + idx := by
          rw [kAliveAddr_eq, kOutAddr_eq]; omega
        have h2 : 5 + G.n + u.val ≠ kInQAddr G + idx := by
          rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
        have h3 : 5 + G.n + u.val ≠ kQAddr G + idx := by
          rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
        have h4 : 5 + G.n + u.val ≠ kWtAddr G + idx := by
          rw [kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
        have h5 : 5 + G.n + u.val ≠ kDegAddr G + idx := by
          rw [kDegAddr_eq, kWtAddr_eq, kAliveAddr_eq, kOutAddr_eq]; omega
        wram_simp [h1, h2, h3, h4, h5, hwt0 u]
      · by_cases hui : u.val = idx
        · have hu_eq : u = v := Fin.ext hui
          subst hu_eq
          have h12 : kAliveAddr G + idx ≠ kInQAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have h13 : kAliveAddr G + idx ≠ kQAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have h14 : kAliveAddr G + idx ≠ kWtAddr G + idx := by
            rw [kWtAddr_eq]; omega
          have h15 : kAliveAddr G + idx ≠ kDegAddr G + idx := by
            rw [kDegAddr_eq, kWtAddr_eq]; omega
          have h23 : kInQAddr G + idx ≠ kQAddr G + idx := by
            rw [kQAddr_eq]; omega
          have h24 : kInQAddr G + idx ≠ kWtAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq]; omega
          have h25 : kInQAddr G + idx ≠ kDegAddr G + idx := by
            rw [kInQAddr_eq]; omega
          have h34 : kQAddr G + idx ≠ kWtAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
          have h35 : kQAddr G + idx ≠ kDegAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq]; omega
          have h45 : kWtAddr G + idx ≠ kDegAddr G + idx := by
            rw [kDegAddr_eq]; omega
          wram_simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
            h5_1, h5_2, h5_3, show x.mem (5 + G.n + idx) = G.weights v from hv_wt]
          have hdiff : csrOffset G.adj (idx + 1) - csrOffset G.adj idx = (G.adj v).length := by
            have hsc : csrOffset G.adj (idx + 1) = csrOffset G.adj idx + (G.adj v).length := hsucc
            omega
          omega
        · have hult : u.val < idx := by omega
          have hprev := hdone u hult
          have h1 : kAliveAddr G + u.val ≠ kAliveAddr G + idx := by omega
          have h2 : kAliveAddr G + u.val ≠ kInQAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have h3 : kAliveAddr G + u.val ≠ kQAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have h4 : kAliveAddr G + u.val ≠ kWtAddr G + idx := by
            rw [kWtAddr_eq]; omega
          have h5 : kAliveAddr G + u.val ≠ kDegAddr G + idx := by
            rw [kDegAddr_eq, kWtAddr_eq]; omega
          have h6 : kInQAddr G + u.val ≠ kInQAddr G + idx := by omega
          have h7 : kInQAddr G + u.val ≠ kQAddr G + idx := by
            rw [kQAddr_eq]; omega
          have h8 : kInQAddr G + u.val ≠ kWtAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq]; omega
          have h9 : kInQAddr G + u.val ≠ kDegAddr G + idx := by
            rw [kInQAddr_eq]; omega
          have h10 : kQAddr G + u.val ≠ kQAddr G + idx := by omega
          have h11 : kQAddr G + u.val ≠ kWtAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
          have h12 : kQAddr G + u.val ≠ kDegAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq]; omega
          have h13 : kWtAddr G + u.val ≠ kWtAddr G + idx := by omega
          have h14 : kWtAddr G + u.val ≠ kDegAddr G + idx := by
            rw [kDegAddr_eq]; omega
          have h15 : kDegAddr G + u.val ≠ kDegAddr G + idx := by omega
          have hr1 : kInQAddr G + u.val ≠ kAliveAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have hr2 : kQAddr G + u.val ≠ kAliveAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq, kWtAddr_eq]; omega
          have hr3 : kQAddr G + u.val ≠ kInQAddr G + idx := by
            rw [kQAddr_eq]; omega
          have hr4 : kWtAddr G + u.val ≠ kAliveAddr G + idx := by
            rw [kWtAddr_eq]; omega
          have hr5 : kWtAddr G + u.val ≠ kInQAddr G + idx := by
            rw [kInQAddr_eq, kDegAddr_eq]; omega
          have hr6 : kWtAddr G + u.val ≠ kQAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq, kDegAddr_eq]; omega
          have hr7 : kDegAddr G + u.val ≠ kAliveAddr G + idx := by
            rw [kDegAddr_eq, kWtAddr_eq]; omega
          have hr8 : kDegAddr G + u.val ≠ kInQAddr G + idx := by
            rw [kInQAddr_eq]; omega
          have hr9 : kDegAddr G + u.val ≠ kQAddr G + idx := by
            rw [kQAddr_eq, kInQAddr_eq]; omega
          have hr10 : kDegAddr G + u.val ≠ kWtAddr G + idx := by
            rw [kDegAddr_eq]; omega
          wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
            hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10,
            hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, hprev.2.2.2.2]
    obtain ⟨x₁, hex₁, hregs₁, hk₁, hok₁, hqh₁, hqt₁, hv₁, hcsr₁, hwt₁, hdone₁⟩ := hstep
    have hrest :=
      ih (idx + 1) x₁ (by omega) hregs₁ hk₁ hok₁ hqh₁ hqt₁ hv₁ hcsr₁ hwt₁ hdone₁
    obtain ⟨y, hex₂, hsty⟩ := hrest
    refine ⟨y, ?_, hsty⟩
    have hcond : Cond.Holds (.lt vReg nReg) x := by simp [hv, hregs.hn, hidx_lt]
    exact (ExecWithin.loop_iter hcond hex₁ hex₂).mono (by simp; omega)

theorem initCode_spec (G : WBDDCSRInstance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w initCode (Data.init G.encode) y (20 * G.n + 30) ∧
      StateAt G (wInit G) 0 y := by
  have hfit_bound : Fits w (12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20) :=
    G.wordBound_eq ▸ hfit
  have hn := G.init_n (reg := 32)
  have hk := G.init_k (reg := 32)
  have hr := G.init_r (reg := 32)
  have hm : (Data.init G.encode : Data 32).mem (4 + G.n) = G.mDir :=
    (G.init_offset le_rfl).trans G.mDir_eq.symm
  unfold initCode initSetupCode
  wram_exec [hn, hk, hr, hm]
  refine WP.name fun x₀ hx₀ => ?_
  have hregs : WBDDStaticRegs G x₀ :=
    ⟨by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp,
     by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp,
     by rw [hx₀]; wram_simp [hn], by rw [hx₀]; wram_simp [hr], by rw [hx₀]; wram_simp [hm],
     by rw [hx₀]; wram_simp, by rw [hx₀]; wram_simp; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq]; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq, kAliveAddr_eq]; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq, kAliveAddr_eq, kWtAddr_eq]; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq, kAliveAddr_eq, kWtAddr_eq, kDegAddr_eq]; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq, kAliveAddr_eq, kWtAddr_eq, kDegAddr_eq,
          kInQAddr_eq]; omega,
     by rw [hx₀]; wram_simp [kOutAddr_eq, kAliveAddr_eq, kWtAddr_eq, kDegAddr_eq,
          kInQAddr_eq, kQAddr_eq]; omega,
     by rw [hx₀]; wram_simp⟩
  have hloop := initLoop_spec G hfit G.n 0 x₀ (by simp) hregs
    (by rw [hx₀]; wram_simp [hk]) (by rw [hx₀]; wram_simp) (by rw [hx₀]; wram_simp)
    (by rw [hx₀]; wram_simp [hn]) (by rw [hx₀]; wram_simp)
    (by rw [hx₀]; exact G.init_csrAt (reg := 32))
    (fun v => by rw [hx₀]; exact G.init_weight (reg := 32) v)
    (fun v hv => (Nat.not_lt_zero _ hv).elim)
  obtain ⟨y, hexy, hsty⟩ := hloop
  exact WP.of_execWithin hexy ⟨by omega, hsty⟩

end Papers.arxiv_2308_00501
