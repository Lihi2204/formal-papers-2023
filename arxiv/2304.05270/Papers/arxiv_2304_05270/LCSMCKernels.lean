module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.LCSMCModel
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Kernels for Lemma 1 (`lem:specc`): `M_1`, Sliding Windows `A`/`B`, and `M_{p+1}`

This module implements and verifies the four `O(N)` Word-RAM matrix kernels used in the `O(N k)`
`LCS-MC` algorithm (Lemma 1, `lem:specc`, `main.tex:291-306`):

* `buildM1Code`: populates `M_1` and sets `rFound = 1` iff any entry is `1`.
* `buildACode`: horizontal sliding-window sums `A[i, j] = rowWinSum M d i j`.
* `buildBCode`: vertical sliding-window sums `B[i, j] = boxWinSum M d i j`.
* `buildMNextCode`: builds `M_{p+1}` from `B` and `gc[p-1].lower`, setting `rFound`.

## Main definitions

* `MCEnv`: register and input-memory invariant shared across all phases.
* `buildM1Code`, `buildACode`, `buildBCode`, `buildMNextCode`: `Code .standard 24` kernels.

## Main results

* `exec_buildM1`, `exec_buildA`, `exec_buildB`, `exec_buildMNext`: exact execution and
  memory-framing certificates for all four kernels.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Register layout and memory map -/

/-- Register holding `m = |v|`. -/
public abbrev rM : Fin 24 := 0
/-- Register holding `n = |w|`. -/
public abbrev rN : Fin 24 := 1
/-- Register holding base address `3` of string `v`. -/
public abbrev rVBase : Fin 24 := 2
/-- Register holding base address `3 + m` of string `w`. -/
public abbrev rWBase : Fin 24 := 3
/-- Register holding base address `3 + m + n` of gap constraints `gc`. -/
public abbrev rGCBase : Fin 24 := 4
/-- Register holding base address of horizontal sliding-sum matrix `A`. -/
public abbrev rABase : Fin 24 := 5
/-- Register holding base address of 2D box sliding-sum matrix `B`. -/
public abbrev rBBase : Fin 24 := 6
/-- Register holding constant `1`. -/
public abbrev rOne : Fin 24 := 7
/-- Register holding constant `0`. -/
public abbrev rZero : Fin 24 := 8
/-- Register holding base address of the current binary DP matrix `M_p`. -/
public abbrev rMCur : Fin 24 := 9
/-- Register holding base address of the next binary DP matrix `M_{p+1}`. -/
public abbrev rMNext : Fin 24 := 10
/-- Register holding current subsequence length `p`. -/
public abbrev rP : Fin 24 := 11
/-- Register holding best common constrained subsequence length found so far. -/
public abbrev rAns : Fin 24 := 12
/-- Register holding outer-loop continuation flag (`1` to continue, `0` to halt). -/
public abbrev rCont : Fin 24 := 13
/-- Register holding phase non-emptiness flag (`1` iff current `M_p` contains a `1`). -/
public abbrev rFound : Fin 24 := 14
/-- Row loop index register. -/
public abbrev rI : Fin 24 := 15
/-- Column loop index register. -/
public abbrev rJ : Fin 24 := 16
/-- Register holding current gap lower bound `l`. -/
public abbrev rL : Fin 24 := 17
/-- Register holding current sliding-window width `d = u - l + 1`. -/
public abbrev rD : Fin 24 := 18
/-- Register holding running sliding-window sum (or `v[i]` during `buildMNext`). -/
public abbrev rSum : Fin 24 := 19
/-- Register holding row offset `i * n`. -/
public abbrev rRowOff : Fin 24 := 20
/-- Scratch register 0. -/
public abbrev rT0 : Fin 24 := 21
/-- Scratch register 1. -/
public abbrev rT1 : Fin 24 := 22
/-- Scratch register 2. -/
public abbrev rT2 : Fin 24 := 23

/-- Base address of working matrix buffer 0. -/
@[expose] public def mcBase0 (I : LCSMCInstance) : ℕ := I.encode.length + 1
/-- Formula for `mcBase0 I`. -/
public theorem mcBase0_eq (I : LCSMCInstance) : mcBase0 I = I.encode.length + 1 := rfl
/-- Base address of working matrix buffer 1. -/
@[expose] public def mcBase1 (I : LCSMCInstance) : ℕ := mcBase0 I + I.v.length * I.w.length
/-- Base address of horizontal sliding-sum matrix `A`. -/
@[expose] public def mcBaseA (I : LCSMCInstance) : ℕ := mcBase1 I + I.v.length * I.w.length
/-- Base address of 2D box sliding-sum matrix `B`. -/
@[expose] public def mcBaseB (I : LCSMCInstance) : ℕ := mcBaseA I + I.v.length * I.w.length

/-- Disjoint ping-pong buffer invariant for `(rMCur, rMNext)`. -/
@[expose] public def PairSwap (b0 b1 c nx : ℕ) : Prop :=
  (c = b0 ∧ nx = b1) ∨ (c = b1 ∧ nx = b0)

/-- Register and read-only input-memory invariant for the `LCS-MC` Word-RAM machine. -/
public structure MCEnv (I : LCSMCInstance) (st : Data 24) : Prop where
  /-- `rM = |v|`. -/
  hm : st.regs rM = I.v.length
  /-- `rN = |w|`. -/
  hn : st.regs rN = I.w.length
  /-- `rVBase = 3`. -/
  hvBase : st.regs rVBase = 3
  /-- `rWBase = 3 + |v|`. -/
  hwBase : st.regs rWBase = 3 + I.v.length
  /-- `rGCBase = 3 + |v| + |w|`. -/
  hgcBase : st.regs rGCBase = 3 + I.v.length + I.w.length
  /-- `rABase = mcBaseA I`. -/
  haBase : st.regs rABase = mcBaseA I
  /-- `rBBase = mcBaseB I`. -/
  hbBase : st.regs rBBase = mcBaseB I
  /-- `rOne = 1`. -/
  hone : st.regs rOne = 1
  /-- `rZero = 0`. -/
  hzero : st.regs rZero = 0
  /-- `(rMCur, rMNext)` is either `(mcBase0 I, mcBase1 I)` or swapped. -/
  hpair : PairSwap (mcBase0 I) (mcBase1 I) (st.regs rMCur) (st.regs rMNext)
  /-- Encoded input memory `[0 .. I.encode.length]` is untouched. -/
  hmem : ∀ a ≤ I.encode.length, st.mem a = (Data.init I.encode : Data 24).mem a

/-- Read `v[i]` from memory under `MCEnv`. -/
public theorem MCEnv.v_mem {I : LCSMCInstance} {st : Data 24} (h : MCEnv I st)
    {i : ℕ} (hi : i < I.v.length) : st.mem (3 + i) = I.v[i] := by
  have hle : 3 + i ≤ I.encode.length := by rw [I.length_encode]; omega
  rw [h.hmem _ hle, I.init_mem_v hi]

/-- Read `w[j]` from memory under `MCEnv`. -/
public theorem MCEnv.w_mem {I : LCSMCInstance} {st : Data 24} (h : MCEnv I st)
    {j : ℕ} (hj : j < I.w.length) : st.mem (3 + I.v.length + j) = I.w[j] := by
  have hle : 3 + I.v.length + j ≤ I.encode.length := by rw [I.length_encode]; omega
  rw [h.hmem _ hle, I.init_mem_w hj]

/-- Read `gc[q].lower` from memory under `MCEnv`. -/
public theorem MCEnv.gc_lower_mem {I : LCSMCInstance} {st : Data 24} (h : MCEnv I st)
    {q : ℕ} (hq : q < I.gc.length) :
    st.mem (3 + I.v.length + I.w.length + 2 * q) = I.gc[q].lower := by
  have hle : 3 + I.v.length + I.w.length + 2 * q ≤ I.encode.length := by
    rw [I.length_encode]; have := I.hgc_len; omega
  rw [h.hmem _ hle, I.init_mem_gc_lower hq]

/-- Read `gc[q].upper` from memory under `MCEnv`. -/
public theorem MCEnv.gc_upper_mem {I : LCSMCInstance} {st : Data 24} (h : MCEnv I st)
    {q : ℕ} (hq : q < I.gc.length) :
    st.mem (3 + I.v.length + I.w.length + 2 * q + 1) = I.gc[q].upper := by
  have hle : 3 + I.v.length + I.w.length + 2 * q + 1 ≤ I.encode.length := by
    rw [I.length_encode]; have := I.hgc_len; omega
  rw [h.hmem _ hle, I.init_mem_gc_upper hq]

/-- Frame preservation for `MCEnv` across any subprogram preserving fixed registers and
modifying only memory past the encoded input. -/
public theorem MCEnv.of_exec_frame {I : LCSMCInstance} {w T b len : ℕ}
    {c : Code .standard 24} {x y : Data 24}
    (hx : MCEnv I x) (he : ExecWithin w c x y T)
    (hpM : c.Preserves rM) (hpN : c.Preserves rN) (hpV : c.Preserves rVBase)
    (hpW : c.Preserves rWBase) (hpGC : c.Preserves rGCBase)
    (hpA : c.Preserves rABase) (hpB : c.Preserves rBBase)
    (hp1 : c.Preserves rOne) (hp0 : c.Preserves rZero)
    (hpMC : c.Preserves rMCur) (hpMN : c.Preserves rMNext)
    (hb : I.encode.length < b)
    (hmod : Modifies (Block.mk b len).footprint x.mem y.mem) : MCEnv I y := by
  obtain ⟨_, -, h⟩ := he
  refine ⟨(h.regs_eq hpM).trans hx.hm, (h.regs_eq hpN).trans hx.hn,
    (h.regs_eq hpV).trans hx.hvBase, (h.regs_eq hpW).trans hx.hwBase,
    (h.regs_eq hpGC).trans hx.hgcBase, (h.regs_eq hpA).trans hx.haBase,
    (h.regs_eq hpB).trans hx.hbBase, (h.regs_eq hp1).trans hx.hone,
    (h.regs_eq hp0).trans hx.hzero, ?_, fun a ha ↦ ?_⟩
  · rw [h.regs_eq hpMC, h.regs_eq hpMN]; exact hx.hpair
  · rw [hmod a (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact hx.hmem a ha

/-- Frame preservation for `MCEnv` when memory is completely unchanged. -/
public theorem MCEnv.of_exec_mem_eq {I : LCSMCInstance} {w T : ℕ}
    {c : Code .standard 24} {x y : Data 24}
    (hx : MCEnv I x) (he : ExecWithin w c x y T)
    (hpM : c.Preserves rM) (hpN : c.Preserves rN) (hpV : c.Preserves rVBase)
    (hpW : c.Preserves rWBase) (hpGC : c.Preserves rGCBase)
    (hpA : c.Preserves rABase) (hpB : c.Preserves rBBase)
    (hp1 : c.Preserves rOne) (hp0 : c.Preserves rZero)
    (hpMC : c.Preserves rMCur) (hpMN : c.Preserves rMNext)
    (hmem : y.mem = x.mem) : MCEnv I y :=
  hx.of_exec_frame he hpM hpN hpV hpW hpGC hpA hpB hp1 hp0 hpMC hpMN
    (b := I.encode.length + 1) (len := 0) (by omega) (fun _ _ ↦ by rw [hmem])

/-- Any value bounded by `8 * m * n + 4 * m + 4 * n + 32` fits under `I.FitsWidth w`. -/
public theorem fits_of_le_bound {I : LCSMCInstance} {w x : ℕ} (hw : I.FitsWidth w)
    (hx : x ≤ 8 * I.v.length * I.w.length + 4 * I.v.length + 4 * I.w.length + 32) :
    Fits w x :=
  hw.1.of_le hx

/-- All working matrix addresses lie within `8 * m * n + 4 * m + 4 * n + 32`. -/
public theorem mcBaseB_end_le (I : LCSMCInstance) :
    mcBaseB I + I.v.length * I.w.length ≤
      8 * I.v.length * I.w.length + 4 * I.v.length + 4 * I.w.length + 32 := by
  simp only [mcBaseB, mcBaseA, mcBase1, mcBase0, I.length_encode]
  have h : 2 * (I.v.length - 1) ≤ 2 * I.v.length := by omega
  nlinarith

/-- Disjointness and ordering inequalities for ping-pong matrix buffers `(c, nx)`. -/
public theorem pairSwap_bounds {I : LCSMCInstance} {c nx : ℕ}
    (hp : PairSwap (mcBase0 I) (mcBase1 I) c nx) :
    I.encode.length < c ∧ I.encode.length < nx ∧
      c + I.v.length * I.w.length ≤ mcBaseA I ∧
      nx + I.v.length * I.w.length ≤ mcBaseA I ∧
      (c + I.v.length * I.w.length ≤ nx ∨ nx + I.v.length * I.w.length ≤ c) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mcBaseA, mcBase1, mcBase0] <;> omega

/-! ## Subprogram 1: Build `M_1` (`buildM1`) -/

private def buildM1Inner : Code .standard 24 :=
  .seq (ram[ rT0 ← rWBase + rJ; rT1 ← *rT0 ])
    (.seq (.branch (.eq rL rT1) (ram[ rT2 ← #1; rFound ← #1 ]) (ram[ rT2 ← #0 ]))
      (ram[
        rT0 ← rMCur + rRowOff;
        rT0 ← rT0 + rJ;
        *rT0 ← rT2;
        rJ ← rJ + rOne ]))

private def buildM1Outer : Code .standard 24 :=
  .seq (ram[ rT0 ← rVBase + rI; rL ← *rT0; rJ ← #0 ])
    (.seq (.loop (.lt rJ rN) buildM1Inner)
      (ram[ rRowOff ← rRowOff + rN; rI ← rI + rOne ]))

/-- Kernel building `M_1` into `rMCur` and setting `rFound`. -/
public def buildM1Code : Code .standard 24 :=
  .seq (ram[ rFound ← #0; rI ← #0; rRowOff ← #0 ])
    (.loop (.lt rI rM) buildM1Outer)

private theorem exec_buildM1Inner {I : LCSMCInstance} {w i : ℕ} (hw : I.FitsWidth w)
    (hi : i < I.v.length) {x : Data 24} (hEnv : MCEnv I x)
    (hL : x.regs rL = I.v[i]) (hRow : x.regs rRowOff = i * I.w.length)
    (hj : x.regs rJ < I.w.length) (_hF : x.regs rFound ≤ 1) :
    ∃ y, ExecWithin w buildM1Inner x y 12 ∧
      y.mem = Function.update x.mem (x.regs rMCur + i * I.w.length + x.regs rJ)
        (mcMat I 1 i (x.regs rJ)) ∧
      y.regs rJ = x.regs rJ + 1 ∧
      y.regs rL = I.v[i] ∧
      y.regs rRowOff = i * I.w.length ∧
      y.regs rI = x.regs rI ∧
      y.regs rFound = (if I.v[i] = I.w[x.regs rJ] then 1 else x.regs rFound) ∧
      MCEnv I y := by
  have hb := pairSwap_bounds hEnv.hpair
  have hBnd := mcBaseB_end_le I
  have hlt := matIdx_lt hi hj
  have hpre : ExecWithin w (ram[ rT0 ← rWBase + rJ; rT1 ← *rT0 ]) x
      ((x.set rT0 (3 + I.v.length + x.regs rJ)).set rT1 I.w[x.regs rJ]) 2 := by
    wram_exec [hEnv.hwBase, hEnv.w_mem hj]
    exact fits_of_le_bound hw (by omega)
  let x1 := (x.set rT0 (3 + I.v.length + x.regs rJ)).set rT1 I.w[x.regs rJ]
  have hmc : mcMat I 1 i (x.regs rJ) = if I.v[i] = I.w[x.regs rJ] then 1 else 0 :=
    mcMat_one I hi hj
  have hbr : ∃ x2, ExecWithin (B := .standard) w
      (.branch (.eq rL rT1) (ram[ rT2 ← #1; rFound ← #1 ]) (ram[ rT2 ← #0 ])) x1 x2 4 ∧
      x2.mem = x.mem ∧
      x2.regs rT2 = mcMat I 1 i (x.regs rJ) ∧
      x2.regs rFound = (if I.v[i] = I.w[x.regs rJ] then 1 else x.regs rFound) ∧
      (∀ r : Fin 24, r ≠ rT2 → r ≠ rFound → x2.regs r = x1.regs r) := by
    by_cases heq : I.v[i] = I.w[x.regs rJ]
    · have hc : (Cond.eq rL rT1).Holds x1 := by
        rw [Cond.holds_eq]; change x.regs rL = I.w[x.regs rJ]; rw [hL, heq]
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #1; rFound ← #1 ]) x1
          ((x1.set rT2 1).set rFound 1) 2 := by
        wram_exec *
        all_goals exact fits_of_le_bound hw (by omega)
      refine ⟨(x1.set rT2 1).set rFound 1, (ExecWithin.branch_pos hc hst).mono (by omega),
        rfl, by change 1 = _; simp [hmc, heq], by change 1 = _; simp [heq],
        fun r hr1 hr2 ↦ by simp [hr1, hr2]⟩
    · have hc : ¬(Cond.eq rL rT1).Holds x1 := by
        rw [Cond.holds_eq]; change x.regs rL ≠ I.w[x.regs rJ]; rw [hL]; exact heq
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #0 ]) x1 (x1.set rT2 0) 1 := by
        wram_exec *
      refine ⟨x1.set rT2 0, (ExecWithin.branch_neg hc hst).mono (by omega),
        rfl, by change 0 = _; simp [hmc, heq], by change x.regs rFound = _; simp [heq],
        fun r hr1 _ ↦ by simp [hr1]⟩
  obtain ⟨x2, hx2, hx2mem, hx2T2, hx2F, hx2regs⟩ := hbr
  have hx2MC : x2.regs rMCur = x.regs rMCur := by rw [hx2regs _ (by decide) (by decide)]; rfl
  have hx2Row : x2.regs rRowOff = i * I.w.length := by
    rw [hx2regs _ (by decide) (by decide)]; exact hRow
  have hx2J : x2.regs rJ = x.regs rJ := by rw [hx2regs _ (by decide) (by decide)]; rfl
  have hx2One : x2.regs rOne = 1 := by rw [hx2regs _ (by decide) (by decide)]; exact hEnv.hone
  have hAB : mcBaseA I + I.v.length * I.w.length = mcBaseB I := rfl
  have hpost : ExecWithin w
      (ram[ rT0 ← rMCur + rRowOff; rT0 ← rT0 + rJ; *rT0 ← rT2; rJ ← rJ + rOne ]) x2
      ((((x2.set rT0 (x.regs rMCur + i * I.w.length)).set rT0
          (x.regs rMCur + i * I.w.length + x.regs rJ)).write
          (x.regs rMCur + i * I.w.length + x.regs rJ) (mcMat I 1 i (x.regs rJ))).set
          rJ (x.regs rJ + 1)) 4 := by
    wram_exec [hx2MC, hx2Row, hx2J, hx2T2, hx2One]
    all_goals exact fits_of_le_bound hw (by omega)
  let y := ((((x2.set rT0 (x.regs rMCur + i * I.w.length)).set rT0
      (x.regs rMCur + i * I.w.length + x.regs rJ)).write
      (x.regs rMCur + i * I.w.length + x.regs rJ) (mcMat I 1 i (x.regs rJ))).set
      rJ (x.regs rJ + 1))
  have hall : ExecWithin w buildM1Inner x y 12 :=
    (hpre.seq (hx2.seq hpost)).mono (by omega)
  have hmod : Modifies (Block.mk (x.regs rMCur) (I.v.length * I.w.length)).footprint
      x.mem y.mem := by
    change Modifies _ x.mem (Function.update x2.mem _ _)
    rw [hx2mem]
    exact modifies_mat_cell hi hj
  refine ⟨y, hall, by change Function.update x2.mem _ _ = _; rw [hx2mem], rfl,
    by obtain ⟨_, -, he⟩ := hall; rw [he.regs_eq (by decide), hL],
    by obtain ⟨_, -, he⟩ := hall; rw [he.regs_eq (by decide), hRow],
    by obtain ⟨_, -, he⟩ := hall; exact he.regs_eq (by decide),
    by change x2.regs rFound = _; exact hx2F,
    hEnv.of_exec_frame hall (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb.1 hmod⟩

/-- Initializing `rFound`, `rI`, `rRowOff` to `0` preserves `MCEnv I`. -/
private theorem mcEnv_init_found {I : LCSMCInstance} {w : ℕ} {x : Data 24} (hEnv : MCEnv I x) :
    let x0 := ((x.set rFound 0).set rI 0).set rRowOff 0
    ExecWithin (B := .standard) w (ram[ rFound ← #0; rI ← #0; rRowOff ← #0 ]) x x0 3 ∧
      x0.regs rI = 0 ∧ MCEnv I x0 := by
  have hsetup : ExecWithin (B := .standard) w (ram[ rFound ← #0; rI ← #0; rRowOff ← #0 ]) x
      (((x.set rFound 0).set rI 0).set rRowOff 0) 3 := by
    wram_exec *
  exact ⟨hsetup, rfl, hEnv.of_exec_mem_eq hsetup (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩

/-- Loading `v[s.regs rI]` into register `rDst` (`rDst ≥ 11`) and resetting `rJ ← 0` preserves
`MCEnv I`. -/
private theorem mcEnv_load_v_init_j {I : LCSMCInstance} {w : ℕ} (hw : I.FitsWidth w)
    {s : Data 24} (hsEnv : MCEnv I s) (hsI : s.regs rI < I.v.length) (rDst : Fin 24)
    (hDst : 11 ≤ rDst.1) :
    let s1 := ((s.set rT0 (3 + s.regs rI)).set rDst I.v[s.regs rI]).set rJ 0
    ExecWithin (B := .standard) w (ram[ rT0 ← rVBase + rI; rDst ← *rT0; rJ ← #0 ]) s s1 3 ∧
      s1.regs rJ = 0 ∧ MCEnv I s1 := by
  have hpre : ExecWithin w (ram[ rT0 ← rVBase + rI; rDst ← *rT0; rJ ← #0 ]) s
      (((s.set rT0 (3 + s.regs rI)).set rDst I.v[s.regs rI]).set rJ 0) 3 := by
    wram_exec [hsEnv.hvBase, hsEnv.v_mem hsI]
    exact fits_of_le_bound hw (by omega)
  have hkeep : ∀ r : Fin 24, r.1 < 11 →
      (((s.set rT0 (3 + s.regs rI)).set rDst I.v[s.regs rI]).set rJ 0).regs r = s.regs r := by
    intro r hr
    have h1 : r ≠ rJ := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    have h2 : r ≠ rDst := Fin.ne_of_val_ne (by omega)
    have h3 : r ≠ rT0 := Fin.ne_of_val_ne (by change r.1 ≠ 21; omega)
    simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  refine ⟨hpre, rfl, ?_⟩
  exact ⟨(hkeep rM (by decide)).trans hsEnv.hm, (hkeep rN (by decide)).trans hsEnv.hn,
    (hkeep rVBase (by decide)).trans hsEnv.hvBase, (hkeep rWBase (by decide)).trans hsEnv.hwBase,
    (hkeep rGCBase (by decide)).trans hsEnv.hgcBase, (hkeep rABase (by decide)).trans hsEnv.haBase,
    (hkeep rBBase (by decide)).trans hsEnv.hbBase, (hkeep rOne (by decide)).trans hsEnv.hone,
    (hkeep rZero (by decide)).trans hsEnv.hzero,
    by rw [hkeep rMCur (by decide), hkeep rMNext (by decide)]; exact hsEnv.hpair, hsEnv.hmem⟩

/-- Advancing `rRowOff ← rRowOff + rN; rI ← rI + rOne` at the end of a row preserves `MCEnv I`. -/
private theorem mcEnv_row_advance {I : LCSMCInstance} {w i : ℕ} (hw : I.FitsWidth w)
    {s2 : Data 24} (hs2Env : MCEnv I s2) (hi : i < I.v.length)
    (hs2I : s2.regs rI = i) (hs2Row : s2.regs rRowOff = i * I.w.length) :
    let s3 := (s2.set rRowOff (i * I.w.length + I.w.length)).set rI (i + 1)
    ExecWithin (B := .standard) w (ram[ rRowOff ← rRowOff + rN; rI ← rI + rOne ]) s2 s3 2 ∧
      MCEnv I s3 := by
  have hmul_le : i * I.w.length + I.w.length ≤ I.v.length * I.w.length := by
    have := Nat.mul_le_mul_right I.w.length hi
    rw [Nat.succ_mul] at this; exact this
  have h8 : I.v.length * I.w.length ≤ 8 * I.v.length * I.w.length := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hpost : ExecWithin w (ram[ rRowOff ← rRowOff + rN; rI ← rI + rOne ]) s2
      ((s2.set rRowOff (i * I.w.length + I.w.length)).set rI (i + 1)) 2 := by
    wram_exec [hs2Row, hs2Env.hn, hs2I, hs2Env.hone]
    · exact fits_of_le_bound hw (by omega)
    · exact fits_of_le_bound hw (by omega)
  exact ⟨hpost, hs2Env.of_exec_mem_eq hpost (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩

/-- Execution certificate for `buildM1Code`. -/
public theorem exec_buildM1 {I : LCSMCInstance} {w : ℕ} (hw : I.FitsWidth w)
    {x : Data 24} (hEnv : MCEnv I x) :
    ∃ y, ExecWithin w buildM1Code x y (I.v.length * (I.w.length * 14 + 14) + 8) ∧
      MatAt (x.regs rMCur) I.v.length I.w.length (mcMat I 1) y.mem ∧
      y.regs rMCur = x.regs rMCur ∧
      y.regs rFound ≤ 1 ∧
      (y.regs rFound = 1 ↔ ∃ i < I.v.length, ∃ j < I.w.length, mcMat I 1 i j = 1) ∧
      Modifies (Block.mk (x.regs rMCur) (I.v.length * I.w.length)).footprint x.mem y.mem ∧
      MCEnv I y := by
  have hb := pairSwap_bounds hEnv.hpair
  have hBnd := mcBaseB_end_le I
  let x0 := ((x.set rFound 0).set rI 0).set rRowOff 0
  obtain ⟨hsetup, hx0I, hEnv0⟩ := mcEnv_init_found (w := w) hEnv
  let P_out (i : ℕ) (s : Data 24) : Prop :=
    MCEnv I s ∧ s.regs rMCur = x.regs rMCur ∧ s.regs rRowOff = i * I.w.length ∧
    s.regs rFound ≤ 1 ∧
    (∀ i' < i, ∀ j < I.w.length, s.mem (x.regs rMCur + i' * I.w.length + j) = mcMat I 1 i' j) ∧
    (s.regs rFound = 1 ↔ ∃ i' < i, ∃ j < I.w.length, mcMat I 1 i' j = 1) ∧
    Modifies (Block.mk (x.regs rMCur) (I.v.length * I.w.length)).footprint x.mem s.mem
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (index := rI) (limit := rM)
    (N := I.v.length) (T := I.w.length * 14 + 12) (body := buildM1Outer) P_out
    (fun s hs ↦ hs.1.hm)
    (fun s hs hi ↦ by
      rcases hs with ⟨hsEnv, hsMC, hsRow, hsF, hsMat, hsFiff, hsMod⟩
      have hsI : s.regs rI < I.v.length := hi
      let s1 := ((s.set rT0 (3 + s.regs rI)).set rL I.v[s.regs rI]).set rJ 0
      obtain ⟨hpre, hs1J, hs1Env⟩ := mcEnv_load_v_init_j hw hsEnv hsI rL (by decide)
      let P_in (j : ℕ) (t : Data 24) : Prop :=
        MCEnv I t ∧ t.regs rMCur = x.regs rMCur ∧ t.regs rI = s.regs rI ∧
        t.regs rL = I.v[s.regs rI] ∧ t.regs rRowOff = s.regs rI * I.w.length ∧
        t.regs rFound ≤ 1 ∧
        (∀ i' < s.regs rI, ∀ j' < I.w.length,
          t.mem (x.regs rMCur + i' * I.w.length + j') = mcMat I 1 i' j') ∧
        (∀ j' < j, t.mem (x.regs rMCur + s.regs rI * I.w.length + j') = mcMat I 1 (s.regs rI) j') ∧
        (t.regs rFound = 1 ↔
          (∃ i' < s.regs rI, ∃ j' < I.w.length, mcMat I 1 i' j' = 1) ∨
          (∃ j' < j, mcMat I 1 (s.regs rI) j' = 1)) ∧
        Modifies (Block.mk (x.regs rMCur) (I.v.length * I.w.length)).footprint x.mem t.mem
      obtain ⟨s2, hs2, hPs2, _⟩ := ExecWithin.loop_count (index := rJ) (limit := rN)
        (N := I.w.length) (T := 12) (body := buildM1Inner) P_in
        (fun t ht ↦ ht.1.hn)
        (fun t ht hj ↦ by
          rcases ht with ⟨htEnv, htMC, htI, htL, htRow, htF, htPrev, htCur, htFiff, htMod⟩
          obtain ⟨u, hu, humem, huJ, huL, huRow, huI, huF, huEnv⟩ :=
            exec_buildM1Inner hw (htI ▸ hsI) htEnv (by simpa [htI] using htL)
              (by simpa [htI] using htRow) hj htF
          have huMC : u.regs rMCur = x.regs rMCur := by
            obtain ⟨_, -, he⟩ := hu; exact (he.regs_eq (by decide)).trans htMC
          refine ⟨u, hu, ⟨huEnv, huMC, huI.trans htI, by simpa [htI] using huL,
            by simpa [htI] using huRow, by split_ifs at huF <;> omega, ?_, ?_, ?_, ?_⟩, huJ⟩
          · intro i' hi' j' hj'
            rw [humem, htMC, update_mat_ne hj hj' (Or.inl (by omega))]
            exact htPrev i' hi' j' hj'
          · intro j' hj'
            rw [humem, htMC]
            by_cases hjj : j' = t.regs rJ
            · subst hjj; rw [htI, Function.update_self]
            · rw [update_mat_ne hj (by omega) (Or.inr hjj)]
              exact htCur j' (by omega)
          · rw [huF]
            by_cases heq : I.v[t.regs rI] = I.w[t.regs rJ]
            · rw [ite_eq_left heq]
              have heq' : I.v[s.regs rI] = I.w[t.regs rJ] := by simpa [htI] using heq
              refine ⟨fun _ ↦ Or.inr ⟨t.regs rJ, by omega, ?_⟩, fun _ ↦ rfl⟩
              rw [mcMat_one I hsI hj, ite_eq_left heq']
            · rw [ite_eq_right heq, htFiff]
              have heq' : I.v[s.regs rI] ≠ I.w[t.regs rJ] := by simpa [htI] using heq
              constructor
              · rintro (h1 | ⟨j', hj', h1⟩)
                · exact Or.inl h1
                · exact Or.inr ⟨j', by omega, h1⟩
              · rintro (h1 | ⟨j', hj', h1⟩)
                · exact Or.inl h1
                · by_cases hjj : j' = t.regs rJ
                  · subst hjj; rw [mcMat_one I hsI hj, ite_eq_right heq'] at h1; omega
                  · exact Or.inr ⟨j', by omega, h1⟩
          · refine modifies_trans htMod ?_
            rw [humem, htMC]
            exact modifies_mat_cell (htI ▸ hsI) hj)
        (show s1.regs rJ ≤ I.w.length from Nat.zero_le _)
        ⟨hs1Env, hsMC, rfl, rfl, hsRow, hsF, hsMat, fun _ hj' ↦ by rw [hs1J] at hj'; omega,
          by rw [hs1J]; change s.regs rFound = 1 ↔ _; simpa using hsFiff, hsMod⟩
      rcases hPs2 with ⟨hs2Env, hs2MC, hs2I, _, hs2Row, hs2F, hs2Prev, hs2Cur, hs2Fiff, hs2Mod⟩
      let s3 := (s2.set rRowOff (s.regs rI * I.w.length + I.w.length)).set rI (s.regs rI + 1)
      obtain ⟨hpost, hs3Env⟩ := mcEnv_row_advance hw hs2Env hsI hs2I hs2Row
      refine ⟨s3, (hpre.seq (hs2.seq hpost)).mono (by rw [hs1J]; omega),
        ⟨hs3Env, hs2MC, by change s.regs rI * I.w.length + I.w.length = _; ring,
          hs2F, ?_, ?_, hs2Mod⟩, rfl⟩
      · intro i' hi' j' hj'
        by_cases hii : i' = s.regs rI
        · subst hii; exact hs2Cur j' hj'
        · exact hs2Prev i' (by omega) j' hj'
      · rw [show s3.regs rFound = s2.regs rFound from rfl, hs2Fiff]
        constructor
        · rintro (⟨i', hi', j', hj', h1⟩ | ⟨j', hj', h1⟩)
          · exact ⟨i', by omega, j', hj', h1⟩
          · exact ⟨s.regs rI, by omega, j', hj', h1⟩
        · rintro ⟨i', hi', j', hj', h1⟩
          by_cases hii : i' = s.regs rI
          · subst hii; exact Or.inr ⟨j', hj', h1⟩
          · exact Or.inl ⟨i', by omega, j', hj', h1⟩)
    (show x0.regs rI ≤ I.v.length from Nat.zero_le _)
    ⟨hEnv0, rfl, by rw [hx0I]; change 0 = 0 * I.w.length; simp,
      show x0.regs rFound ≤ 1 from Nat.zero_le _, fun _ hi' ↦ by rw [hx0I] at hi'; omega,
      by rw [hx0I]; change 0 = 1 ↔ _; simp, fun _ _ ↦ rfl⟩
  rcases hPy with ⟨hyEnv, hyMC, _, hyF, hyMat, hyFiff, hyMod⟩
  exact ⟨y, (hsetup.seq hy).mono (by rw [hx0I]; simp only [Nat.sub_zero]; ring_nf; omega),
    ⟨hyMat⟩, hyMC, hyF, hyFiff, hyMod, hyEnv⟩

/-! ## Subprogram 2: Horizontal sliding window `A` (`buildA`) -/

private def buildAInner : Code .standard 24 :=
  .seq (ram[ rT0 ← rMCur + rRowOff; rT0 ← rT0 + rJ; rT1 ← *rT0; rSum ← rSum + rT1 ])
    (.seq (.branch (.lt rJ rD) (ram[ rT2 ← rZero ])
        (ram[
          rT0 ← rJ - rD;
          rT0 ← rRowOff + rT0;
          rT0 ← rMCur + rT0;
          rT1 ← *rT0;
          rSum ← rSum - rT1 ]))
      (ram[
        rT0 ← rABase + rRowOff;
        rT0 ← rT0 + rJ;
        *rT0 ← rSum;
        rJ ← rJ + rOne ]))

private def buildAOuter : Code .standard 24 :=
  .seq (ram[ rSum ← #0; rJ ← #0 ])
    (.seq (.loop (.lt rJ rN) buildAInner)
      (ram[ rRowOff ← rRowOff + rN; rI ← rI + rOne ]))

/-- Kernel computing horizontal sliding-window sums `A = rowWinSum M d` into `mcBaseA I`. -/
public def buildACode : Code .standard 24 :=
  .seq (ram[ rI ← #0; rRowOff ← #0 ])
    (.loop (.lt rI rM) buildAOuter)

/-- Execution certificate for `buildACode`. -/
public theorem exec_buildA {I : LCSMCInstance} {w d : ℕ} {M : ℕ → ℕ → ℕ}
    (hw : I.FitsWidth w) (hd : 1 ≤ d) (hM1 : ∀ i j, M i j ≤ 1)
    {x : Data 24} (hEnv : MCEnv I x)
    (hD : x.regs rD = d) (hMat : MatAt (x.regs rMCur) I.v.length I.w.length M x.mem) :
    ∃ y, ExecWithin w buildACode x y (I.v.length * (I.w.length * 19 + 11) + 6) ∧
      MatAt (mcBaseA I) I.v.length I.w.length (rowWinSum M d) y.mem ∧
      y.regs rMCur = x.regs rMCur ∧ y.regs rMNext = x.regs rMNext ∧
      y.regs rP = x.regs rP ∧ y.regs rAns = x.regs rAns ∧
      y.regs rL = x.regs rL ∧ y.regs rD = d ∧
      Modifies (Block.mk (mcBaseA I) (I.v.length * I.w.length)).footprint x.mem y.mem ∧
      MCEnv I y := by
  have hb := pairSwap_bounds hEnv.hpair
  have hBnd := mcBaseB_end_le I
  have hAB : mcBaseA I + I.v.length * I.w.length = mcBaseB I := rfl
  have hAbnd : I.encode.length < mcBaseA I := by omega
  have hsetup : ExecWithin (B := .standard) w (ram[ rI ← #0; rRowOff ← #0 ]) x
      ((x.set rI 0).set rRowOff 0) 2 := by
    wram_exec *
  let x0 := (x.set rI 0).set rRowOff 0
  have hx0I : x0.regs rI = 0 := rfl
  have hEnv0 : MCEnv I x0 :=
    hEnv.of_exec_mem_eq hsetup (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  let P_out (i : ℕ) (s : Data 24) : Prop :=
    MCEnv I s ∧ s.regs rMCur = x.regs rMCur ∧ s.regs rD = d ∧
    s.regs rRowOff = i * I.w.length ∧
    (∀ i' < i, ∀ j < I.w.length,
      s.mem (mcBaseA I + i' * I.w.length + j) = rowWinSum M d i' j) ∧
    Modifies (Block.mk (mcBaseA I) (I.v.length * I.w.length)).footprint x.mem s.mem
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (index := rI) (limit := rM)
    (N := I.v.length) (T := I.w.length * 19 + 9) (body := buildAOuter) P_out
    (fun s hs ↦ hs.1.hm)
    (fun s hs hi ↦ by
      rcases hs with ⟨hsEnv, hsMC, hsD, hsRow, hsA, hsMod⟩
      have hsI : s.regs rI < I.v.length := hi
      have hpre : ExecWithin (B := .standard) w (ram[ rSum ← #0; rJ ← #0 ]) s
          ((s.set rSum 0).set rJ 0) 2 := by
        wram_exec *
      let s1 := (s.set rSum 0).set rJ 0
      have hs1J : s1.regs rJ = 0 := rfl
      have hs1Env : MCEnv I s1 :=
        hsEnv.of_exec_mem_eq hpre (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      let P_in (j : ℕ) (t : Data 24) : Prop :=
        MCEnv I t ∧ t.regs rMCur = x.regs rMCur ∧ t.regs rD = d ∧
        t.regs rI = s.regs rI ∧ t.regs rRowOff = s.regs rI * I.w.length ∧
        t.regs rSum = (if j = 0 then 0 else rowWinSum M d (s.regs rI) (j - 1)) ∧
        (∀ i' < s.regs rI, ∀ j' < I.w.length,
          t.mem (mcBaseA I + i' * I.w.length + j') = rowWinSum M d i' j') ∧
        (∀ j' < j,
          t.mem (mcBaseA I + s.regs rI * I.w.length + j') = rowWinSum M d (s.regs rI) j') ∧
        Modifies (Block.mk (mcBaseA I) (I.v.length * I.w.length)).footprint x.mem t.mem
      obtain ⟨s2, hs2, hPs2, _⟩ := ExecWithin.loop_count (index := rJ) (limit := rN)
        (N := I.w.length) (T := 17) (body := buildAInner) P_in
        (fun t ht ↦ ht.1.hn)
        (fun t ht hj ↦ by
          rcases ht with ⟨htEnv, htMC, htD, htI, htRow, htSum, htPrev, htCur, htMod⟩
          have htMat : MatAt (x.regs rMCur) I.v.length I.w.length M t.mem :=
            matAt_of_modifies hMat (Or.inl hb.2.2.1) htMod
          have hlt := matIdx_lt hsI hj
          have hMcur : t.mem (x.regs rMCur + s.regs rI * I.w.length + t.regs rJ) =
              M (s.regs rI) (t.regs rJ) := htMat.get _ hsI _ hj
          have hsum_le : t.regs rSum ≤ I.w.length := by
            rw [htSum]; split_ifs
            · omega
            · have := rowWinSum_le_of_le_one hM1 d (s.regs rI) (t.regs rJ - 1); omega
          have hMle := hM1 (s.regs rI) (t.regs rJ)
          have hstep1 : ExecWithin w
              (ram[ rT0 ← rMCur + rRowOff; rT0 ← rT0 + rJ; rT1 ← *rT0; rSum ← rSum + rT1 ]) t
              ((((t.set rT0 (x.regs rMCur + s.regs rI * I.w.length)).set rT0
                (x.regs rMCur + s.regs rI * I.w.length + t.regs rJ)).set rT1
                (M (s.regs rI) (t.regs rJ))).set rSum (t.regs rSum +
                  M (s.regs rI) (t.regs rJ))) 4 := by
            wram_exec [htMC, htRow, hMcur]
            all_goals exact fits_of_le_bound hw (by omega)
          let t1 := ((((t.set rT0 (x.regs rMCur + s.regs rI * I.w.length)).set rT0
            (x.regs rMCur + s.regs rI * I.w.length + t.regs rJ)).set rT1
            (M (s.regs rI) (t.regs rJ))).set rSum (t.regs rSum + M (s.regs rI) (t.regs rJ)))
          have hnextSum : (t.regs rSum + M (s.regs rI) (t.regs rJ)) -
              (if d ≤ t.regs rJ then M (s.regs rI) (t.regs rJ - d) else 0) =
              rowWinSum M d (s.regs rI) (t.regs rJ) := by
            cases hj0 : t.regs rJ with
            | zero =>
              have hltD : ¬d ≤ 0 := by omega
              simp [htSum, hj0, hltD, rowWinSum_zero M hd]
            | succ j' =>
              have hrec := rowWinSum_succ M hd (s.regs rI) j'
              have hsum' : t.regs rSum = rowWinSum M d (s.regs rI) j' := by
                simp [htSum, hj0]
              rw [hsum']; omega
          have hbr : ∃ t2, ExecWithin w
              (.branch (.lt rJ rD) (ram[ rT2 ← rZero ])
                (ram[ rT0 ← rJ - rD; rT0 ← rRowOff + rT0; rT0 ← rMCur + rT0;
                      rT1 ← *rT0; rSum ← rSum - rT1 ])) t1 t2 7 ∧
              t2.mem = t.mem ∧
              t2.regs rSum = rowWinSum M d (s.regs rI) (t.regs rJ) ∧
              (∀ r : Fin 24, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rSum →
                t2.regs r = t1.regs r) := by
            by_cases hjd : t.regs rJ < d
            · have hc : (Cond.lt rJ rD).Holds t1 := by
                rw [Cond.holds_lt]; change t.regs rJ < t.regs rD; rw [htD]; exact hjd
              have hnotle : ¬d ≤ t.regs rJ := by omega
              have hst : ExecWithin (B :=
                .standard) w (ram[ rT2 ← rZero ]) t1 (t1.set rT2 0) 1 := by
                wram_exec [show t1.regs rZero = 0 from htEnv.hzero]
              refine ⟨t1.set rT2 0, (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
                by change t.regs rSum + M (s.regs rI) (t.regs rJ) =
                  _; simpa [hnotle] using hnextSum,
                fun r _ _ hr2 _ ↦ by simp [hr2]⟩
            · have hc : ¬(Cond.lt rJ rD).Holds t1 := by
                rw [Cond.holds_lt]; change ¬t.regs rJ < t.regs rD; rw [htD]; exact hjd
              have hdle : d ≤ t.regs rJ := by omega
              have hjsub : t.regs rJ - d < I.w.length := by omega
              have hltSub := matIdx_lt hsI hjsub
              have hMold : t1.mem (x.regs rMCur + (s.regs rI * I.w.length + (t.regs rJ - d))) =
                  M (s.regs rI) (t.regs rJ - d) := by
                change t.mem _ = _
                rw [← Nat.add_assoc]
                exact htMat.get _ hsI _ hjsub
              have hst : ExecWithin w
                  (ram[ rT0 ← rJ - rD; rT0 ← rRowOff + rT0; rT0 ← rMCur + rT0;
                        rT1 ← *rT0; rSum ← rSum - rT1 ]) t1
                  (((((t1.set rT0 (t.regs rJ - d)).set rT0
                    (s.regs rI * I.w.length + (t.regs rJ - d))).set rT0
                    (x.regs rMCur + (s.regs rI * I.w.length + (t.regs rJ - d)))).set rT1
                    (M (s.regs rI) (t.regs rJ - d))).set rSum
                    (t.regs rSum +
                      M (s.regs rI) (t.regs rJ) - M (s.regs rI) (t.regs rJ - d))) 5 := by
                wram_exec [show t1.regs rJ = t.regs rJ from rfl,
                  show t1.regs rD = d from htD,
                  show t1.regs rRowOff = s.regs rI * I.w.length from htRow,
                  show t1.regs rMCur = x.regs rMCur from htMC,
                  show t1.regs rSum = t.regs rSum + M (s.regs rI) (t.regs rJ) from rfl, hMold]
                all_goals exact fits_of_le_bound hw (by omega)
              refine ⟨_, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
                by simpa [hdle] using hnextSum,
                fun r hr0 hr1 _ hrS ↦ by simp [hr0, hr1, hrS]⟩
          obtain ⟨t2, ht2, ht2mem, ht2Sum, ht2regs⟩ := hbr
          have ht2A : t2.regs rABase = mcBaseA I := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htEnv.haBase
          have ht2Row : t2.regs rRowOff = s.regs rI * I.w.length := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htRow
          have ht2J : t2.regs rJ = t.regs rJ := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; rfl
          have ht2One : t2.regs rOne = 1 := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htEnv.hone
          have hstep3 : ExecWithin w
              (ram[ rT0 ← rABase + rRowOff; rT0 ← rT0 + rJ; *rT0 ← rSum; rJ ← rJ + rOne ]) t2
              ((((t2.set rT0 (mcBaseA I + s.regs rI * I.w.length)).set rT0
                (mcBaseA I + s.regs rI * I.w.length + t.regs rJ)).write
                (mcBaseA I + s.regs rI * I.w.length + t.regs rJ)
                (rowWinSum M d (s.regs rI) (t.regs rJ))).set rJ (t.regs rJ + 1)) 4 := by
            wram_exec [ht2A, ht2Row, ht2J, ht2Sum, ht2One]
            all_goals exact fits_of_le_bound hw (by omega)
          let u := ((((t2.set rT0 (mcBaseA I + s.regs rI * I.w.length)).set rT0
            (mcBaseA I + s.regs rI * I.w.length + t.regs rJ)).write
            (mcBaseA I + s.regs rI * I.w.length + t.regs rJ)
            (rowWinSum M d (s.regs rI) (t.regs rJ))).set rJ (t.regs rJ + 1))
          have hall : ExecWithin w buildAInner t u 17 :=
            (hstep1.seq (ht2.seq hstep3)).mono (by omega)
          have humem : u.mem = Function.update t.mem
              (mcBaseA I + s.regs rI * I.w.length + t.regs rJ)
              (rowWinSum M d (s.regs rI) (t.regs rJ)) := by
            change Function.update t2.mem _ _ = _; rw [ht2mem]
          have hmod_step : Modifies (Block.mk (mcBaseA I) (I.v.length * I.w.length)).footprint
              t.mem u.mem := by rw [humem]; exact modifies_mat_cell hsI hj
          have huEnv : MCEnv I u :=
            htEnv.of_exec_frame hall (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              hAbnd hmod_step
          obtain ⟨_, -, he⟩ := id hall
          refine ⟨u, hall, ⟨huEnv, (he.regs_eq (by decide)).trans htMC,
            (he.regs_eq (by decide)).trans htD, (he.regs_eq (by decide)).trans htI,
            (he.regs_eq (by decide)).trans htRow,
            by change t2.regs rSum = _; simp [ht2Sum], ?_, ?_,
            modifies_trans htMod hmod_step⟩, rfl⟩
          · intro i' hi' j' hj'
            rw [humem, update_mat_ne hj hj' (Or.inl (by omega))]
            exact htPrev i' hi' j' hj'
          · intro j' hj'
            rw [humem]
            by_cases hjj : j' = t.regs rJ
            · subst hjj; rw [Function.update_self]
            · rw [update_mat_ne hj (by omega) (Or.inr hjj)]
              exact htCur j' (by omega))
        (show s1.regs rJ ≤ I.w.length from Nat.zero_le _)
        ⟨hs1Env, hsMC, hsD, rfl, hsRow, by rw [hs1J]; rfl, hsA,
          fun _ hj' ↦ by rw [hs1J] at hj'; omega, hsMod⟩
      rcases hPs2 with ⟨hs2Env, hs2MC, hs2D, hs2I, hs2Row, _, hs2Prev, hs2Cur, hs2Mod⟩
      let s3 := (s2.set rRowOff (s.regs rI * I.w.length + I.w.length)).set rI (s.regs rI + 1)
      obtain ⟨hpost, hs3Env⟩ := mcEnv_row_advance hw hs2Env hsI hs2I hs2Row
      refine ⟨s3, (hpre.seq (hs2.seq hpost)).mono (by rw [hs1J]; simp only [Nat.sub_zero]; omega),
        ⟨hs3Env, hs2MC, hs2D, by change s.regs rI * I.w.length + I.w.length = _; ring,
          ?_, hs2Mod⟩, rfl⟩
      intro i' hi' j' hj'
      by_cases hii : i' = s.regs rI
      · subst hii; exact hs2Cur j' hj'
      · exact hs2Prev i' (by omega) j' hj')
    (show x0.regs rI ≤ I.v.length from Nat.zero_le _)
    ⟨hEnv0, rfl, hD, by rw [hx0I]; change 0 = 0 * I.w.length; simp,
      fun _ hi' ↦ by rw [hx0I] at hi'; omega, fun _ _ ↦ rfl⟩
  rcases hPy with ⟨hyEnv, _, _, _, hyA, hyMod⟩
  have hall : ExecWithin w buildACode x y (I.v.length * (I.w.length * 19 + 11) + 6) :=
    (hsetup.seq hy).mono (by rw [hx0I]; simp only [Nat.sub_zero]; ring_nf; omega)
  obtain ⟨_, -, he⟩ := id hall
  exact ⟨y, hall, ⟨hyA⟩, he.regs_eq (by decide), he.regs_eq (by decide),
    he.regs_eq (by decide), he.regs_eq (by decide), he.regs_eq (by decide),
    (he.regs_eq (by decide)).trans hD, hyMod, hyEnv⟩

/-! ## Subprogram 3: Vertical sliding window `B` (`buildB`) -/

private def buildBInner : Code .standard 24 :=
  .seq (ram[ rT0 ← rABase + rRowOff; rT0 ← rT0 + rJ; rT1 ← *rT0; rSum ← rSum + rT1 ])
    (.seq (.branch (.lt rI rD) (ram[ rT2 ← rZero ])
        (ram[
          rT0 ← rI - rD;
          rT0 ← rT0 * rN;
          rT0 ← rT0 + rJ;
          rT0 ← rABase + rT0;
          rT1 ← *rT0;
          rSum ← rSum - rT1 ]))
      (ram[
        rT0 ← rBBase + rRowOff;
        rT0 ← rT0 + rJ;
        *rT0 ← rSum;
        rRowOff ← rRowOff + rN;
        rI ← rI + rOne ]))

private def buildBOuter : Code .standard 24 :=
  .seq (ram[ rSum ← #0; rI ← #0; rRowOff ← #0 ])
    (.seq (.loop (.lt rI rM) buildBInner)
      (ram[ rJ ← rJ + rOne ]))

/-- Kernel computing vertical sliding-window sums `B = boxWinSum M d` into `mcBaseB I`. -/
public def buildBCode : Code .standard 24 :=
  .seq (ram[ rJ ← #0 ])
    (.loop (.lt rJ rN) buildBOuter)

/-- Execution certificate for `buildBCode`. -/
public theorem exec_buildB {I : LCSMCInstance} {w d : ℕ} {M : ℕ → ℕ → ℕ}
    (hw : I.FitsWidth w) (hd : 1 ≤ d) (hM1 : ∀ i j, M i j ≤ 1)
    {x : Data 24} (hEnv : MCEnv I x)
    (hD : x.regs rD = d) (hMatA : MatAt (mcBaseA I) I.v.length I.w.length (rowWinSum M d) x.mem) :
    ∃ y, ExecWithin w buildBCode x y (I.w.length * (I.v.length * 21 + 11) + 5) ∧
      MatAt (mcBaseB I) I.v.length I.w.length (boxWinSum M d) y.mem ∧
      y.regs rMCur = x.regs rMCur ∧ y.regs rMNext = x.regs rMNext ∧
      y.regs rP = x.regs rP ∧ y.regs rAns = x.regs rAns ∧
      y.regs rL = x.regs rL ∧
      Modifies (Block.mk (mcBaseB I) (I.v.length * I.w.length)).footprint x.mem y.mem ∧
      MCEnv I y := by
  have hBnd := mcBaseB_end_le I
  have hAB : mcBaseA I + I.v.length * I.w.length = mcBaseB I := rfl
  have hBbnd : I.encode.length < mcBaseB I := by
    simp only [mcBaseB, mcBaseA, mcBase1, mcBase0]; omega
  have hsetup : ExecWithin (B := .standard) w (ram[ rJ ← #0 ]) x (x.set rJ 0) 1 := by
    wram_exec *
  let x0 := x.set rJ 0
  have hx0J : x0.regs rJ = 0 := rfl
  have hEnv0 : MCEnv I x0 :=
    hEnv.of_exec_mem_eq hsetup (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  let P_out (j : ℕ) (s : Data 24) : Prop :=
    MCEnv I s ∧ s.regs rD = d ∧
    (∀ i < I.v.length, ∀ j' < j,
      s.mem (mcBaseB I + i * I.w.length + j') = boxWinSum M d i j') ∧
    Modifies (Block.mk (mcBaseB I) (I.v.length * I.w.length)).footprint x.mem s.mem
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (index := rJ) (limit := rN)
    (N := I.w.length) (T := I.v.length * 21 + 9) (body := buildBOuter) P_out
    (fun s hs ↦ hs.1.hn)
    (fun s hs hj ↦ by
      rcases hs with ⟨hsEnv, hsD, hsB, hsMod⟩
      have hsJ : s.regs rJ < I.w.length := hj
      have hpre : ExecWithin (B := .standard) w (ram[ rSum ← #0; rI ← #0; rRowOff ← #0 ]) s
          (((s.set rSum 0).set rI 0).set rRowOff 0) 3 := by
        wram_exec *
      let s1 := ((s.set rSum 0).set rI 0).set rRowOff 0
      have hs1I : s1.regs rI = 0 := rfl
      have hs1Env : MCEnv I s1 :=
        hsEnv.of_exec_mem_eq hpre (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      let P_in (i : ℕ) (t : Data 24) : Prop :=
        MCEnv I t ∧ t.regs rD = d ∧ t.regs rJ = s.regs rJ ∧
        t.regs rRowOff = i * I.w.length ∧
        t.regs rSum = (if i = 0 then 0 else boxWinSum M d (i - 1) (s.regs rJ)) ∧
        (∀ i' < I.v.length, ∀ j' < s.regs rJ,
          t.mem (mcBaseB I + i' * I.w.length + j') = boxWinSum M d i' j') ∧
        (∀ i' < i,
          t.mem (mcBaseB I + i' * I.w.length + s.regs rJ) = boxWinSum M d i' (s.regs rJ)) ∧
        Modifies (Block.mk (mcBaseB I) (I.v.length * I.w.length)).footprint x.mem t.mem
      obtain ⟨s2, hs2, hPs2, _⟩ := ExecWithin.loop_count (index := rI) (limit := rM)
        (N := I.v.length) (T := 19) (body := buildBInner) P_in
        (fun t ht ↦ ht.1.hm)
        (fun t ht hi ↦ by
          rcases ht with ⟨htEnv, htD, htJ, htRow, htSum, htPrev, htCur, htMod⟩
          have htMatA : MatAt (mcBaseA I) I.v.length I.w.length (rowWinSum M d) t.mem :=
            matAt_of_modifies hMatA (Or.inl (by simp [mcBaseB])) htMod
          have hlt := matIdx_lt hi hsJ
          have hAcur : t.mem (mcBaseA I + t.regs rI * I.w.length + s.regs rJ) =
              rowWinSum M d (t.regs rI) (s.regs rJ) := htMatA.get _ hi _ hsJ
          have hsum_le : t.regs rSum ≤ I.v.length * I.w.length := by
            rw [htSum]; split_ifs
            · omega
            · have := boxWinSum_le_of_le_one hM1 d (t.regs rI - 1) (s.regs rJ)
              have h1 : t.regs rI - 1 + 1 ≤ I.v.length := by omega
              have h2 : s.regs rJ + 1 ≤ I.w.length := by omega
              exact this.trans (Nat.mul_le_mul h1 h2)
          have hAle : rowWinSum M d (t.regs rI) (s.regs rJ) ≤ I.w.length := by
            have := rowWinSum_le_of_le_one hM1 d (t.regs rI) (s.regs rJ); omega
          have hstep1 : ExecWithin w
              (ram[ rT0 ← rABase + rRowOff; rT0 ← rT0 + rJ; rT1 ← *rT0; rSum ← rSum + rT1 ]) t
              ((((t.set rT0 (mcBaseA I + t.regs rI * I.w.length)).set rT0
                (mcBaseA I + t.regs rI * I.w.length + s.regs rJ)).set rT1
                (rowWinSum M d (t.regs rI) (s.regs rJ))).set rSum
                (t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ))) 4 := by
            wram_exec [htEnv.haBase, htRow, htJ, hAcur]
            all_goals exact fits_of_le_bound hw (by omega)
          let t1 := ((((t.set rT0 (mcBaseA I + t.regs rI * I.w.length)).set rT0
            (mcBaseA I + t.regs rI * I.w.length + s.regs rJ)).set rT1
            (rowWinSum M d (t.regs rI) (s.regs rJ))).set rSum
            (t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ)))
          have hnextSum : (t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ)) -
              (if d ≤ t.regs rI then rowWinSum M d (t.regs rI - d) (s.regs rJ) else 0) =
              boxWinSum M d (t.regs rI) (s.regs rJ) := by
            cases hi0 : t.regs rI with
            | zero =>
              have hltD : ¬d ≤ 0 := by omega
              simp [htSum, hi0, hltD, boxWinSum_zero M hd]
            | succ i' =>
              have hrec := boxWinSum_succ M hd i' (s.regs rJ)
              have hsum' : t.regs rSum = boxWinSum M d i' (s.regs rJ) := by simp [htSum, hi0]
              rw [hsum']; omega
          have hbr : ∃ t2, ExecWithin w
              (.branch (.lt rI rD) (ram[ rT2 ← rZero ])
                (ram[ rT0 ← rI - rD; rT0 ← rT0 * rN; rT0 ← rT0 + rJ;
                      rT0 ← rABase + rT0; rT1 ← *rT0; rSum ← rSum - rT1 ])) t1 t2 8 ∧
              t2.mem = t.mem ∧
              t2.regs rSum = boxWinSum M d (t.regs rI) (s.regs rJ) ∧
              (∀ r : Fin 24, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rSum →
                t2.regs r = t1.regs r) := by
            by_cases hid : t.regs rI < d
            · have hc : (Cond.lt rI rD).Holds t1 := by
                rw [Cond.holds_lt]; change t.regs rI < t.regs rD; rw [htD]; exact hid
              have hnotle : ¬d ≤ t.regs rI := by omega
              have hst : ExecWithin (B :=
                .standard) w (ram[ rT2 ← rZero ]) t1 (t1.set rT2 0) 1 := by
                wram_exec [show t1.regs rZero = 0 from htEnv.hzero]
              refine ⟨t1.set rT2 0, (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
                by change t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ) = _;
                   simpa [hnotle] using hnextSum,
                fun r _ _ hr2 _ ↦ by simp [hr2]⟩
            · have hc : ¬(Cond.lt rI rD).Holds t1 := by
                rw [Cond.holds_lt]; change ¬t.regs rI < t.regs rD; rw [htD]; exact hid
              have hdle : d ≤ t.regs rI := by omega
              have hisub : t.regs rI - d < I.v.length := by omega
              have hltSub := matIdx_lt hisub hsJ
              have hAold : t1.mem (mcBaseA I + ((t.regs rI - d) * I.w.length + s.regs rJ)) =
                  rowWinSum M d (t.regs rI - d) (s.regs rJ) := by
                change t.mem _ = _
                rw [← Nat.add_assoc]
                exact htMatA.get _ hisub _ hsJ
              have hst : ExecWithin w
                  (ram[ rT0 ← rI - rD; rT0 ← rT0 * rN; rT0 ← rT0 + rJ;
                        rT0 ← rABase + rT0; rT1 ← *rT0; rSum ← rSum - rT1 ]) t1
                  ((((((t1.set rT0 (t.regs rI - d)).set rT0
                    ((t.regs rI - d) * I.w.length)).set rT0
                    ((t.regs rI - d) * I.w.length + s.regs rJ)).set rT0
                    (mcBaseA I + ((t.regs rI - d) * I.w.length + s.regs rJ))).set rT1
                    (rowWinSum M d (t.regs rI - d) (s.regs rJ))).set rSum
                    (t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ) -
                      rowWinSum M d (t.regs rI - d) (s.regs rJ))) 6 := by
                wram_exec [show t1.regs rI = t.regs rI from rfl,
                  show t1.regs rD = d from htD,
                  show t1.regs rN = I.w.length from htEnv.hn,
                  show t1.regs rJ = s.regs rJ from htJ,
                  show t1.regs rABase = mcBaseA I from htEnv.haBase,
                  show t1.regs rSum = t.regs rSum + rowWinSum M d (t.regs rI) (s.regs rJ) from rfl,
                  hAold]
                all_goals exact fits_of_le_bound hw (by omega)
              refine ⟨_, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
                by simpa [hdle] using hnextSum,
                fun r hr0 hr1 _ hrS ↦ by simp [hr0, hr1, hrS]⟩
          obtain ⟨t2, ht2, ht2mem, ht2Sum, ht2regs⟩ := hbr
          have ht2B : t2.regs rBBase = mcBaseB I := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htEnv.hbBase
          have ht2Row : t2.regs rRowOff = t.regs rI * I.w.length := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htRow
          have ht2J : t2.regs rJ = s.regs rJ := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htJ
          have ht2N : t2.regs rN = I.w.length := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htEnv.hn
          have ht2I : t2.regs rI = t.regs rI := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; rfl
          have ht2One : t2.regs rOne = 1 := by
            rw [ht2regs _ (by decide) (by decide) (by decide) (by decide)]; exact htEnv.hone
          have hmul_le : t.regs rI * I.w.length + I.w.length ≤ I.v.length * I.w.length := by
            have := Nat.mul_le_mul_right I.w.length hi
            rw [Nat.succ_mul] at this; exact this
          have hstep3 : ExecWithin w
              (ram[ rT0 ← rBBase + rRowOff; rT0 ← rT0 + rJ; *rT0 ← rSum;
                    rRowOff ← rRowOff + rN; rI ← rI + rOne ]) t2
              (((((t2.set rT0 (mcBaseB I + t.regs rI * I.w.length)).set rT0
                (mcBaseB I + t.regs rI * I.w.length + s.regs rJ)).write
                (mcBaseB I + t.regs rI * I.w.length + s.regs rJ)
                (boxWinSum M d (t.regs rI) (s.regs rJ))).set rRowOff
                (t.regs rI * I.w.length + I.w.length)).set rI (t.regs rI + 1)) 5 := by
            wram_exec [ht2B, ht2Row, ht2J, ht2Sum, ht2N, ht2I, ht2One]
            all_goals exact fits_of_le_bound hw (by omega)
          let u := (((((t2.set rT0 (mcBaseB I + t.regs rI * I.w.length)).set rT0
            (mcBaseB I + t.regs rI * I.w.length + s.regs rJ)).write
            (mcBaseB I + t.regs rI * I.w.length + s.regs rJ)
            (boxWinSum M d (t.regs rI) (s.regs rJ))).set rRowOff
            (t.regs rI * I.w.length + I.w.length)).set rI (t.regs rI + 1))
          have hall : ExecWithin w buildBInner t u 19 :=
            (hstep1.seq (ht2.seq hstep3)).mono (by omega)
          have humem : u.mem = Function.update t.mem
              (mcBaseB I + t.regs rI * I.w.length + s.regs rJ)
              (boxWinSum M d (t.regs rI) (s.regs rJ)) := by
            change Function.update t2.mem _ _ = _; rw [ht2mem]
          have hmod_step : Modifies (Block.mk (mcBaseB I) (I.v.length * I.w.length)).footprint
              t.mem u.mem := by rw [humem]; exact modifies_mat_cell hi hsJ
          have huEnv : MCEnv I u :=
            htEnv.of_exec_frame hall (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              hBbnd hmod_step
          obtain ⟨_, -, he⟩ := id hall
          refine ⟨u, hall, ⟨huEnv, (he.regs_eq (by decide)).trans htD,
            (he.regs_eq (by decide)).trans htJ,
            by change t.regs rI * I.w.length + I.w.length = _; ring,
            by change t2.regs rSum = _; simp [ht2Sum],
            ?_, ?_, modifies_trans htMod hmod_step⟩, rfl⟩
          · intro i' hi' j' hj'
            rw [humem, update_mat_ne hsJ (by omega) (Or.inr (by omega))]
            exact htPrev i' hi' j' hj'
          · intro i' hi'
            rw [humem]
            by_cases hii : i' = t.regs rI
            · subst hii; rw [Function.update_self]
            · rw [update_mat_ne hsJ hsJ (Or.inl hii)]
              exact htCur i' (by omega))
        (show s1.regs rI ≤ I.v.length from Nat.zero_le _)
        ⟨hs1Env, hsD, rfl, by rw [hs1I]; change 0 = 0 * I.w.length; simp, by rw [hs1I]; rfl, hsB,
          fun _ hi' ↦ by rw [hs1I] at hi'; omega, hsMod⟩
      rcases hPs2 with ⟨hs2Env, hs2D, hs2J, _, _, hs2Prev, hs2Cur, hs2Mod⟩
      have hpost : ExecWithin w (ram[ rJ ← rJ + rOne ]) s2 (s2.set rJ (s.regs rJ + 1)) 1 := by
        wram_exec [hs2J, hs2Env.hone]; exact fits_of_le_bound hw (by omega)
      let s3 := s2.set rJ (s.regs rJ + 1)
      have hs3Env : MCEnv I s3 :=
        hs2Env.of_exec_mem_eq hpost (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      refine ⟨s3, (hpre.seq (hs2.seq hpost)).mono (by rw [hs1I]; simp only [Nat.sub_zero]; omega),
        ⟨hs3Env, hs2D, ?_, hs2Mod⟩, rfl⟩
      intro i' hi' j' hj'
      by_cases hjj : j' = s.regs rJ
      · subst hjj; exact hs2Cur i' hi'
      · exact hs2Prev i' hi' j' (by omega))
    (show x0.regs rJ ≤ I.w.length from Nat.zero_le _)
    ⟨hEnv0, hD, fun _ _ _ hj' ↦ by rw [hx0J] at hj'; omega, fun _ _ ↦ rfl⟩
  rcases hPy with ⟨hyEnv, _, hyB, hyMod⟩
  have hall : ExecWithin w buildBCode x y (I.w.length * (I.v.length * 21 + 11) + 5) :=
    (hsetup.seq hy).mono (by rw [hx0J]; simp only [Nat.sub_zero]; ring_nf; omega)
  obtain ⟨_, -, he⟩ := id hall
  exact ⟨y, hall, ⟨hyB⟩, he.regs_eq (by decide), he.regs_eq (by decide),
    he.regs_eq (by decide), he.regs_eq (by decide), he.regs_eq (by decide), hyMod, hyEnv⟩

/-! ## Subprogram 4: Build `M_{p+1}` into `rMNext` (`buildMNext`) -/

private def buildMNextCellCheck : Code .standard 24 :=
  .seq (ram[ rT0 ← rWBase + rJ; rT1 ← *rT0 ])
    (.seq (.branch (.eq rSum rT1) (ram[ rT2 ← #1 ]) (ram[ rT2 ← #0 ]))
      (.seq (.branch (.lt rL rI) (ram[ rT0 ← rZero ]) (ram[ rT2 ← #0 ]))
        (.branch (.lt rL rJ) (ram[ rT0 ← rZero ]) (ram[ rT2 ← #0 ]))))

private def buildMNextCellBox : Code .standard 24 :=
  .branch (.lt rZero rT2)
    (.seq (ram[
        rT0 ← rI - rL;
        rT0 ← rT0 - rOne;
        rT0 ← rT0 * rN;
        rT1 ← rJ - rL;
        rT1 ← rT1 - rOne;
        rT0 ← rT0 + rT1;
        rT0 ← rBBase + rT0;
        rT1 ← *rT0 ])
      (.branch (.lt rZero rT1) (ram[ rFound ← #1 ]) (ram[ rT2 ← #0 ])))
    (ram[ rT0 ← rZero ])

private def buildMNextInner : Code .standard 24 :=
  .seq buildMNextCellCheck
    (.seq buildMNextCellBox
      (ram[
        rT0 ← rMNext + rRowOff;
        rT0 ← rT0 + rJ;
        *rT0 ← rT2;
        rJ ← rJ + rOne ]))

private def buildMNextOuter : Code .standard 24 :=
  .seq (ram[ rT0 ← rVBase + rI; rSum ← *rT0; rJ ← #0 ])
    (.seq (.loop (.lt rJ rN) buildMNextInner)
      (ram[ rRowOff ← rRowOff + rN; rI ← rI + rOne ]))

/-- Kernel building `M_{q+2}` into `rMNext` from `mcBaseB I` and `rL`, setting `rFound`. -/
public def buildMNextCode : Code .standard 24 :=
  .seq (ram[ rFound ← #0; rI ← #0; rRowOff ← #0 ])
    (.loop (.lt rI rM) buildMNextOuter)

private theorem exec_buildMNextInner {I : LCSMCInstance} {w q : ℕ} (hw : I.FitsWidth w)
    (hq : q < I.gc.length) {x : Data 24} (hEnv : MCEnv I x)
    (hi : x.regs rI < I.v.length) (hj : x.regs rJ < I.w.length)
    (hL : x.regs rL = I.gc[q].lower) (hVi : x.regs rSum = I.v[x.regs rI])
    (hRow : x.regs rRowOff = x.regs rI * I.w.length) (_hF : x.regs rFound ≤ 1)
    (hMatB : MatAt (mcBaseB I) I.v.length I.w.length
      (boxWinSum (mcMat I (q + 1)) (I.gc[q].upper - I.gc[q].lower + 1)) x.mem) :
    ∃ y, ExecWithin w buildMNextInner x y 29 ∧
      y.mem = Function.update x.mem
        (x.regs rMNext + x.regs rI * I.w.length + x.regs rJ)
        (mcMat I (q + 2) (x.regs rI) (x.regs rJ)) ∧
      y.regs rJ = x.regs rJ + 1 ∧
      y.regs rFound =
        (if mcMat I (q + 2) (x.regs rI) (x.regs rJ) = 1 then 1 else x.regs rFound) ∧
      MCEnv I y := by
  set i := x.regs rI
  set j := x.regs rJ with hj_eq
  set l := I.gc[q].lower
  set d := I.gc[q].upper - I.gc[q].lower + 1
  have hb := pairSwap_bounds hEnv.hpair
  have hBnd := mcBaseB_end_le I
  have hlt := matIdx_lt hi hj
  -- Step 1: check `I.v[i] = I.w[j] ∧ l < i ∧ l < j`
  have hpre : ExecWithin w (ram[ rT0 ← rWBase + rJ; rT1 ← *rT0 ]) x
      ((x.set rT0 (3 + I.v.length + j)).set rT1 I.w[j]) 2 := by
    wram_exec [hEnv.hwBase, ← hj_eq, hEnv.w_mem hj]
    exact fits_of_le_bound hw (by omega)
  let x1 := (x.set rT0 (3 + I.v.length + j)).set rT1 I.w[j]
  have hbr1 : ∃ x2, ExecWithin (B := .standard) w
      (.branch (.eq rSum rT1) (ram[ rT2 ← #1 ]) (ram[ rT2 ← #0 ])) x1 x2 3 ∧
      x2.mem = x.mem ∧ x2.regs rT2 = (if I.v[i] = I.w[j] then 1 else 0) ∧
      (∀ r : Fin 24, r ≠ rT2 → x2.regs r = x1.regs r) := by
    by_cases heq : I.v[i] = I.w[j]
    · have hc : (Cond.eq rSum rT1).Holds x1 := by
        rw [Cond.holds_eq]; change x.regs rSum = I.w[j]; rw [hVi, heq]
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #1 ]) x1 (x1.set rT2 1) 1 := by
        wram_exec *; exact fits_of_le_bound hw (by omega)
      refine ⟨x1.set rT2 1, (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
        by change 1 = _; simp [heq], fun r hr ↦ by simp [hr]⟩
    · have hc : ¬(Cond.eq rSum rT1).Holds x1 := by
        rw [Cond.holds_eq]; change x.regs rSum ≠ I.w[j]; rw [hVi]; exact heq
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #0 ]) x1 (x1.set rT2 0) 1 := by
        wram_exec *
      refine ⟨x1.set rT2 0, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
        by change 0 = _; simp [heq], fun r hr ↦ by simp [hr]⟩
  obtain ⟨x2, hx2, hx2mem, hx2T2, hx2regs⟩ := hbr1
  have hbr2 : ∃ x3, ExecWithin (B := .standard) w
      (.branch (.lt rL rI) (ram[ rT0 ← rZero ]) (ram[ rT2 ← #0 ])) x2 x3 3 ∧
      x3.mem = x.mem ∧
      x3.regs rT2 = (if I.v[i] = I.w[j] ∧ l < i then 1 else 0) ∧
      (∀ r : Fin 24, r ≠ rT0 → r ≠ rT2 → x3.regs r = x1.regs r) := by
    have hx2L : x2.regs rL = l := by rw [hx2regs _ (by decide)]; exact hL
    have hx2I : x2.regs rI = i := by rw [hx2regs _ (by decide)]; rfl
    have hx2Z : x2.regs rZero = 0 := by rw [hx2regs _ (by decide)]; exact hEnv.hzero
    by_cases hli : l < i
    · have hc : (Cond.lt rL rI).Holds x2 := by simp [Cond.holds_lt, hx2L, hx2I, hli]
      have hst : ExecWithin (B := .standard) w (ram[ rT0 ← rZero ]) x2 (x2.set rT0 0) 1 := by
        wram_exec [hx2Z]
      refine ⟨x2.set rT0 0, (ExecWithin.branch_pos hc hst).mono (by omega), hx2mem,
        by change x2.regs rT2 = _; simp [hx2T2, hli],
        fun r hr0 hr2 ↦ by simp [hr0, hx2regs r hr2]⟩
    · have hc : ¬(Cond.lt rL rI).Holds x2 := by simp [Cond.holds_lt, hx2L, hx2I, hli]
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #0 ]) x2 (x2.set rT2 0) 1 := by
        wram_exec *
      refine ⟨x2.set rT2 0, (ExecWithin.branch_neg hc hst).mono (by omega), hx2mem,
        by change 0 = _; simp [hli], fun r _ hr2 ↦ by simp [hr2, hx2regs r hr2]⟩
  obtain ⟨x3, hx3, hx3mem, hx3T2, hx3regs⟩ := hbr2
  have hbr3 : ∃ x4, ExecWithin (B := .standard) w
      (.branch (.lt rL rJ) (ram[ rT0 ← rZero ]) (ram[ rT2 ← #0 ])) x3 x4 3 ∧
      x4.mem = x.mem ∧
      x4.regs rT2 = (if I.v[i] = I.w[j] ∧ l < i ∧ l < j then 1 else 0) ∧
      (∀ r : Fin 24, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → x4.regs r = x.regs r) := by
    have hx3L : x3.regs rL = l := by rw [hx3regs _ (by decide) (by decide)]; exact hL
    have hx3J : x3.regs rJ = j := by rw [hx3regs _ (by decide) (by decide)]; rfl
    have hx3Z : x3.regs rZero = 0 := by rw [hx3regs _ (by decide) (by decide)]; exact hEnv.hzero
    by_cases hlj : l < j
    · have hc : (Cond.lt rL rJ).Holds x3 := by simp [Cond.holds_lt, hx3L, hx3J, hlj]
      have hst : ExecWithin (B := .standard) w (ram[ rT0 ← rZero ]) x3 (x3.set rT0 0) 1 := by
        wram_exec [hx3Z]
      refine ⟨x3.set rT0 0, (ExecWithin.branch_pos hc hst).mono (by omega), hx3mem,
        by change x3.regs rT2 = _; simp [hx3T2, hlj],
        fun r hr0 hr1 hr2 ↦ by simp [hr0, hx3regs r hr0 hr2, x1, hr1]⟩
    · have hc : ¬(Cond.lt rL rJ).Holds x3 := by simp [Cond.holds_lt, hx3L, hx3J, hlj]
      have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #0 ]) x3 (x3.set rT2 0) 1 := by
        wram_exec *
      refine ⟨x3.set rT2 0, (ExecWithin.branch_neg hc hst).mono (by omega), hx3mem,
        by change 0 = _; simp [hlj],
        fun r hr0 hr1 hr2 ↦ by simp [hr2, hx3regs r hr0 hr2, x1, hr0, hr1]⟩
  obtain ⟨x4, hx4, hx4mem, hx4T2, hx4regs⟩ := hbr3
  have hcheck : ExecWithin w buildMNextCellCheck x x4 11 :=
    (hpre.seq (hx2.seq (hx3.seq hx4))).mono (by omega)
  -- Step 2: if `rT2 = 1`, check `0 < boxWinSum`
  have hmc : mcMat I (q + 2) i j =
      if I.v[i] = I.w[j] ∧ l < i ∧ l < j ∧
          0 < boxWinSum (mcMat I (q + 1)) d (i - l - 1) (j - l - 1) then 1 else 0 :=
    mcMat_succ_succ I hq hi hj
  have hbox : ∃ x5, ExecWithin w buildMNextCellBox x4 x5 13 ∧
      x5.mem = x.mem ∧
      x5.regs rT2 = mcMat I (q + 2) i j ∧
      x5.regs rFound = (if mcMat I (q + 2) i j = 1 then 1 else x.regs rFound) ∧
      (∀ r : Fin 24, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rFound → x5.regs r = x.regs r) := by
    have hx4Z : x4.regs rZero = 0 := by
      rw [hx4regs _ (by decide) (by decide) (by decide)]; exact hEnv.hzero
    by_cases hcond : I.v[i] = I.w[j] ∧ l < i ∧ l < j
    · obtain ⟨heq, hli, hlj⟩ := hcond
      have hc : (Cond.lt rZero rT2).Holds x4 := by simp [Cond.holds_lt, hx4Z, hx4T2, heq, hli, hlj]
      have hx4I : x4.regs rI = i := hx4regs _ (by decide) (by decide) (by decide)
      have hx4J : x4.regs rJ = j := hx4regs _ (by decide) (by decide) (by decide)
      have hx4L : x4.regs rL = l := by rw [hx4regs _ (by decide) (by decide) (by decide)]; exact hL
      have hx4One : x4.regs rOne = 1 := by
        rw [hx4regs _ (by decide) (by decide) (by decide)]; exact hEnv.hone
      have hx4N : x4.regs rN = I.w.length := by
        rw [hx4regs _ (by decide) (by decide) (by decide)]; exact hEnv.hn
      have hx4B : x4.regs rBBase = mcBaseB I := by
        rw [hx4regs _ (by decide) (by decide) (by decide)]; exact hEnv.hbBase
      have hltSub := matIdx_lt (show i - l - 1 < I.v.length by omega)
        (show j - l - 1 < I.w.length by omega)
      have hBval : x4.mem (mcBaseB I + ((i - l - 1) * I.w.length + (j - l - 1))) =
          boxWinSum (mcMat I (q + 1)) d (i - l - 1) (j - l - 1) := by
        rw [hx4mem, ← Nat.add_assoc]
        exact hMatB.get _ (by omega) _ (by omega)
      have hload : ExecWithin w
          (ram[ rT0 ← rI - rL; rT0 ← rT0 - rOne; rT0 ← rT0 * rN;
                rT1 ← rJ - rL; rT1 ← rT1 - rOne; rT0 ← rT0 + rT1;
                rT0 ← rBBase + rT0; rT1 ← *rT0 ]) x4
          ((((((((x4.set rT0 (i - l)).set rT0 (i - l - 1)).set rT0
            ((i - l - 1) * I.w.length)).set rT1 (j - l)).set rT1 (j - l - 1)).set rT0
            ((i - l - 1) * I.w.length + (j - l - 1))).set rT0
            (mcBaseB I + ((i - l - 1) * I.w.length + (j - l - 1)))).set rT1
            (boxWinSum (mcMat I (q + 1)) d (i - l - 1) (j - l - 1))) 8 := by
        wram_exec [hx4I, hx4L, hx4One, hx4N, hx4J, hx4B, hBval]
        all_goals exact fits_of_le_bound hw (by omega)
      let x4' := ((((((((x4.set rT0 (i - l)).set rT0 (i - l - 1)).set rT0
        ((i - l - 1) * I.w.length)).set rT1 (j - l)).set rT1 (j - l - 1)).set rT0
        ((i - l - 1) * I.w.length + (j - l - 1))).set rT0
        (mcBaseB I + ((i - l - 1) * I.w.length + (j - l - 1)))).set rT1
        (boxWinSum (mcMat I (q + 1)) d (i - l - 1) (j - l - 1)))
      by_cases hpos : 0 < boxWinSum (mcMat I (q + 1)) d (i - l - 1) (j - l - 1)
      · have hc2 : (Cond.lt rZero rT1).Holds x4' := by
          rw [Cond.holds_lt]; change x4.regs rZero < _; rw [hx4Z]; exact hpos
        have hst : ExecWithin (B := .standard) w (ram[ rFound ← #1 ]) x4' (x4'.set rFound 1) 1 := by
          wram_exec *; exact fits_of_le_bound hw (by omega)
        refine ⟨x4'.set rFound 1, (ExecWithin.branch_pos hc
          (hload.seq (ExecWithin.branch_pos hc2 hst))).mono (by omega),
          hx4mem, by change x4.regs rT2 = _; simp [hx4T2, hmc, heq, hli, hlj, hpos],
          by change 1 = _; simp [hmc, heq, hli, hlj, hpos],
          fun r hr0 hr1 hr2 hrF ↦ by simp [x4', hr0, hr1, hrF, hx4regs r hr0 hr1 hr2]⟩
      · have hc2 : ¬(Cond.lt rZero rT1).Holds x4' := by
          rw [Cond.holds_lt]; change ¬x4.regs rZero < _; rw [hx4Z]; exact hpos
        have hst : ExecWithin (B := .standard) w (ram[ rT2 ← #0 ]) x4' (x4'.set rT2 0) 1 := by
          wram_exec *
        refine ⟨x4'.set rT2 0, (ExecWithin.branch_pos hc
          (hload.seq (ExecWithin.branch_neg hc2 hst))).mono (by omega),
          hx4mem, by change 0 = _; simp [hmc, heq, hli, hlj, hpos],
          by change x4.regs rFound = _;
             simp [hmc, heq, hli, hlj, hpos, hx4regs rFound (by decide) (by decide) (by decide)],
          fun r hr0 hr1 hr2 _ ↦ by simp [x4', hr0, hr1, hr2, hx4regs r hr0 hr1 hr2]⟩
    · have hc : ¬(Cond.lt rZero rT2).Holds x4 := by simp [Cond.holds_lt, hx4Z, hx4T2, hcond]
      have hmc0 : mcMat I (q + 2) i j = 0 := by
        rw [hmc]; rw [ite_eq_right]; intro ⟨h1, h2, h3, _⟩; exact hcond ⟨h1, h2, h3⟩
      have hst : ExecWithin (B := .standard) w (ram[ rT0 ← rZero ]) x4 (x4.set rT0 0) 1 := by
        wram_exec [hx4Z]
      refine ⟨x4.set rT0 0, (ExecWithin.branch_neg hc hst).mono (by omega),
        hx4mem, by change x4.regs rT2 = _; simp [hx4T2, hcond, hmc0],
        by change x4.regs rFound = _;
           simp [hmc0, hx4regs rFound (by decide) (by decide) (by decide)],
        fun r hr0 hr1 hr2 _ ↦ by simp [hr0, hx4regs r hr0 hr1 hr2]⟩
  obtain ⟨x5, hx5, hx5mem, hx5T2, hx5F, hx5regs⟩ := hbox
  -- Step 3: store `rT2` into `rMNext + rRowOff + rJ` and increment `rJ`
  have hx5MN : x5.regs rMNext = x.regs rMNext :=
    hx5regs _ (by decide) (by decide) (by decide) (by decide)
  have hx5Row : x5.regs rRowOff = i * I.w.length := by
    rw [hx5regs _ (by decide) (by decide) (by decide) (by decide)]; exact hRow
  have hx5J : x5.regs rJ = j := hx5regs _ (by decide) (by decide) (by decide) (by decide)
  have hx5One : x5.regs rOne = 1 := by
    rw [hx5regs _ (by decide) (by decide) (by decide) (by decide)]; exact hEnv.hone
  have hAB : mcBaseA I + I.v.length * I.w.length = mcBaseB I := rfl
  have hstore : ExecWithin w
      (ram[ rT0 ← rMNext + rRowOff; rT0 ← rT0 + rJ; *rT0 ← rT2; rJ ← rJ + rOne ]) x5
      ((((x5.set rT0 (x.regs rMNext + i * I.w.length)).set rT0
        (x.regs rMNext + i * I.w.length + j)).write
        (x.regs rMNext + i * I.w.length + j) (mcMat I (q + 2) i j)).set rJ (j + 1)) 4 := by
    wram_exec [hx5MN, hx5Row, hx5J, hx5T2, hx5One]
    all_goals exact fits_of_le_bound hw (by omega)
  let y := ((((x5.set rT0 (x.regs rMNext + i * I.w.length)).set rT0
      (x.regs rMNext + i * I.w.length + j)).write
      (x.regs rMNext + i * I.w.length + j) (mcMat I (q + 2) i j)).set rJ (j + 1))
  have hall : ExecWithin w buildMNextInner x y 29 :=
    (hcheck.seq (hx5.seq hstore)).mono (by omega)
  have hymem : y.mem = Function.update x.mem
      (x.regs rMNext + i * I.w.length + j) (mcMat I (q + 2) i j) := by
    change Function.update x5.mem _ _ = _; rw [hx5mem]
  have hmod : Modifies (Block.mk (x.regs rMNext) (I.v.length * I.w.length)).footprint
      x.mem y.mem := by
    rw [hymem]; exact modifies_mat_cell hi hj
  refine ⟨y, hall, hymem, rfl, by change x5.regs rFound = _; exact hx5F,
    hEnv.of_exec_frame hall (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb.2.1 hmod⟩

/-- Execution certificate for `buildMNextCode`. -/
public theorem exec_buildMNext {I : LCSMCInstance} {w q : ℕ} (hw : I.FitsWidth w)
    (hq : q < I.gc.length) {x : Data 24} (hEnv : MCEnv I x)
    (hL : x.regs rL = I.gc[q].lower)
    (hMatB : MatAt (mcBaseB I) I.v.length I.w.length
      (boxWinSum (mcMat I (q + 1)) (I.gc[q].upper - I.gc[q].lower + 1)) x.mem) :
    ∃ y, ExecWithin w buildMNextCode x y (I.v.length * (I.w.length * 31 + 14) + 8) ∧
      MatAt (x.regs rMNext) I.v.length I.w.length (mcMat I (q + 2)) y.mem ∧
      y.regs rMCur = x.regs rMCur ∧ y.regs rMNext = x.regs rMNext ∧
      y.regs rP = x.regs rP ∧ y.regs rAns = x.regs rAns ∧
      y.regs rFound ≤ 1 ∧
      (y.regs rFound = 1 ↔ ∃ i < I.v.length, ∃ j < I.w.length, mcMat I (q + 2) i j = 1) ∧
      Modifies (Block.mk (x.regs rMNext) (I.v.length * I.w.length)).footprint x.mem y.mem ∧
      MCEnv I y := by
  have hb := pairSwap_bounds hEnv.hpair
  have hBnd := mcBaseB_end_le I
  let x0 := ((x.set rFound 0).set rI 0).set rRowOff 0
  obtain ⟨hsetup, hx0I, hEnv0⟩ := mcEnv_init_found (w := w) hEnv
  let P_out (i : ℕ) (s : Data 24) : Prop :=
    MCEnv I s ∧ s.regs rMNext = x.regs rMNext ∧ s.regs rL = I.gc[q].lower ∧
    s.regs rRowOff = i * I.w.length ∧ s.regs rFound ≤ 1 ∧
    (∀ i' < i, ∀ j < I.w.length,
      s.mem (x.regs rMNext + i' * I.w.length + j) = mcMat I (q + 2) i' j) ∧
    (s.regs rFound = 1 ↔ ∃ i' < i, ∃ j < I.w.length, mcMat I (q + 2) i' j = 1) ∧
    Modifies (Block.mk (x.regs rMNext) (I.v.length * I.w.length)).footprint x.mem s.mem
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (index := rI) (limit := rM)
    (N := I.v.length) (T := I.w.length * 31 + 12) (body := buildMNextOuter) P_out
    (fun s hs ↦ hs.1.hm)
    (fun s hs hi ↦ by
      rcases hs with ⟨hsEnv, hsMN, hsL, hsRow, hsF, hsMat, hsFiff, hsMod⟩
      have hsI : s.regs rI < I.v.length := hi
      let s1 := ((s.set rT0 (3 + s.regs rI)).set rSum I.v[s.regs rI]).set rJ 0
      obtain ⟨hpre, hs1J, hs1Env⟩ := mcEnv_load_v_init_j hw hsEnv hsI rSum (by decide)
      let P_in (j : ℕ) (t : Data 24) : Prop :=
        MCEnv I t ∧ t.regs rMNext = x.regs rMNext ∧ t.regs rI = s.regs rI ∧
        t.regs rL = I.gc[q].lower ∧ t.regs rSum = I.v[s.regs rI] ∧
        t.regs rRowOff = s.regs rI * I.w.length ∧ t.regs rFound ≤ 1 ∧
        (∀ i' < s.regs rI, ∀ j' < I.w.length,
          t.mem (x.regs rMNext + i' * I.w.length + j') = mcMat I (q + 2) i' j') ∧
        (∀ j' < j,
          t.mem (x.regs rMNext + s.regs rI * I.w.length + j') = mcMat I (q + 2) (s.regs rI) j') ∧
        (t.regs rFound = 1 ↔
          (∃ i' < s.regs rI, ∃ j' < I.w.length, mcMat I (q + 2) i' j' = 1) ∨
          (∃ j' < j, mcMat I (q + 2) (s.regs rI) j' = 1)) ∧
        Modifies (Block.mk (x.regs rMNext) (I.v.length * I.w.length)).footprint x.mem t.mem
      obtain ⟨s2, hs2, hPs2, _⟩ := ExecWithin.loop_count (index := rJ) (limit := rN)
        (N := I.w.length) (T := 29) (body := buildMNextInner) P_in
        (fun t ht ↦ ht.1.hn)
        (fun t ht hj ↦ by
          rcases ht with ⟨htEnv, htMN, htI, htL, htVi, htRow, htF, htPrev, htCur, htFiff, htMod⟩
          have htMatB : MatAt (mcBaseB I) I.v.length I.w.length
              (boxWinSum (mcMat I (q + 1)) (I.gc[q].upper - I.gc[q].lower + 1)) t.mem :=
            matAt_of_modifies hMatB (Or.inr (by
              have := hb.2.2.2.1; simp only [mcBaseB, mcBaseA] at *; omega)) htMod
          obtain ⟨u, hu, humem, huJ, huF, huEnv⟩ :=
            exec_buildMNextInner hw hq htEnv (htI ▸ hsI) hj htL
              (by simpa [htI] using htVi) (by simpa [htI] using htRow) htF htMatB
          obtain ⟨_, -, he⟩ := id hu
          refine ⟨u, hu, ⟨huEnv, (he.regs_eq (by decide)).trans htMN,
            (he.regs_eq (by decide)).trans htI, (he.regs_eq (by decide)).trans htL,
            (he.regs_eq (by decide)).trans htVi, (he.regs_eq (by decide)).trans htRow,
            by split_ifs at huF <;> omega, ?_, ?_, ?_, ?_⟩, huJ⟩
          · intro i' hi' j' hj'
            rw [humem, htMN, htI, update_mat_ne hj hj' (Or.inl (by omega))]
            exact htPrev i' hi' j' hj'
          · intro j' hj'
            rw [humem, htMN, htI]
            by_cases hjj : j' = t.regs rJ
            · subst hjj; rw [Function.update_self]
            · rw [update_mat_ne hj (by omega) (Or.inr hjj)]
              exact htCur j' (by omega)
          · rw [huF, htI]
            by_cases h1 : mcMat I (q + 2) (s.regs rI) (t.regs rJ) = 1
            · rw [ite_eq_left h1]
              exact ⟨fun _ ↦ Or.inr ⟨t.regs rJ, by omega, h1⟩, fun _ ↦ rfl⟩
            · rw [ite_eq_right h1, htFiff]
              constructor
              · rintro (hA | ⟨j', hj', hB⟩)
                · exact Or.inl hA
                · exact Or.inr ⟨j', by omega, hB⟩
              · rintro (hA | ⟨j', hj', hB⟩)
                · exact Or.inl hA
                · by_cases hjj : j' = t.regs rJ
                  · subst hjj; exact absurd hB h1
                  · exact Or.inr ⟨j', by omega, hB⟩
          · refine modifies_trans htMod ?_
            rw [humem, htMN]
            exact modifies_mat_cell (htI ▸ hsI) hj)
        (show s1.regs rJ ≤ I.w.length from Nat.zero_le _)
        ⟨hs1Env, hsMN, rfl, hsL, rfl, hsRow, hsF, hsMat, fun _ hj' ↦ by rw [hs1J] at hj'; omega,
          by rw [hs1J]; change s.regs rFound = 1 ↔ _; simpa using hsFiff, hsMod⟩
      rcases hPs2 with ⟨hs2Env, hs2MN, hs2I, hs2L, _, hs2Row, hs2F, hs2Prev, hs2Cur, hs2Fiff,
        hs2Mod⟩
      let s3 := (s2.set rRowOff (s.regs rI * I.w.length + I.w.length)).set rI (s.regs rI + 1)
      obtain ⟨hpost, hs3Env⟩ := mcEnv_row_advance hw hs2Env hsI hs2I hs2Row
      refine ⟨s3, (hpre.seq (hs2.seq hpost)).mono (by rw [hs1J]; simp only [Nat.sub_zero]; omega),
        ⟨hs3Env, hs2MN, hs2L, by change s.regs rI * I.w.length + I.w.length = _; ring,
          hs2F, ?_, ?_, hs2Mod⟩, rfl⟩
      · intro i' hi' j' hj'
        by_cases hii : i' = s.regs rI
        · subst hii; exact hs2Cur j' hj'
        · exact hs2Prev i' (by omega) j' hj'
      · rw [show s3.regs rFound = s2.regs rFound from rfl, hs2Fiff]
        constructor
        · rintro (⟨i', hi', j', hj', h1⟩ | ⟨j', hj', h1⟩)
          · exact ⟨i', by omega, j', hj', h1⟩
          · exact ⟨s.regs rI, by omega, j', hj', h1⟩
        · rintro ⟨i', hi', j', hj', h1⟩
          by_cases hii : i' = s.regs rI
          · subst hii; exact Or.inr ⟨j', hj', h1⟩
          · exact Or.inl ⟨i', by omega, j', hj', h1⟩)
    (show x0.regs rI ≤ I.v.length from Nat.zero_le _)
    ⟨hEnv0, rfl, hL, by rw [hx0I]; change 0 = 0 * I.w.length; simp,
      show x0.regs rFound ≤ 1 from Nat.zero_le _, fun _ hi' ↦ by rw [hx0I] at hi'; omega,
      by rw [hx0I]; change 0 = 1 ↔ _; simp, fun _ _ ↦ rfl⟩
  rcases hPy with ⟨hyEnv, _, _, _, hyF, hyMat, hyFiff, hyMod⟩
  have hall : ExecWithin w buildMNextCode x y (I.v.length * (I.w.length * 31 + 14) + 8) :=
    (hsetup.seq hy).mono (by rw [hx0I]; simp only [Nat.sub_zero]; ring_nf; omega)
  obtain ⟨_, -, he⟩ := id hall
  exact ⟨y, hall, ⟨hyMat⟩, he.regs_eq (by decide), he.regs_eq (by decide),
    he.regs_eq (by decide), he.regs_eq (by decide), hyF, hyFiff, hyMod, hyEnv⟩


end Papers.arxiv_2304_05270
