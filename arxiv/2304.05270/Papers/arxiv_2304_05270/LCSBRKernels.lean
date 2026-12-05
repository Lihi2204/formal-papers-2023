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
public import Papers.arxiv_2304_05270.RAMUtil
public import Papers.arxiv_2304_05270.Seaweed
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 4 Word-RAM Seaweed Combing and Utility Kernels for `LCS-BR`

Provides the 30-register standard-basis Word-RAM register convention and low-level kernels used by
the exact `O(N log B)` algorithm and `O(N)` `1/3`-approximation algorithm of Section 4 (`sec:bwin`,
`main.tex:499-533`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`):

* `brCopyRevCode`: `O(L)` array reversal into scratch memory.
* `brSeaweedRowStepCode`: `O(K)` single-row Tiskin seaweed combing (supporting both in-place and
  out-of-place output arrays).
* `brSeaweedAllRowsCode`: `O(L * K)` full-table seaweed combing storing all `L + 1` rows.
* `brSeaweedLastRowCode`: `O(L * K)` space-efficient seaweed combing storing only row `L` in `K`
  words.
* `brInvPosCode`: `O(L + K)` inverse position table builder computing `invPosOf top K`.
* `brCountDeficitCode`: `O(len)` threshold counter computing `seaweedDeficit` directly.
* `brPow2TabCode`: `O(log limit + 1)` powers-of-two table builder for doubling-stride monotone
  minima.

## Main definitions

* `brZero` .. `brAns`, `BrConstEnv`: 30-register standard-basis Word-RAM convention.
* `brCopyRevCode`, `brSeaweedRowStepCode`, `brSeaweedAllRowsCode`, `brSeaweedLastRowCode`,
  `brInvPosCode`, `brCountDeficitCode`, `brPow2TabCode`.

## Main results

* `exec_brCopyRev`, `exec_brSeaweedRowStep`, `exec_brSeaweedAllRows`, `exec_brSeaweedLastRow`,
  `exec_brInvPos`, `exec_brCountDeficit`, `exec_brPow2Tab`: exact correctness and worst-case time
  certificates.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## 30-Register Convention for Section 4 (`LCS-BR`) -/

/-- Register `0`: constant `0`. -/
public abbrev brZero : Fin 30 := ⟨0, by decide⟩
/-- Register `1`: constant `1`. -/
public abbrev brOne : Fin 30 := ⟨1, by decide⟩
/-- Register `2`: constant `2`. -/
public abbrev brTwo : Fin 30 := ⟨2, by decide⟩
/-- Kernel argument register `3`. -/
public abbrev brA : Fin 30 := ⟨3, by decide⟩
/-- Kernel argument register `4`. -/
public abbrev brB : Fin 30 := ⟨4, by decide⟩
/-- Kernel argument register `5`. -/
public abbrev brC : Fin 30 := ⟨5, by decide⟩
/-- Kernel argument register `6`. -/
public abbrev brD : Fin 30 := ⟨6, by decide⟩
/-- Kernel argument register `7`. -/
public abbrev brE : Fin 30 := ⟨7, by decide⟩
/-- Kernel argument register `8`. -/
public abbrev brF : Fin 30 := ⟨8, by decide⟩
/-- Kernel argument / output register `9`. -/
public abbrev brG : Fin 30 := ⟨9, by decide⟩
/-- Kernel scratch register `10`. -/
public abbrev brT0 : Fin 30 := ⟨10, by decide⟩
/-- Kernel scratch register `11`. -/
public abbrev brT1 : Fin 30 := ⟨11, by decide⟩
/-- Kernel scratch register `12`. -/
public abbrev brT2 : Fin 30 := ⟨12, by decide⟩
/-- Kernel scratch register `13`. -/
public abbrev brT3 : Fin 30 := ⟨13, by decide⟩
/-- Kernel scratch register `14`. -/
public abbrev brT4 : Fin 30 := ⟨14, by decide⟩
/-- Kernel scratch register `15`. -/
public abbrev brT5 : Fin 30 := ⟨15, by decide⟩
/-- Kernel scratch register `16`. -/
public abbrev brT6 : Fin 30 := ⟨16, by decide⟩
/-- Kernel scratch register `17`. -/
public abbrev brT7 : Fin 30 := ⟨17, by decide⟩
/-- Caller register `18`: base address of `v`. -/
public abbrev brVBase : Fin 30 := ⟨18, by decide⟩
/-- Caller register `19`: base address of `w`. -/
public abbrev brWBase : Fin 30 := ⟨19, by decide⟩
/-- Caller register `20`: length `m = |v|`. -/
public abbrev brM : Fin 30 := ⟨20, by decide⟩
/-- Caller register `21`: length `n = |w|`. -/
public abbrev brN : Fin 30 := ⟨21, by decide⟩
/-- Caller register `22`: window bound `B`. -/
public abbrev brBound : Fin 30 := ⟨22, by decide⟩
/-- Caller register `23`: workspace base address. -/
public abbrev brWork : Fin 30 := ⟨23, by decide⟩
/-- Caller register `24`: outer loop index / block start `sV`. -/
public abbrev brSV : Fin 30 := ⟨24, by decide⟩
/-- Caller register `25`: inner loop index / block start `sW`. -/
public abbrev brSW : Fin 30 := ⟨25, by decide⟩
/-- Caller register `26`: block length `L_v` / auxiliary index. -/
public abbrev brLV : Fin 30 := ⟨26, by decide⟩
/-- Caller register `27`: block length `L_w` / auxiliary index. -/
public abbrev brLW : Fin 30 := ⟨27, by decide⟩
/-- Caller register `28`: auxiliary caller register. -/
public abbrev brAux : Fin 30 := ⟨28, by decide⟩
/-- Caller register `29`: running maximum answer (`Program.output`). -/
public abbrev brAns : Fin 30 := ⟨29, by decide⟩

/-- Constant registers `brZero = 0`, `brOne = 1`, `brTwo = 2`. -/
public structure BrConstEnv (x : Data 30) : Prop where
  /-- `brZero = 0`. -/
  hzero : x.regs brZero = 0
  /-- `brOne = 1`. -/
  hone : x.regs brOne = 1
  /-- `brTwo = 2`. -/
  htwo : x.regs brTwo = 2

/-! ## Kernel 1: `brCopyRevCode` (`O(L)`) -/

/-- Copies `src[0..len-1]` reversed into `dst[0..len-1]` (`brA = srcBase`, `brB = dstBase`,
`brC = len`). -/
public def brCopyRevCode : Code .standard 30 :=
  .seq (ram[ brT0 ← #0 ])
    (.loop (.lt brT0 brC)
      (ram[
        brT1 ← brC - brOne; brT1 ← brT1 - brT0;
        brT1 ← brA + brT1; brT2 ← *brT1;
        brT3 ← brB + brT0; *brT3 ← brT2;
        brT0 ← brT0 + brOne ]))

/-- Exact `O(l.length)` execution certificate for `brCopyRevCode`. -/
public theorem exec_brCopyRev {srcBase dstBase width : ℕ} {l : List ℕ} {x : Data 30}
    (hC : BrConstEnv x) (hA : x.regs brA = srcBase) (hB : x.regs brB = dstBase)
    (hL : x.regs brC = l.length)
    (hMem : ∀ i (hi : i < l.length), x.mem (srcBase + i) = l[i]'hi)
    (hDisj : srcBase + l.length ≤ dstBase ∨ dstBase + l.length ≤ srcBase)
    (hFit : Fits width (max (srcBase + l.length) (dstBase + l.length) + 2))
    (hFitL : ∀ a ∈ l, Fits width a) :
    ∃ y, ExecWithin width brCopyRevCode x y (9 * l.length + 3) ∧
      (∀ i (hi : i < l.reverse.length), y.mem (dstBase + i) = l.reverse[i]'hi) ∧
      Modifies (Block.mk dstBase l.length).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → y.regs r = x.regs r) := by
  have h0 : ExecWithin (B := .standard) width (ram[ brT0 ← #0 ]) x (x.set brT0 0) 1 := by
    wram_exec
  let s0 := x.set brT0 0
  let Inv (s : Data 30) : Prop :=
    ∃ (k : ℕ) (hkle : k ≤ l.length), s.regs brT0 = k ∧
      (∀ i (hi : i < k), s.mem (dstBase + i) = l[l.length - 1 - i]'(by omega)) ∧
      Modifies (Block.mk dstBase l.length).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (l.length - s.regs brT0) * 9
  have hI0 : Inv s0 := ⟨0, Nat.zero_le _, rfl, fun _ hi ↦ by omega, fun _ _ ↦ rfl,
    fun r hr ↦ by
      have hne : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s0, Data.set, hne]⟩
  obtain ⟨y, hy, ⟨kEnd, hkle, hy0, hydone, hyMod, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brC)
      (body := ram[
        brT1 ← brC - brOne; brT1 ← brT1 - brT0;
        brT1 ← brA + brT1; brT2 ← *brT1;
        brT3 ← brB + brT0; *brT3 ← brT2;
        brT0 ← brT0 + brOne ]) Inv Φ
      (fun s ⟨k, hkle, hs0, hsdone, hsMod, hsKeep⟩ hc ↦ by
        have hk : k < l.length := by
          rw [Cond.holds_lt, hs0, hsKeep brC (Or.inl (by decide)), hL] at hc; exact hc
        have hidx : l.length - 1 - k < l.length := by omega
        have hval_mem : s.mem (srcBase + (l.length - 1 - k)) = l[l.length - 1 - k]'hidx := by
          rw [hsMod (srcBase + (l.length - 1 - k))
            (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hMem (l.length - 1 - k) hidx
        have hF1 : Fits width (l.length - 1) := hFit.of_le (by omega)
        have hF2 : Fits width (l.length - 1 - k) := hFit.of_le (by omega)
        have hF3 : Fits width (srcBase + (l.length - 1 - k)) := hFit.of_le (by omega)
        have hF4 : Fits width (l[l.length - 1 - k]'hidx) := hFitL _ (List.getElem_mem hidx)
        have hF5 : Fits width (dstBase + k) := hFit.of_le (by omega)
        have hF6 : Fits width (k + 1) := hFit.of_le (by omega)
        let s' : Data 30 := (((((((s.set brT1 (l.length - 1)).set brT1 (l.length - 1 - k)).set
          brT1 (srcBase + (l.length - 1 - k))).set brT2 (l[l.length - 1 - k]'hidx)).set brT3
          (dstBase + k)).write (dstBase + k) (l[l.length - 1 - k]'hidx)).set brT0 (k + 1))
        have hstep : ExecWithin (B := .standard) width
            (ram[
              brT1 ← brC - brOne; brT1 ← brT1 - brT0;
              brT1 ← brA + brT1; brT2 ← *brT1;
              brT3 ← brB + brT0; *brT3 ← brT2;
              brT0 ← brT0 + brOne ]) s s' 7 := by
          wram_exec [hsKeep brC (Or.inl (by decide)), hL,
            hsKeep brOne (Or.inl (by decide)), hC.hone, hs0,
            hsKeep brA (Or.inl (by decide)), hA, hval_mem,
            hsKeep brB (Or.inl (by decide)), hB]
        refine ⟨s', 7, hstep, ⟨k + 1, hk, rfl, fun i hi ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩, by
          dsimp only [Φ]; rw [hs0]; simp only [s', Data.set, Function.update_self]
          have hsub : l.length - k = (l.length - (k + 1)) + 1 := by omega
          omega⟩
        · change Function.update s.mem (dstBase + k) (l[l.length - 1 - k]'hidx) (dstBase + i) = _
          by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne (by omega)]; exact hsdone i (by omega)
        · change Function.update s.mem (dstBase + k) _ a = x.mem a
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hsMod a ha
        · have hne0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
          have hne1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          have hne2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have hne3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
          simp only [s', Data.set, Data.write, Function.update_of_ne hne0,
            Function.update_of_ne hne3, Function.update_of_ne hne2, Function.update_of_ne hne1]
          exact hsKeep r hr) hI0
  have hkEnd : kEnd = l.length := by
    rw [Cond.holds_lt, hy0, hyKeep brC (Or.inl (by decide)), hL] at hstop; omega
  subst hkEnd
  refine ⟨y, (h0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), fun i hi ↦ ?_, hyMod,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩
  have hilen : i < l.length := by simpa using hi
  rw [hydone i hilen, List.getElem_reverse]

/-! ## Kernel 2: `brSeaweedRowStepCode` (`O(K)`) -/

/-- One row of Tiskin seaweed combing: transforms `srcTop[0..K-1]` (`brA`) into `dstTop[0..K-1]`
(`brB`) against string `b` at `brE` (length `K` in `brF`), row symbol `x` in `brC`, initial left
wire `u₀` in `brD`. Supports both in-place (`dstTop = srcTop`) and disjoint `dstTop`. Only clobbers
`brT0..brT5` (`10..15`). -/
public def brSeaweedRowStepCode : Code .standard 30 :=
  .seq (ram[ brT0 ← #0; brT1 ← brD ])
    (.loop (.lt brT0 brF)
      (.seq (ram[
          brT2 ← brE + brT0; brT2 ← *brT2;
          brT3 ← brA + brT0; brT3 ← *brT3 ])
        (.seq (.branch (.eq brC brT2)
            (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
            (.branch (.lt brT3 brT1)
              (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
              (ram[ brT4 ← brZero ])))
          (ram[
            brT5 ← brB + brT0; *brT5 ← brT3;
            brT0 ← brT0 + brOne ]))))

/-- Exact `O(b.length)` execution certificate for `brSeaweedRowStepCode`. -/
public theorem exec_brSeaweedRowStep {srcTop dstTop bBase sym u₀ width : ℕ}
    {b : List ℕ} {top : ℕ → ℕ} {x : Data 30}
    (hC : BrConstEnv x)
    (hA : x.regs brA = srcTop) (hB : x.regs brB = dstTop)
    (hSym : x.regs brC = sym) (hU0 : x.regs brD = u₀)
    (hE : x.regs brE = bBase) (hF : x.regs brF = b.length)
    (hTop : ∀ j < b.length, x.mem (srcTop + j) = top j)
    (hMemB : ∀ j (hj : j < b.length), x.mem (bBase + j) = b[j]'hj)
    (hOv : dstTop = srcTop ∨ srcTop + b.length ≤ dstTop ∨ dstTop + b.length ≤ srcTop)
    (hDisjB : bBase + b.length ≤ dstTop ∨ dstTop + b.length ≤ bBase)
    (hFit : Fits width (max (max (srcTop + b.length) (dstTop + b.length)) (bBase + b.length) + 2))
    (hFitU : Fits width u₀)
    (hFitTop : ∀ j < b.length, Fits width (top j))
    (hFitB : ∀ c ∈ b, Fits width c) :
    ∃ y, ExecWithin width brSeaweedRowStepCode x y (16 * b.length + 4) ∧
      (∀ j < b.length, y.mem (dstTop + j) = (seaweedRow sym b top u₀ b.length).1 j) ∧
      Modifies (Block.mk dstTop b.length).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → y.regs r = x.regs r) := by
  set K := b.length
  have h0 : ExecWithin (B := .standard) width (ram[ brT0 ← #0; brT1 ← brD ]) x
      ((x.set brT0 0).set brT1 u₀) 2 := by wram_exec [hU0]
  let s0 := (x.set brT0 0).set brT1 u₀
  let Inv (s : Data 30) : Prop :=
    ∃ j ≤ K, s.regs brT0 = j ∧
      s.regs brT1 = (seaweedRow sym b top u₀ j).2 ∧
      Fits width (s.regs brT1) ∧
      (∀ c < j, s.mem (dstTop + c) = (seaweedRow sym b top u₀ j).1 c) ∧
      (∀ c, j ≤ c → c < K → s.mem (srcTop + c) = top c) ∧
      Modifies (Block.mk dstTop K).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (K - s.regs brT0) * 16
  have hI0 : Inv s0 :=
    ⟨0, Nat.zero_le _, by simp [s0], by simp [s0, seaweedRow_zero],
    by simpa [s0] using hFitU, fun _ hc ↦ by omega, fun c _ hc ↦ hTop c hc, fun _ _ ↦ rfl,
    fun r hr ↦ by
      have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      simp [s0, Data.set, h0, h1]⟩
  obtain ⟨y, hy, ⟨jEnd, hjle, hy0, _, _, hydone, _, hyMod, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brF)
      (body := .seq (ram[
          brT2 ← brE + brT0; brT2 ← *brT2;
          brT3 ← brA + brT0; brT3 ← *brT3 ])
        (.seq (.branch (.eq brC brT2)
            (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
            (.branch (.lt brT3 brT1)
              (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
              (ram[ brT4 ← brZero ])))
          (ram[
            brT5 ← brB + brT0; *brT5 ← brT3;
            brT0 ← brT0 + brOne ]))) Inv Φ
      (fun s ⟨j, hjle, hs0, hs1, hs1F, hsdone, hssrc, hsMod, hsKeep⟩ hc ↦ by
        have hj : j < K := by
          rw [Cond.holds_lt, hs0, hsKeep brF (Or.inl (by decide)), hF] at hc; exact hc
        set u := (seaweedRow sym b top u₀ j).2
        set v := top j
        have hbj_mem : s.mem (bBase + j) = b[j]'hj := by
          rw [hsMod (bBase + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hMemB j hj
        have hbj_getD : b.getD j 0 = b[j]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hv_mem : s.mem (srcTop + j) = v := hssrc j le_rfl hj
        have hFb : Fits width (bBase + j) := hFit.of_le (by omega)
        have hFbval : Fits width (b[j]'hj) := hFitB _ (List.getElem_mem hj)
        have hFs : Fits width (srcTop + j) := hFit.of_le (by omega)
        have hFv : Fits width v := hFitTop j hj
        have hFu : Fits width u := hs1 ▸ hs1F
        let sa : Data 30 := ((((s.set brT2 (bBase + j)).set brT2 (b[j]'hj)).set brT3
          (srcTop + j)).set brT3 v)
        have hsa : ExecWithin (B := .standard) width (ram[
            brT2 ← brE + brT0; brT2 ← *brT2;
            brT3 ← brA + brT0; brT3 ← *brT3 ]) s sa 4 := by
          wram_exec [hsKeep brE (Or.inl (by decide)), hE, hs0, hbj_mem,
            hsKeep brA (Or.inl (by decide)), hA, hv_mem]
        set cell := seaweedCell sym (b[j]'hj) u v
        have hbr : ∃ sb, ExecWithin (B := .standard) width (.branch (.eq brC brT2)
              (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
              (.branch (.lt brT3 brT1)
                (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ])
                (ram[ brT4 ← brZero ]))) sa sb 6 ∧
            sb.mem = s.mem ∧ sb.regs brT0 = j ∧
            sb.regs brT1 = cell.1 ∧ sb.regs brT3 = cell.2 ∧
            Fits width (sb.regs brT1) ∧ Fits width (sb.regs brT3) ∧
            (∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → sb.regs r = x.regs r) := by
          have hsa_keep : ∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
            have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
            have h3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
            simp only [sa, Data.set, Function.update_of_ne h3, Function.update_of_ne h2]
            exact hsKeep r hr
          have hsa0 : sa.regs brT0 = j := by simpa [sa] using hs0
          have hsa1 : sa.regs brT1 = u := by simpa [sa] using hs1
          have hsa2 : sa.regs brT2 = b[j]'hj := by simp [sa]
          have hsa3 : sa.regs brT3 = v := by simp [sa]
          by_cases heq : sym = b[j]'hj
          · have hce : (Cond.eq brC brT2).Holds sa := by
              rw [Cond.holds_eq, hsa_keep brC (Or.inl (by decide)), hSym, hsa2]; exact heq
            let sb : Data 30 := (((sa.set brT4 v).set brT3 u).set brT1 v)
            have hsw : ExecWithin (B := .standard) width
                (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ]) sa sb 3 := by
              wram_exec [hsa3, hsa1]
            have hcell : cell = (v, u) := by simp [cell, seaweedCell_eq, heq]
            refine ⟨sb, (ExecWithin.branch_pos hce hsw).mono (by omega), rfl,
              by simpa [sb] using hsa0, by simp [sb, hcell], by simp [sb, hcell],
              by simpa [sb] using hFv, by simpa [sb] using hFu, fun r hr ↦ ?_⟩
            have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            have h3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
            have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
            simp only [sb, Data.set, Function.update_of_ne h1, Function.update_of_ne h3,
              Function.update_of_ne h4]
            exact hsa_keep r hr
          · have hce : ¬(Cond.eq brC brT2).Holds sa := by
              rw [Cond.holds_eq, hsa_keep brC (Or.inl (by decide)), hSym, hsa2]; exact heq
            by_cases hlt : v < u
            · have hcl : (Cond.lt brT3 brT1).Holds sa := by
                rw [Cond.holds_lt, hsa3, hsa1]; exact hlt
              let sb : Data 30 := (((sa.set brT4 v).set brT3 u).set brT1 v)
              have hsw : ExecWithin (B := .standard) width
                  (ram[ brT4 ← brT3; brT3 ← brT1; brT1 ← brT4 ]) sa sb 3 := by
                wram_exec [hsa3, hsa1]
              have hcell : cell = (v, u) := by simp [cell, seaweedCell_eq, hlt]
              refine ⟨sb, (ExecWithin.branch_neg hce (ExecWithin.branch_pos hcl hsw)).mono
                  (by omega), rfl, by simpa [sb] using hsa0, by simp [sb, hcell],
                by simp [sb, hcell], by simpa [sb] using hFv, by simpa [sb] using hFu,
                fun r hr ↦ ?_⟩
              have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
              have h3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
              have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
              simp only [sb, Data.set, Function.update_of_ne h1, Function.update_of_ne h3,
                Function.update_of_ne h4]
              exact hsa_keep r hr
            · have hcl : ¬(Cond.lt brT3 brT1).Holds sa := by
                rw [Cond.holds_lt, hsa3, hsa1]; exact hlt
              let sb : Data 30 := sa.set brT4 0
              have hnop : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) sa sb 1 := by
                wram_exec [hsa_keep brZero (Or.inl (by decide)), hC.hzero]
              have hcell : cell = (u, v) := by simp [cell, seaweedCell_eq, heq, hlt]
              refine ⟨sb, (ExecWithin.branch_neg hce (ExecWithin.branch_neg hcl hnop)).mono
                  (by omega), rfl, by simpa [sb] using hsa0,
                by simp [sb, hcell, hsa1], by simp [sb, hcell, hsa3],
                by simpa [sb, hsa1] using hFu, by simpa [sb, hsa3] using hFv, fun r hr ↦ ?_⟩
              have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
              simp only [sb, Data.set, Function.update_of_ne h4]
              exact hsa_keep r hr
        obtain ⟨sb, hsb, hsbmem, hsb0, hsb1, hsb3, hsb1F, hsb3F, hsbKeep⟩ := hbr
        have hFdst : Fits width (dstTop + j) := hFit.of_le (by omega)
        have hFj1 : Fits width (j + 1) := hFit.of_le (by omega)
        let sc : Data 30 := (((sb.set brT5 (dstTop + j)).write (dstTop + j) cell.2).set brT0
          (j + 1))
        have hsc : ExecWithin (B := .standard) width (ram[
            brT5 ← brB + brT0; *brT5 ← brT3;
            brT0 ← brT0 + brOne ]) sb sc 3 := by
          wram_exec [hsbKeep brB (Or.inl (by decide)), hB, hsb0, hsb3,
            hsbKeep brOne (Or.inl (by decide)), hC.hone]
        have hrow_eq : seaweedRow sym b top u₀ (j + 1) =
            (Function.update (seaweedRow sym b top u₀ j).1 j cell.2, cell.1) := by
          simp only [seaweedRow_succ, hbj_getD, cell, u, v]
        refine ⟨sc, 13, (hsa.seq (hsb.seq hsc)).mono (by omega),
          ⟨j + 1, hj, rfl, by rw [hrow_eq]; simpa [sc] using hsb1,
           by simpa [sc] using hsb1F, fun c hc ↦ ?_, fun c hc1 hc2 ↦ ?_,
           fun a ha ↦ ?_, fun r hr ↦ ?_⟩,
          by
            dsimp only [Φ]; rw [hs0]; simp only [sc, Data.set, Data.write, Function.update_self]
            have hsub : K - j = (K - (j + 1)) + 1 := by omega
            omega⟩
        · rw [hrow_eq]
          change Function.update sb.mem (dstTop + j) cell.2 (dstTop + c) =
            Function.update (seaweedRow sym b top u₀ j).1 j cell.2 c
          by_cases hcj : c = j
          · subst hcj; simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hcj, hsbmem]
            exact hsdone c (by omega)
        · change Function.update sb.mem (dstTop + j) cell.2 (srcTop + c) = top c
          rw [Function.update_of_ne (by rcases hOv with rfl | h1 | h2 <;> omega), hsbmem]
          exact hssrc c (by omega) hc2
        · change Function.update sb.mem (dstTop + j) cell.2 a = x.mem a
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)), hsbmem]
          exact hsMod a ha
        · have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
          have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [sc, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h5]
          exact hsbKeep r hr) hI0
  have hjEnd : jEnd = K := by
    rw [Cond.holds_lt, hy0, hyKeep brF (Or.inl (by decide)), hF] at hstop; omega
  subst hjEnd
  exact ⟨y, (h0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), hydone, hyMod,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩

/-! ## Kernel 3: `brSeaweedAllRowsCode` (`O(L * K)`) -/

/-- Full-table Tiskin seaweed combing storing all `L + 1` rows `seaweedTop a b r` at
`tblBase + r * K + j` (`brG = aBase`, `brE = bBase`, `brT6 = L`, `brF = K`, `brA = tblBase`).
Preserves `BrConstEnv` and all caller registers `18..29`. -/
public def brSeaweedAllRowsCode : Code .standard 30 :=
  .seq (ram[ brT0 ← #0 ])
    (.seq (.loop (.lt brT0 brF)
        (ram[
          brT1 ← brT6 + brT0;
          brT2 ← brA + brT0; *brT2 ← brT1;
          brT0 ← brT0 + brOne ]))
      (.seq (ram[ brT7 ← #0; brB ← brA + brF ])
        (.loop (.lt brT7 brT6)
          (.seq (ram[
              brT0 ← brG + brT7; brC ← *brT0;
              brD ← brT6 - brOne; brD ← brD - brT7 ])
            (.seq brSeaweedRowStepCode
              (ram[ brA ← brB; brB ← brB + brF; brT7 ← brT7 + brOne ]))))))

/-- Exact `O(L * K + K)` execution certificate for `brSeaweedAllRowsCode`. -/
public theorem exec_brSeaweedAllRows {aBase bBase tblBase width : ℕ}
    {a b : List ℕ} {x : Data 30}
    (hC : BrConstEnv x)
    (hG : x.regs brG = aBase) (hE : x.regs brE = bBase)
    (hL : x.regs brT6 = a.length) (hK : x.regs brF = b.length)
    (hA : x.regs brA = tblBase)
    (hMemA : ∀ r (hr : r < a.length), x.mem (aBase + r) = a[r]'hr)
    (hMemB : ∀ j (hj : j < b.length), x.mem (bBase + j) = b[j]'hj)
    (hDisjA : aBase + a.length ≤ tblBase ∨ tblBase + (a.length + 1) * b.length ≤ aBase)
    (hDisjB : bBase + b.length ≤ tblBase ∨ tblBase + (a.length + 1) * b.length ≤ bBase)
    (hFit : Fits width (max (max (aBase + a.length) (bBase + b.length))
      (tblBase + (a.length + 2) * b.length + a.length) + 4))
    (hFitA : ∀ c ∈ a, Fits width c) (hFitB : ∀ c ∈ b, Fits width c) :
    ∃ y, ExecWithin width brSeaweedAllRowsCode x y
        (a.length * (16 * b.length + 15) + 6 * b.length + 10) ∧
      (∀ r ≤ a.length, ∀ j < b.length, y.mem (tblBase + r * b.length + j) = seaweedTop a b r j) ∧
      y.regs brA = tblBase + a.length * b.length ∧
      Modifies (Block.mk tblBase ((a.length + 1) * b.length)).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set L := a.length
  set K := b.length
  have h1K : K ≤ (L + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos L)
  have hInit0 : ExecWithin (B := .standard) width (ram[ brT0 ← #0 ]) x (x.set brT0 0) 1 := by
    wram_exec
  let s0 := x.set brT0 0
  let InitInv (s : Data 30) : Prop :=
    ∃ j ≤ K, s.regs brT0 = j ∧
      (∀ c < j, s.mem (tblBase + c) = L + c) ∧
      Modifies (Block.mk tblBase ((L + 1) * K)).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → s.regs r = x.regs r)
  let InitPhi (s : Data 30) : ℕ := (K - s.regs brT0) * 6
  have hI0 : InitInv s0 := ⟨0, Nat.zero_le _, rfl, fun _ hc ↦ by omega, fun _ _ ↦ rfl,
    fun r hr ↦ by
      have hne : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s0, Data.set, hne]⟩
  obtain ⟨s1, hs1, ⟨jEnd, hjle, hs1_0, hs1row0, hs1Mod, hs1Keep⟩, hstop0⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brF)
      (body := ram[
        brT1 ← brT6 + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ])
      InitInv InitPhi
      (fun s ⟨j, hjle, hs0, hsdone, hsMod, hsKeep⟩ hc ↦ by
        have hj : j < K := by
          rw [Cond.holds_lt, hs0, hsKeep brF (Or.inl (by decide)), hK] at hc; exact hc
        have hF1 : Fits width (L + j) := hFit.of_le (by
          have h2 : K ≤ (L + 2) * K := Nat.le_mul_of_pos_left K (by omega)
          omega)
        have hF2 : Fits width (tblBase + j) := hFit.of_le (by
          have h2 : K ≤ (L + 2) * K := Nat.le_mul_of_pos_left K (by omega)
          omega)
        have hF3 : Fits width (j + 1) := hFit.of_le (by
          have h2 : K ≤ (L + 2) * K := Nat.le_mul_of_pos_left K (by omega)
          omega)
        let s' : Data 30 := ((((s.set brT1 (L + j)).set brT2 (tblBase + j)).write (tblBase + j)
          (L + j)).set brT0 (j + 1))
        have hst : ExecWithin (B := .standard) width (ram[
            brT1 ← brT6 + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ]) s s' 4 :=
          by wram_exec [hsKeep brT6 (Or.inr (by decide)), hL, hs0,
            hsKeep brA (Or.inl (by decide)), hA, hsKeep brOne (Or.inl (by decide)), hC.hone]
        refine ⟨s', 4, hst, ⟨j + 1, hj, rfl, fun c hc ↦ ?_, fun addr ha ↦ ?_, fun r hr ↦ ?_⟩, by
          dsimp only [InitPhi]; rw [hs0]; simp only [s', Data.set, Data.write, Function.update_self]
          have hsub : K - j = (K - (j + 1)) + 1 := by omega
          omega⟩
        · change Function.update s.mem (tblBase + j) (L + j) (tblBase + c) = L + c
          by_cases hcj : c = j
          · subst hcj; simp
          · rw [Function.update_of_ne (by omega)]; exact hsdone c (by omega)
        · change Function.update s.mem (tblBase + j) (L + j) addr = x.mem addr
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hsMod addr ha
        · have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
          have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [s', Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h2,
            Function.update_of_ne h1]
          exact hsKeep r hr) hI0
  have hjEnd : jEnd = K := by
    rw [Cond.holds_lt, hs1_0, hs1Keep brF (Or.inl (by decide)), hK] at hstop0; omega
  subst hjEnd
  have hFtblK : Fits width (tblBase + K) := hFit.of_le (by
    have h2 : K ≤ (L + 2) * K := Nat.le_mul_of_pos_left K (by omega)
    omega)
  let s2 : Data 30 := ((s1.set brT7 0).set brB (tblBase + K))
  have hs2 : ExecWithin (B := .standard) width (ram[ brT7 ← #0; brB ← brA + brF ]) s1 s2 2 := by
    wram_exec [hs1Keep brA (Or.inl (by decide)), hA, hs1Keep brF (Or.inl (by decide)), hK]
  let RowInv (s : Data 30) : Prop :=
    ∃ r ≤ L, s.regs brT7 = r ∧ s.regs brA = tblBase + r * K ∧
      s.regs brB = tblBase + (r + 1) * K ∧
      (∀ t ≤ r, ∀ j < K, s.mem (tblBase + t * K + j) = seaweedTop a b t j) ∧
      Modifies (Block.mk tblBase ((L + 1) * K)).footprint x.mem s.mem ∧
      BrConstEnv s ∧
      s.regs brG = aBase ∧ s.regs brE = bBase ∧ s.regs brT6 = L ∧ s.regs brF = K ∧
      (∀ reg : Fin 30, 18 ≤ reg.1 → s.regs reg = x.regs reg)
  let RowPhi (s : Data 30) : ℕ := (L - s.regs brT7) * (16 * K + 15)
  have hR0 : RowInv s2 := ⟨0, Nat.zero_le _, by simp [s2],
    by simpa [s2] using (hs1Keep brA (Or.inl (by decide))).trans hA,
    by simp [s2], fun t ht j hj ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; simpa [s2, seaweedTop_zero] using hs1row0 j hj,
    hs1Mod,
    ⟨by simpa [s2] using (hs1Keep brZero (Or.inl (by decide))).trans hC.hzero,
     by simpa [s2] using (hs1Keep brOne (Or.inl (by decide))).trans hC.hone,
     by simpa [s2] using (hs1Keep brTwo (Or.inl (by decide))).trans hC.htwo⟩,
    by simpa [s2] using (hs1Keep brG (Or.inl (by decide))).trans hG,
    by simpa [s2] using (hs1Keep brE (Or.inl (by decide))).trans hE,
    by simpa [s2] using (hs1Keep brT6 (Or.inr (by decide))).trans hL,
    by simpa [s2] using (hs1Keep brF (Or.inl (by decide))).trans hK,
    fun reg hreg ↦ by
      have h1 : reg ≠ brB := Fin.ne_of_val_ne (by change reg.1 ≠ 4; omega)
      have h2 : reg ≠ brT7 := Fin.ne_of_val_ne (by change reg.1 ≠ 17; omega)
      simp only [s2, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
      exact hs1Keep reg (Or.inr (by omega))⟩
  obtain ⟨y, hy, ⟨rEnd, hrle, hy7, hyA, _, hydone, hyMod, hyC, _, _, hyL, _, hyKeep⟩, hstopR⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT7 brT6)
      (body := .seq (ram[
          brT0 ← brG + brT7; brC ← *brT0;
          brD ← brT6 - brOne; brD ← brD - brT7 ])
        (.seq brSeaweedRowStepCode
          (ram[ brA ← brB; brB ← brB + brF; brT7 ← brT7 + brOne ]))) RowInv RowPhi
      (fun s ⟨r, hrle, hs7, hsA, hsB, hsdone, hsMod, hsC, hsG, hsE, hsL, hsK, hsKeep⟩ hc ↦ by
        have hr : r < L := by rw [Cond.holds_lt, hs7, hsL] at hc; exact hc
        have har_mem : s.mem (aBase + r) = a[r]'hr := by
          rw [hsMod (aBase + r) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hMemA r hr
        have har_getD : a.getD r 0 = a[r]'hr := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        have hF_ar : Fits width (aBase + r) := hFit.of_le (by omega)
        have hF_av : Fits width (a[r]'hr) := hFitA _ (List.getElem_mem hr)
        have hF_L1 : Fits width (L - 1) := hFit.of_le (by omega)
        have hF_u0 : Fits width (L - 1 - r) := hFit.of_le (by omega)
        let sa : Data 30 := ((((s.set brT0 (aBase + r)).set brC (a[r]'hr)).set brD (L - 1)).set
          brD (L - 1 - r))
        have hsa : ExecWithin (B := .standard) width (ram[
            brT0 ← brG + brT7; brC ← *brT0;
            brD ← brT6 - brOne; brD ← brD - brT7 ]) s sa 4 := by
          wram_exec [hsG, hs7, har_mem, hsL, hsC.hone]
        have hr1K_le : (r + 1) * K + K ≤ (L + 1) * K := by
          have : r + 2 ≤ L + 1 := by omega
          have hmul := Nat.mul_le_mul_right K this
          rw [show r + 2 = (r + 1) + 1 by omega, Nat.succ_mul] at hmul; exact hmul
        have hrK_add : tblBase + r * K + K = tblBase + (r + 1) * K := by
          rw [Nat.succ_mul]; omega
        have hprops := seaweedTop_props a b r (by omega)
        have hFstep : Fits width (max (max (tblBase + r * K + K) (tblBase + (r + 1) * K + K))
            (bBase + K) + 2) := hFit.of_le (by
          have h1 : (L + 1) * K ≤ (L + 2) * K := Nat.mul_le_mul_right K (by omega)
          omega)
        have hFtop : ∀ j < K, Fits width (seaweedTop a b r j) := fun j hj ↦ hFit.of_le (by
          have hle := (hprops.1 j hj).2
          have hK2 : K ≤ (L + 2) * K := Nat.le_mul_of_pos_left K (by omega)
          omega)
        obtain ⟨sb, hsb, hsbrow, hsbMod, hsbC, hsbKeep⟩ := exec_brSeaweedRowStep
          (x := sa) (srcTop := tblBase + r * K) (dstTop := tblBase + (r + 1) * K)
          (bBase := bBase) (sym := a[r]'hr) (u₀ := L - 1 - r) (b := b) (top := seaweedTop a b r)
          ⟨by simpa [sa] using hsC.hzero, by simpa [sa] using hsC.hone,
           by simpa [sa] using hsC.htwo⟩
          (by simpa [sa] using hsA) (by simpa [sa] using hsB) (by simp [sa]) (by simp [sa])
          (by simpa [sa] using hsE) (by simpa [sa] using hsK)
          (fun j hj ↦ hsdone r le_rfl j hj)
          (fun j hj ↦ by
            change s.mem (bBase + j) = b[j]'hj
            rw [hsMod (bBase + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
            exact hMemB j hj)
          (Or.inr (Or.inl (by omega)))
          (by rcases hDisjB with h1 | h2
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))
          hFstep hF_u0 hFtop hFitB
        have hF_r2K : Fits width (tblBase + (r + 1) * K + K) := hFit.of_le (by
          have h1 : (L + 1) * K ≤ (L + 2) * K := Nat.mul_le_mul_right K (by omega)
          omega)
        have hF_r1 : Fits width (r + 1) := hFit.of_le (by omega)
        let sc : Data 30 := (((sb.set brA (tblBase + (r + 1) * K)).set brB
          (tblBase + (r + 1) * K + K)).set brT7 (r + 1))
        have hsc : ExecWithin (B := .standard) width
            (ram[ brA ← brB; brB ← brB + brF; brT7 ← brT7 + brOne ]) sb sc 3 := by
          wram_exec [hsbKeep brB (Or.inl (by decide)), show sa.regs brB = tblBase + (r + 1) * K by
              simpa [sa] using hsB,
            hsbKeep brF (Or.inl (by decide)), show sa.regs brF = K by simpa [sa] using hsK,
            hsbKeep brT7 (Or.inr (by decide)), show sa.regs brT7 = r by simpa [sa] using hs7,
            hsbC.hone]
        refine ⟨sc, 4 + (16 * K + 4) + 3, (hsa.seq (hsb.seq hsc)).mono (by omega),
          ⟨r + 1, hr, rfl, by simp [sc], by simp [sc, Nat.succ_mul, Nat.add_assoc],
           fun t ht j hj ↦ ?_, fun addr ha ↦ ?_,
           ⟨by simpa [sc] using hsbC.hzero, by simpa [sc] using hsbC.hone,
            by simpa [sc] using hsbC.htwo⟩,
           by simpa [sc,
             sa] using (hsbKeep brG (Or.inl (by decide))).trans (by simpa [sa] using hsG),
           by simpa [sc,
             sa] using (hsbKeep brE (Or.inl (by decide))).trans (by simpa [sa] using hsE),
           by simpa [sc,
             sa] using (hsbKeep brT6 (Or.inr (by decide))).trans (by simpa [sa] using hsL),
           by simpa [sc,
             sa] using (hsbKeep brF (Or.inl (by decide))).trans (by simpa [sa] using hsK),
           fun reg hreg ↦ ?_⟩,
          by
            dsimp only [RowPhi]; rw [hs7]; simp only [sc, Data.set, Function.update_self]
            have hsub : L - r = (L - (r + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩
        · change sb.mem (tblBase + t * K + j) = seaweedTop a b t j
          by_cases htr : t = r + 1
          · subst htr
            rw [hsbrow j hj]
            change (seaweedRow (a[r]'hr) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 j =
              (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 j
            rw [har_getD]
          · have htle : t ≤ r := by omega
            have htk : (t + 1) * K ≤ (r + 1) * K := Nat.mul_le_mul_right K (by omega)
            rw [Nat.succ_mul] at htk
            rw [hsbMod (tblBase + t * K + j)
              (by simp only [Block.mem_footprint, Block.Owns]; omega)]
            exact hsdone t htle j hj
        · change sb.mem addr = x.mem addr
          rw [hsbMod addr (by
            simp only [Block.mem_footprint, Block.Owns] at ha ⊢; omega)]
          exact hsMod addr ha
        · have h1 : reg ≠ brA := Fin.ne_of_val_ne (by change reg.1 ≠ 3; omega)
          have h2 : reg ≠ brB := Fin.ne_of_val_ne (by change reg.1 ≠ 4; omega)
          have h3 : reg ≠ brT7 := Fin.ne_of_val_ne (by change reg.1 ≠ 17; omega)
          simp only [sc, Data.set, Function.update_of_ne h3, Function.update_of_ne h2,
            Function.update_of_ne h1]
          rw [hsbKeep reg (Or.inr (by omega))]
          have h4 : reg ≠ brT0 := Fin.ne_of_val_ne (by change reg.1 ≠ 10; omega)
          have h5 : reg ≠ brC := Fin.ne_of_val_ne (by change reg.1 ≠ 5; omega)
          have h6 : reg ≠ brD := Fin.ne_of_val_ne (by change reg.1 ≠ 6; omega)
          simp only [sa, Data.set, Function.update_of_ne h6, Function.update_of_ne h5,
            Function.update_of_ne h4]
          exact hsKeep reg hreg) hR0
  have hrEnd : rEnd = L := by rw [Cond.holds_lt, hy7, hyL] at hstopR; omega
  subst hrEnd
  exact ⟨y, (hInit0.seq (hs1.seq (hs2.seq hy))).mono (by
    dsimp only [InitPhi, RowPhi]; simp [s0, s2]; omega), hydone, hyA, hyMod, hyC, hyKeep⟩

/-! ## Kernel 4: `brSeaweedLastRowCode` (`O(L * K)` time, `K` words of space) -/

/-- Space-efficient Tiskin seaweed combing storing ONLY the final row `seaweedTop a b L` in-place
at `topBase[0..K-1]` (`brG = aBase`, `brE = bBase`, `brT6 = L`, `brF = K`, `brA = topBase`). -/
public def brSeaweedLastRowCode : Code .standard 30 :=
  .seq (ram[ brT0 ← #0 ])
    (.seq (.loop (.lt brT0 brF)
        (ram[
          brT1 ← brT6 + brT0;
          brT2 ← brA + brT0; *brT2 ← brT1;
          brT0 ← brT0 + brOne ]))
      (.seq (ram[ brT7 ← #0; brB ← brA ])
        (.loop (.lt brT7 brT6)
          (.seq (ram[
              brT0 ← brG + brT7; brC ← *brT0;
              brD ← brT6 - brOne; brD ← brD - brT7 ])
            (.seq brSeaweedRowStepCode
              (ram[ brT7 ← brT7 + brOne ]))))))

/-- Exact `O(L * K + K)` execution certificate for `brSeaweedLastRowCode`. -/
public theorem exec_brSeaweedLastRow {aBase bBase topBase width : ℕ}
    {a b : List ℕ} {x : Data 30}
    (hC : BrConstEnv x)
    (hG : x.regs brG = aBase) (hE : x.regs brE = bBase)
    (hL : x.regs brT6 = a.length) (hK : x.regs brF = b.length)
    (hA : x.regs brA = topBase)
    (hMemA : ∀ r (hr : r < a.length), x.mem (aBase + r) = a[r]'hr)
    (hMemB : ∀ j (hj : j < b.length), x.mem (bBase + j) = b[j]'hj)
    (hDisjA : aBase + a.length ≤ topBase ∨ topBase + b.length ≤ aBase)
    (hDisjB : bBase + b.length ≤ topBase ∨ topBase + b.length ≤ bBase)
    (hFit : Fits width (max (max (aBase + a.length) (bBase + b.length))
      (topBase + b.length + a.length) + 4))
    (hFitA : ∀ c ∈ a, Fits width c) (hFitB : ∀ c ∈ b, Fits width c) :
    ∃ y, ExecWithin width brSeaweedLastRowCode x y
        (a.length * (16 * b.length + 13) + 6 * b.length + 10) ∧
      (∀ j < b.length, y.mem (topBase + j) = seaweedTop a b a.length j) ∧
      y.regs brA = topBase ∧
      Modifies (Block.mk topBase b.length).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set L := a.length
  set K := b.length
  have hInit0 : ExecWithin (B := .standard) width (ram[ brT0 ← #0 ]) x (x.set brT0 0) 1 := by
    wram_exec
  let s0 := x.set brT0 0
  let InitInv (s : Data 30) : Prop :=
    ∃ j ≤ K, s.regs brT0 = j ∧
      (∀ c < j, s.mem (topBase + c) = L + c) ∧
      Modifies (Block.mk topBase K).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 16 ≤ r.1 → s.regs r = x.regs r)
  let InitPhi (s : Data 30) : ℕ := (K - s.regs brT0) * 6
  have hI0 : InitInv s0 := ⟨0, Nat.zero_le _, rfl, fun _ hc ↦ by omega, fun _ _ ↦ rfl,
    fun r hr ↦ by
      have hne : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s0, Data.set, hne]⟩
  obtain ⟨s1, hs1, ⟨jEnd, hjle, hs1_0, hs1row0, hs1Mod, hs1Keep⟩, hstop0⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brF)
      (body := ram[
        brT1 ← brT6 + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ])
      InitInv InitPhi
      (fun s ⟨j, hjle, hs0, hsdone, hsMod, hsKeep⟩ hc ↦ by
        have hj : j < K := by
          rw [Cond.holds_lt, hs0, hsKeep brF (Or.inl (by decide)), hK] at hc; exact hc
        have hF1 : Fits width (L + j) := hFit.of_le (by omega)
        have hF2 : Fits width (topBase + j) := hFit.of_le (by omega)
        have hF3 : Fits width (j + 1) := hFit.of_le (by omega)
        let s' : Data 30 := ((((s.set brT1 (L + j)).set brT2 (topBase + j)).write (topBase + j)
          (L + j)).set brT0 (j + 1))
        have hst : ExecWithin (B := .standard) width (ram[
            brT1 ← brT6 + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ]) s s' 4 :=
          by wram_exec [hsKeep brT6 (Or.inr (by decide)), hL, hs0,
            hsKeep brA (Or.inl (by decide)), hA, hsKeep brOne (Or.inl (by decide)), hC.hone]
        refine ⟨s', 4, hst, ⟨j + 1, hj, rfl, fun c hc ↦ ?_, fun addr ha ↦ ?_, fun r hr ↦ ?_⟩, by
          dsimp only [InitPhi]; rw [hs0]; simp only [s', Data.set, Data.write, Function.update_self]
          have hsub : K - j = (K - (j + 1)) + 1 := by omega
          omega⟩
        · change Function.update s.mem (topBase + j) (L + j) (topBase + c) = L + c
          by_cases hcj : c = j
          · subst hcj; simp
          · rw [Function.update_of_ne (by omega)]; exact hsdone c (by omega)
        · change Function.update s.mem (topBase + j) (L + j) addr = x.mem addr
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hsMod addr ha
        · have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
          have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [s', Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h2,
            Function.update_of_ne h1]
          exact hsKeep r hr) hI0
  have hjEnd : jEnd = K := by
    rw [Cond.holds_lt, hs1_0, hs1Keep brF (Or.inl (by decide)), hK] at hstop0; omega
  subst hjEnd
  let s2 : Data 30 := ((s1.set brT7 0).set brB topBase)
  have hs2 : ExecWithin (B := .standard) width (ram[ brT7 ← #0; brB ← brA ]) s1 s2 2 := by
    wram_exec [hs1Keep brA (Or.inl (by decide)), hA]
  let RowInv (s : Data 30) : Prop :=
    ∃ r ≤ L, s.regs brT7 = r ∧ s.regs brA = topBase ∧ s.regs brB = topBase ∧
      (∀ j < K, s.mem (topBase + j) = seaweedTop a b r j) ∧
      Modifies (Block.mk topBase K).footprint x.mem s.mem ∧
      BrConstEnv s ∧
      s.regs brG = aBase ∧ s.regs brE = bBase ∧ s.regs brT6 = L ∧ s.regs brF = K ∧
      (∀ reg : Fin 30, 18 ≤ reg.1 → s.regs reg = x.regs reg)
  let RowPhi (s : Data 30) : ℕ := (L - s.regs brT7) * (16 * K + 13)
  have hR0 : RowInv s2 := ⟨0, Nat.zero_le _, by simp [s2],
    by simpa [s2] using (hs1Keep brA (Or.inl (by decide))).trans hA,
    by simp [s2], fun j hj ↦ by simpa [s2, seaweedTop_zero] using hs1row0 j hj,
    hs1Mod,
    ⟨by simpa [s2] using (hs1Keep brZero (Or.inl (by decide))).trans hC.hzero,
     by simpa [s2] using (hs1Keep brOne (Or.inl (by decide))).trans hC.hone,
     by simpa [s2] using (hs1Keep brTwo (Or.inl (by decide))).trans hC.htwo⟩,
    by simpa [s2] using (hs1Keep brG (Or.inl (by decide))).trans hG,
    by simpa [s2] using (hs1Keep brE (Or.inl (by decide))).trans hE,
    by simpa [s2] using (hs1Keep brT6 (Or.inr (by decide))).trans hL,
    by simpa [s2] using (hs1Keep brF (Or.inl (by decide))).trans hK,
    fun reg hreg ↦ by
      have h1 : reg ≠ brB := Fin.ne_of_val_ne (by change reg.1 ≠ 4; omega)
      have h2 : reg ≠ brT7 := Fin.ne_of_val_ne (by change reg.1 ≠ 17; omega)
      simp only [s2, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
      exact hs1Keep reg (Or.inr (by omega))⟩
  obtain ⟨y, hy, ⟨rEnd, hrle, hy7, hyA, _, hydone, hyMod, hyC, _, _, hyL, _, hyKeep⟩, hstopR⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT7 brT6)
      (body := .seq (ram[
          brT0 ← brG + brT7; brC ← *brT0;
          brD ← brT6 - brOne; brD ← brD - brT7 ])
        (.seq brSeaweedRowStepCode (ram[ brT7 ← brT7 + brOne ]))) RowInv RowPhi
      (fun s ⟨r, hrle, hs7, hsA, hsB, hsdone, hsMod, hsC, hsG, hsE, hsL, hsK, hsKeep⟩ hc ↦ by
        have hr : r < L := by rw [Cond.holds_lt, hs7, hsL] at hc; exact hc
        have har_mem : s.mem (aBase + r) = a[r]'hr := by
          rw [hsMod (aBase + r) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hMemA r hr
        have har_getD : a.getD r 0 = a[r]'hr := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        have hF_ar : Fits width (aBase + r) := hFit.of_le (by omega)
        have hF_av : Fits width (a[r]'hr) := hFitA _ (List.getElem_mem hr)
        have hF_L1 : Fits width (L - 1) := hFit.of_le (by omega)
        have hF_u0 : Fits width (L - 1 - r) := hFit.of_le (by omega)
        let sa : Data 30 := ((((s.set brT0 (aBase + r)).set brC (a[r]'hr)).set brD (L - 1)).set
          brD (L - 1 - r))
        have hsa : ExecWithin (B := .standard) width (ram[
            brT0 ← brG + brT7; brC ← *brT0;
            brD ← brT6 - brOne; brD ← brD - brT7 ]) s sa 4 := by
          wram_exec [hsG, hs7, har_mem, hsL, hsC.hone]
        have hprops := seaweedTop_props a b r (by omega)
        have hFstep : Fits width (max (max (topBase + K) (topBase + K)) (bBase + K) + 2) :=
          hFit.of_le (by omega)
        have hFtop : ∀ j < K, Fits width (seaweedTop a b r j) := fun j hj ↦ hFit.of_le (by
          have hle := (hprops.1 j hj).2; omega)
        obtain ⟨sb, hsb, hsbrow, hsbMod, hsbC, hsbKeep⟩ := exec_brSeaweedRowStep
          (x := sa) (srcTop := topBase) (dstTop := topBase)
          (bBase := bBase) (sym := a[r]'hr) (u₀ := L - 1 - r) (b := b) (top := seaweedTop a b r)
          ⟨by simpa [sa] using hsC.hzero, by simpa [sa] using hsC.hone,
           by simpa [sa] using hsC.htwo⟩
          (by simpa [sa] using hsA) (by simpa [sa] using hsB) (by simp [sa]) (by simp [sa])
          (by simpa [sa] using hsE) (by simpa [sa] using hsK)
          hsdone
          (fun j hj ↦ by
            change s.mem (bBase + j) = b[j]'hj
            rw [hsMod (bBase + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
            exact hMemB j hj)
          (Or.inl rfl) hDisjB hFstep hF_u0 hFtop hFitB
        have hF_r1 : Fits width (r + 1) := hFit.of_le (by omega)
        let sc : Data 30 := sb.set brT7 (r + 1)
        have hsc : ExecWithin (B := .standard) width (ram[ brT7 ← brT7 + brOne ]) sb sc 1 := by
          wram_exec [hsbKeep brT7 (Or.inr (by decide)), show sa.regs brT7 = r by
            simpa [sa] using hs7, hsbC.hone]
        refine ⟨sc, 4 + (16 * K + 4) + 1, (hsa.seq (hsb.seq hsc)).mono (by omega),
          ⟨r + 1, hr, rfl,
           by simpa [sc,
             sa] using (hsbKeep brA (Or.inl (by decide))).trans (by simpa [sa] using hsA),
           by simpa [sc,
             sa] using (hsbKeep brB (Or.inl (by decide))).trans (by simpa [sa] using hsB),
           fun j hj ↦ by
             rw [show sc.mem = sb.mem from rfl, hsbrow j hj]
             change (seaweedRow (a[r]'hr) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 j =
               (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 j
             rw [har_getD],
           fun addr ha ↦ (hsbMod addr ha).trans (hsMod addr ha),
           ⟨by simpa [sc] using hsbC.hzero, by simpa [sc] using hsbC.hone,
            by simpa [sc] using hsbC.htwo⟩,
           by simpa [sc,
             sa] using (hsbKeep brG (Or.inl (by decide))).trans (by simpa [sa] using hsG),
           by simpa [sc,
             sa] using (hsbKeep brE (Or.inl (by decide))).trans (by simpa [sa] using hsE),
           by simpa [sc,
             sa] using (hsbKeep brT6 (Or.inr (by decide))).trans (by simpa [sa] using hsL),
           by simpa [sc,
             sa] using (hsbKeep brF (Or.inl (by decide))).trans (by simpa [sa] using hsK),
           fun reg hreg ↦ ?_⟩,
          by
            dsimp only [RowPhi]; rw [hs7]; simp only [sc, Data.set, Function.update_self]
            have hsub : L - r = (L - (r + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩
        have h3 : reg ≠ brT7 := Fin.ne_of_val_ne (by change reg.1 ≠ 17; omega)
        simp only [sc, Data.set, Function.update_of_ne h3]
        rw [hsbKeep reg (Or.inr (by omega))]
        have h4 : reg ≠ brT0 := Fin.ne_of_val_ne (by change reg.1 ≠ 10; omega)
        have h5 : reg ≠ brC := Fin.ne_of_val_ne (by change reg.1 ≠ 5; omega)
        have h6 : reg ≠ brD := Fin.ne_of_val_ne (by change reg.1 ≠ 6; omega)
        simp only [sa, Data.set, Function.update_of_ne h6, Function.update_of_ne h5,
          Function.update_of_ne h4]
        exact hsKeep reg hreg) hR0
  have hrEnd : rEnd = L := by rw [Cond.holds_lt, hy7, hyL] at hstopR; omega
  subst hrEnd
  exact ⟨y, (hInit0.seq (hs1.seq (hs2.seq hy))).mono (by
    dsimp only [InitPhi, RowPhi]; simp [s0, s2]; omega), hydone, hyA, hyMod, hyC, hyKeep⟩

/-! ## Kernel 5: `brInvPosCode` (`O(L + K)`) -/

/-- Builds inverse position table `pos[0..L+K-1]` at `brB` from `top[0..K-1]` at `brA` (`brC = L`,
`brD = K`), computing `invPosOf top K x` for every `x < L + K`. -/
public def brInvPosCode : Code .standard 30 :=
  .seq (ram[ brT1 ← brC + brD; brT0 ← #0 ])
    (.seq (.loop (.lt brT0 brT1)
        (ram[ brT2 ← brB + brT0; *brT2 ← brD; brT0 ← brT0 + brOne ]))
      (.seq (ram[ brT0 ← #0 ])
        (.loop (.lt brT0 brD)
          (ram[
            brT2 ← brA + brT0; brT2 ← *brT2;
            brT3 ← brB + brT2; *brT3 ← brT0;
            brT0 ← brT0 + brOne ]))))

/-- Exact `O(L + K)` execution certificate for `brInvPosCode`. -/
public theorem exec_brInvPos {topBase posBase L K width : ℕ} {top : ℕ → ℕ} {x : Data 30}
    (hC : BrConstEnv x) (hA : x.regs brA = topBase) (hB : x.regs brB = posBase)
    (hL : x.regs brC = L) (hK : x.regs brD = K)
    (hTop : ∀ j < K, x.mem (topBase + j) = top j)
    (hBnd : ∀ j < K, top j < L + K)
    (hInj : ∀ c₁ < K, ∀ c₂ < K, c₁ ≠ c₂ → top c₁ ≠ top c₂)
    (hDisj : topBase + K ≤ posBase ∨ posBase + (L + K) ≤ topBase)
    (hFit : Fits width (max (topBase + K) (posBase + L + K) + 2)) :
    ∃ y, ExecWithin width brInvPosCode x y (5 * (L + K) + 7 * K + 8) ∧
      (∀ v < L + K, y.mem (posBase + v) = invPosOf top K v) ∧
      Modifies (Block.mk posBase (L + K)).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → y.regs r = x.regs r) := by
  have hFLK : Fits width (L + K) := hFit.of_le (by omega)
  let s0 : Data 30 := (x.set brT1 (L + K)).set brT0 0
  have hs0 : ExecWithin (B := .standard) width (ram[ brT1 ← brC + brD; brT0 ← #0 ]) x s0 2 := by
    wram_exec [hL, hK]
  let P1Inv (s : Data 30) : Prop :=
    ∃ v ≤ L + K, s.regs brT0 = v ∧ s.regs brT1 = L + K ∧
      (∀ u < v, s.mem (posBase + u) = K) ∧
      Modifies (Block.mk posBase (L + K)).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s.regs r = x.regs r)
  let P1Phi (s : Data 30) : ℕ := (L + K - s.regs brT0) * 5
  have hP1_0 : P1Inv s0 := ⟨0, Nat.zero_le _, rfl, by simp [s0], fun _ hu ↦ by omega,
    fun _ _ ↦ rfl, fun r hr ↦ by
      have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      simp [s0, Data.set, h0, h1]⟩
  obtain ⟨s1, hs1, ⟨vEnd, hvle, hs1_0, _, hs1fill, hs1Mod, hs1Keep⟩, hstop1⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brT1)
      (body := ram[ brT2 ← brB + brT0; *brT2 ← brD; brT0 ← brT0 + brOne ]) P1Inv P1Phi
      (fun s ⟨v, hvle, h0, h1, hfill, hMod, hKeep⟩ hc ↦ by
        have hv : v < L + K := by rw [Cond.holds_lt, h0, h1] at hc; exact hc
        have hF1 : Fits width (posBase + v) := hFit.of_le (by omega)
        have hF2 : Fits width (v + 1) := hFit.of_le (by omega)
        let s' : Data 30 := (((s.set brT2 (posBase + v)).write (posBase + v) K).set brT0 (v + 1))
        have hst : ExecWithin (B := .standard) width
            (ram[ brT2 ← brB + brT0; *brT2 ← brD; brT0 ← brT0 + brOne ]) s s' 3 := by
          wram_exec [hKeep brB (Or.inl (by decide)), hB, h0, hKeep brD (Or.inl (by decide)), hK,
            hKeep brOne (Or.inl (by decide)), hC.hone]
        refine ⟨s', 3, hst, ⟨v + 1, hv, rfl, by simpa [s'] using h1,
          fun u hu ↦ by
            change Function.update s.mem (posBase + v) K (posBase + u) = K
            by_cases huv : u = v
            · subst huv; simp
            · rw [Function.update_of_ne (by omega)]; exact hfill u (by omega),
          fun a ha ↦ by
            change Function.update s.mem (posBase + v) K a = x.mem a
            rw [Function.update_of_ne (fun h ↦ ha (by
              rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
            exact hMod a ha,
          fun r hr ↦ by
            have hn0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            have hn2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
            simp only [s', Data.set, Data.write, Function.update_of_ne hn0,
              Function.update_of_ne hn2]
            exact hKeep r hr⟩,
          by
            dsimp only [P1Phi]; rw [h0]; simp only [s', Data.set, Data.write, Function.update_self]
            have hsub : L + K - v = (L + K - (v + 1)) + 1 := by omega
            omega⟩) hP1_0
  have hvEnd : vEnd = L + K := by rw [Cond.holds_lt, hs1_0] at hstop1; omega
  subst hvEnd
  let s2 : Data 30 := s1.set brT0 0
  have hs2 : ExecWithin (B := .standard) width (ram[ brT0 ← #0 ]) s1 s2 1 := by wram_exec
  let P2Inv (s : Data 30) : Prop :=
    ∃ j ≤ K, s.regs brT0 = j ∧
      (∀ v < L + K, s.mem (posBase + v) =
        if ∃ c < j, top c = v then invPosOf top K v else K) ∧
      Modifies (Block.mk posBase (L + K)).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s.regs r = x.regs r)
  let P2Phi (s : Data 30) : ℕ := (K - s.regs brT0) * 7
  have hP2_0 : P2Inv s2 := ⟨0, Nat.zero_le _, rfl, fun v hv ↦ by
      simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
      exact hs1fill v hv,
    hs1Mod, fun r hr ↦ by
      have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp only [s2, Data.set, Function.update_of_ne h0]
      exact hs1Keep r hr⟩
  obtain ⟨y, hy, ⟨jEnd, hjle, hy0, hydone, hyMod, hyKeep⟩, hstop2⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brD)
      (body := ram[
        brT2 ← brA + brT0; brT2 ← *brT2;
        brT3 ← brB + brT2; *brT3 ← brT0;
        brT0 ← brT0 + brOne ]) P2Inv P2Phi
      (fun s ⟨j, hjle, h0, hmap, hMod, hKeep⟩ hc ↦ by
        have hj : j < K := by
          rw [Cond.holds_lt, h0, hKeep brD (Or.inl (by decide)), hK] at hc; exact hc
        have htj_mem : s.mem (topBase + j) = top j := by
          rw [hMod (topBase + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hTop j hj
        have htj_lt : top j < L + K := hBnd j hj
        have hF1 : Fits width (topBase + j) := hFit.of_le (by omega)
        have hF2 : Fits width (top j) := hFit.of_le (by omega)
        have hF3 : Fits width (posBase + top j) := hFit.of_le (by omega)
        have hF4 : Fits width (j + 1) := hFit.of_le (by omega)
        let s' : Data 30 := (((((s.set brT2 (topBase + j)).set brT2 (top j)).set brT3
          (posBase + top j)).write (posBase + top j) j).set brT0 (j + 1))
        have hst : ExecWithin (B := .standard) width (ram[
            brT2 ← brA + brT0; brT2 ← *brT2;
            brT3 ← brB + brT2; *brT3 ← brT0;
            brT0 ← brT0 + brOne ]) s s' 5 := by
          wram_exec [hKeep brA (Or.inl (by decide)), hA, h0, htj_mem,
            hKeep brB (Or.inl (by decide)), hB, hKeep brOne (Or.inl (by decide)), hC.hone]
        refine ⟨s', 5, hst, ⟨j + 1, hj, rfl, fun v hv ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩, by
          dsimp only [P2Phi]; rw [h0]; simp only [s', Data.set, Data.write, Function.update_self]
          have hsub : K - j = (K - (j + 1)) + 1 := by omega
          omega⟩
        · change Function.update s.mem (posBase + top j) j (posBase + v) = _
          by_cases hvj : v = top j
          · subst hvj
            rw [Function.update_self, ite_eq_left ⟨j, Nat.lt_succ_self j, rfl⟩]
            exact (invPosOf_eq_of_eq hInj hj rfl).symm
          · rw [Function.update_of_ne (by omega), hmap v hv]
            have hiff : (∃ c < j, top c = v) ↔ (∃ c < j + 1, top c = v) := by
              constructor
              · rintro ⟨c, hc, htc⟩; exact ⟨c, by omega, htc⟩
              · rintro ⟨c, hc, htc⟩
                by_cases hcj : c = j
                · subst hcj; exact absurd htc.symm hvj
                · exact ⟨c, by omega, htc⟩
            exact if_congr hiff rfl rfl
        · change Function.update s.mem (posBase + top j) j a = x.mem a
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hMod a ha
        · have hn0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
          have hn2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have hn3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
          simp only [s', Data.set, Data.write, Function.update_of_ne hn0,
            Function.update_of_ne hn3, Function.update_of_ne hn2]
          exact hKeep r hr) hP2_0
  have hjEnd : jEnd = K := by
    rw [Cond.holds_lt, hy0, hyKeep brD (Or.inl (by decide)), hK] at hstop2; omega
  subst hjEnd
  refine ⟨y, (hs0.seq (hs1.seq (hs2.seq hy))).mono (by
    dsimp only [P1Phi, P2Phi]; simp [s0, s2]; omega), fun v hv ↦ ?_, hyMod,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩
  rw [hydone v hv]
  split_ifs with hex
  · rfl
  · push Not at hex
    exact (invPosOf_eq_of_none hex).symm

/-! ## Kernel 6: `brCountDeficitCode` (`O(len)`) -/

/-- Counts `|{ j < len | thresh ≤ top[j] }|` into `brG` (`brA = topBase`, `brB = thresh`,
`brC = len`). Preserves all memory, `BrConstEnv`, and all registers `< 9` or `≥ 18`. -/
public def brCountDeficitCode : Code .standard 30 :=
  .seq (ram[ brG ← #0; brT0 ← #0 ])
    (.loop (.lt brT0 brC)
      (.seq (ram[ brT1 ← brA + brT0; brT1 ← *brT1 ])
        (.seq (.branch (.lt brT1 brB)
            (ram[ brT2 ← brZero ])
            (ram[ brG ← brG + brOne ]))
          (ram[ brT0 ← brT0 + brOne ]))))

/-- Exact `O(len)` execution certificate for `brCountDeficitCode`. -/
public theorem exec_brCountDeficit {topBase thresh len width : ℕ} {top : ℕ → ℕ} {x : Data 30}
    (hC : BrConstEnv x) (hA : x.regs brA = topBase) (hB : x.regs brB = thresh)
    (hL : x.regs brC = len)
    (hTop : ∀ j < len, x.mem (topBase + j) = top j)
    (hFit : Fits width (topBase + len + 2))
    (hFitTop : ∀ j < len, Fits width (top j)) :
    ∃ y, ExecWithin width brCountDeficitCode x y (8 * len + 4) ∧
      y.regs brG = ((Finset.range len).filter fun j ↦ thresh ≤ top j).card ∧
      y.mem = x.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → y.regs r = x.regs r) := by
  let s0 : Data 30 := (x.set brG 0).set brT0 0
  have hs0 : ExecWithin (B := .standard) width (ram[ brG ← #0; brT0 ← #0 ]) x s0 2 := by wram_exec
  let Inv (s : Data 30) : Prop :=
    ∃ j ≤ len, s.regs brT0 = j ∧
      s.regs brG = ((Finset.range j).filter fun c ↦ thresh ≤ top c).card ∧
      s.mem = x.mem ∧
      (∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (len - s.regs brT0) * 8
  have hI0 : Inv s0 := ⟨0, Nat.zero_le _, rfl, by simp [s0], rfl, fun r hr ↦ by
    have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
    have hG : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
    simp [s0, Data.set, h0, hG]⟩
  obtain ⟨y, hy, ⟨jEnd, hjle, hy0, hyG, hymem, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brC)
      (body := .seq (ram[ brT1 ← brA + brT0; brT1 ← *brT1 ])
        (.seq (.branch (.lt brT1 brB) (ram[ brT2 ← brZero ]) (ram[ brG ← brG + brOne ]))
          (ram[ brT0 ← brT0 + brOne ]))) Inv Φ
      (fun s ⟨j, hjle, h0, hG, hmem, hKeep⟩ hc ↦ by
        have hj : j < len := by
          rw [Cond.holds_lt, h0, hKeep brC (Or.inl (by decide)), hL] at hc; exact hc
        have hF1 : Fits width (topBase + j) := hFit.of_le (by omega)
        have hF2 : Fits width (top j) := hFitTop j hj
        have hF3 : Fits width (j + 1) := hFit.of_le (by omega)
        have hcard_le : ((Finset.range j).filter fun c ↦ thresh ≤ top c).card ≤ j :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        have hF4 : Fits width (((Finset.range j).filter fun c ↦ thresh ≤ top c).card + 1) :=
          hFit.of_le (by omega)
        let sa : Data 30 := (s.set brT1 (topBase + j)).set brT1 (top j)
        have hsa : ExecWithin (B := .standard) width (ram[ brT1 ← brA + brT0; brT1 ← *brT1 ]) s
            sa 2 := by
          wram_exec [hKeep brA (Or.inl (by decide)), hA, h0, hmem, hTop j hj]
        have hstep_card : ((Finset.range (j + 1)).filter fun c ↦ thresh ≤ top c).card =
            ((Finset.range j).filter fun c ↦ thresh ≤ top c).card +
              if thresh ≤ top j then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          by_cases ht : thresh ≤ top j
          · rw [ite_eq_left ht, Finset.card_insert_of_notMem (by simp), ite_eq_left ht]
          · rw [ite_eq_right ht, ite_eq_right ht, Nat.add_zero]
        have hbr : ∃ sb, ExecWithin width
              (.branch (.lt brT1 brB) (ram[ brT2 ← brZero ]) (ram[ brG ← brG + brOne ])) sa sb 3 ∧
            sb.mem = x.mem ∧ sb.regs brT0 = j ∧
            sb.regs brG = ((Finset.range (j + 1)).filter fun c ↦ thresh ≤ top c).card ∧
            (∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → sb.regs r = x.regs r) := by
          have hsaKeep : ∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
            have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            simp only [sa, Data.set, Function.update_of_ne h1]; exact hKeep r hr
          by_cases hlt : top j < thresh
          · have hcl : (Cond.lt brT1 brB).Holds sa := by
              rw [Cond.holds_lt, show sa.regs brT1 = top j by simp [sa],
                hsaKeep brB (Or.inl (by decide)), hB]; exact hlt
            let sb : Data 30 := sa.set brT2 0
            have hnop : ExecWithin (B := .standard) width (ram[ brT2 ← brZero ]) sa sb 1 := by
              wram_exec [hsaKeep brZero (Or.inl (by decide)), hC.hzero]
            refine ⟨sb, (ExecWithin.branch_pos hcl hnop).mono (by omega), hmem,
              by simpa [sb, sa] using h0,
              by rw [hstep_card, ite_eq_right (by omega), Nat.add_zero]; simpa [sb, sa] using hG,
              fun r hr ↦ by
                have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
                simp only [sb, Data.set, Function.update_of_ne h2]; exact hsaKeep r hr⟩
          · have hcl : ¬(Cond.lt brT1 brB).Holds sa := by
              rw [Cond.holds_lt, show sa.regs brT1 = top j by simp [sa],
                hsaKeep brB (Or.inl (by decide)), hB]; exact hlt
            let sb : Data 30 := sa.set brG
              (((Finset.range j).filter fun c ↦ thresh ≤ top c).card + 1)
            have hinc : ExecWithin (B := .standard) width (ram[ brG ← brG + brOne ]) sa sb 1 := by
              wram_exec [show sa.regs brG = _ by simpa [sa] using hG,
                hsaKeep brOne (Or.inl (by decide)), hC.hone]
            refine ⟨sb, (ExecWithin.branch_neg hcl hinc).mono (by omega), hmem,
              by simpa [sb, sa] using h0,
              by rw [hstep_card, ite_eq_left (by omega)]; simp [sb],
              fun r hr ↦ by
                have hGne : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
                simp only [sb, Data.set, Function.update_of_ne hGne]; exact hsaKeep r hr⟩
        obtain ⟨sb, hsb, hsbmem, hsb0, hsbG, hsbKeep⟩ := hbr
        let sc : Data 30 := sb.set brT0 (j + 1)
        have hsc : ExecWithin (B := .standard) width (ram[ brT0 ← brT0 + brOne ]) sb sc 1 := by
          wram_exec [hsb0, hsbKeep brOne (Or.inl (by decide)), hC.hone]
        refine ⟨sc, 6, (hsa.seq (hsb.seq hsc)).mono (by omega),
          ⟨j + 1, hj, rfl, by simpa [sc] using hsbG, hsbmem, fun r hr ↦ by
            have hn0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            simp only [sc, Data.set, Function.update_of_ne hn0]; exact hsbKeep r hr⟩,
          by
            dsimp only [Φ]; rw [h0]; simp only [sc, Data.set, Function.update_self]
            have hsub : len - j = (len - (j + 1)) + 1 := by omega
            omega⟩) hI0
  have hjEnd : jEnd = len := by
    rw [Cond.holds_lt, hy0, hyKeep brC (Or.inl (by decide)), hL] at hstop; omega
  subst hjEnd
  exact ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), hyG, hymem,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩

/-! ## Kernel 7: `brPow2TabCode` (`O(log limit + 1)`) -/

/-- Precomputes `pow2[t] = 2^t` for `t = 0 .. Nat.log 2 limit` at `brA` (`brB = limit ≥ 1`),
leaving `Nat.log 2 limit` in `brG`. Preserves `BrConstEnv` and all registers `< 9` or `≥ 18`. -/
public def brPow2TabCode : Code .standard 30 :=
  .seq (ram[
      brG ← #0; *brA ← brOne;
      brT0 ← #2; brT1 ← brB + brOne ])
    (.loop (.lt brT0 brT1)
      (ram[
        brG ← brG + brOne;
        brT2 ← brA + brG; *brT2 ← brT0;
        brT0 ← brT0 + brT0 ]))

/-- Exact `O(log limit + 1)` execution certificate for `brPow2TabCode`. -/
public theorem exec_brPow2Tab {powBase limit width : ℕ} {x : Data 30}
    (hlim : 1 ≤ limit) (hC : BrConstEnv x) (hA : x.regs brA = powBase) (hB : x.regs brB = limit)
    (hFit : Fits width (max (powBase + Nat.log 2 limit + 2) (2 * limit + 2))) :
    ∃ y, ExecWithin width brPow2TabCode x y (7 * Nat.log 2 limit + 8) ∧
      y.regs brG = Nat.log 2 limit ∧
      (∀ t ≤ Nat.log 2 limit, y.mem (powBase + t) = 2 ^ t) ∧
      Modifies (Block.mk powBase (Nat.log 2 limit + 1)).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → y.regs r = x.regs r) := by
  have hFlim1 : Fits width (limit + 1) := hFit.of_le (by omega)
  have hFpb : Fits width powBase := hFit.of_le (by omega)
  let s0 : Data 30 := ((((x.set brG 0).write powBase 1).set brT0 2).set brT1 (limit + 1))
  have hs0 : ExecWithin (B := .standard) width (ram[
      brG ← #0; *brA ← brOne; brT0 ← #2; brT1 ← brB + brOne ]) x s0 4 := by
    wram_exec [hA, hC.hone, hB]
  let Inv (s : Data 30) : Prop :=
    ∃ t ≤ Nat.log 2 limit, s.regs brG = t ∧ s.regs brT0 = 2 ^ (t + 1) ∧
      s.regs brT1 = limit + 1 ∧
      (∀ k ≤ t, s.mem (powBase + k) = 2 ^ k) ∧
      Modifies (Block.mk powBase (Nat.log 2 limit + 1)).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 9 ∨ 18 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (Nat.log 2 limit - s.regs brG) * 7
  have hI0 : Inv s0 := ⟨0, Nat.zero_le _, by simp [s0], by simp [s0], by simp [s0],
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [s0],
    fun a ha ↦ by
      change Function.update x.mem powBase 1 a = x.mem a
      rw [Function.update_of_ne (fun h ↦ ha (by
        rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))],
    fun r hr ↦ by
      have hG : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
      have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      simp [s0, Data.set, Data.write, hG, h0, h1]⟩
  obtain ⟨y, hy, ⟨tEnd, htle, hyG, hyT0, hyT1, hydone, hyMod, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brT1)
      (body := ram[
        brG ← brG + brOne; brT2 ← brA + brG; *brT2 ← brT0; brT0 ← brT0 + brT0 ]) Inv Φ
      (fun s ⟨t, htle, hG, h0, h1, htab, hMod, hKeep⟩ hc ↦ by
        have hpow_le : 2 ^ (t + 1) ≤ limit := by rw [Cond.holds_lt, h0, h1] at hc; omega
        have ht_lt : t < Nat.log 2 limit := by
          have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : limit ≠ 0)).mpr hpow_le
          omega
        have hF1 : Fits width (t + 1) := hFit.of_le (by omega)
        have hF2 : Fits width (powBase + (t + 1)) := hFit.of_le (by omega)
        have hF3 : Fits width (2 ^ (t + 1)) := hFit.of_le (by omega)
        have hF4 : Fits width (2 ^ (t + 1) + 2 ^ (t + 1)) := hFit.of_le (by omega)
        let s' : Data 30 := ((((s.set brG (t + 1)).set brT2 (powBase + (t + 1))).write
          (powBase + (t + 1)) (2 ^ (t + 1))).set brT0 (2 ^ (t + 1) + 2 ^ (t + 1)))
        have hst : ExecWithin (B := .standard) width (ram[
            brG ← brG + brOne; brT2 ← brA + brG; *brT2 ← brT0; brT0 ← brT0 + brT0 ]) s s' 4 := by
          wram_exec [hG, hKeep brOne (Or.inl (by decide)), hC.hone,
            hKeep brA (Or.inl (by decide)), hA, h0]
        refine ⟨s', 4, hst, ⟨t + 1, ht_lt, by simp [s'],
          by simp only [s', Data.set, Data.write, Function.update_self]; rw [Nat.pow_succ]; omega,
          by simpa [s'] using h1,
          fun k hk ↦ by
            change Function.update s.mem (powBase + (t + 1)) (2 ^ (t + 1)) (powBase + k) = 2 ^ k
            by_cases hkt : k = t + 1
            · subst hkt; simp
            · rw [Function.update_of_ne (by omega)]; exact htab k (by omega),
          fun a ha ↦ by
            change Function.update s.mem (powBase + (t + 1)) _ a = x.mem a
            rw [Function.update_of_ne (fun h ↦ ha (by
              rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
            exact hMod a ha,
          fun r hr ↦ by
            have hnG : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
            have hn0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            have hn2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
            simp only [s', Data.set, Data.write, Function.update_of_ne hn0,
              Function.update_of_ne hn2, Function.update_of_ne hnG]
            exact hKeep r hr⟩,
          by
            dsimp only [Φ]; rw [hG]; simp [s']
            have hsub : Nat.log 2 limit - t = (Nat.log 2 limit - (t + 1)) + 1 := by omega
            omega⟩) hI0
  have htEnd : tEnd = Nat.log 2 limit := by
    rw [Cond.holds_lt, hyT0, hyT1] at hstop
    have hlt_pow : limit < 2 ^ (tEnd + 1) := by omega
    have hlog_le : Nat.log 2 limit < tEnd + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : limit ≠ 0)).mpr hlt_pow
    omega
  subst htEnd
  exact ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), hyG, hydone, hyMod,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩

end Papers.arxiv_2304_05270
