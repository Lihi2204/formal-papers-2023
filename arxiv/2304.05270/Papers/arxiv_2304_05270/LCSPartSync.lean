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
public import CslibFrontier.Computability.WordRAM.InputArray
public import Papers.arxiv_2304_05270.LCSSync
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Partition-Synchronized Generalization of Theorem 3 (`main.tex:407`)

Formalizes the generalized partition-synchronized family of gap constraints stated right after
Theorem 3 (`main.tex:407`) on a standard-basis Word-RAM, achieving `O(h * N)` time linear in the
number of partition classes `h`, together with a concrete `h = 2` non-vacuity witness.

## Main definitions

* `LCSPartSyncInstance`, `LCSPartSyncInstance.encode`, `LCSPartSyncInstance.FitsWidth`:
  partition-synchronized instances (`main.tex:407`) and their flat Word-RAM encoding.
* `lcsPartSyncProgram`: 30-register standard-basis Word-RAM program reusing `syncDPCode`.

## Main results

* `uniformComputableInTime_lcsPartSync`, `uniformComputableInTime_lcsPartSync_pos`:
  `O(h * N)` Word-RAM computability for partition-synchronized `LCS-MC` (`main.tex:407`).
* `lcsPartSync_nonvacuity_witness`: concrete non-degenerate witness with `h = 2`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Partition-Synchronized Instances & Encoding (`main.tex:407`) -/

/-- An instance of the partition-synchronized generalization (`main.tex:407`) of Theorem 3,
equipped with an explicit partition `cls : Fin inst.gc.length → Fin h` into `h` classes. -/
public structure LCSPartSyncInstance where
  /-- Underlying `LCS-MC` instance. -/
  inst : LCSMCInstance
  /-- Number of partition classes. -/
  h : ℕ
  /-- Partition class label of each gap constraint. -/
  cls : Fin inst.gc.length → Fin h
  /-- Partition-synchronization witness (`main.tex:407`). -/
  hpart : IsPartitionSynchronizedGC inst.gc h cls

namespace LCSPartSyncInstance

/-- Flat Word-RAM input encoding `[m, n, h] ++ v ++ w ++ flatMap(gc) ++ cls`. -/
public def encode (P : LCSPartSyncInstance) : List ℕ :=
  [P.inst.v.length, P.inst.w.length, P.h] ++ P.inst.v ++ P.inst.w ++
    P.inst.gc.flatMap (fun c ↦ [c.lower, c.upper]) ++
    (List.finRange P.inst.gc.length).map (fun k ↦ (P.cls k).1)

/-- Length of `LCSPartSyncInstance.encode`. -/
public theorem length_encode (P : LCSPartSyncInstance) :
    P.encode.length = 3 + P.inst.v.length + P.inst.w.length + 3 * P.inst.gc.length := by
  unfold encode
  simp; omega

/-- Word-width admissibility for `lcsPartSyncProgram`. -/
@[expose] public def FitsWidth (P : LCSPartSyncInstance) (w : ℕ) : Prop :=
  Fits w (4 + 4 * P.inst.v.length + P.inst.w.length +
      syncTotalSize P.inst.v.length P.inst.w.length (max 1 P.h) + 8) ∧
    (∀ a ∈ P.inst.v, Fits w a) ∧ (∀ b ∈ P.inst.w, Fits w b)

/-- `FitsWidth` implies `InputFits` for `LCSPartSyncInstance.encode`. -/
public theorem FitsWidth.inputFits {P : LCSPartSyncInstance} {w : ℕ} (hw : P.FitsWidth w) :
    InputFits w P.encode := by
  refine ⟨?_, ?_⟩
  · rw [P.length_encode]
    exact hw.1.of_le (by have := P.inst.hgc_len; simp only [syncTotalSize_eq]; omega)
  · intro x hx
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with ((((((rfl | rfl | rfl) | hx) | hx) | ⟨g, hg, rfl | rfl⟩) | ⟨k, _, rfl⟩))
    · exact hw.1.of_le (by simp only [syncTotalSize_eq]; omega)
    · exact hw.1.of_le (by simp only [syncTotalSize_eq]; omega)
    · exact hw.1.of_le (by simp only [syncTotalSize_eq]; omega)
    · exact hw.2.1 x hx
    · exact hw.2.2 x hx
    · have hv := P.inst.hgc_valid g hg
      exact hw.1.of_le (by have := hv.1; have := hv.2; simp only [syncTotalSize_eq]; omega)
    · have hv := P.inst.hgc_valid g hg
      exact hw.1.of_le (by have := hv.2; simp only [syncTotalSize_eq]; omega)
    · exact hw.1.of_le (by have := (P.cls k).2; simp only [syncTotalSize_eq]; omega)

/-- Every `LCSPartSyncInstance` admits a fitting word width. -/
public theorem inputAdmissible :
    InputAdmissible (fun _ ↦ LCSPartSyncInstance.encode) LCSPartSyncInstance.FitsWidth := by
  intro P
  let B := 4 + 4 * P.inst.v.length + P.inst.w.length +
      syncTotalSize P.inst.v.length P.inst.w.length (max 1 P.h) + 8
  let M := max B (max (P.inst.v.foldr max 0) (P.inst.w.foldr max 0))
  have hF : P.FitsWidth (M + 1) := by
    refine ⟨((fits_self M).of_le (le_max_left _ _)).mono (Nat.le_succ _),
      fun a ha ↦ ((fits_self M).of_le
        ((le_foldr_max P.inst.v ha).trans ((le_max_left _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _),
      fun b hb ↦ ((fits_self M).of_le
        ((le_foldr_max P.inst.w hb).trans ((le_max_right _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _)⟩
  exact ⟨M + 1, hF, hF.inputFits⟩

/-- Reading `m = |v|` from initial memory cell `1`. -/
public theorem init_mem_m {reg : ℕ} (P : LCSPartSyncInstance) :
    (Data.init P.encode : Data reg).mem 1 = P.inst.v.length := by simp [encode]

/-- Reading `n = |w|` from initial memory cell `2`. -/
public theorem init_mem_n {reg : ℕ} (P : LCSPartSyncInstance) :
    (Data.init P.encode : Data reg).mem 2 = P.inst.w.length := by simp [encode]

/-- Reading `h` from initial memory cell `3`. -/
public theorem init_mem_h {reg : ℕ} (P : LCSPartSyncInstance) :
    (Data.init P.encode : Data reg).mem 3 = P.h := by simp [encode]

/-- Reading `v[i]` from initial memory cell `4 + i`. -/
public theorem init_mem_v {reg : ℕ} (P : LCSPartSyncInstance) {i : ℕ} (hi : i < P.inst.v.length) :
    (Data.init P.encode : Data reg).mem (4 + i) = P.inst.v[i] := by
  let rest := P.inst.v ++ (P.inst.w ++ (P.inst.gc.flatMap (fun c ↦ [c.lower, c.upper]) ++
      (List.finRange P.inst.gc.length).map (fun k ↦ (P.cls k).1)))
  have hsplit : P.encode = [P.inst.v.length, P.inst.w.length, P.h] ++ rest := by
    simp [encode, rest, List.append_assoc]
  rw [hsplit]
  have hlt : i < rest.length := by simp [rest]; omega
  have hread := init_mem_append_getElem (r := reg) [P.inst.v.length, P.inst.w.length, P.h] rest hlt
  simp only [List.length_cons, List.length_nil] at hread
  rw [hread]; simp only [rest, List.getElem_append_left hi]

/-- Reading `w[j]` from initial memory cell `4 + |v| + j`. -/
public theorem init_mem_w {reg : ℕ} (P : LCSPartSyncInstance) {j : ℕ} (hj : j < P.inst.w.length) :
    (Data.init P.encode : Data reg).mem (4 + P.inst.v.length + j) = P.inst.w[j] := by
  let rest := P.inst.w ++ (P.inst.gc.flatMap (fun c ↦ [c.lower, c.upper]) ++
      (List.finRange P.inst.gc.length).map (fun k ↦ (P.cls k).1))
  have hsplit : P.encode = ([P.inst.v.length, P.inst.w.length, P.h] ++ P.inst.v) ++ rest := by
    simp [encode, rest, List.append_assoc]
  rw [hsplit]
  have hlt : j < rest.length := by simp [rest]; omega
  have hread := init_mem_append_getElem (r := reg)
    ([P.inst.v.length, P.inst.w.length, P.h] ++ P.inst.v) rest hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hread
  have haddr : 3 + P.inst.v.length + 1 + j = 4 + P.inst.v.length + j := by omega
  rw [← haddr, hread]; simp only [rest, List.getElem_append_left hj]

/-- Reading `gc[k].lower` and `gc[k].upper` from initial memory cells `4 + |v| + |w| + 2 * k` and
`+ 1`. -/
public theorem init_mem_gc {reg : ℕ} (P : LCSPartSyncInstance) {k : ℕ}
    (hk : k < P.inst.gc.length) :
    (Data.init P.encode : Data reg).mem (4 + P.inst.v.length + P.inst.w.length + 2 * k) =
      (P.inst.gc[k]'hk).lower ∧
    (Data.init P.encode : Data reg).mem (4 + P.inst.v.length + P.inst.w.length + 2 * k + 1) =
      (P.inst.gc[k]'hk).upper := by
  let pfx := [P.inst.v.length, P.inst.w.length, P.h] ++ P.inst.v ++ P.inst.w
  let flat := P.inst.gc.flatMap fun c ↦ [c.lower, c.upper]
  let rest := flat ++ (List.finRange P.inst.gc.length).map (fun k ↦ (P.cls k).1)
  have hsplit : P.encode = pfx ++ rest := by simp [encode, pfx, rest, flat, List.append_assoc]
  rw [hsplit]
  have hfl : flat.length = 2 * P.inst.gc.length := length_flatMap_gc P.inst.gc
  have hlt1 : 2 * k < rest.length := by simp [rest, hfl]; omega
  have hlt2 : 2 * k + 1 < rest.length := by simp [rest, hfl]; omega
  have hr1 := init_mem_append_getElem (r := reg) pfx rest hlt1
  have hr2 := init_mem_append_getElem (r := reg) pfx rest hlt2
  have hpfx : pfx.length = 3 + P.inst.v.length + P.inst.w.length := by simp [pfx]; omega
  rw [hpfx] at hr1 hr2
  have ha1 : 3 + P.inst.v.length + P.inst.w.length + 1 + 2 * k =
      4 + P.inst.v.length + P.inst.w.length + 2 * k := by omega
  have ha2 : 3 + P.inst.v.length + P.inst.w.length + 1 + (2 * k + 1) =
      4 + P.inst.v.length + P.inst.w.length + 2 * k + 1 := by omega
  have h2k : 2 * k < flat.length := by omega
  have h2k1 : 2 * k + 1 < flat.length := by omega
  exact ⟨by rw [← ha1, hr1,
    List.getElem_append_left h2k]; exact flatMap_gc_getElem_even P.inst.gc hk,
    by rw [← ha2, hr2, List.getElem_append_left h2k1]; exact flatMap_gc_getElem_odd P.inst.gc hk⟩

/-- Reading `cls[k]` from initial memory cell `4 + |v| + |w| + 2 * |gc| + k`. -/
public theorem init_mem_cls {reg : ℕ} (P : LCSPartSyncInstance) {k : ℕ}
    (hk : k < P.inst.gc.length) :
    (Data.init P.encode : Data reg).mem
        (4 + P.inst.v.length + P.inst.w.length + 2 * P.inst.gc.length + k) =
      (P.cls ⟨k, hk⟩).1 := by
  let pfx := [P.inst.v.length, P.inst.w.length, P.h] ++ P.inst.v ++ P.inst.w ++
      P.inst.gc.flatMap (fun c ↦ [c.lower, c.upper])
  let clsL := (List.finRange P.inst.gc.length).map (fun j ↦ (P.cls j).1)
  have hsplit : P.encode = pfx ++ clsL := rfl
  rw [hsplit]
  have hlt : k < clsL.length := by simp [clsL, hk]
  have hr := init_mem_append_getElem (r := reg) pfx clsL hlt
  have hpfx : pfx.length = 3 + P.inst.v.length + P.inst.w.length + 2 * P.inst.gc.length := by
    simp [pfx]; omega
  rw [hpfx] at hr
  have ha : 3 + P.inst.v.length + P.inst.w.length + 2 * P.inst.gc.length + 1 + k =
      4 + P.inst.v.length + P.inst.w.length + 2 * P.inst.gc.length + k := by omega
  rw [← ha, hr]
  simp [clsL]

end LCSPartSyncInstance

/-! ## Preprocessing & `O(h * N)` Word-RAM Program (`main.tex:407`) -/

/-- Populate `repL[0..h-1]`, `repU[0..h-1]`, and `lbl[0..m-2]` for `LCSPartSyncInstance`
in `O(h + m)` time. -/
private def syncPartInitCode : Code .standard 30 :=
  .seq (ram[
      dqU2 ← #8; dqU2 ← dqExtra0 + dqU2;
      dqL1 ← dqU2 + dqM; dqU1 ← dqL1 + dqExtra1;
      dqHead ← #0 ])
    (.seq (.loop (.lt dqHead dqExtra1)
        (ram[
          dqS0 ← dqL1 + dqHead; *dqS0 ← dqOne;
          dqS0 ← dqU1 + dqHead; *dqS0 ← dqOne;
          dqHead ← dqHead + dqOne ]))
      (.seq (ram[
          dqL2 ← dqWBase + dqN; dqTail ← dqM - dqOne;
          dqValBase ← dqTail + dqTail; dqValBase ← dqL2 + dqValBase;
          dqI ← #0 ])
        (.loop (.lt dqI dqTail)
          (.seq (ram[
              dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
              dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
              dqS0 ← dqI + dqI ])
            (.seq (ram[
                dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
                dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ])
              (ram[
                dqVal ← dqVal + dqOne;
                dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
                dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
                dqI ← dqI + dqOne ]))))))

/-- Helper loop 1 of `syncPartInitCode`: initialize `repL[0..h-1]` and `repU[0..h-1]` to `1`. -/
private theorem exec_syncPartInitLoop1 {tblBase m n h w : ℕ} {x : Data 30}
    (hh1 : 1 ≤ h) (hC : DeqConstEnv x)
    (hU2 : x.regs dqU2 = tblBase + 8) (hL1 : x.regs dqL1 = tblBase + 8 + m)
    (hU1 : x.regs dqU1 = tblBase + 8 + m + h) (hHd : x.regs dqHead = 0)
    (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hV : x.regs dqVBase = 4) (hW : x.regs dqWBase = 4 + m)
    (hT : x.regs dqExtra0 = tblBase) (hE : x.regs dqExtra1 = h)
    (hFrw : Fits w (syncRwBase tblBase m h)) :
    ∃ s1, ExecWithin (B := .standard) w
        (.loop (.lt dqHead dqExtra1)
          (ram[
            dqS0 ← dqL1 + dqHead; *dqS0 ← dqOne;
            dqS0 ← dqU1 + dqHead; *dqS0 ← dqOne;
            dqHead ← dqHead + dqOne ])) x s1 (7 * h + 2) ∧
      (∀ c < h, s1.mem (tblBase + 8 + m + c) = 1 ∧ s1.mem (tblBase + 8 + m + h + c) = 1) ∧
      (∀ a, a < tblBase + 8 + m ∨ syncRwBase tblBase m h ≤ a → s1.mem a = x.mem a) ∧
      DeqConstEnv s1 ∧ s1.regs dqU2 = tblBase + 8 ∧ s1.regs dqL1 = tblBase + 8 + m ∧
      s1.regs dqU1 = tblBase + 8 + m + h ∧ s1.regs dqM = m ∧ s1.regs dqN = n ∧
      s1.regs dqVBase = 4 ∧ s1.regs dqWBase = 4 + m ∧
      s1.regs dqExtra0 = tblBase ∧ s1.regs dqExtra1 = h := by
  let Inv1At (r : ℕ) (s : Data 30) : Prop :=
    r ≤ h ∧
    (∀ c < r, s.mem (tblBase + 8 + m + c) = 1 ∧ s.mem (tblBase + 8 + m + h + c) = 1) ∧
    (∀ a, a < tblBase + 8 + m ∨ syncRwBase tblBase m h ≤ a → s.mem a = x.mem a) ∧
    DeqConstEnv s ∧ s.regs dqU2 = tblBase + 8 ∧ s.regs dqL1 = tblBase + 8 + m ∧
    s.regs dqU1 = tblBase + 8 + m + h ∧ s.regs dqM = m ∧ s.regs dqN = n ∧
    s.regs dqVBase = 4 ∧ s.regs dqWBase = 4 + m ∧ s.regs dqExtra0 = tblBase ∧
    s.regs dqExtra1 = h
  let Inv1 (s : Data 30) : Prop := ∃ r, s.regs dqHead = r ∧ Inv1At r s
  let Φ1 (s : Data 30) : ℕ := (h - s.regs dqHead) * 7
  have hI10 : Inv1 x := ⟨0, hHd, by omega, fun _ hc ↦ by omega, fun _ _ ↦ rfl,
    hC, hU2, hL1, hU1, hM, hN, hV, hW, hT, hE⟩
  obtain ⟨s1, hs1, hIs1, hstop1⟩ := ExecWithin.loop_potential (w := w) (cond := .lt dqHead dqExtra1)
    (body := ram[
      dqS0 ← dqL1 + dqHead; *dqS0 ← dqOne;
      dqS0 ← dqU1 + dqHead; *dqS0 ← dqOne;
      dqHead ← dqHead + dqOne ]) Inv1 Φ1
    (fun s hI hc ↦ by
      rcases hI with ⟨r, hr_eq, hrle, hdone, hkeep, hsC, hsU2, hsL1, hsU1, hsM, hsN, hsV, hsW,
        hsT, hsE⟩
      have hr : r < h := by rw [Cond.holds_lt, hsE, hr_eq] at hc; exact hc
      have hFr1 : Fits w (tblBase + 8 + m + h + r) :=
        hFrw.of_le (by simp only [syncRwBase_eq]; omega)
      have hFr2 : Fits w (r + 1) := hFrw.of_le (by simp only [syncRwBase_eq]; omega)
      have hstep : ExecWithin (B := .standard) w (ram[
          dqS0 ← dqL1 + dqHead; *dqS0 ← dqOne;
          dqS0 ← dqU1 + dqHead; *dqS0 ← dqOne;
          dqHead ← dqHead + dqOne ]) s
          (((((s.set dqS0 (tblBase + 8 + m + r)).write (tblBase + 8 + m + r) 1).set
            dqS0 (tblBase + 8 + m + h + r)).write (tblBase + 8 + m + h + r) 1).set
            dqHead (r + 1)) 5 := by
        wram_exec [hsL1, hr_eq, hsC.hone, hsU1]
      refine ⟨_, 5, hstep, ⟨r + 1, rfl, by omega,
        fun c hc ↦ by
          change Function.update (Function.update s.mem _ 1) _ 1 _ = 1 ∧
            Function.update (Function.update s.mem _ 1) _ 1 _ = 1
          by_cases hcr : c = r
          · subst hcr
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone c (by omega),
        fun a ha ↦ by
          change Function.update (Function.update s.mem _ 1) _ 1 a = x.mem a
          rw [Function.update_of_ne (by simp only [syncRwBase_eq] at ha; omega),
            Function.update_of_ne (by simp only [syncRwBase_eq] at ha; omega)]
          exact hkeep a ha,
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsU2, hsL1, hsU1, hsM, hsN, hsV, hsW, hsT, hsE⟩, by
          dsimp only [Φ1]; rw [hr_eq]; change 5 + 2 + (h - (r + 1)) * 7 ≤ (h - r) * 7
          have : h - r = (h - (r + 1)) + 1 := by omega
          omega⟩) hI10
  rcases hIs1 with ⟨rEnd, hs1Hd, _, hs1done, hs1keep, hs1C, hs1U2, hs1L1, hs1U1, hs1M, hs1N, hs1V,
    hs1W, hs1T, hs1E⟩
  have hrEnd : rEnd = h := by rw [Cond.holds_lt, hs1Hd, hs1E] at hstop1; omega
  subst hrEnd
  exact ⟨s1, hs1.mono (by dsimp only [Φ1]; rw [hHd, Nat.sub_zero]; omega),
    hs1done, hs1keep, hs1C, hs1U2, hs1L1, hs1U1, hs1M, hs1N, hs1V, hs1W, hs1T, hs1E⟩

/-- Canonical representative gap constraint for partition class `r < P.h`. -/
private noncomputable def partRep (P : LCSPartSyncInstance) (r : ℕ) : GapConstraint := by
  classical
  exact if hex : ∃ k : ℕ, ∃ hk : k < P.inst.gc.length, (P.cls ⟨k, hk⟩).1 = r then
    P.inst.gc[hex.choose]'hex.choose_spec.1
  else ⟨0, 0⟩

private theorem partRep_eq (P : LCSPartSyncInstance) {k : ℕ} (hk : k < P.inst.gc.length) :
    P.inst.gc[k]'hk = partRep P (P.cls ⟨k, hk⟩).1 := by
  unfold partRep
  have hex : ∃ k' : ℕ, ∃ hk' : k' < P.inst.gc.length, (P.cls ⟨k', hk'⟩).1 = (P.cls ⟨k, hk⟩).1 :=
    ⟨k, hk, rfl⟩
  rw [dite_eq_left hex]
  have hcls : P.cls ⟨hex.choose, hex.choose_spec.1⟩ = P.cls ⟨k, hk⟩ :=
    Fin.ext hex.choose_spec.2
  rcases le_total (⟨hex.choose, hex.choose_spec.1⟩ : Fin P.inst.gc.length) ⟨k, hk⟩ with hle | hle
  · exact (P.hpart _ ⟨k, hk⟩ hle hcls).1.symm
  · exact (P.hpart ⟨k, hk⟩ _ hle hcls.symm).1

private theorem partRep_valid (P : LCSPartSyncInstance) (r : ℕ) :
    (partRep P r).Valid P.inst.w.length := by
  unfold partRep; split_ifs with hex
  · exact P.inst.hgc_valid _ (List.getElem_mem _)
  · exact ⟨le_rfl, Nat.zero_le _⟩

private theorem partRep_of_not_exists (P : LCSPartSyncInstance) {r : ℕ}
    (hex : ¬∃ k : ℕ, ∃ hk : k < P.inst.gc.length, (P.cls ⟨k, hk⟩).1 = r) :
    partRep P r = ⟨0, 0⟩ := by
  unfold partRep; rw [dite_eq_right hex]

/-- Loop-2 invariant at iteration `k` of `syncPartInitCode` (decoupled from `s.regs dqI`). -/
private def SyncPartInitInvAt (P : LCSPartSyncInstance) (rep : ℕ → GapConstraint)
    (mem0 : ℕ → ℕ) (k : ℕ) (s : Data 30) : Prop :=
  let m := P.inst.v.length
  let n := P.inst.w.length
  let tblBase := 4 + 4 * m + n
  k ≤ m - 1 ∧
  (∀ j, j < k → ∀ (hjk : j < P.inst.gc.length),
    s.mem (tblBase + 8 + j) = (P.cls ⟨j, hjk⟩).1) ∧
  (∀ r < P.h,
    (∀ j, j < k → ∀ (hjk : j < P.inst.gc.length), (P.cls ⟨j, hjk⟩).1 = r →
      s.mem (tblBase + 8 + m + r) = (rep r).lower + 1 ∧
      s.mem (tblBase + 8 + m + P.h + r) = (rep r).upper + 1) ∧
    ((∀ j, j < k → ∀ (hjk : j < P.inst.gc.length), (P.cls ⟨j, hjk⟩).1 ≠ r) →
      s.mem (tblBase + 8 + m + r) = 1 ∧
      s.mem (tblBase + 8 + m + P.h + r) = 1)) ∧
  (∀ a, a < tblBase + 8 ∨ syncRwBase tblBase m P.h ≤ a → s.mem a = mem0 a) ∧
  DeqConstEnv s ∧ s.regs dqL2 = 4 + m + n ∧ s.regs dqTail = m - 1 ∧
  s.regs dqValBase = 4 + m + n + 2 * (m - 1) ∧
  s.regs dqU2 = tblBase + 8 ∧ s.regs dqL1 = tblBase + 8 + m ∧
  s.regs dqU1 = tblBase + 8 + m + P.h ∧ s.regs dqM = m ∧ s.regs dqN = n ∧
  s.regs dqVBase = 4 ∧ s.regs dqWBase = 4 + m ∧ s.regs dqExtra0 = tblBase ∧
  s.regs dqExtra1 = P.h

/-- Single iteration `k → k + 1` of loop 2 in `syncPartInitCode`. -/
private theorem exec_syncPartInitStep {P : LCSPartSyncInstance} {rep : ℕ → GapConstraint}
    {mem0 : ℕ → ℕ} {k w : ℕ} {s : Data 30}
    (hk : k < P.inst.v.length - 1) (hh1 : 1 ≤ P.h)
    (hmem0 : mem0 = (Data.init P.encode : Data 30).mem)
    (hrep_eq : ∀ j (hj : j < P.inst.gc.length), P.inst.gc[j]'hj = rep (P.cls ⟨j, hj⟩).1)
    (hrep_valid : ∀ r < P.h, (rep r).Valid P.inst.w.length)
    (hI : s.regs dqI = k) (hInv : SyncPartInitInvAt P rep mem0 k s)
    (hFit : Fits w (4 + 4 * P.inst.v.length + P.inst.w.length +
      syncTotalSize P.inst.v.length P.inst.w.length P.h + 8)) :
    ∃ sc, ExecWithin (B := .standard) w
        (.seq (ram[
            dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
            dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
            dqS0 ← dqI + dqI ])
          (.seq (ram[
              dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
              dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ])
            (ram[
              dqVal ← dqVal + dqOne;
              dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
              dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
              dqI ← dqI + dqOne ]))) s sc 16 ∧
      sc.regs dqI = k + 1 ∧ SyncPartInitInvAt P rep mem0 (k + 1) sc := by
  classical
  set m := P.inst.v.length
  set n := P.inst.w.length
  set tblBase := 4 + 4 * m + n
  rcases hInv with ⟨hkle, hlbl, hrepM, hkeep, hsC, hsL2, hsTl, hsVB, hsU2, hsL1, hsU1, hsM, hsN,
    hsV, hsW, hsT, hsE⟩
  have hgc_len : P.inst.gc.length = m - 1 := P.inst.hgc_len
  have hk_gc : k < P.inst.gc.length := by omega
  set c := (P.cls ⟨k, hk_gc⟩).1
  have hc_lt : c < P.h := (P.cls ⟨k, hk_gc⟩).2
  have hgc_eq : P.inst.gc[k]'hk_gc = rep c := hrep_eq k hk_gc
  have hval_c := hrep_valid c hc_lt
  have hFrw : Fits w (syncRwBase tblBase m P.h) :=
    hFit.of_le (by simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
  have hm_cls : s.mem (4 + m + n + 2 * (m - 1) + k) = c := by
    rw [hkeep _ (Or.inl (by dsimp only [m, n]; omega)), hmem0]
    have heq : 4 + m + n + 2 * (m - 1) + k =
        4 + P.inst.v.length + P.inst.w.length + 2 * P.inst.gc.length + k := by omega
    rw [heq]; exact P.init_mem_cls hk_gc
  have hm_lo : s.mem (4 + m + n + (k + k)) = (rep c).lower := by
    rw [hkeep _ (Or.inl (by dsimp only [m, n]; omega)), hmem0, ← hgc_eq]
    have heq : 4 + m + n + (k + k) = 4 + P.inst.v.length + P.inst.w.length + 2 * k := by omega
    rw [heq]; exact (P.init_mem_gc hk_gc).1
  have hm_hi : s.mem (4 + m + n + (k + k) + 1) = (rep c).upper := by
    rw [hkeep _ (Or.inl (by dsimp only [m, n]; omega)), hmem0, ← hgc_eq]
    have heq : 4 + m + n + (k + k) + 1 = 4 + P.inst.v.length + P.inst.w.length + 2 * k + 1 :=
      by omega
    rw [heq]; exact (P.init_mem_gc hk_gc).2
  have hsVB' : s.regs dqValBase = 4 + m + n + 2 * (m - 1) := hsVB
  have hsU2' : s.regs dqU2 = tblBase + 8 := hsU2
  have hsL2' : s.regs dqL2 = 4 + m + n := hsL2
  have hsL1' : s.regs dqL1 = tblBase + 8 + m := hsL1
  have hsU1' : s.regs dqU1 = tblBase + 8 + m + P.h := hsU1
  have hblk_le : deq2DSize m n ≤ P.h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have hF1 : Fits w (4 + m + n + 2 * (m - 1) + k) :=
    hFrw.of_le (by simp only [syncRwBase_eq, tblBase]; omega)
  have hF2 : Fits w (tblBase + 8 + m + P.h + c) := hFrw.of_le (by simp only [syncRwBase_eq]; omega)
  have hF3 : Fits w ((rep c).lower + 1) := hFit.of_le (by
    have := hval_c.1; have := hval_c.2; simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  have hF4 : Fits w ((rep c).upper + 1) := hFit.of_le (by
    have := hval_c.2; simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  have hF5 : Fits w (k + 1) := hFrw.of_le (by simp only [syncRwBase_eq]; omega)
  have hpart1 : ∃ sa, ExecWithin (B := .standard) w (ram[
        dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
        dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
        dqS0 ← dqI + dqI ]) s sa 5 ∧
      sa.mem = Function.update s.mem (tblBase + 8 + k) c ∧
      sa.regs dqRes = c ∧ sa.regs dqS0 = k + k ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqRes → sa.regs r = s.regs r) := by
    have hst : ExecWithin (B := .standard) w (ram[
        dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
        dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
        dqS0 ← dqI + dqI ]) s
        (((((s.set dqS0 (4 + m + n + 2 * (m - 1) + k)).set dqRes c).set
          dqS0 (tblBase + 8 + k)).write (tblBase + 8 + k) c).set dqS0 (k + k)) 5 := by
      wram_exec [hsVB', hI, hm_cls, hsU2']
    exact ⟨_, hst, rfl, rfl, rfl, fun r h1 h2 ↦ by simp [Data.set, Data.write, h1, h2]⟩
  obtain ⟨sa, hsa, hsamem, hsaRes, hsaS0, hsaKeep⟩ := hpart1
  have hpart2 : ∃ sb, ExecWithin (B := .standard) w (ram[
        dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
        dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ]) sa sb 5 ∧
      sb.mem = sa.mem ∧
      sb.regs dqKey = (rep c).lower + 1 ∧ sb.regs dqVal = (rep c).upper ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqKey → r ≠ dqVal → sb.regs r = sa.regs r) := by
    have hm_lo' : sa.mem (4 + m + n + (k + k)) = (rep c).lower := by
      rw [hsamem, Function.update_of_ne (by unfold tblBase; omega)]; exact hm_lo
    have hm_hi' : sa.mem (4 + m + n + (k + k) + 1) = (rep c).upper := by
      rw [hsamem, Function.update_of_ne (by unfold tblBase; omega)]; exact hm_hi
    have hst : ExecWithin (B := .standard) w (ram[
        dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
        dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ]) sa
        (((((sa.set dqS0 (4 + m + n + (k + k))).set dqKey (rep c).lower).set
          dqKey ((rep c).lower + 1)).set dqS0 (4 + m + n + (k + k) + 1)).set
          dqVal (rep c).upper) 5 := by
      wram_exec [show sa.regs dqL2 = 4 + m + n from (hsaKeep _ (by decide) (by decide)).trans
        hsL2', hsaS0, hm_lo',
        show sa.regs dqOne = 1 from (hsaKeep _ (by decide) (by decide)).trans hsC.hone, hm_hi']
    exact ⟨_, hst, rfl, rfl, rfl, fun r h1 h2 h3 ↦ by simp [Data.set, h1, h2, h3]⟩
  obtain ⟨sb, hsb, hsbmem, hsbKey, hsbVal, hsbKeep⟩ := hpart2
  have hpart3 : ∃ sc, ExecWithin (B := .standard) w (ram[
        dqVal ← dqVal + dqOne;
        dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
        dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
        dqI ← dqI + dqOne ]) sb sc 6 ∧
      sc.mem = Function.update (Function.update (Function.update s.mem (tblBase + 8 + k) c)
        (tblBase + 8 + m + c) ((rep c).lower + 1))
        (tblBase + 8 + m + P.h + c) ((rep c).upper + 1) ∧
      sc.regs dqI = k + 1 ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqVal → r ≠ dqI → sc.regs r = sb.regs r) := by
    have hst : ExecWithin (B := .standard) w (ram[
        dqVal ← dqVal + dqOne;
        dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
        dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
        dqI ← dqI + dqOne ]) sb
        ((((((sb.set dqVal ((rep c).upper + 1)).set dqS0 (tblBase + 8 + m + c)).write
          (tblBase + 8 + m + c) ((rep c).lower + 1)).set
          dqS0 (tblBase + 8 + m + P.h + c)).write
          (tblBase + 8 + m + P.h + c) ((rep c).upper + 1)).set dqI (k + 1)) 6 := by
      wram_exec [hsbVal,
        show sb.regs dqOne = 1 from
          (hsbKeep _ (by decide) (by decide) (by decide)).trans
            ((hsaKeep _ (by decide) (by decide)).trans hsC.hone),
        show sb.regs dqL1 = tblBase + 8 + m from
          (hsbKeep _ (by decide) (by decide) (by decide)).trans
            ((hsaKeep _ (by decide) (by decide)).trans hsL1'),
        show sb.regs dqRes = c from
          (hsbKeep _ (by decide) (by decide) (by decide)).trans hsaRes,
        hsbKey,
        show sb.regs dqU1 = tblBase + 8 + m + P.h from
          (hsbKeep _ (by decide) (by decide) (by decide)).trans
            ((hsaKeep _ (by decide) (by decide)).trans hsU1'),
        show sb.regs dqI = k from
          (hsbKeep _ (by decide) (by decide) (by decide)).trans
            ((hsaKeep _ (by decide) (by decide)).trans hI)]
    have hmem_sc : Function.update (Function.update sb.mem (tblBase + 8 + m + c)
        ((rep c).lower + 1)) (tblBase + 8 + m + P.h + c) ((rep c).upper + 1) =
        Function.update (Function.update (Function.update s.mem (tblBase + 8 + k) c)
          (tblBase + 8 + m + c) ((rep c).lower + 1))
          (tblBase + 8 + m + P.h + c) ((rep c).upper + 1) := by
      rw [hsbmem, hsamem]
    exact ⟨_, hst, hmem_sc, rfl, fun r h1 h2 h3 ↦ by simp [Data.set, Data.write, h1, h2, h3]⟩
  obtain ⟨sc, hsc, hscmem, hscI, hscKeep⟩ := hpart3
  have hscReg : ∀ r : Fin 30, r ≠ dqS0 → r ≠ dqRes → r ≠ dqKey → r ≠ dqVal → r ≠ dqI →
      sc.regs r = s.regs r := fun r h0 hR hK hV hI' ↦
    (hscKeep r h0 hV hI').trans ((hsbKeep r h0 hK hV).trans (hsaKeep r h0 hR))
  refine ⟨sc, (hsa.seq (hsb.seq hsc)).mono (by omega), hscI, by omega,
    fun j hj hjk ↦ by
      rw [hscmem]
      by_cases hjk' : j = k
      · subst hjk'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hlbl j (by omega) hjk,
    fun r hr ↦ by
      rw [hscmem]
      by_cases hrc : r = c
      · subst hrc
        refine ⟨fun _ _ _ _ ↦ ⟨?_, ?_⟩, fun hno ↦ (hno k (Nat.lt_succ_self k) hk_gc rfl).elim⟩
        · rw [Function.update_of_ne (by omega), Function.update_self]
        · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        obtain ⟨h1, h2⟩ := hrepM r hr
        refine ⟨fun j hj hjk hcls ↦ ?_, fun hno ↦ h2 fun j hj hjk ↦ hno j (by omega) hjk⟩
        by_cases hjk' : j = k
        · subst hjk'; exact (hrc hcls.symm).elim
        · exact h1 j (by omega) hjk hcls,
    fun a ha ↦ by
      rw [hscmem, Function.update_of_ne (by simp only [syncRwBase_eq] at ha; omega),
        Function.update_of_ne (by simp only [syncRwBase_eq] at ha; omega),
        Function.update_of_ne (by simp only [syncRwBase_eq] at ha; omega)]
      exact hkeep a ha,
    ⟨(hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsC.hzero,
     (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsC.hone,
     (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsC.htwo⟩,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsL2,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsTl,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsVB,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsU2,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsL1,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsU1,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsM,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsV,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsW,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsT,
    (hscReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsE⟩

/-- Preamble 1 of `syncPartInitCode`: compute `dqU2`, `dqL1`, `dqU1`, `dqHead = 0`. -/
private theorem exec_syncPartInitPre1 {tblBase m n h w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hV : x.regs dqVBase = 4) (hW : x.regs dqWBase = 4 + m)
    (hT : x.regs dqExtra0 = tblBase) (hH : x.regs dqExtra1 = h)
    (hFrw : Fits w (syncRwBase tblBase m h)) :
    ∃ s0, ExecWithin (B := .standard) w (ram[
        dqU2 ← #8; dqU2 ← dqExtra0 + dqU2;
        dqL1 ← dqU2 + dqM; dqU1 ← dqL1 + dqExtra1;
        dqHead ← #0 ]) x s0 5 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqU2 = tblBase + 8 ∧ s0.regs dqL1 = tblBase + 8 + m ∧
      s0.regs dqU1 = tblBase + 8 + m + h ∧ s0.regs dqHead = 0 ∧
      s0.regs dqM = m ∧ s0.regs dqN = n ∧ s0.regs dqVBase = 4 ∧
      s0.regs dqWBase = 4 + m ∧ s0.regs dqExtra0 = tblBase ∧ s0.regs dqExtra1 = h := by
  have hFu1 : Fits w (tblBase + 8 + m + h) := hFrw.of_le (by simp only [syncRwBase_eq]; omega)
  have h0 : ExecWithin (B := .standard) w (ram[
      dqU2 ← #8; dqU2 ← dqExtra0 + dqU2;
      dqL1 ← dqU2 + dqM; dqU1 ← dqL1 + dqExtra1;
      dqHead ← #0 ]) x
      (((((x.set dqU2 8).set dqU2 (tblBase + 8)).set dqL1 (tblBase + 8 + m)).set
        dqU1 (tblBase + 8 + m + h)).set dqHead 0) 5 := by wram_exec [hT, hM, hH]
  have hkeep : ∀ r : Fin 30, r ≠ dqU2 → r ≠ dqL1 → r ≠ dqU1 → r ≠ dqHead →
      (((((x.set dqU2 8).set dqU2 (tblBase + 8)).set dqL1 (tblBase + 8 + m)).set
        dqU1 (tblBase + 8 + m + h)).set dqHead 0).regs r = x.regs r :=
    fun r h1 h2 h3 h4 ↦ by simp [Data.set, h1, h2, h3, h4]
  exact ⟨_, h0, rfl,
    ⟨(hkeep dqZero (by decide) (by decide) (by decide) (by decide)).trans hC.hzero,
     (hkeep dqOne (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
     (hkeep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hC.htwo⟩,
    rfl, rfl, rfl, rfl,
    (hkeep dqM (by decide) (by decide) (by decide) (by decide)).trans hM,
    (hkeep dqN (by decide) (by decide) (by decide) (by decide)).trans hN,
    (hkeep dqVBase (by decide) (by decide) (by decide) (by decide)).trans hV,
    (hkeep dqWBase (by decide) (by decide) (by decide) (by decide)).trans hW,
    (hkeep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hT,
    (hkeep dqExtra1 (by decide) (by decide) (by decide) (by decide)).trans hH⟩

/-- Preamble 2 of `syncPartInitCode`: compute `dqL2`, `dqTail`, `dqValBase`, `dqI = 0`. -/
private theorem exec_syncPartInitPre2 {tblBase m n h w : ℕ} {s1 : Data 30}
    (htbl : tblBase = 4 + 4 * m + n)
    (hs1C : DeqConstEnv s1)
    (hs1U2 : s1.regs dqU2 = tblBase + 8) (hs1L1 : s1.regs dqL1 = tblBase + 8 + m)
    (hs1U1 : s1.regs dqU1 = tblBase + 8 + m + h) (hs1M : s1.regs dqM = m)
    (hs1N : s1.regs dqN = n) (hs1V : s1.regs dqVBase = 4)
    (hs1W : s1.regs dqWBase = 4 + m) (hs1T : s1.regs dqExtra0 = tblBase)
    (hs1E : s1.regs dqExtra1 = h) (hFrw : Fits w (syncRwBase tblBase m h)) :
    ∃ s2, ExecWithin (B := .standard) w (ram[
        dqL2 ← dqWBase + dqN; dqTail ← dqM - dqOne;
        dqValBase ← dqTail + dqTail; dqValBase ← dqL2 + dqValBase;
        dqI ← #0 ]) s1 s2 5 ∧
      s2.mem = s1.mem ∧ DeqConstEnv s2 ∧
      s2.regs dqL2 = 4 + m + n ∧ s2.regs dqTail = m - 1 ∧
      s2.regs dqValBase = 4 + m + n + 2 * (m - 1) ∧ s2.regs dqI = 0 ∧
      s2.regs dqU2 = tblBase + 8 ∧ s2.regs dqL1 = tblBase + 8 + m ∧
      s2.regs dqU1 = tblBase + 8 + m + h ∧ s2.regs dqM = m ∧ s2.regs dqN = n ∧
      s2.regs dqVBase = 4 ∧ s2.regs dqWBase = 4 + m ∧ s2.regs dqExtra0 = tblBase ∧
      s2.regs dqExtra1 = h := by
  have hFvb : Fits w (4 + m + n + (m - 1 + (m - 1))) :=
    hFrw.of_le (by simp only [syncRwBase_eq]; omega)
  have h0 : ExecWithin (B := .standard) w (ram[
      dqL2 ← dqWBase + dqN; dqTail ← dqM - dqOne;
      dqValBase ← dqTail + dqTail; dqValBase ← dqL2 + dqValBase;
      dqI ← #0 ]) s1
      (((((s1.set dqL2 (4 + m + n)).set dqTail (m - 1)).set
        dqValBase (m - 1 + (m - 1))).set dqValBase (4 + m + n + (m - 1 + (m - 1)))).set
        dqI 0) 5 := by wram_exec [hs1W, hs1N, hs1M, hs1C.hone]
  have hkeep : ∀ r : Fin 30, r ≠ dqL2 → r ≠ dqTail → r ≠ dqValBase → r ≠ dqI →
      (((((s1.set dqL2 (4 + m + n)).set dqTail (m - 1)).set
        dqValBase (m - 1 + (m - 1))).set dqValBase (4 + m + n + (m - 1 + (m - 1)))).set
        dqI 0).regs r = s1.regs r :=
    fun r h1 h2 h3 h4 ↦ by simp [Data.set, h1, h2, h3, h4]
  exact ⟨_, h0, rfl,
    ⟨(hkeep dqZero (by decide) (by decide) (by decide) (by decide)).trans hs1C.hzero,
     (hkeep dqOne (by decide) (by decide) (by decide) (by decide)).trans hs1C.hone,
     (hkeep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hs1C.htwo⟩,
    rfl, rfl,
    by simp only [Data.set, Function.update_of_ne (by decide : dqValBase ≠ dqI),
      Function.update_self]; omega,
    by simp [Data.set],
    (hkeep dqU2 (by decide) (by decide) (by decide) (by decide)).trans hs1U2,
    (hkeep dqL1 (by decide) (by decide) (by decide) (by decide)).trans hs1L1,
    (hkeep dqU1 (by decide) (by decide) (by decide) (by decide)).trans hs1U1,
    (hkeep dqM (by decide) (by decide) (by decide) (by decide)).trans hs1M,
    (hkeep dqN (by decide) (by decide) (by decide) (by decide)).trans hs1N,
    (hkeep dqVBase (by decide) (by decide) (by decide) (by decide)).trans hs1V,
    (hkeep dqWBase (by decide) (by decide) (by decide) (by decide)).trans hs1W,
    (hkeep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hs1T,
    (hkeep dqExtra1 (by decide) (by decide) (by decide) (by decide)).trans hs1E⟩

/-- Loop 2 of `syncPartInitCode` factored with `rep` as a parameter to keep `whnf` fast. -/
private theorem exec_syncPartInitLoop2 {P : LCSPartSyncInstance} {rep : ℕ → GapConstraint}
    {mem0 : ℕ → ℕ} {w : ℕ} {s2 : Data 30}
    (hh1 : 1 ≤ P.h) (hmem : mem0 = (Data.init P.encode : Data 30).mem)
    (hrep_eq : ∀ j (hj : j < P.inst.gc.length), P.inst.gc[j]'hj = rep (P.cls ⟨j, hj⟩).1)
    (hrep_valid : ∀ r < P.h, (rep r).Valid P.inst.w.length)
    (hs2I : s2.regs dqI = 0) (hInv0 : SyncPartInitInvAt P rep mem0 0 s2)
    (hFit : Fits w (4 + 4 * P.inst.v.length + P.inst.w.length +
      syncTotalSize P.inst.v.length P.inst.w.length P.h + 8)) :
    ∃ y, ExecWithin (B := .standard) w
        (.loop (.lt dqI dqTail)
          (.seq (ram[
              dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
              dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
              dqS0 ← dqI + dqI ])
            (.seq (ram[
                dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
                dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ])
              (ram[
                dqVal ← dqVal + dqOne;
                dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
                dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
                dqI ← dqI + dqOne ])))) s2 y ((P.inst.v.length - 1) * 18 + 2) ∧
      SyncPartInitInvAt P rep mem0 (P.inst.v.length - 1) y := by
  let Inv2 (s : Data 30) : Prop := ∃ k, s.regs dqI = k ∧ SyncPartInitInvAt P rep mem0 k s
  let Φ2 (s : Data 30) : ℕ := (P.inst.v.length - 1 - s.regs dqI) * 18
  obtain ⟨y, hy, ⟨kEnd, hyI, hInvEnd⟩, hstop2⟩ := ExecWithin.loop_potential (w := w)
    (cond := .lt dqI dqTail)
    (body := .seq (ram[
        dqS0 ← dqValBase + dqI; dqRes ← *dqS0;
        dqS0 ← dqU2 + dqI; *dqS0 ← dqRes;
        dqS0 ← dqI + dqI ])
      (.seq (ram[
          dqS0 ← dqL2 + dqS0; dqKey ← *dqS0; dqKey ← dqKey + dqOne;
          dqS0 ← dqS0 + dqOne; dqVal ← *dqS0 ])
        (ram[
          dqVal ← dqVal + dqOne;
          dqS0 ← dqL1 + dqRes; *dqS0 ← dqKey;
          dqS0 ← dqU1 + dqRes; *dqS0 ← dqVal;
          dqI ← dqI + dqOne ]))) Inv2 Φ2
    (fun s ⟨k, hsI, hInvk⟩ hc ↦ by
      have hsTl := hInvk.2.2.2.2.2.2.1
      have hk : k < P.inst.v.length - 1 := by rw [Cond.holds_lt, hsTl, hsI] at hc; exact hc
      obtain ⟨sc, hsc, hscI, hInv'⟩ := exec_syncPartInitStep hk hh1 hmem hrep_eq hrep_valid
        hsI hInvk hFit
      refine ⟨sc, 16, hsc, ⟨k + 1, hscI, hInv'⟩, by
        dsimp only [Φ2]; rw [hscI, hsI]
        have : P.inst.v.length - 1 - k = (P.inst.v.length - 1 - (k + 1)) + 1 := by omega
        omega⟩) ⟨0, hs2I, hInv0⟩
  have hle : kEnd ≤ P.inst.v.length - 1 := hInvEnd.1
  have hyTl : y.regs dqTail = P.inst.v.length - 1 := hInvEnd.2.2.2.2.2.2.1
  have hkeq : kEnd = P.inst.v.length - 1 := by rw [Cond.holds_lt, hyI, hyTl] at hstop2; omega
  rw [hkeq] at hInvEnd
  exact ⟨y, hy.mono (by dsimp only [Φ2]; rw [hs2I, Nat.sub_zero]), hInvEnd⟩

/-- Execution certificate for `syncPartInitCode` (`≤ 7 * h + 18 * m + 16` instructions). -/
private theorem exec_syncPartInit {P : LCSPartSyncInstance} {w : ℕ} {x : Data 30}
    (hm2 : 2 ≤ P.inst.v.length) (hC : DeqConstEnv x)
    (hM : x.regs dqM = P.inst.v.length) (hN : x.regs dqN = P.inst.w.length)
    (hV : x.regs dqVBase = 4) (hW : x.regs dqWBase = 4 + P.inst.v.length)
    (hT : x.regs dqExtra0 = 4 + 4 * P.inst.v.length + P.inst.w.length)
    (hH : x.regs dqExtra1 = P.h)
    (hmem : x.mem = (Data.init P.encode : Data 30).mem)
    (hFit : Fits w (4 + 4 * P.inst.v.length + P.inst.w.length +
      syncTotalSize P.inst.v.length P.inst.w.length (max 1 P.h) + 8)) :
    let m := P.inst.v.length
    let n := P.inst.w.length
    let tblBase := 4 + 4 * m + n
    ∃ (y : Data 30) (rep : ℕ → GapConstraint),
      ExecWithin w syncPartInitCode x y (7 * P.h + 18 * m + 16) ∧
      (∀ r < P.h, (rep r).Valid n ∧
        y.mem (tblBase + 8 + m + r) = (rep r).lower + 1 ∧
        y.mem (tblBase + 8 + m + P.h + r) = (rep r).upper + 1) ∧
      (∀ k (hk : k < P.inst.gc.length),
        y.mem (tblBase + 8 + k) = (P.cls ⟨k, hk⟩).1 ∧
        P.inst.gc[k]'hk = rep (P.cls ⟨k, hk⟩).1) ∧
      (∀ a, a < tblBase + 8 ∨ syncRwBase tblBase m P.h ≤ a → y.mem a = x.mem a) ∧
      DeqConstEnv y ∧ y.regs dqM = m ∧ y.regs dqN = n ∧ y.regs dqVBase = 4 ∧
      y.regs dqWBase = 4 + m ∧ y.regs dqExtra0 = tblBase ∧ y.regs dqExtra1 = P.h := by
  intro m n tblBase
  have hgc_len : P.inst.gc.length = m - 1 := P.inst.hgc_len
  have h0_gc : 0 < P.inst.gc.length := by omega
  have hh1 : 1 ≤ P.h := by have := (P.cls ⟨0, h0_gc⟩).2; omega
  have hmax_h : max 1 P.h = P.h := by omega
  rw [hmax_h] at hFit
  have hFrw : Fits w (syncRwBase tblBase m P.h) :=
    hFit.of_le (by clear * -; simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0U2, hs0L1, hs0U1, hs0Hd, hs0M, hs0N, hs0V, hs0W, hs0T, hs0E⟩ :=
    exec_syncPartInitPre1 hC hM hN hV hW hT hH hFrw
  obtain ⟨s1, hs1, hs1done, hs1keep, hs1C, hs1U2, hs1L1, hs1U1, hs1M, hs1N, hs1V, hs1W, hs1T,
    hs1E⟩ := exec_syncPartInitLoop1 hh1 hs0C hs0U2 hs0L1 hs0U1 hs0Hd hs0M hs0N hs0V hs0W hs0T hs0E
      hFrw
  obtain ⟨s2, hs2, hs2mem, hs2C, hs2L2, hs2Tl, hs2VB, hs2I, hs2U2, hs2L1, hs2U1, hs2M, hs2N, hs2V,
    hs2W, hs2T, hs2E⟩ := exec_syncPartInitPre2 rfl hs1C hs1U2 hs1L1 hs1U1 hs1M hs1N hs1V hs1W
      hs1T hs1E hFrw
  have hrep_eq : ∀ k (hk : k < P.inst.gc.length), P.inst.gc[k]'hk =
    partRep P (P.cls ⟨k, hk⟩).1 := fun _ hk ↦ partRep_eq P hk
  have hrep_valid : ∀ r < P.h, (partRep P r).Valid n := fun r _ ↦ partRep_valid P r
  have hI20 : SyncPartInitInvAt P (partRep P) x.mem 0 s2 := ⟨Nat.zero_le _,
    fun _ hj _ ↦ (Nat.not_lt_zero _ hj).elim,
    fun r hr ↦ ⟨fun _ hj _ _ ↦ (Nat.not_lt_zero _ hj).elim,
      fun _ ↦ by rw [hs2mem]; exact hs1done r hr⟩,
    fun a ha ↦ by
      rw [hs2mem, hs1keep a (ha.imp (fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) id),
        hs0mem],
    hs2C, hs2L2, hs2Tl, hs2VB, hs2U2, hs2L1, hs2U1, hs2M, hs2N, hs2V, hs2W, hs2T, hs2E⟩
  obtain ⟨y, hy, _, hylbl, hyrepM, hykeep, hyC, _, _, _, _, _, _, hyM, hyN, hyV, hyW, hyT, hyE⟩ :=
    exec_syncPartInitLoop2 hh1 hmem hrep_eq hrep_valid hs2I hI20 hFit
  have hExec : ExecWithin w syncPartInitCode x y (7 * P.h + 18 * m + 16) :=
    (hs0.seq (hs1.seq (hs2.seq hy))).mono (by clear * - hm2; omega)
  refine ⟨y, partRep P, hExec,
    fun r hr ↦ ?_, fun k hk ↦ ⟨hylbl k (hgc_len ▸ hk) hk, hrep_eq k hk⟩, hykeep, hyC, hyM, hyN,
    hyV, hyW, hyT, hyE⟩
  refine ⟨hrep_valid r hr, ?_⟩
  obtain ⟨h1, h2⟩ := hyrepM r hr
  by_cases hex : ∃ k : ℕ, ∃ hk : k < P.inst.gc.length, (P.cls ⟨k, hk⟩).1 = r
  · obtain ⟨k, hk, hcls⟩ := hex
    exact h1 k (hgc_len ▸ hk) hk hcls
  · rw [partRep_of_not_exists P hex]
    exact h2 fun j _ hjk hcls ↦ hex ⟨j, hjk, hcls⟩

private def lcsPartSyncCode : Code .standard 30 :=
  .seq (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqS0 ← #3; dqExtra1 ← *dqS0;
      dqVBase ← #4; dqWBase ← dqVBase + dqM;
      dqExtra0 ← dqWBase + dqN; dqExtra0 ← dqExtra0 + dqM;
      dqExtra0 ← dqExtra0 + dqM; dqExtra0 ← dqExtra0 + dqM;
      dqAns ← #0 ])
    (.branch (.lt dqZero dqM)
      (.branch (.lt dqOne dqM)
        (.seq syncPartInitCode (.seq syncWriteHdrCode syncDPCode))
        syncLenOneCode)
      (ram[ dqAns ← #0 ]))

/-- 30-register standard-basis Word-RAM program for the partition-synchronized generalization
(`main.tex:407`) of Theorem 3 in `O(h * N)` time. -/
public def lcsPartSyncProgram : Program .standard 30 :=
  lcsPartSyncCode.program dqAns

/-- Exact time-and-correctness certificate for `lcsPartSyncProgram` (`main.tex:407`). -/
public theorem computesInTime_lcsPartSyncProgram :
    lcsPartSyncProgram.ComputesInTime
      (fun _ (P : LCSPartSyncInstance) ↦ P.encode)
      (fun P _ ↦ 360 * (P.h + 1) * (P.inst.v.length * P.inst.w.length) +
        30 * P.inst.w.length + 10 * P.h + 100)
      (fun P w ↦ P.FitsWidth w)
      (fun P ↦ lcsMCLength P.inst.v P.inst.w P.inst.gc) := by
  unfold lcsPartSyncProgram
  refine lcsPartSyncCode.computesInTime_program
    (encode := fun _ (P : LCSPartSyncInstance) ↦ P.encode)
    (time := fun P _ ↦ 360 * (P.h + 1) * (P.inst.v.length * P.inst.w.length) +
      30 * P.inst.w.length + 10 * P.h + 99)
    (allowed := fun P w ↦ P.FitsWidth w)
    (f := fun P ↦ lcsMCLength P.inst.v P.inst.w P.inst.gc) dqAns fun P w hw _ ↦ ?_
  rcases hw with ⟨hFitAll, hFv, hFw⟩
  set m := P.inst.v.length
  set n := P.inst.w.length
  set tblBase := 4 + 4 * m + n
  let s0 : Data 30 :=
    ((((((((((((((Data.init P.encode : Data 30).set dqZero 0).set dqOne 1).set dqTwo 2).set
      dqM m).set dqN n).set dqS0 3).set dqExtra1 P.h).set dqVBase 4).set dqWBase (4 + m)).set
      dqExtra0 (4 + m + n)).set dqExtra0 (4 + m + n + m)).set
      dqExtra0 (4 + m + n + m + m)).set dqExtra0 (4 + m + n + m + m + m)).set dqAns 0
  have hpre : ExecWithin (B := .standard) w (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqS0 ← #3; dqExtra1 ← *dqS0;
      dqVBase ← #4; dqWBase ← dqVBase + dqM;
      dqExtra0 ← dqWBase + dqN; dqExtra0 ← dqExtra0 + dqM;
      dqExtra0 ← dqExtra0 + dqM; dqExtra0 ← dqExtra0 + dqM;
      dqAns ← #0 ]) (.init P.encode) s0 14 := by
    have hFm : Fits w m := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFn : Fits w n := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFh : Fits w P.h := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFt : Fits w (4 + m + n + m + m + m) :=
      hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    wram_exec [P.init_mem_m, P.init_mem_n, P.init_mem_h]
  have hs0T : s0.regs dqExtra0 = tblBase := by
    change 4 + m + n + m + m + m = 4 + 4 * m + n; omega
  have hs0C : DeqConstEnv s0 := ⟨rfl, rfl, rfl⟩
  by_cases hm0 : m = 0
  · have hc0 : ¬(Cond.lt dqZero dqM).Holds s0 := by rw [Cond.holds_lt]; change ¬(0 < m); omega
    have hnoop : ExecWithin (B := .standard) w (ram[ dqAns ← #0 ]) s0 (s0.set dqAns 0) 1 := by
      wram_exec
    have hlcs0 : lcsMCLength P.inst.v P.inst.w P.inst.gc = 0 := by
      have := lcsMCLength_le_left P.inst.v P.inst.w P.inst.gc; omega
    exact ⟨_, (hpre.seq (ExecWithin.branch_neg hc0 hnoop)).mono (by omega), by rw [hlcs0]; rfl⟩
  · have hc0 : (Cond.lt dqZero dqM).Holds s0 := by rw [Cond.holds_lt]; change 0 < m; omega
    by_cases hm1 : 1 < m
    · have hc1 : (Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; change 1 < m; exact hm1
      have h0_gc : 0 < P.inst.gc.length := by have := P.inst.hgc_len; omega
      have hh1 : 1 ≤ P.h := by have := (P.cls ⟨0, h0_gc⟩).2; omega
      have hmax_h : max 1 P.h = P.h := by omega
      have hFitH : Fits w (tblBase + syncTotalSize m n P.h + 8) := by rwa [hmax_h] at hFitAll
      obtain ⟨s1, rep, hs1, hs1rep, hs1lbl, hs1keep, hs1C, hs1M, hs1N, hs1V, hs1W, hs1T, hs1E⟩ :=
        exec_syncPartInit (P := P) (x := s0) (by omega) hs0C rfl rfl rfl rfl hs0T rfl rfl hFitAll
      obtain ⟨s2, hs2, hs2hh, hs2blk, hs2deq, hs2rLB, hs2rUB, hs2rHB, hs2rTB, hs2mB, hs2Mod,
        hs2C, hs2Hi⟩ := exec_syncWriteHdr hh1 hs1C hs1M hs1N hs1T hs1E hFitH
      have hs2_ge8 : ∀ a, tblBase + 8 ≤ a → s2.mem a = s1.mem a := fun a ha ↦
        hs2Mod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
      have hs2_lt : ∀ a < tblBase, s2.mem a = (Data.init P.encode : Data 30).mem a := fun a ha ↦
        (hs2Mod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega).trans
          (hs1keep a (Or.inl (by omega)))
      let lblFn : ℕ → ℕ := fun k ↦ if hk : k < P.inst.gc.length then (P.cls ⟨k, hk⟩).1 else 0
      have hRO2 : SyncReadOnlyInv tblBase 4 (4 + m) m n P.h P.inst.v P.inst.w rep lblFn s2.mem :=
        ⟨hs2hh, hs2blk, hs2deq, hs2rLB, hs2rUB, hs2rHB, hs2rTB, hs2mB,
         fun k hk ↦ by
           have hkg : k < P.inst.gc.length := by have := P.inst.hgc_len; omega
           rw [hs2_ge8 _ (by omega), (hs1lbl k hkg).1]
           dsimp only [lblFn]; rw [dite_eq_left hkg]
           exact ⟨rfl, (P.cls ⟨k, hkg⟩).2⟩,
         fun r hr ↦ by rw [hs2_ge8 _ (by omega)]; exact (hs1rep r hr).2.1,
         fun r hr ↦ by rw [hs2_ge8 _ (by omega)]; exact (hs1rep r hr).2.2,
         fun i hi ↦ by rw [hs2_lt _ (by unfold tblBase; omega)]; exact P.init_mem_v hi,
         fun j hj ↦ by rw [hs2_lt _ (by unfold tblBase; omega)]; exact P.init_mem_w hj,
         by simp only [syncRwBase_eq, tblBase]; omega, by simp only [syncRwBase_eq, tblBase]; omega⟩
      have hZero2 : ∀ k < syncRwSize m n P.h, s2.mem (syncRwBase tblBase m P.h + k) = 0 :=
        fun k _ ↦ by
          rw [hs2_ge8 _ (by simp only [syncRwBase_eq]; omega),
            hs1keep _ (Or.inr (Nat.le_add_right _ _))]
          change (Data.init P.encode : Data 30).mem (syncRwBase tblBase m P.h + k) = 0
          exact Data.init_mem_of_length_lt (r := 30) (by
            rw [P.length_encode]; have := P.inst.hgc_len; simp only [syncRwBase_eq, tblBase]; omega)
      obtain ⟨y, hy, hyAns, _⟩ := exec_syncDP (by omega) (by have := P.inst.hmn; omega) hh1 rfl rfl
        (fun r hr ↦ (hs1rep r hr).1) hs2C ((hs2Hi _ (by decide)).trans hs1M)
        ((hs2Hi _ (by decide)).trans hs1N) ((hs2Hi _ (by decide)).trans hs1V)
        ((hs2Hi _ (by decide)).trans hs1W) ((hs2Hi _ (by decide)).trans hs1T)
        hRO2 hZero2 (fun i hi ↦ hFv _ (List.getElem_mem hi))
        (fun j hj ↦ hFw _ (List.getElem_mem hj)) hFitH
      have hEqLcs : matMaxPrefix (syncCellBest P.inst.v P.inst.w P.h rep lblFn) n (m * n) =
          lcsMCLength P.inst.v P.inst.w P.inst.gc :=
        matMaxPrefix_syncCellBest_eq_lcsMCLength (rep := rep) (lbl := lblFn) P.inst P.hpart
          (fun k hk ↦ by dsimp only [lblFn]; rw [dite_eq_left hk])
          (fun k hk ↦ by dsimp only [lblFn]; rw [dite_eq_left hk]; exact (hs1lbl k hk).2)
          (fun r hr ↦ (hs1rep r hr).1.1)
      have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m (by have := P.inst.hmn; omega)
      have hmh_le : m * P.h ≤ P.h * (m * n) := by
        have := Nat.mul_le_mul_left P.h hm_le; rw [Nat.mul_comm P.h m] at this; exact this
      have hT : 14 + (2 + (2 + (7 * P.h + 18 * m + 16 + 36 +
          (m * (n * (260 * P.h + 60) + 7 * P.h + 20) + 4)))) ≤
          360 * (P.h + 1) * (m * n) + 30 * n + 10 * P.h + 99 := by
        have h1 : m * (n * (260 * P.h + 60) + 7 * P.h + 20) =
            260 * (P.h * (m * n)) + 60 * (m * n) + 7 * (m * P.h) + 20 * m := by ring
        have h2 : 360 * (P.h + 1) * (m * n) = 360 * (P.h * (m * n)) + 360 * (m * n) := by ring
        omega
      refine ⟨y, (hpre.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_pos hc1
        (hs1.seq (hs2.seq hy))))).mono (by
          change 14 + (((7 * P.h + 18 * m + 16) +
            (36 + (m * (n * (260 * P.h + 60) + 7 * P.h + 20) + 4))) + 1 + 1) ≤
            360 * (P.h + 1) * (m * n) + 30 * n + 10 * P.h + 99
          omega), by rw [hyAns, hEqLcs]⟩
    · have hc1 : ¬(Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; change ¬(1 < m); exact hm1
      have hm_eq : m = 1 := by omega
      have hFit1 : Fits w (4 + m + n + 8) := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
      obtain ⟨y, hy, hyAns⟩ := exec_syncLenOne (vBase := 4) (wBase := 4 + m) (n := n)
        hm_eq rfl hs0C rfl rfl rfl (P.init_mem_v (reg := 30) (i := 0) (by omega))
        (fun j hj ↦ P.init_mem_w (reg := 30) hj) hFit1
      have hgc0 : P.inst.gc.length = 0 := by have := P.inst.hgc_len; omega
      refine ⟨y, (hpre.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_neg hc1 hy))).mono
        (by omega), by rw [hyAns, lcsMCLength_of_length_one hm_eq hgc0]⟩

/-- Partition-synchronized generalization (`main.tex:407`) of Theorem 3: uniformly computable on a
standard-basis Word-RAM in `O((h + 1) * N + n + h + 1)` instructions. -/
public theorem uniformComputableInTime_lcsPartSync :
    UniformComputableInTime .standard
      (fun P : LCSPartSyncInstance ↦ lcsMCLength P.inst.v P.inst.w P.inst.gc)
      (fun _ P ↦ P.encode)
      (fun P _ ↦ 360 * (P.h + 1) * (P.inst.v.length * P.inst.w.length) +
        30 * P.inst.w.length + 10 * P.h + 100)
      (fun P w ↦ P.FitsWidth w) :=
  ⟨30, lcsPartSyncProgram, computesInTime_lcsPartSyncProgram,
    fun P ↦ LCSPartSyncInstance.inputAdmissible P⟩

/-- Exact `O(h * N)` specialization of the partition-synchronized generalization (`main.tex:407`)
for all instances with `2 ≤ |v|` (hence `1 ≤ h` and `N ≥ 4`): at most `800 * h * N` instructions.
-/
public theorem uniformComputableInTime_lcsPartSync_pos :
    UniformComputableInTime .standard
      (fun P : { P : LCSPartSyncInstance // 2 ≤ P.inst.v.length } ↦
        lcsMCLength P.1.inst.v P.1.inst.w P.1.inst.gc)
      (fun _ P ↦ P.1.encode)
      (fun P _ ↦ 800 * P.1.h * (P.1.inst.v.length * P.1.inst.w.length))
      (fun P w ↦ P.1.FitsWidth w) := by
  refine ⟨30, lcsPartSyncProgram, ?_, fun P ↦ LCSPartSyncInstance.inputAdmissible P.1⟩
  intro ⟨P, hm2⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsPartSyncProgram P w hw hif
  refine ⟨t, ht, htle.trans ?_⟩
  have h0_gc : 0 < P.inst.gc.length := by have := P.inst.hgc_len; omega
  have hh1 : 1 ≤ P.h := by have := (P.cls ⟨0, h0_gc⟩).2; omega
  set m := P.inst.v.length
  set n := P.inst.w.length
  have hn2 : 2 ≤ n := hm2.trans P.inst.hmn
  have hN4 : 4 ≤ m * n := Nat.mul_le_mul hm2 hn2
  have hn_le : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hN_le : m * n ≤ P.h * (m * n) := Nat.le_mul_of_pos_left _ hh1
  have hN_le440 : 440 * (m * n) ≤ 440 * (P.h * (m * n)) := Nat.mul_le_mul_left 440 hN_le
  have hh_le : P.h ≤ P.h * (m * n) := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : 360 * (P.h + 1) * (m * n) = 360 * (P.h * (m * n)) + 360 * (m * n) := by ring
  have h2 : 800 * P.h * (m * n) = 800 * (P.h * (m * n)) := by ring
  change 360 * (P.h + 1) * (m * n) + 30 * n + 10 * P.h + 100 ≤ 800 * P.h * (m * n)
  omega

/-- Non-vacuity witness for the partition-synchronized generalization (`main.tex:407`) on a
concrete `h = 2` instance with `|v| = 4`, `|w| = 6`, and `lcsMCLength = 3`. -/
public theorem lcsPartSync_nonvacuity_witness :
    ∃ P : LCSPartSyncInstance, P.h = 2 ∧ P.inst.v.length = 4 ∧ P.inst.w.length = 6 ∧
      lcsMCLength P.inst.v P.inst.w P.inst.gc = 3 ∧
      ∃ w, P.FitsWidth w ∧
        ∃ t, Executes w lcsPartSyncProgram (.init P.encode) 3 t ∧
          t ≤ 800 * P.h * (P.inst.v.length * P.inst.w.length) := by
  obtain ⟨I, hsync, hcard, hm, hn, hlcs, _, _, _, _, _⟩ := lcsSync_nonvacuity_witness
  let st := dedupConstraints I.gc
  have hreps : st.reps.length = 2 := (dedupConstraints_reps_length I.gc).trans hcard
  let cls : Fin I.gc.length → Fin 2 := fun k ↦
    ⟨st.labels[k.1]'(by rw [dedupConstraints_labels_length]; exact k.2),
      hreps ▸ (dedupConstraints_get I.gc k.2).1⟩
  have hpart : IsPartitionSynchronizedGC I.gc 2 cls := by
    have hp := dedupConstraints_isPartitionSynchronizedGC hsync
    intro i j hij hcls
    have hval : st.labels[i.1]'(by rw [dedupConstraints_labels_length]; exact i.2) =
        st.labels[j.1]'(by rw [dedupConstraints_labels_length]; exact j.2) :=
      congrArg Fin.val hcls
    exact hp i j hij (Fin.ext hval)
  let P : LCSPartSyncInstance := ⟨I, 2, cls, hpart⟩
  obtain ⟨w, hw, hif⟩ := LCSPartSyncInstance.inputAdmissible P
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsPartSyncProgram P w hw hif
  refine ⟨P, rfl, hm, hn, hlcs, w, hw, t, hlcs ▸ ht, ?_⟩
  dsimp only at htle; simp only [P, hm, hn] at htle ⊢; omega

end Papers.arxiv_2304_05270
