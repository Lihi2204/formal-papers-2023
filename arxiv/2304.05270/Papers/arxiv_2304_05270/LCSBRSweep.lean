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
public import Papers.arxiv_2304_05270.LCSBRMonge
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 4 `LCS-BR` Instance Model, Short-String Sweep, and `O(N)` `1/3`-Approximation

Defines the Word-RAM input instance `LCSBRInstance` for Section 4 (`sec:bwin`, `main.tex:499-533`)
of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`), the `O(|a| * |b|)` short-string
sliding-window solver `brSweepFixedACode` (used by `LCSBR` when `min(|v|, |w|) < B`), and the
unconditional `O(N)` Word-RAM `1/3`-approximation algorithm `lcsBRApproxProgram`
(`main.tex:531-533`).

## Main definitions

* `LCSBRInstance`: Word-RAM input bundle `{ v, w, B }` with encoding `[m, n, B] ++ v ++ w`.
* `brTotalSize`, `LCSBRInstance.FitsWidth`: word-width admissibility for both exact and
  approximation `LCS-BR` programs.
* `brSweepFixedACode`: `O(|a| * |b|)` exact solver for `LCS-BR` when `1 ≤ |a| ≤ B` and `1 ≤ |b|`.
* `lcsBRApproxProgram`: `O(N)` Word-RAM `1/3`-approximation program over disjoint `B`-blocks.

## Main results

* `lcsBRLength_comm`: symmetry `lcsBRLength v w B = lcsBRLength w v B`.
* `exec_brSweepFixedA`: exact `O(|a| * |b|)` certificate for `brSweepFixedACode`.
* `computesInTime_lcsBRApproxProgram`, `uniformComputableInTime_lcsBRApprox`: unconditional
  `O(N)` `1/3`-approximation theorem (`M ≤ lcsBRLength v w B ∧ lcsBRLength v w B ≤ 3 * M`).
* `lcsBRApprox_nonvacuity_witness`: concrete non-degenerate execution witness (`|v|=5, |w|=6, B=3`).
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM
open Cslib.Algorithms.Lean.EditDistance

/-! ## Word-RAM Instance Encoding for `LCS-BR` -/

/-- Total scratch-inclusive memory footprint bound for `LCS-BR` on lengths `m, n` and window `B`. -/
@[expose] public def brTotalSize (m n B : ℕ) : ℕ :=
  4 + m + n +
    max (if B ≤ m ∧ B ≤ n then brBlockWorkSize B + 4 * B + 16 else 0)
      (3 * (m + n) + 32) + 32

/-- Explicit formula for `brTotalSize`. -/
public theorem brTotalSize_eq (m n B : ℕ) :
    brTotalSize m n B =
      4 + m + n +
        max (if B ≤ m ∧ B ≤ n then brBlockWorkSize B + 4 * B + 16 else 0)
          (3 * (m + n) + 32) + 32 := rfl

/-- Word-RAM input instance for `LCS-BR` (`sec:bwin`, `main.tex:499-533`). -/
@[ext]
public structure LCSBRInstance where
  /-- First input string `v` over `ℕ`. -/
  v : List ℕ
  /-- Second input string `w` over `ℕ`. -/
  w : List ℕ
  /-- Bounded-range window parameter `B`. -/
  B : ℕ

namespace LCSBRInstance

/-- Flat Word-RAM tape encoding `[|v|, |w|, B] ++ v ++ w`. -/
@[expose] public def encode (I : LCSBRInstance) : List ℕ :=
  [I.v.length, I.w.length, I.B] ++ I.v ++ I.w

/-- Every element of a list of naturals is at most its `foldr max 0`. -/
private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Word-width admissibility predicate ensuring all addresses, symbols, and `B` fit in `w` bits. -/
@[expose] public def FitsWidth (I : LCSBRInstance) (w : ℕ) : Prop :=
  Fits w (max (max I.B (brTotalSize I.v.length I.w.length I.B))
    (max (I.v.foldr max 0) (I.w.foldr max 0)))

/-- `FitsWidth` implies `Fits w I.B`. -/
public theorem fits_B {I : LCSBRInstance} {w : ℕ} (h : I.FitsWidth w) : Fits w I.B :=
  h.of_le (le_trans (le_max_left _ _) (le_max_left _ _))

/-- `FitsWidth` implies `Fits w (brTotalSize |v| |w| B)`. -/
public theorem fits_totalSize {I : LCSBRInstance} {w : ℕ} (h : I.FitsWidth w) :
    Fits w (brTotalSize I.v.length I.w.length I.B) :=
  h.of_le (le_trans (le_max_right _ _) (le_max_left _ _))

/-- `FitsWidth` implies every symbol of `I.v` fits in `w` bits. -/
public theorem fits_mem_v {I : LCSBRInstance} {w : ℕ} (h : I.FitsWidth w) :
    ∀ c ∈ I.v, Fits w c := fun _ hc ↦
  h.of_le (le_trans (le_foldr_max hc) (le_trans (le_max_left _ _) (le_max_right _ _)))

/-- `FitsWidth` implies every symbol of `I.w` fits in `w` bits. -/
public theorem fits_mem_w {I : LCSBRInstance} {w : ℕ} (h : I.FitsWidth w) :
    ∀ c ∈ I.w, Fits w c := fun _ hc ↦
  h.of_le (le_trans (le_foldr_max hc) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- `encode` has length `3 + |v| + |w|`. -/
public theorem encode_length (I : LCSBRInstance) :
    I.encode.length = 3 + I.v.length + I.w.length := by
  simp [encode]; omega

/-- Word `1` of `Data.init I.encode` holds `|v|`. -/
public theorem init_mem_m {r : ℕ} (I : LCSBRInstance) :
    (Data.init I.encode : Data r).mem 1 = I.v.length := by
  simp [Data.init, encode]

/-- Word `2` of `Data.init I.encode` holds `|w|`. -/
public theorem init_mem_n {r : ℕ} (I : LCSBRInstance) :
    (Data.init I.encode : Data r).mem 2 = I.w.length := by
  simp [Data.init, encode]

/-- Word `3` of `Data.init I.encode` holds `B`. -/
public theorem init_mem_B {r : ℕ} (I : LCSBRInstance) :
    (Data.init I.encode : Data r).mem 3 = I.B := by
  simp [Data.init, encode]

/-- Words `4 + i` (`i < |v|`) hold `v[i]`. -/
public theorem init_mem_v {r : ℕ} {I : LCSBRInstance} {i : ℕ} (hi : i < I.v.length) :
    (Data.init I.encode : Data r).mem (4 + i) = I.v[i]'hi := by
  let rest := I.v ++ I.w
  have hsplit : I.encode = [I.v.length, I.w.length, I.B] ++ rest := by simp [encode, rest]
  rw [hsplit]
  have hlt : i < rest.length := by simp [rest]; omega
  have hr := init_mem_append_getElem (r := r) [I.v.length, I.w.length, I.B] rest hlt
  simp only [List.length_cons, List.length_nil] at hr
  have ha : 3 + 1 + i = 4 + i := by omega
  rw [← ha, hr]
  exact List.getElem_append_left hi

/-- Words `4 + |v| + j` (`j < |w|`) hold `w[j]`. -/
public theorem init_mem_w {r : ℕ} {I : LCSBRInstance} {j : ℕ} (hj : j < I.w.length) :
    (Data.init I.encode : Data r).mem (4 + I.v.length + j) = I.w[j]'hj := by
  let pfx := [I.v.length, I.w.length, I.B] ++ I.v
  have hsplit : I.encode = pfx ++ I.w := by simp [encode, pfx]
  rw [hsplit]
  have hr := init_mem_append_getElem (r := r) pfx I.w hj
  have hpfx : pfx.length = 3 + I.v.length := by simp [pfx]; omega
  rw [hpfx] at hr
  have ha : 3 + I.v.length + 1 + j = 4 + I.v.length + j := by omega
  rw [← ha, hr]

/-- `LCSBRInstance.FitsWidth` implies `InputFits` for `encode` at any admissible width `w`. -/
public theorem inputFits_of_fitsWidth {I : LCSBRInstance} {w : ℕ} (hF : I.FitsWidth w) :
    InputFits w I.encode := by
  refine ⟨?_, ?_⟩
  · rw [encode_length]
    exact (I.fits_totalSize hF).of_le (by unfold brTotalSize; omega)
  · intro x hx
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hv) | hw
    · exact (I.fits_totalSize hF).of_le (by unfold brTotalSize; omega)
    · exact (I.fits_totalSize hF).of_le (by unfold brTotalSize; omega)
    · exact I.fits_B hF
    · exact I.fits_mem_v hF x hv
    · exact I.fits_mem_w hF x hw

/-- `LCSBRInstance.FitsWidth` satisfies `InputAdmissible` for `encode`. -/
public theorem inputAdmissible :
    InputAdmissible (fun _ (I : LCSBRInstance) ↦ I.encode) (fun I w ↦ I.FitsWidth w) := by
  intro I
  let M := max (max I.B (brTotalSize I.v.length I.w.length I.B))
    (max (I.v.foldr max 0) (I.w.foldr max 0))
  exact ⟨M, fits_self M, I.inputFits_of_fitsWidth (fits_self M)⟩

end LCSBRInstance

/-- Register preservation helper for scratch writes (`a < 18`) and caller registers (`r ≥ 18`). -/
private theorem sw_set_hi {d : Data 30} {a r : Fin 30} {v : ℕ}
    (hr : 18 ≤ r.1) (ha : a.1 < 18) : (d.set a v).regs r = d.regs r :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Memory writes preserve all register values. -/
private theorem sw_write_regs (d : Data 30) (a v : ℕ) : (d.write a v).regs = d.regs := rfl

/-! ## Pure Mathematical Lemmas for `LCS-BR` Edge Cases -/

/-- Symmetry of `lcsBRLength`: `lcsBRLength v w B = lcsBRLength w v B`. -/
public theorem lcsBRLength_comm {α : Type*} (v w : List α) (B : ℕ) :
    lcsBRLength v w B = lcsBRLength w v B := by
  apply le_antisymm
  · obtain ⟨s, hs, hv, hw⟩ := (isGreatest_lcsBRLength v w B).1
    exact (isGreatest_lcsBRLength w v B).2 ⟨s, hs, hw, hv⟩
  · obtain ⟨s, hs, hw, hv⟩ := (isGreatest_lcsBRLength w v B).1
    exact (isGreatest_lcsBRLength v w B).2 ⟨s, hs, hv, hw⟩

/-- `lcsBRLength v w B = 0` whenever `B = 0`, `v = []`, or `w = []`. -/
public theorem lcsBRLength_eq_zero_of_zero {v w : List ℕ} {B : ℕ}
    (h : B = 0 ∨ v.length = 0 ∨ w.length = 0) : lcsBRLength v w B = 0 := by
  obtain ⟨⟨p, _, q, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff v w B _).mp rfl
  rw [← hEq]
  rcases h with rfl | hv | hw
  · simp
  · rw [List.length_eq_zero_iff.mp hv]; simp
  · rw [List.length_eq_zero_iff.mp hw]; simp

/-- When `|a| ≤ B` and `|b| ≤ B`, `lcsBRLength a b B = lcsLength a b`. -/
public theorem lcsBRLength_eq_lcsLength_of_le {a b : List ℕ} {B : ℕ}
    (ha : a.length ≤ B) (hb : b.length ≤ B) : lcsBRLength a b B = lcsLength a b := by
  apply le_antisymm
  · obtain ⟨⟨p, _, q, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff a b B _).mp rfl
    rw [← hEq]
    obtain ⟨s, hs1, hs2, hl⟩ := (isGreatest_lcsLength ((a.drop p).take B) ((b.drop q).take B)).1
    exact hl ▸ length_le_lcsLength
      (hs1.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
      (hs2.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
  · have h0 := ((lcsBRLength_eq_iff a b B _).mp rfl).2 0 0
    rwa [List.drop_zero, List.drop_zero, List.take_of_length_le ha,
      List.take_of_length_le hb] at h0

/-- When `|a| ≤ B` and `B ≤ |b|`, `lcsBRLength a b B` is the supremum of
`lcsLength a ((b.drop q).take B)` over `q ≤ |b| - B`. -/
public theorem lcsBRLength_eq_sup_fixed_left {a b : List ℕ} {B : ℕ}
    (ha : a.length ≤ B) (hb : B ≤ b.length) :
    lcsBRLength a b B =
      (Finset.range (b.length - B + 1)).sup fun q ↦ lcsLength a ((b.drop q).take B) := by
  apply le_antisymm
  · obtain ⟨⟨p, _, q0, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff a b B _).mp rfl
    rw [← hEq]
    set q := min q0 (b.length - B)
    have hsubB : List.Sublist ((b.drop q0).take B) ((b.drop q).take B) := by
      by_cases hle : q0 ≤ b.length - B
      · rw [show q = q0 from Nat.min_eq_left hle]
      · rw [show q = b.length - B from Nat.min_eq_right (by omega),
          List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [show b.drop q0 = (b.drop (b.length - B)).drop (q0 - (b.length - B)) by
          rw [List.drop_drop, show b.length - B + (q0 - (b.length - B)) = q0 by omega]]
        exact List.drop_sublist _ _
    have hle : lcsLength ((a.drop p).take B) ((b.drop q0).take B) ≤
        lcsLength a ((b.drop q).take B) := by
      obtain ⟨s, hs1, hs2, hl⟩ :=
        (isGreatest_lcsLength ((a.drop p).take B) ((b.drop q0).take B)).1
      exact hl ▸ length_le_lcsLength
        (hs1.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
        (hs2.trans hsubB)
    exact hle.trans (Finset.le_sup (f := fun q ↦ lcsLength a ((b.drop q).take B))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))))
  · refine Finset.sup_le fun q _ ↦ ?_
    have h0 := ((lcsBRLength_eq_iff a b B _).mp rfl).2 0 q
    rwa [List.drop_zero, List.take_of_length_le ha] at h0

/-! ## Short-String Exact Solver: `brSweepFixedACode` (`O(|a| * |b|)`) -/

/-- One sliding-window step `q → q + 1` in `brSweepFixedACode` (`brA = topBase`, `brB = posBase`,
`brC = L`, `brD = B`, `brE = q`, `brF = D(q)`, `brT0 = K - B`, updating `brAns`). -/
private def brSweepWinStepCode : Code .standard 30 :=
  .seq (ram[
      brT1 ← brE + brD; brT1 ← brA + brT1; brT1 ← *brT1;
      brT2 ← brC + brE ])
    (.seq (.branch (.lt brT1 brT2) (ram[ brT3 ← brZero ]) (ram[ brF ← brF + brOne ]))
      (.seq (ram[
          brT1 ← brB + brT2; brT1 ← *brT1;
          brE ← brE + brOne; brT3 ← brE + brD ])
        (.seq (.branch (.lt brT1 brT3) (ram[ brF ← brF - brOne ]) (ram[ brT4 ← brZero ]))
          (.seq (ram[ brT1 ← brD - brF ])
            (.branch (.lt brAns brT1) (ram[ brAns ← brT1 ]) (ram[ brT4 ← brZero ]))))))

/-- Exact `O(|a| * |b|)` solver for `LCS-BR` when `1 ≤ |a| ≤ B` and `1 ≤ |b|`:
takes `brSV = aBase`, `brSW = bBase`, `brLV = |a|`, `brLW = |b|`, `brBound = B`,
`brWork = workBase`, placing `lcsBRLength a b B` into `brAns`. -/
public def brSweepFixedACode : Code .standard 30 :=
  .seq (ram[
      brG ← brSV; brE ← brSW; brT6 ← brLV; brF ← brLW; brA ← brWork ])
    (.seq brSeaweedLastRowCode
      (.branch (.lt brBound brLW)
        (.seq (ram[
            brA ← brWork; brB ← brWork + brLW; brC ← brLV; brD ← brLW ])
          (.seq brInvPosCode
            (.seq (ram[ brA ← brWork; brB ← brLV; brC ← brBound ])
              (.seq brCountDeficitCode
                (.seq (ram[
                    brAns ← brBound - brG;
                    brA ← brWork; brB ← brWork + brLW;
                    brC ← brLV; brD ← brBound; brE ← #0; brF ← brG; brT0 ← brLW - brBound ])
                  (.loop (.lt brE brT0) brSweepWinStepCode))))))
        (.seq (ram[ brA ← brWork; brB ← brLV; brC ← brLW ])
          (.seq brCountDeficitCode
            (ram[ brAns ← brLW - brG ])))))

/-- Execution certificate for one sliding-window step `brSweepWinStepCode`. -/
private theorem exec_brSweepWinStep {topBase posBase B q ans width : ℕ}
    {a b : List ℕ} {x : Data 30}
    (hqlt : q < b.length - B) (hC : BrConstEnv x)
    (hA : x.regs brA = topBase) (hB : x.regs brB = posBase)
    (hL : x.regs brC = a.length) (hBnd : x.regs brD = B)
    (hE : x.regs brE = q) (hF : x.regs brF = seaweedDeficit a b a.length q (q + B))
    (hAns : x.regs brAns = ans)
    (hTop : ∀ j < b.length, x.mem (topBase + j) = seaweedTop a b a.length j)
    (hPos : ∀ z < a.length + b.length, x.mem (posBase + z) =
      invPosOf (seaweedTop a b a.length) b.length z)
    (hFit : Fits width (max (topBase + b.length) (posBase + a.length + b.length) + 4)) :
    ∃ y, ExecWithin width brSweepWinStepCode x y 22 ∧
      y.regs brE = q + 1 ∧
      y.regs brF = seaweedDeficit a b a.length (q + 1) (q + 1 + B) ∧
      y.regs brAns = max ans (lcsLength a ((b.drop (q + 1)).take B)) ∧
      y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, r ≠ brE → r ≠ brF → r ≠ brT1 → r ≠ brT2 → r ≠ brT3 → r ≠ brT4 →
        r ≠ brAns → y.regs r = x.regs r) := by
  set L := a.length; set K := b.length
  set t := seaweedTop a b L (q + B)
  set pos := invPosOf (seaweedTop a b L) K (L + q)
  have ht_lt : t < L + K := by
    have := ((seaweedTop_props a b L le_rfl).1 (q + B) (by omega)).2; omega
  have hpos_le : pos ≤ K := invPosOf_le _ K _
  have hcur_le : seaweedDeficit a b L q (q + B) ≤ K :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
  have hsr := seaweedDeficit_step_right a b L q (q + B)
  have hsl := seaweedDeficit_step_left (a := a) (b := b) (r := L) (j₁ := q) (j₂ := q + 1 + B)
    le_rfl (by omega)
  rw [show q + B + 1 = q + 1 + B by omega] at hsr
  have hFqB : Fits width (q + B) := hFit.of_le (by omega)
  have hFa : Fits width (topBase + (q + B)) := hFit.of_le (by omega)
  have hFt : Fits width t := hFit.of_le (by omega)
  have hFLq : Fits width (L + q) := hFit.of_le (by omega)
  let s1 : Data 30 := ((((x.set brT1 (q + B)).set brT1 (topBase + (q + B))).set brT1 t).set
    brT2 (L + q))
  have hs1 : ExecWithin (B := .standard) width (ram[
      brT1 ← brE + brD; brT1 ← brA + brT1; brT1 ← *brT1; brT2 ← brC + brE ]) x s1 4 := by
    wram_exec [hE, hBnd, hA, hTop (q + B) (by omega), hL]
  have hFF1 : Fits width (seaweedDeficit a b L q (q + B) + 1) := hFit.of_le (by omega)
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width
      (.branch (.lt brT1 brT2) (ram[ brT3 ← brZero ]) (ram[ brF ← brF + brOne ])) s1 s2 3 ∧
      s2.regs brF = seaweedDeficit a b L q (q + 1 + B) ∧ s2.regs brT2 = L + q ∧
      s2.mem = x.mem ∧ BrConstEnv s2 ∧
      (∀ r : Fin 30, r ≠ brF → r ≠ brT1 → r ≠ brT2 → r ≠ brT3 → s2.regs r = x.regs r) := by
    have hs1Keep : ∀ r : Fin 30, r ≠ brT1 → r ≠ brT2 → s1.regs r = x.regs r := fun r h1 h2 ↦ by
      simp only [s1, Data.set, Function.update_of_ne h2, Function.update_of_ne h1]
    by_cases hlt : t < L + q
    · have hc : (Cond.lt brT1 brT2).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT1 = t from rfl, show s1.regs brT2 = L + q from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brT3 0
      have hst : ExecWithin (B := .standard) width (ram[ brT3 ← brZero ]) s1 s2 1 := by
        wram_exec [show s1.regs brZero = 0 from hC.hzero]
      refine ⟨s2, (ExecWithin.branch_pos hc hst).mono (by omega),
        by change x.regs brF = _; rw [hF, hsr, ite_eq_right (by omega : ¬a.length + q ≤ t),
             Nat.add_zero], rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r _ h1 h2 h3 ↦ by
          simp only [s2, Data.set, Function.update_of_ne h3]; exact hs1Keep r h1 h2⟩
    · have hc : ¬(Cond.lt brT1 brT2).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT1 = t from rfl, show s1.regs brT2 = L + q from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brF (seaweedDeficit a b L q (q + B) + 1)
      have hst : ExecWithin (B := .standard) width (ram[ brF ← brF + brOne ]) s1 s2 1 := by
        wram_exec [show s1.regs brF = seaweedDeficit a b L q (q + B) from hF,
          show s1.regs brOne = 1 from hC.hone]
      refine ⟨s2, (ExecWithin.branch_neg hc hst).mono (by omega),
        by change seaweedDeficit a b L q (q + B) + 1 = _
           rw [hsr, ite_eq_left (by omega : a.length + q ≤ t)], rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hFne h1 h2 _ ↦ by
          simp only [s2, Data.set, Function.update_of_ne hFne]; exact hs1Keep r h1 h2⟩
  obtain ⟨s2, hs2, hs2F, hs2T2, hs2mem, hs2C, hs2Keep⟩ := hs2_ex
  have hFpa : Fits width (posBase + (L + q)) := hFit.of_le (by omega)
  have hFpos : Fits width pos := hFit.of_le (by omega)
  have hFq1 : Fits width (q + 1) := hFit.of_le (by omega)
  have hFq1B : Fits width (q + 1 + B) := hFit.of_le (by omega)
  let s3 : Data 30 := ((((s2.set brT1 (posBase + (L + q))).set brT1 pos).set brE (q + 1)).set
    brT3 (q + 1 + B))
  have hs3 : ExecWithin (B := .standard) width (ram[
      brT1 ← brB + brT2; brT1 ← *brT1; brE ← brE + brOne; brT3 ← brE + brD ]) s2 s3 4 := by
    wram_exec [hs2Keep brB (by decide) (by decide) (by decide) (by decide), hB, hs2T2, hs2mem,
      hPos (L + q) (by omega), hs2Keep brE (by decide) (by decide) (by decide) (by decide), hE,
      hs2C.hone, hs2Keep brD (by decide) (by decide) (by decide) (by decide), hBnd]
  have hFcur2 : Fits width (seaweedDeficit a b L q (q + 1 + B) - 1) :=
    hFit.of_le (by
      have hcard : seaweedDeficit a b L q (q + 1 + B) ≤ q + 1 + B :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      omega)
  have hs4_ex : ∃ s4, ExecWithin (B := .standard) width
      (.branch (.lt brT1 brT3) (ram[ brF ← brF - brOne ]) (ram[ brT4 ← brZero ])) s3 s4 3 ∧
      s4.regs brF = seaweedDeficit a b L (q + 1) (q + 1 + B) ∧ s4.regs brE = q + 1 ∧
      s4.mem = x.mem ∧ BrConstEnv s4 ∧
      (∀ r : Fin 30, r ≠ brE → r ≠ brF → r ≠ brT1 → r ≠ brT2 → r ≠ brT3 → r ≠ brT4 →
        s4.regs r = x.regs r) := by
    have hs3Keep : ∀ r : Fin 30, r ≠ brE → r ≠ brF → r ≠ brT1 → r ≠ brT2 → r ≠ brT3 →
        s3.regs r = x.regs r := fun r hEne hFne h1 h2 h3 ↦ by
      simp only [s3, Data.set, Function.update_of_ne h3, Function.update_of_ne hEne,
        Function.update_of_ne h1]
      exact hs2Keep r hFne h1 h2 h3
    by_cases hlt : pos < q + 1 + B
    · have hc : (Cond.lt brT1 brT3).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT1 = pos from rfl,
          show s3.regs brT3 = q + 1 + B from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brF (seaweedDeficit a b L q (q + 1 + B) - 1)
      have hst : ExecWithin (B := .standard) width (ram[ brF ← brF - brOne ]) s3 s4 1 := by
        wram_exec [show s3.regs brF = seaweedDeficit a b L q (q + 1 + B) from hs2F,
          show s3.regs brOne = 1 from hs2C.hone]
      refine ⟨s4, (ExecWithin.branch_pos hc hst).mono (by omega),
        by change seaweedDeficit a b L q (q + 1 + B) - 1 = _
           rw [hsl, ite_eq_left hlt]; omega, rfl, hs2mem, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩,
        fun r hEne hFne h1 h2 h3 _ ↦ by
          simp only [s4, Data.set, Function.update_of_ne hFne]; exact hs3Keep r hEne hFne h1 h2 h3⟩
    · have hc : ¬(Cond.lt brT1 brT3).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT1 = pos from rfl,
          show s3.regs brT3 = q + 1 + B from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brT4 0
      have hst : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s3 s4 1 := by
        wram_exec [show s3.regs brZero = 0 from hs2C.hzero]
      refine ⟨s4, (ExecWithin.branch_neg hc hst).mono (by omega),
        by change s2.regs brF = _; rw [hs2F, hsl, ite_eq_right hlt, Nat.add_zero], rfl, hs2mem,
        ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hEne hFne h1 h2 h3 h4 ↦ by
          simp only [s4, Data.set, Function.update_of_ne h4]; exact hs3Keep r hEne hFne h1 h2 h3⟩
  obtain ⟨s4, hs4, hs4F, hs4E, hs4mem, hs4C, hs4Keep⟩ := hs4_ex
  have hlcs_eq : lcsLength a ((b.drop (q + 1)).take B) =
      B - seaweedDeficit a b L (q + 1) (q + 1 + B) := by
    have h := lcsLength_add_seaweedDeficit (a := a) (b := b) (r := L) (j₁ := q + 1)
      (j₂ := q + 1 + B) le_rfl (by omega) (by omega)
    rw [List.take_length, show q + 1 + B - (q + 1) = B by omega] at h; omega
  have hFBsub : Fits width (B - seaweedDeficit a b L (q + 1) (q + 1 + B)) := hFit.of_le (by omega)
  let s5 : Data 30 := s4.set brT1 (B - seaweedDeficit a b L (q + 1) (q + 1 + B))
  have hs5 : ExecWithin (B := .standard) width (ram[ brT1 ← brD - brF ]) s4 s5 1 := by
    wram_exec [hs4Keep brD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hBnd, hs4F]
  have hs5Ans : s5.regs brAns = ans :=
    (hs4Keep brAns (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hAns
  have hs6_ex : ∃ y, ExecWithin (B := .standard) width
      (.branch (.lt brAns brT1) (ram[ brAns ← brT1 ]) (ram[ brT4 ← brZero ])) s5 y 3 ∧
      y.regs brE = q + 1 ∧ y.regs brF = seaweedDeficit a b L (q + 1) (q + 1 + B) ∧
      y.regs brAns = max ans (lcsLength a ((b.drop (q + 1)).take B)) ∧
      y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, r ≠ brE → r ≠ brF → r ≠ brT1 → r ≠ brT2 → r ≠ brT3 → r ≠ brT4 →
        r ≠ brAns → y.regs r = x.regs r) := by
    by_cases hlt : ans < B - seaweedDeficit a b L (q + 1) (q + 1 + B)
    · have hc : (Cond.lt brAns brT1).Holds s5 := by
        rw [Cond.holds_lt, hs5Ans,
          show s5.regs brT1 = B - seaweedDeficit a b L (q + 1) (q + 1 + B) from rfl]
        exact hlt
      let y : Data 30 := s5.set brAns (B - seaweedDeficit a b L (q + 1) (q + 1 + B))
      have hst : ExecWithin (B := .standard) width (ram[ brAns ← brT1 ]) s5 y 1 := by
        wram_exec [show s5.regs brT1 = B - seaweedDeficit a b L (q + 1) (q + 1 + B) from rfl]
      refine ⟨y, (ExecWithin.branch_pos hc hst).mono (by omega), hs4E, hs4F,
        by simp [y, hlcs_eq, max_eq_right (Nat.le_of_lt hlt)], hs4mem,
        ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, fun r hEne hFne h1 h2 h3 h4 hAne ↦ by
          simp only [y, s5, Data.set, Function.update_of_ne hAne, Function.update_of_ne h1]
          exact hs4Keep r hEne hFne h1 h2 h3 h4⟩
    · have hc : ¬(Cond.lt brAns brT1).Holds s5 := by
        rw [Cond.holds_lt, hs5Ans, show s5.regs brT1 = _ from rfl]; exact hlt
      let y : Data 30 := s5.set brT4 0
      have hst : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s5 y 1 := by
        wram_exec [show s5.regs brZero = 0 from hs4C.hzero]
      refine ⟨y, (ExecWithin.branch_neg hc hst).mono (by omega), hs4E, hs4F,
        by simp [y, hs5Ans, hlcs_eq, max_eq_left (Nat.le_of_not_lt hlt)], hs4mem,
        ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, fun r hEne hFne h1 h2 h3 h4 _ ↦ by
          simp only [y, s5, Data.set, Function.update_of_ne h4, Function.update_of_ne h1]
          exact hs4Keep r hEne hFne h1 h2 h3 h4⟩
  obtain ⟨y, hy, hyE, hyF, hyAns, hymem, hyC, hyKeep⟩ := hs6_ex
  exact ⟨y, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hy))))).mono (by omega),
    hyE, hyF, hyAns, hymem, hyC, hyKeep⟩

/-- Exact `O(|a| * |b|)` execution certificate for `brSweepFixedACode` (`1 ≤ |a| ≤ B`, `1 ≤ |b|`).
-/
public theorem exec_brSweepFixedA {aBase bBase workBase B width : ℕ}
    {a b : List ℕ} {x : Data 30}
    (ha1 : 1 ≤ a.length) (hb1 : 1 ≤ b.length) (haB : a.length ≤ B)
    (hC : BrConstEnv x)
    (hSV : x.regs brSV = aBase) (hSW : x.regs brSW = bBase)
    (hLV : x.regs brLV = a.length) (hLW : x.regs brLW = b.length)
    (hBnd : x.regs brBound = B) (hW : x.regs brWork = workBase)
    (hMemA : ∀ i (hi : i < a.length), x.mem (aBase + i) = a[i]'hi)
    (hMemB : ∀ j (hj : j < b.length), x.mem (bBase + j) = b[j]'hj)
    (hDisjA : aBase + a.length ≤ workBase) (hDisjB : bBase + b.length ≤ workBase)
    (hFitA : ∀ c ∈ a, Fits width c) (hFitB : ∀ c ∈ b, Fits width c)
    (hFit : Fits width (workBase + 2 * b.length + a.length + 16)) :
    ∃ y, ExecWithin width brSweepFixedACode x y
        (16 * (a.length * b.length) + 18 * a.length + 50 * b.length + 50) ∧
      y.regs brAns = lcsBRLength a b B := by
  set L := a.length; set K := b.length
  let s0 : Data 30 := (((((x.set brG aBase).set brE bBase).set brT6 L).set brF K).set brA workBase)
  have hs0 : ExecWithin (B := .standard) width
      (ram[ brG ← brSV; brE ← brSW; brT6 ← brLV; brF ← brLW; brA ← brWork ]) x s0 5 := by
    wram_exec [hSV, hSW, hLV, hLW, hW]
  have hs0Keep : ∀ r : Fin 30, 18 ≤ r.1 → s0.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s0]; repeat rw [sw_set_hi hr (by decide)]
  obtain ⟨s1, hs1, hs1top, _, hs1Mod, hs1C, hs1Keep⟩ := exec_brSeaweedLastRow (x := s0)
    (a := a) (b := b) ⟨hC.hzero, hC.hone, hC.htwo⟩
    (show s0.regs brG = aBase from rfl) (show s0.regs brE = bBase from rfl)
    (show s0.regs brT6 = L from rfl) (show s0.regs brF = K from rfl)
    (show s0.regs brA = workBase from rfl) hMemA hMemB
    (Or.inl hDisjA) (Or.inl hDisjB) (hFit.of_le (by omega)) hFitA hFitB
  have hs1Keep' : ∀ r : Fin 30, 18 ≤ r.1 → s1.regs r = x.regs r := fun r hr ↦
    (hs1Keep r hr).trans (hs0Keep r hr)
  by_cases hBK : B < K
  · have hc : (Cond.lt brBound brLW).Holds s1 := by
      rw [Cond.holds_lt, hs1Keep' brBound (by decide), hBnd, hs1Keep' brLW (by decide), hLW]
      exact hBK
    have hFwK : Fits width (workBase + K) := hFit.of_le (by omega)
    let s2 : Data 30 := ((((s1.set brA workBase).set brB (workBase + K)).set brC L).set brD K)
    have hs2 : ExecWithin (B := .standard) width
        (ram[ brA ← brWork; brB ← brWork + brLW; brC ← brLV; brD ← brLW ]) s1 s2 4 := by
      wram_exec [hs1Keep' brWork (by decide), hW, hs1Keep' brLW (by decide), hLW,
        hs1Keep' brLV (by decide), hLV]
    have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
      dsimp only [s2]
      repeat rw [sw_set_hi hr (by decide)]
      exact hs1Keep' r hr
    have hprops := seaweedTop_props a b L le_rfl
    obtain ⟨s3, hs3, hs3pos, hs3Mod, hs3C, hs3Keep⟩ := exec_brInvPos (x := s2)
      (top := seaweedTop a b L) ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩
      (show s2.regs brA = workBase from rfl) (show s2.regs brB = workBase + K from rfl)
      (show s2.regs brC = L from rfl) (show s2.regs brD = K from rfl)
      hs1top (fun j hj ↦ by have := (hprops.1 j hj).2; omega) hprops.2 (Or.inl le_rfl)
      (hFit.of_le (by omega))
    have hs3Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦
      (hs3Keep r (Or.inr hr)).trans (hs2Keep r hr)
    have hs3top : ∀ j < K, s3.mem (workBase + j) = seaweedTop a b L j := fun j hj ↦
      (hs3Mod _ (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans (hs1top j hj)
    let s4 : Data 30 := (((s3.set brA workBase).set brB L).set brC B)
    have hs4 : ExecWithin (B := .standard) width
        (ram[ brA ← brWork; brB ← brLV; brC ← brBound ]) s3 s4 3 := by
      wram_exec [hs3Keep18 brWork (by decide), hW, hs3Keep18 brLV (by decide), hLV,
        hs3Keep18 brBound (by decide), hBnd]
    have hs4Keep : ∀ r : Fin 30, 18 ≤ r.1 → s4.regs r = x.regs r := fun r hr ↦ by
      dsimp only [s4]
      repeat rw [sw_set_hi hr (by decide)]
      exact hs3Keep18 r hr
    obtain ⟨s5, hs5, hs5G, hs5mem, hs5C, hs5Keep⟩ := exec_brCountDeficit (x := s4)
      (top := seaweedTop a b L) ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩
      (show s4.regs brA = workBase from rfl) (show s4.regs brB = L from rfl)
      (show s4.regs brC = B from rfl)
      (fun j hj ↦ hs3top j (by omega)) (hFit.of_le (by omega))
      (fun j hj ↦ hFit.of_le (by have := (hprops.1 j (by omega)).2; omega))
    have hs5Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s5.regs r = x.regs r := fun r hr ↦
      (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
    set D0 := seaweedDeficit a b L 0 B
    have hD0_eq : s5.regs brG = D0 := by rw [hs5G]; rfl
    have hlcs0 : lcsLength a ((b.drop 0).take B) = B - D0 := by
      have h := lcsLength_add_seaweedDeficit (a := a) (b := b) (r := L) (j₁ := 0) (j₂ := B)
        le_rfl (Nat.zero_le B) (by omega)
      rw [List.take_length, Nat.sub_zero] at h; omega
    have hF_BD0 : Fits width (B - D0) := hFit.of_le (by omega)
    have hF_KB : Fits width (K - B) := hFit.of_le (by omega)
    let s6 : Data 30 := ((((((((s5.set brAns (B - D0)).set brA workBase).set brB
      (workBase + K)).set brC L).set brD B).set brE 0).set brF D0).set brT0 (K - B))
    have hs6 : ExecWithin (B := .standard) width (ram[
        brAns ← brBound - brG; brA ← brWork; brB ← brWork + brLW;
        brC ← brLV; brD ← brBound; brE ← #0; brF ← brG; brT0 ← brLW - brBound ]) s5 s6 8 := by
      wram_exec [hs5Keep18 brBound (by decide), hBnd, hD0_eq, hs5Keep18 brWork (by decide), hW,
        hs5Keep18 brLW (by decide), hLW, hs5Keep18 brLV (by decide), hLV]
    let WInv (s : Data 30) : Prop :=
      ∃ q ≤ K - B, s.regs brE = q ∧ s.regs brF = seaweedDeficit a b L q (q + B) ∧
        s.regs brAns = (Finset.range (q + 1)).sup (fun u ↦ lcsLength a ((b.drop u).take B)) ∧
        s.mem = s3.mem ∧ BrConstEnv s ∧
        s.regs brA = workBase ∧ s.regs brB = workBase + K ∧
        s.regs brC = L ∧ s.regs brD = B ∧ s.regs brT0 = K - B
    let WPhi (s : Data 30) : ℕ := (K - B - s.regs brE) * 24
    have hW0 : WInv s6 := ⟨0, Nat.zero_le _, rfl, by simp [s6, D0],
      by change B - D0 = _; rw [Finset.range_one, Finset.sup_singleton, hlcs0], hs5mem,
      ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨y, hy, ⟨qEnd, _, hyE, _, hyAns, _, _, _, _, _, _, hyT0⟩, hstop⟩ :=
      ExecWithin.loop_potential (w := width) (cond := .lt brE brT0)
        (body := brSweepWinStepCode) WInv WPhi
        (fun s ⟨q, hqle, hsE, hsF, hsAns, hsmem, hsC, hsA, hsB, hsCreg, hsD, hsT0⟩ hcw ↦ by
          have hqlt : q < K - B := by rw [Cond.holds_lt, hsE, hsT0] at hcw; exact hcw
          obtain ⟨s', hs', hs'E, hs'F, hs'Ans, hs'mem, hs'C, hs'Keep⟩ :=
            exec_brSweepWinStep (a := a) (b := b) hqlt hsC hsA hsB hsCreg hsD hsE hsF hsAns
              (hsmem.symm ▸ hs3top) (hsmem.symm ▸ hs3pos) (hFit.of_le (by omega))
          have hs'Ans' : s'.regs brAns =
              (Finset.range (q + 1 + 1)).sup (fun u ↦ lcsLength a ((b.drop u).take B)) := by
            rw [hs'Ans]; symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
          exact ⟨s', 22, hs', ⟨q + 1, hqlt, hs'E, hs'F, hs'Ans', hs'mem.trans hsmem, hs'C,
            (hs'Keep brA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hsA,
            (hs'Keep brB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hsB,
            (hs'Keep brC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hsCreg,
            (hs'Keep brD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hsD,
            (hs'Keep brT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hsT0⟩, by
            dsimp only [WPhi]; rw [hsE, hs'E]; clear * - hqlt; omega⟩) hW0
    have hqEndEq : qEnd = K - B := by rw [Cond.holds_lt, hyE, hyT0] at hstop; omega
    rw [hqEndEq] at hyAns
    have hExec : ExecWithin width brSweepFixedACode x y
        (5 + ((L * (16 * K + 13) + 6 * K + 10) +
          ((4 + ((5 * (L + K) + 7 * K + 8) + (3 + ((8 * B + 4) + (8 + (WPhi s6 + 2)))))) + 1))) :=
      hs0.seq (hs1.seq (ExecWithin.branch_pos hc
        (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hy)))))))
    have hT : 5 + ((L * (16 * K + 13) + 6 * K + 10) +
        ((4 + ((5 * (L + K) + 7 * K + 8) + (3 + ((8 * B + 4) + (8 + (WPhi s6 + 2)))))) + 1)) ≤
        16 * (L * K) + 18 * L + 50 * K + 50 := by
      dsimp only [WPhi]; rw [show s6.regs brE = 0 from rfl, Nat.sub_zero]
      have h1 : L * (16 * K + 13) = 16 * (L * K) + 13 * L := by ring
      clear * - h1 hBK; omega
    exact ⟨y, hExec.mono hT, hyAns.trans (lcsBRLength_eq_sup_fixed_left haB (by omega)).symm⟩
  · have hc : ¬(Cond.lt brBound brLW).Holds s1 := by
      rw [Cond.holds_lt, hs1Keep' brBound (by decide), hBnd, hs1Keep' brLW (by decide), hLW]
      exact hBK
    let s2 : Data 30 := (((s1.set brA workBase).set brB L).set brC K)
    have hs2 : ExecWithin (B := .standard) width
        (ram[ brA ← brWork; brB ← brLV; brC ← brLW ]) s1 s2 3 := by
      wram_exec [hs1Keep' brWork (by decide), hW, hs1Keep' brLV (by decide), hLV,
        hs1Keep' brLW (by decide), hLW]
    have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
      dsimp only [s2]
      repeat rw [sw_set_hi hr (by decide)]
      exact hs1Keep' r hr
    have hprops := seaweedTop_props a b L le_rfl
    obtain ⟨s3, hs3, hs3G, _, _, hs3Keep⟩ := exec_brCountDeficit (x := s2)
      (top := seaweedTop a b L) ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩
      (show s2.regs brA = workBase from rfl) (show s2.regs brB = L from rfl)
      (show s2.regs brC = K from rfl) hs1top
      (hFit.of_le (by omega)) (fun j hj ↦ hFit.of_le (by have := (hprops.1 j hj).2; omega))
    have hs3Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦
      (hs3Keep r (Or.inr hr)).trans (hs2Keep r hr)
    have hFKsub : Fits width (K - seaweedDeficit a b L 0 K) := hFit.of_le (by omega)
    let y : Data 30 := s3.set brAns (K - seaweedDeficit a b L 0 K)
    have hs4 : ExecWithin (B := .standard) width (ram[ brAns ← brLW - brG ]) s3 y 1 := by
      have hG' : s3.regs brG = seaweedDeficit a b L 0 K := by rw [hs3G]; rfl
      wram_exec [hs3Keep18 brLW (by decide), hLW, hG']
    have hlcs_eq : K - seaweedDeficit a b L 0 K = lcsBRLength a b B := by
      have h := lcsLength_add_seaweedDeficit (a := a) (b := b) (r := L) (j₁ := 0) (j₂ := K)
        le_rfl (Nat.zero_le K) le_rfl
      rw [List.take_length, List.drop_zero, Nat.sub_zero, List.take_length] at h
      rw [lcsBRLength_eq_lcsLength_of_le haB (by omega)]; omega
    have hExec : ExecWithin width brSweepFixedACode x y
        (5 + ((L * (16 * K + 13) + 6 * K + 10) + ((3 + ((8 * K + 4) + 1)) + 2))) :=
      hs0.seq (hs1.seq (ExecWithin.branch_neg hc (hs2.seq (hs3.seq hs4))))
    have hT : 5 + ((L * (16 * K + 13) + 6 * K + 10) + ((3 + ((8 * K + 4) + 1)) + 2)) ≤
        16 * (L * K) + 18 * L + 50 * K + 50 := by
      have h1 : L * (16 * K + 13) = 16 * (L * K) + 13 * L := by ring
      clear * - h1; omega
    exact ⟨y, hExec.mono hT, hlcs_eq⟩

/-! ## `O(N)` `1/3`-Approximation Word-RAM Program (`main.tex:531-533`) -/

/-- One disjoint-block pair step `(sV, sW)` of `lcsBRApproxCode`: computes
`lcsLength (v[sV..sV+L_v)) (w[sW..sW+L_w))` via `brSeaweedLastRowCode` + `brCountDeficitCode`
and updates `brAns`. -/
private def brApproxPairCode : Code .standard 30 :=
  .seq (ram[ brLW ← brN - brSW ])
    (.seq (.branch (.lt brBound brLW) (ram[ brLW ← brBound ]) (ram[ brT0 ← brZero ]))
      (.seq (ram[
          brG ← brVBase + brSV; brE ← brWBase + brSW;
          brT6 ← brLV; brF ← brLW; brA ← brWork ])
        (.seq brSeaweedLastRowCode
          (.seq (ram[ brA ← brWork; brB ← brLV; brC ← brLW ])
            (.seq brCountDeficitCode
              (.seq (ram[ brT1 ← brLW - brG ])
                (.seq (.branch (.lt brAns brT1) (ram[ brAns ← brT1 ]) (ram[ brT0 ← brZero ]))
                  (ram[ brSW ← brSW + brBound ]))))))))

/-- One outer-row step `i` of `lcsBRApproxCode`: computes `L_v = min(B, m - sV)`, sweeps all
disjoint `B`-blocks `j` of `w` via `brApproxPairCode`, and advances `sV ← sV + B`. -/
private def brApproxRowCode : Code .standard 30 :=
  .seq (ram[ brLV ← brM - brSV ])
    (.seq (.branch (.lt brBound brLV) (ram[ brLV ← brBound ]) (ram[ brT0 ← brZero ]))
      (.seq (ram[ brSW ← #0 ])
        (.seq (.loop (.lt brSW brN) brApproxPairCode)
          (ram[ brSV ← brSV + brBound ]))))

/-- Structured Word-RAM code for the `O(N)` `1/3`-approximation algorithm for `LCS-BR`
(`main.tex:531-533`). -/
private def lcsBRApproxCode : Code .standard 30 :=
  .seq (ram[
      brZero ← #0; brOne ← #1; brTwo ← #2;
      brM ← *brOne; brN ← *brTwo; brT0 ← #3; brBound ← *brT0; brAns ← #0 ])
    (.branch (.lt brZero brBound)
      (.branch (.lt brZero brM)
        (.branch (.lt brZero brN)
          (.seq (ram[
              brVBase ← #4; brWBase ← brVBase + brM;
              brWork ← brWBase + brN; brSV ← #0 ])
            (.loop (.lt brSV brM) brApproxRowCode))
          (ram[ brT0 ← brZero ]))
        (ram[ brT0 ← brZero ]))
      (ram[ brT0 ← brZero ]))

/-- Standard-basis Word-RAM program implementing the `O(N)` `1/3`-approximation algorithm for
`LCS-BR` (`main.tex:531-533`). -/
public def lcsBRApproxProgram : Program .standard 30 :=
  lcsBRApproxCode.program brAns

/-- Execution certificate for one disjoint-block pair `(i, j)` in `brApproxPairCode`. -/
private theorem exec_brApproxPair {I : LCSBRInstance} {i j ans width : ℕ} {x : Data 30}
    (hB1 : 1 ≤ I.B) (hi : i * I.B < I.v.length) (hj : j * I.B < I.w.length)
    (hC : BrConstEnv x)
    (hVB : x.regs brVBase = 4) (hWB : x.regs brWBase = 4 + I.v.length)
    (hM : x.regs brM = I.v.length) (hN : x.regs brN = I.w.length)
    (hBnd : x.regs brBound = I.B) (hW : x.regs brWork = 4 + I.v.length + I.w.length)
    (hSV : x.regs brSV = i * I.B) (hSW : x.regs brSW = j * I.B)
    (hLV : x.regs brLV = (brDisjointBlock I.v I.B i).length)
    (hAns : x.regs brAns = ans)
    (hMemV : ∀ k (hk : k < I.v.length), x.mem (4 + k) = I.v[k]'hk)
    (hMemW : ∀ k (hk : k < I.w.length), x.mem (4 + I.v.length + k) = I.w[k]'hk)
    (hFit : I.FitsWidth width) :
    let vBlk := brDisjointBlock I.v I.B i
    let wBlk := brDisjointBlock I.w I.B j
    ∃ y, ExecWithin width brApproxPairCode x y
        (vBlk.length * (16 * wBlk.length + 13) + 14 * wBlk.length + 34) ∧
      y.regs brSW = (j + 1) * I.B ∧
      y.regs brAns = max ans (lcsLength vBlk wBlk) ∧
      Modifies (Block.mk (4 + I.v.length + I.w.length) wBlk.length).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brSW → r ≠ brLW → r ≠ brAns → y.regs r = x.regs r) := by
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  set vBlk := brDisjointBlock I.v B i; set wBlk := brDisjointBlock I.w B j
  have hvLen : vBlk.length = min B (m - i * B) := by
    simp only [vBlk, brDisjointBlock_eq]; rw [List.length_take, List.length_drop]
  have hwLen : wBlk.length = min B (n - j * B) := by
    simp only [wBlk, brDisjointBlock_eq]; rw [List.length_take, List.length_drop]
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hFrem : Fits width (n - j * B) := hFitTot.of_le (by unfold brTotalSize; omega)
  let s1 : Data 30 := x.set brLW (n - j * B)
  have hs1 : ExecWithin (B := .standard) width (ram[ brLW ← brN - brSW ]) x s1 1 := by
    wram_exec [hN, hSW]
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width
      (.branch (.lt brBound brLW) (ram[ brLW ← brBound ]) (ram[ brT0 ← brZero ])) s1 s2 3 ∧
      s2.regs brLW = wBlk.length ∧ s2.mem = x.mem ∧ BrConstEnv s2 ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s2.regs r = x.regs r) := by
    by_cases hlt : B < n - j * B
    · have hc : (Cond.lt brBound brLW).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brBound = B from hBnd, show s1.regs brLW =
          n - j * B from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brLW B
      have hst : ExecWithin (B := .standard) width (ram[ brLW ← brBound ]) s1 s2 1 := by
        wram_exec [show s1.regs brBound = B from hBnd]
      refine ⟨s2, (ExecWithin.branch_pos hc hst).mono (by omega),
        by rw [hwLen, Nat.min_eq_left (Nat.le_of_lt hlt)]; rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r _ hne ↦ by
          simp only [s2, s1, Data.set, Function.update_of_ne hne]⟩
    · have hc : ¬(Cond.lt brBound brLW).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brBound = B from hBnd, show s1.regs brLW =
          n - j * B from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brT0 0
      have hst : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s1 s2 1 := by
        wram_exec [show s1.regs brZero = 0 from hC.hzero]
      refine ⟨s2, (ExecWithin.branch_neg hc hst).mono (by omega),
        by rw [hwLen, Nat.min_eq_right (Nat.le_of_not_lt hlt)]; rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr hne ↦ by
          dsimp only [s2]; rw [sw_set_hi hr (by decide)]
          simp only [s1, Data.set, Function.update_of_ne hne]⟩
  obtain ⟨s2, hs2, hs2LW, hs2mem, hs2C, hs2Keep⟩ := hs2_ex
  have hFvb : Fits width (4 + i * B) := hFitTot.of_le (by unfold brTotalSize; omega)
  have hFwb : Fits width (4 + m + j * B) := hFitTot.of_le (by unfold brTotalSize; omega)
  let s3 : Data 30 := (((((s2.set brG (4 + i * B)).set brE (4 + m + j * B)).set brT6
    vBlk.length).set brF wBlk.length).set brA workBase)
  have hs3 : ExecWithin (B := .standard) width (ram[
      brG ← brVBase + brSV; brE ← brWBase + brSW;
      brT6 ← brLV; brF ← brLW; brA ← brWork ]) s2 s3 5 := by
    wram_exec [hs2Keep brVBase (by decide) (by decide), hVB,
      hs2Keep brSV (by decide) (by decide), hSV,
      hs2Keep brWBase (by decide) (by decide), hWB,
      hs2Keep brSW (by decide) (by decide), hSW,
      hs2Keep brLV (by decide) (by decide), hLV, hs2LW,
      hs2Keep brWork (by decide) (by decide), hW]
  have hs3Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s3.regs r = x.regs r := fun r hr hne ↦ by
    dsimp only [s3]
    repeat rw [sw_set_hi hr (by decide)]
    exact hs2Keep r hr hne
  have hFitV : ∀ c ∈ vBlk, Fits width c := fun c hc ↦
    I.fits_mem_v hFit c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  have hFitW : ∀ c ∈ wBlk, Fits width c := fun c hc ↦
    I.fits_mem_w hFit c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  have hv_le : i * B + vBlk.length ≤ m := by rw [hvLen]; omega
  have hw_le : j * B + wBlk.length ≤ n := by rw [hwLen]; omega
  obtain ⟨s4, hs4, hs4top, _, hs4Mod, hs4C, hs4Keep⟩ := exec_brSeaweedLastRow (x := s3)
    (a := vBlk) (b := wBlk) ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩
    (show s3.regs brG = 4 + i * B from rfl) (show s3.regs brE = 4 + m + j * B from rfl)
    (show s3.regs brT6 = vBlk.length from rfl) (show s3.regs brF = wBlk.length from rfl)
    (show s3.regs brA = workBase from rfl)
    (fun k hk ↦ by
      change s2.mem (4 + i * B + k) = _
      rw [hs2mem, Nat.add_assoc, hMemV (i * B + k) (by omega)]
      simp only [vBlk, brDisjointBlock_eq, List.getElem_take, List.getElem_drop])
    (fun k hk ↦ by
      change s2.mem (4 + m + j * B + k) = _
      rw [hs2mem, Nat.add_assoc, hMemW (j * B + k) (by omega)]
      simp only [wBlk, brDisjointBlock_eq, List.getElem_take, List.getElem_drop])
    (Or.inl (by unfold workBase; omega)) (Or.inl (by unfold workBase; omega))
    (hFitTot.of_le (by unfold workBase brTotalSize; omega)) hFitV hFitW
  have hs4Keep' : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s4.regs r = x.regs r := fun r hr hne ↦
    (hs4Keep r hr).trans (hs3Keep r hr hne)
  let s5 : Data 30 := (((s4.set brA workBase).set brB vBlk.length).set brC wBlk.length)
  have hs5 : ExecWithin (B := .standard) width
      (ram[ brA ← brWork; brB ← brLV; brC ← brLW ]) s4 s5 3 := by
    wram_exec [hs4Keep' brWork (by decide) (by decide), hW,
      hs4Keep' brLV (by decide) (by decide), hLV, hs4Keep brLW (by decide),
      show s3.regs brLW = wBlk.length from hs2LW]
  have hs5Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s5.regs r = x.regs r := fun r hr hne ↦ by
    dsimp only [s5]
    repeat rw [sw_set_hi hr (by decide)]
    exact hs4Keep' r hr hne
  have hprops := seaweedTop_props vBlk wBlk vBlk.length le_rfl
  obtain ⟨s6, hs6, hs6G, hs6mem, hs6C, hs6Keep⟩ := exec_brCountDeficit (x := s5)
    (top := seaweedTop vBlk wBlk vBlk.length) ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩
    (show s5.regs brA = workBase from rfl) (show s5.regs brB = vBlk.length from rfl)
    (show s5.regs brC = wBlk.length from rfl)
    hs4top (hFitTot.of_le (by unfold workBase brTotalSize; omega))
    (fun k hk ↦ hFitTot.of_le (by have := (hprops.1 k hk).2; unfold brTotalSize; omega))
  have hs6Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s6.regs r = x.regs r := fun r hr hne ↦
    (hs6Keep r (Or.inr hr)).trans (hs5Keep r hr hne)
  have hlcs_eq : wBlk.length - seaweedDeficit vBlk wBlk vBlk.length 0 wBlk.length =
      lcsLength vBlk wBlk := by
    have h := lcsLength_add_seaweedDeficit (a := vBlk) (b := wBlk) (r := vBlk.length)
      (j₁ := 0) (j₂ := wBlk.length) le_rfl (Nat.zero_le _) le_rfl
    rw [List.take_length, List.drop_zero, Nat.sub_zero, List.take_length] at h; omega
  have hFcand : Fits width (lcsLength vBlk wBlk) :=
    hFitTot.of_le (by rw [← hlcs_eq]; unfold brTotalSize; omega)
  let s7 : Data 30 := s6.set brT1 (lcsLength vBlk wBlk)
  have hs7 : ExecWithin (B := .standard) width (ram[ brT1 ← brLW - brG ]) s6 s7 1 := by
    have h6LW : s6.regs brLW = wBlk.length :=
      (hs6Keep brLW (Or.inr (by decide))).trans ((hs4Keep brLW (by decide)).trans hs2LW)
    have h6G : s6.regs brG = seaweedDeficit vBlk wBlk vBlk.length 0 wBlk.length := by
      rw [hs6G]; rfl
    wram_exec [h6LW, h6G, hlcs_eq]
  have hs7Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → s7.regs r = x.regs r := fun r hr hne ↦ by
    dsimp only [s7]; rw [sw_set_hi hr (by decide)]; exact hs6Keep18 r hr hne
  have hs8_ex : ∃ s8, ExecWithin (B := .standard) width
      (.branch (.lt brAns brT1) (ram[ brAns ← brT1 ]) (ram[ brT0 ← brZero ])) s7 s8 3 ∧
      s8.regs brAns = max ans (lcsLength vBlk wBlk) ∧ s8.mem = s4.mem ∧ BrConstEnv s8 ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLW → r ≠ brAns → s8.regs r = x.regs r) := by
    by_cases hlt : ans < lcsLength vBlk wBlk
    · have hc : (Cond.lt brAns brT1).Holds s7 := by
        rw [Cond.holds_lt, hs7Keep brAns (by decide) (by decide), hAns,
          show s7.regs brT1 = lcsLength vBlk wBlk from rfl]
        exact hlt
      let s8 : Data 30 := s7.set brAns (lcsLength vBlk wBlk)
      have hst : ExecWithin (B := .standard) width (ram[ brAns ← brT1 ]) s7 s8 1 := by
        wram_exec [show s7.regs brT1 = lcsLength vBlk wBlk from rfl]
      refine ⟨s8, (ExecWithin.branch_pos hc hst).mono (by omega),
        by simp [s8, max_eq_right (Nat.le_of_lt hlt)], hs6mem,
        ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩, fun r hr hne1 hne2 ↦ by
          simp only [s8, Data.set, Function.update_of_ne hne2]; exact hs7Keep r hr hne1⟩
    · have hc : ¬(Cond.lt brAns brT1).Holds s7 := by
        rw [Cond.holds_lt, hs7Keep brAns (by decide) (by decide), hAns,
          show s7.regs brT1 = lcsLength vBlk wBlk from rfl]
        exact hlt
      let s8 : Data 30 := s7.set brT0 0
      have hst : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s7 s8 1 := by
        wram_exec [show s7.regs brZero = 0 from hs6C.hzero]
      refine ⟨s8, (ExecWithin.branch_neg hc hst).mono (by omega),
        by rw [show s8.regs brAns = s7.regs brAns from rfl,
             hs7Keep brAns (by decide) (by decide), hAns, max_eq_left (Nat.le_of_not_lt hlt)],
        hs6mem, ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩, fun r hr hne1 _ ↦ by
          dsimp only [s8]; rw [sw_set_hi hr (by decide)]; exact hs7Keep r hr hne1⟩
  obtain ⟨s8, hs8, hs8Ans, hs8mem, hs8C, hs8Keep⟩ := hs8_ex
  have hFj1B : Fits width (j * B + B) := by
    by_cases hBn : B ≤ n
    · exact hFitTot.of_le (by unfold brTotalSize; omega)
    · have hj0 : j = 0 := by
        by_contra hne
        have : B ≤ j * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hne); omega
      subst hj0; simpa using I.fits_B hFit
  let y : Data 30 := s8.set brSW (j * B + B)
  have hs9 : ExecWithin (B := .standard) width (ram[ brSW ← brSW + brBound ]) s8 y 1 := by
    wram_exec [hs8Keep brSW (by decide) (by decide) (by decide), hSW,
      hs8Keep brBound (by decide) (by decide) (by decide), hBnd]
  have hExec : ExecWithin width brApproxPairCode x y
      (1 + (3 + (5 + ((vBlk.length * (16 * wBlk.length + 13) + 6 * wBlk.length + 10) +
        (3 + ((8 * wBlk.length + 4) + (1 + (3 + 1)))))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq hs9)))))))
  refine ⟨y, hExec.mono (by omega), by change j * B + B = (j + 1) * B; ring,
    hs8Ans, fun a ha ↦ (hs8mem ▸ hs4Mod a ha).trans (congrFun hs2mem a),
    ⟨hs8C.hzero, hs8C.hone, hs8C.htwo⟩, fun r hr hSWne hLWne hAne ↦ ?_⟩
  simp only [y, Data.set, Function.update_of_ne hSWne]
  exact hs8Keep r hr hLWne hAne

/-- Execution certificate for one outer row `i` (`brApproxRowCode`). -/
private theorem exec_brApproxRow {I : LCSBRInstance} {i ans width : ℕ} {s : Data 30}
    (hBpos : 0 < I.B) (hi : i * I.B < I.v.length) (hC : BrConstEnv s)
    (hsVB : s.regs brVBase = 4) (hsWB : s.regs brWBase = 4 + I.v.length)
    (hsM : s.regs brM = I.v.length) (hsN : s.regs brN = I.w.length)
    (hsBnd : s.regs brBound = I.B) (hsWk : s.regs brWork = 4 + I.v.length + I.w.length)
    (hsSV : s.regs brSV = i * I.B) (hsAns : s.regs brAns = ans)
    (hsV : ∀ k (hk : k < I.v.length), s.mem (4 + k) = I.v[k]'hk)
    (hsW : ∀ k (hk : k < I.w.length), s.mem (4 + I.v.length + k) = I.w[k]'hk)
    (hFit : I.FitsWidth width) :
    let vBlk := brDisjointBlock I.v I.B i
    ∃ se, ExecWithin width brApproxRowCode s se
        (I.w.length * (29 * vBlk.length + 50) + 8) ∧
      se.regs brSV = (i + 1) * I.B ∧
      se.regs brAns = max ans ((Finset.range (I.w.length / I.B + 1)).sup fun j ↦
        lcsLength vBlk (brDisjointBlock I.w I.B j)) ∧
      (∀ k (hk : k < I.v.length), se.mem (4 + k) = I.v[k]'hk) ∧
      (∀ k (hk : k < I.w.length), se.mem (4 + I.v.length + k) = I.w[k]'hk) ∧
      BrConstEnv se ∧ se.regs brVBase = 4 ∧ se.regs brWBase = 4 + I.v.length ∧
      se.regs brM = I.v.length ∧ se.regs brN = I.w.length ∧
      se.regs brBound = I.B ∧ se.regs brWork = 4 + I.v.length + I.w.length := by
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  set vBlk := brDisjointBlock I.v B i
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hFB : Fits width B := I.fits_B hFit
  have hvLen : vBlk.length = min B (m - i * B) := by
    simp only [vBlk, brDisjointBlock_eq]; rw [List.length_take, List.length_drop]
  have hFremV : Fits width (m - i * B) := hFitTot.of_le (by unfold brTotalSize; omega)
  let sa : Data 30 := s.set brLV (m - i * B)
  have hsa : ExecWithin (B := .standard) width (ram[ brLV ← brM - brSV ]) s sa 1 := by
    wram_exec [hsM, hsSV]
  have hsb_ex : ∃ sb, ExecWithin (B := .standard) width
      (.branch (.lt brBound brLV) (ram[ brLV ← brBound ]) (ram[ brT0 ← brZero ]))
      sa sb 3 ∧ sb.regs brLV = vBlk.length ∧ sb.mem = s.mem ∧ BrConstEnv sb ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brLV → sb.regs r = s.regs r) := by
    by_cases hlt : B < m - i * B
    · have hc : (Cond.lt brBound brLV).Holds sa := by
        rw [Cond.holds_lt, show sa.regs brBound = B from hsBnd,
          show sa.regs brLV = m - i * B from rfl]
        exact hlt
      let sb : Data 30 := sa.set brLV B
      have hst : ExecWithin (B := .standard) width (ram[ brLV ← brBound ]) sa sb 1 := by
        wram_exec [show sa.regs brBound = B from hsBnd]
      refine ⟨sb, (ExecWithin.branch_pos hc hst).mono (by omega),
        by rw [hvLen, Nat.min_eq_left (Nat.le_of_lt hlt)]; rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r _ hne ↦ by
          simp only [sb, sa, Data.set, Function.update_of_ne hne]⟩
    · have hc : ¬(Cond.lt brBound brLV).Holds sa := by
        rw [Cond.holds_lt, show sa.regs brBound = B from hsBnd,
          show sa.regs brLV = m - i * B from rfl]
        exact hlt
      let sb : Data 30 := sa.set brT0 0
      have hst : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) sa sb 1 := by
        wram_exec [show sa.regs brZero = 0 from hC.hzero]
      refine ⟨sb, (ExecWithin.branch_neg hc hst).mono (by omega),
        by rw [hvLen, Nat.min_eq_right (Nat.le_of_not_lt hlt)]; rfl, rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr hne ↦ by
          dsimp only [sb]; rw [sw_set_hi hr (by decide)]
          simp only [sa, Data.set, Function.update_of_ne hne]⟩
  obtain ⟨sb, hsb, hsbLV, hsbmem, hsbC, hsbKeep⟩ := hsb_ex
  let sc : Data 30 := sb.set brSW 0
  have hsc : ExecWithin (B := .standard) width (ram[ brSW ← #0 ]) sb sc 1 := by wram_exec
  let InInv (u : Data 30) : Prop :=
    ∃ j, u.regs brSW = j * B ∧
      u.regs brAns = max ans ((Finset.range j).sup fun c ↦
        lcsLength vBlk (brDisjointBlock I.w B c)) ∧
      (∀ k (hk : k < m), u.mem (4 + k) = I.v[k]'hk) ∧
      (∀ k (hk : k < n), u.mem (4 + m + k) = I.w[k]'hk) ∧
      BrConstEnv u ∧ u.regs brVBase = 4 ∧ u.regs brWBase = 4 + m ∧
      u.regs brM = m ∧ u.regs brN = n ∧ u.regs brBound = B ∧ u.regs brWork = workBase ∧
      u.regs brSV = i * B ∧ u.regs brLV = vBlk.length
  let InPhi (u : Data 30) : ℕ := (n - min (u.regs brSW) n) * (29 * vBlk.length + 50)
  have hIn0 : InInv sc := ⟨0, by simp [sc],
    by rw [show sc.regs brAns = sb.regs brAns from rfl,
         hsbKeep brAns (by decide) (by decide), hsAns, Finset.range_zero, Finset.sup_empty]
       exact (max_eq_left (Nat.zero_le _)).symm,
    hsbmem.symm ▸ hsV, hsbmem.symm ▸ hsW, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
    (hsbKeep brVBase (by decide) (by decide)).trans hsVB,
    (hsbKeep brWBase (by decide) (by decide)).trans hsWB,
    (hsbKeep brM (by decide) (by decide)).trans hsM,
    (hsbKeep brN (by decide) (by decide)).trans hsN,
    (hsbKeep brBound (by decide) (by decide)).trans hsBnd,
    (hsbKeep brWork (by decide) (by decide)).trans hsWk,
    (hsbKeep brSV (by decide) (by decide)).trans hsSV, hsbLV⟩
  obtain ⟨sd, hsd, ⟨jEnd, hsdSW, hsdAns, hsdV, hsdW, hsdC, hsdVB, hsdWB, hsdM, hsdN,
      hsdBnd, hsdWk, hsdSV, _⟩, hstopIn⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brSW brN)
      (body := brApproxPairCode) InInv InPhi
      (fun u ⟨j, huSW, huAns, huV, huW, huC, huVB, huWB, huM, huN, huBnd, huWk, huSV, huLV⟩
          hcin ↦ by
        have hj : j * B < n := by rw [Cond.holds_lt, huSW, huN] at hcin; exact hcin
        set wBlk := brDisjointBlock I.w B j
        have hwLen : wBlk.length = min B (n - j * B) := by
          simp only [wBlk, brDisjointBlock_eq]; rw [List.length_take, List.length_drop]
        have hwPos : 1 ≤ wBlk.length := by rw [hwLen]; omega
        obtain ⟨u', hu', hu'SW, hu'Ans, hu'Mod, hu'C, hu'Keep⟩ :=
          exec_brApproxPair hBpos hi hj huC huVB huWB huM huN huBnd huWk huSV huSW huLV
            huAns huV huW hFit
        have hu'Ans' : u'.regs brAns = max ans ((Finset.range (j + 1)).sup fun c ↦
            lcsLength vBlk (brDisjointBlock I.w B c)) := by
          rw [hu'Ans, max_assoc]; congr 1
          symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
        refine ⟨u', vBlk.length * (16 * wBlk.length + 13) + 14 * wBlk.length + 34, hu',
          ⟨j + 1, hu'SW, hu'Ans',
           fun k hk ↦ (hu'Mod _ (by
             simp only [Block.mem_footprint, Block.Owns]; omega)).trans (huV k hk),
           fun k hk ↦ (hu'Mod _ (by
             simp only [Block.mem_footprint, Block.Owns]; omega)).trans (huW k hk),
           hu'C,
           (hu'Keep brVBase (by decide) (by decide) (by decide) (by decide)).trans huVB,
           (hu'Keep brWBase (by decide) (by decide) (by decide) (by decide)).trans huWB,
           (hu'Keep brM (by decide) (by decide) (by decide) (by decide)).trans huM,
           (hu'Keep brN (by decide) (by decide) (by decide) (by decide)).trans huN,
           (hu'Keep brBound (by decide) (by decide) (by decide) (by decide)).trans huBnd,
           (hu'Keep brWork (by decide) (by decide) (by decide) (by decide)).trans huWk,
           (hu'Keep brSV (by decide) (by decide) (by decide) (by decide)).trans huSV,
           (hu'Keep brLV (by decide) (by decide) (by decide) (by decide)).trans huLV⟩, by
          dsimp only [InPhi]; rw [huSW, hu'SW, Nat.min_eq_left (Nat.le_of_lt hj)]
          have hdrop : n - j * B = (n - min ((j + 1) * B) n) + wBlk.length := by
            rw [hwLen, show (j + 1) * B = j * B + B by ring]; clear * - hj; omega
          rw [hdrop, Nat.add_mul (n - min ((j + 1) * B) n) wBlk.length]
          have h13 : 13 * vBlk.length ≤ 13 * (vBlk.length * wBlk.length) :=
            Nat.mul_le_mul_left 13 (Nat.le_mul_of_pos_right _ hwPos)
          have h36 : 36 ≤ 36 * wBlk.length := Nat.le_mul_of_pos_right 36 hwPos
          have hmul1 : vBlk.length * (16 * wBlk.length + 13) =
              16 * (vBlk.length * wBlk.length) + 13 * vBlk.length := by ring
          have hmul2 : wBlk.length * (29 * vBlk.length + 50) =
              29 * (vBlk.length * wBlk.length) + 50 * wBlk.length := by ring
          dsimp only [B] at *
          clear * - h13 h36 hmul1 hmul2; omega⟩) hIn0
  have hjEndGe : n ≤ jEnd * B := by rw [Cond.holds_lt, hsdSW, hsdN] at hstopIn; omega
  have hRowEq : (Finset.range jEnd).sup (fun c ↦ lcsLength vBlk (brDisjointBlock I.w B c)) =
      (Finset.range (n / B + 1)).sup (fun c ↦ lcsLength vBlk (brDisjointBlock I.w B c)) := by
    apply le_antisymm
    · refine Finset.sup_le fun c hc ↦ ?_
      by_cases hcn' : c ≤ n / B
      · exact Finset.le_sup (f := fun j ↦ lcsLength vBlk (brDisjointBlock I.w B j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hcn'))
      · have hnil : brDisjointBlock I.w B c = [] := by
          simp only [brDisjointBlock_eq]
          have hge : n ≤ c * B := by
            have h1 := Nat.mul_le_mul_right B (show n / B + 1 ≤ c by omega)
            have h2 := Nat.div_add_mod n B; have h3 := Nat.mod_lt n hBpos
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm] at h2; omega
          rw [List.drop_eq_nil_of_le hge, List.take_nil]
        rw [hnil, lcsLength_nil_right]; exact Nat.zero_le _
    · refine Finset.sup_le fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      by_cases hcj : c < jEnd
      · exact Finset.le_sup (f := fun c ↦ lcsLength vBlk (brDisjointBlock I.w B c))
          (Finset.mem_range.mpr hcj)
      · have hnil : brDisjointBlock I.w B c = [] := by
          simp only [brDisjointBlock_eq]
          have hge : n ≤ c * B := hjEndGe.trans (Nat.mul_le_mul_right B (by omega))
          rw [List.drop_eq_nil_of_le hge, List.take_nil]
        rw [hnil, lcsLength_nil_right]; exact Nat.zero_le _
  have hFi1B : Fits width (i * B + B) := by
    by_cases hBm : B ≤ m
    · exact hFitTot.of_le (by unfold brTotalSize; omega)
    · have hi0 : i = 0 := by
        by_contra hne
        have : B ≤ i * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hne); omega
      subst hi0; simpa using hFB
  let se : Data 30 := sd.set brSV (i * B + B)
  have hse : ExecWithin (B := .standard) width (ram[ brSV ← brSV + brBound ]) sd se 1 := by
    wram_exec [hsdSV, hsdBnd]
  have hInPhi0 : InPhi sc = n * (29 * vBlk.length + 50) := by dsimp only [InPhi]; simp [sc]
  have hExec : ExecWithin width brApproxRowCode s se (1 + (3 + (1 + (InPhi sc + 2 + 1)))) :=
    hsa.seq (hsb.seq (hsc.seq (hsd.seq hse)))
  refine ⟨se, hExec.mono (by rw [hInPhi0]; dsimp only [n]; clear * -; omega),
    by change i * B + B = (i + 1) * B; ring,
    by change sd.regs brAns = _; rw [hsdAns, hRowEq], hsdV, hsdW,
    ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩, hsdVB, hsdWB, hsdM, hsdN, hsdBnd, hsdWk⟩

/-- Exact `O(N)` execution certificate for `lcsBRApproxProgram`: returns
`M = max_{i, j} LCS(ṽ_i, w̃_j)` in `80 * (|v| * |w|) + 30 * |v| + 30` instructions. -/
public theorem computesInTime_lcsBRApproxProgram :
    lcsBRApproxProgram.ComputesInTime
      (fun _ (I : LCSBRInstance) ↦ I.encode)
      (fun I _ ↦ 80 * (I.v.length * I.w.length) + 30 * I.v.length + 30)
      (fun I w ↦ I.FitsWidth w)
      (fun I : LCSBRInstance ↦
        if I.B = 0 ∨ I.v.length = 0 ∨ I.w.length = 0 then 0
        else (Finset.range (I.v.length / I.B + 1)).sup fun i ↦
          (Finset.range (I.w.length / I.B + 1)).sup fun j ↦
            lcsLength (brDisjointBlock I.v I.B i) (brDisjointBlock I.w I.B j)) := by
  unfold lcsBRApproxProgram
  refine lcsBRApproxCode.computesInTime_program
    (encode := fun _ (I : LCSBRInstance) ↦ I.encode)
    (time := fun I _ ↦ 80 * (I.v.length * I.w.length) + 30 * I.v.length + 29)
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I : LCSBRInstance ↦
      if I.B = 0 ∨ I.v.length = 0 ∨ I.w.length = 0 then 0
      else (Finset.range (I.v.length / I.B + 1)).sup fun i ↦
        (Finset.range (I.w.length / I.B + 1)).sup fun j ↦
          lcsLength (brDisjointBlock I.v I.B i) (brDisjointBlock I.w I.B j))
    brAns fun I width hFit _ ↦ ?_
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hF3 : Fits width 3 := hFitTot.of_le (by unfold brTotalSize; omega)
  have hFm : Fits width m := hFitTot.of_le (by unfold brTotalSize; omega)
  have hFn : Fits width n := hFitTot.of_le (by unfold brTotalSize; omega)
  have hFB : Fits width B := I.fits_B hFit
  let s0 : Data 30 := (((((((((Data.init I.encode : Data 30).set brZero 0).set brOne 1).set
    brTwo 2).set brM m).set brN n).set brT0 3).set brBound B).set brAns 0)
  have hs0 : ExecWithin (B := .standard) width (ram[
      brZero ← #0; brOne ← #1; brTwo ← #2;
      brM ← *brOne; brN ← *brTwo; brT0 ← #3; brBound ← *brT0; brAns ← #0 ])
      (.init I.encode) s0 8 := by
    wram_exec [I.init_mem_m (r := 30), I.init_mem_n (r := 30), I.init_mem_B (r := 30)]
  have hs0C : BrConstEnv s0 := ⟨rfl, rfl, rfl⟩
  by_cases hBpos : 0 < B
  · have hcB : (Cond.lt brZero brBound).Holds s0 := by
      rw [Cond.holds_lt, hs0C.hzero, show s0.regs brBound = B from rfl]; exact hBpos
    by_cases hmpos : 0 < m
    · have hcm : (Cond.lt brZero brM).Holds s0 := by
        rw [Cond.holds_lt, hs0C.hzero, show s0.regs brM = m from rfl]; exact hmpos
      by_cases hnpos : 0 < n
      · have hcn : (Cond.lt brZero brN).Holds s0 := by
          rw [Cond.holds_lt, hs0C.hzero, show s0.regs brN = n from rfl]; exact hnpos
        have hF4 : Fits width 4 := hFitTot.of_le (by unfold brTotalSize; omega)
        have hF4m : Fits width (4 + m) := hFitTot.of_le (by unfold brTotalSize; omega)
        have hF4mn : Fits width workBase := hFitTot.of_le (by unfold workBase brTotalSize; omega)
        let s1 : Data 30 := ((((s0.set brVBase 4).set brWBase (4 + m)).set brWork workBase).set
          brSV 0)
        have hs1 : ExecWithin (B := .standard) width
            (ram[ brVBase ← #4; brWBase ← brVBase + brM; brWork ← brWBase + brN; brSV ← #0 ])
            s0 s1 4 := by
          wram_exec [show s0.regs brM = m from rfl, show s0.regs brN = n from rfl]
        set rowSup : ℕ → ℕ := fun i ↦ (Finset.range (n / B + 1)).sup fun j ↦
          lcsLength (brDisjointBlock I.v B i) (brDisjointBlock I.w B j)
        let OutInv (s : Data 30) : Prop :=
          ∃ i, s.regs brSV = i * B ∧
            s.regs brAns = (Finset.range i).sup rowSup ∧
            (∀ k (hk : k < m), s.mem (4 + k) = I.v[k]'hk) ∧
            (∀ k (hk : k < n), s.mem (4 + m + k) = I.w[k]'hk) ∧
            BrConstEnv s ∧ s.regs brVBase = 4 ∧ s.regs brWBase = 4 + m ∧
            s.regs brM = m ∧ s.regs brN = n ∧ s.regs brBound = B ∧ s.regs brWork = workBase
        let OutPhi (s : Data 30) : ℕ := (m - min (s.regs brSV) m) * (80 * n + 20)
        have hO0 : OutInv s1 := ⟨0, by simp [s1], by simp [s1, s0],
          fun k hk ↦ I.init_mem_v (r := 30) hk, fun k hk ↦ I.init_mem_w (r := 30) hk,
          ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨y, hy, ⟨iEnd, hySV, hyAns, _, _, _, _, _, hyM, _, _, _⟩, hstopO⟩ :=
          ExecWithin.loop_potential (w := width) (cond := .lt brSV brM)
            (body := brApproxRowCode) OutInv OutPhi
            (fun s ⟨i, hsSV, hsAns, hsV, hsW, hsC, hsVB, hsWB, hsM, hsN, hsBnd, hsWk⟩ hcO ↦ by
              have hi : i * B < m := by rw [Cond.holds_lt, hsSV, hsM] at hcO; exact hcO
              set vBlk := brDisjointBlock I.v B i
              have hvLen : vBlk.length = min B (m - i * B) := by
                simp only [vBlk, brDisjointBlock_eq]; rw [List.length_take, List.length_drop]
              have hvPos : 1 ≤ vBlk.length := by rw [hvLen]; omega
              obtain ⟨se, hse, hseSV, hseAns, hseV, hseW, hseC, hseVB, hseWB, hseM, hseN,
                  hseBnd, hseWk⟩ :=
                exec_brApproxRow hBpos hi hsC hsVB hsWB hsM hsN hsBnd hsWk hsSV hsAns hsV hsW hFit
              have hseAns' : se.regs brAns = (Finset.range (i + 1)).sup rowSup := by
                rw [hseAns]; symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
              refine ⟨se, n * (29 * vBlk.length + 50) + 8, hse,
                ⟨i + 1, hseSV, hseAns', hseV, hseW, hseC, hseVB, hseWB, hseM, hseN, hseBnd,
                 hseWk⟩, by
                dsimp only [OutPhi]; rw [hsSV, hseSV, Nat.min_eq_left (Nat.le_of_lt hi)]
                have hdrop : m - i * B = (m - min ((i + 1) * B) m) + vBlk.length := by
                  rw [hvLen, show (i + 1) * B = i * B + B by ring]; clear * - hi; omega
                rw [hdrop, Nat.add_mul (m - min ((i + 1) * B) m) vBlk.length]
                have h50 : 50 * n ≤ 50 * (vBlk.length * n) :=
                  Nat.mul_le_mul_left 50 (Nat.le_mul_of_pos_left n hvPos)
                have h10 : 10 ≤ 10 * vBlk.length := Nat.le_mul_of_pos_right 10 hvPos
                have hm1 : n * (29 * vBlk.length + 50) =
                    29 * (vBlk.length * n) + 50 * n := by ring
                have hm2 : vBlk.length * (80 * n + 20) =
                    80 * (vBlk.length * n) + 20 * vBlk.length := by ring
                dsimp only [B, n] at *
                clear * - h50 h10 hm1 hm2; omega⟩) hO0
        have hiEndGe : m ≤ iEnd * B := by rw [Cond.holds_lt, hySV, hyM] at hstopO; omega
        have hAllEq : (Finset.range iEnd).sup rowSup = (Finset.range (m / B + 1)).sup rowSup := by
          apply le_antisymm
          · refine Finset.sup_le fun i _ ↦ ?_
            by_cases him : i ≤ m / B
            · exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
            · have hnil : brDisjointBlock I.v B i = [] := by
                simp only [brDisjointBlock_eq]
                have hge : m ≤ i * B := by
                  have h1 := Nat.mul_le_mul_right B (show m / B + 1 ≤ i by omega)
                  have h2 := Nat.div_add_mod m B; have h3 := Nat.mod_lt m hBpos
                  rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm] at h2; omega
                rw [List.drop_eq_nil_of_le hge, List.take_nil]
              have h0 : rowSup i = 0 := by
                apply Nat.le_zero.mp; refine Finset.sup_le fun j _ ↦ ?_
                rw [hnil, lcsLength_nil_left]
              rw [h0]; exact Nat.zero_le _
          · refine Finset.sup_le fun i hi ↦ ?_
            by_cases hii : i < iEnd
            · exact Finset.le_sup (Finset.mem_range.mpr hii)
            · have hnil : brDisjointBlock I.v B i = [] := by
                simp only [brDisjointBlock_eq]
                have hge : m ≤ i * B := hiEndGe.trans (Nat.mul_le_mul_right B (by omega))
                rw [List.drop_eq_nil_of_le hge, List.take_nil]
              have h0 : rowSup i = 0 := by
                apply Nat.le_zero.mp; refine Finset.sup_le fun j _ ↦ ?_
                rw [hnil, lcsLength_nil_left]
              rw [h0]; exact Nat.zero_le _
        have hOP0 : OutPhi s1 = m * (80 * n + 20) := by dsimp only [OutPhi]; simp [s1]
        have hExec : ExecWithin width lcsBRApproxCode (.init I.encode) y
            (8 + ((((4 + (OutPhi s1 + 2)) + 1) + 1) + 1)) :=
          hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
            (ExecWithin.branch_pos hcn (hs1.seq hy))))
        have hT : 8 + ((((4 + (OutPhi s1 + 2)) + 1) + 1) + 1) + 1 ≤
            80 * (m * n) + 30 * m + 30 := by
          rw [hOP0]; have h1 : m * (80 * n + 20) = 80 * (m * n) + 20 * m := by ring
          clear * - h1; omega
        refine ⟨y, hExec.mono (by omega), ?_⟩
        rw [ite_eq_right (by omega), hyAns, hAllEq]
      · have hcn : ¬(Cond.lt brZero brN).Holds s0 := by
          rw [Cond.holds_lt, hs0C.hzero, show s0.regs brN = n from rfl]; exact hnpos
        let y : Data 30 := s0.set brT0 0
        have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
          wram_exec [hs0C.hzero]
        refine ⟨y, (hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
          (ExecWithin.branch_neg hcn hnop)))).mono (by omega), ?_⟩
        rw [ite_eq_left (Or.inr (Or.inr (by omega)))]; rfl
    · have hcm : ¬(Cond.lt brZero brM).Holds s0 := by
        rw [Cond.holds_lt, hs0C.hzero, show s0.regs brM = m from rfl]; exact hmpos
      let y : Data 30 := s0.set brT0 0
      have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
        wram_exec [hs0C.hzero]
      refine ⟨y, (hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_neg hcm hnop))).mono
        (by omega), ?_⟩
      rw [ite_eq_left (Or.inr (Or.inl (by omega)))]; rfl
  · have hcB : ¬(Cond.lt brZero brBound).Holds s0 := by
      rw [Cond.holds_lt, hs0C.hzero, show s0.regs brBound = B from rfl]; exact hBpos
    let y : Data 30 := s0.set brT0 0
    have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
      wram_exec [hs0C.hzero]
    refine ⟨y, (hs0.seq (ExecWithin.branch_neg hcB hnop)).mono (by omega), ?_⟩
    rw [ite_eq_left (Or.inl (by omega))]; rfl

/-- Section 4 (`sec:bwin`, `main.tex:531-533`): there is an `O(N)` standard-basis Word-RAM
algorithm computing a `1/3`-approximation `M` to `lcsBRLength v w B`
(`M ≤ lcsBRLength v w B ∧ lcsBRLength v w B ≤ 3 * M` for every `I : LCSBRInstance`). -/
public theorem uniformComputableInTime_lcsBRApprox :
    ∃ approx : LCSBRInstance → ℕ,
      (∀ I : LCSBRInstance,
        approx I ≤ lcsBRLength I.v I.w I.B ∧ lcsBRLength I.v I.w I.B ≤ 3 * approx I) ∧
      UniformComputableInTime .standard approx
        (fun _ I ↦ I.encode)
        (fun I _ ↦ 80 * (I.v.length * I.w.length) + 30 * I.v.length + 30)
        (fun I w ↦ I.FitsWidth w) := by
  refine ⟨fun I ↦
      if I.B = 0 ∨ I.v.length = 0 ∨ I.w.length = 0 then 0
      else (Finset.range (I.v.length / I.B + 1)).sup fun i ↦
        (Finset.range (I.w.length / I.B + 1)).sup fun j ↦
          lcsLength (brDisjointBlock I.v I.B i) (brDisjointBlock I.w I.B j),
    fun I ↦ ?_,
    ⟨30, lcsBRApproxProgram, computesInTime_lcsBRApproxProgram, LCSBRInstance.inputAdmissible⟩⟩
  dsimp only
  by_cases hz : I.B = 0 ∨ I.v.length = 0 ∨ I.w.length = 0
  · rw [ite_eq_left hz, lcsBRLength_eq_zero_of_zero hz]; omega
  · rw [ite_eq_right hz]
    exact lcsBRLength_disjoint_approx_three I.v I.w (by omega)

/-- Concrete non-degenerate joint non-vacuity witness for `LCSBRInstance` and
`lcsBRApproxProgram`: `v = [0, 1, 2, 0, 1]`, `w = [2, 0, 1, 2, 1, 0]`, `B = 3` (`B < |v| < |w|`),
where `lcsBRLength v w 3 = 3` and `lcsBRApproxProgram` outputs a valid `1/3`-approximation `M`
with `1 ≤ M ≤ 3` within `80 * (5 * 6) + 30 * 5 + 30 = 2580` Word-RAM steps. -/
public theorem lcsBRApprox_nonvacuity_witness :
    let I : LCSBRInstance := ⟨[0, 1, 2, 0, 1], [2, 0, 1, 2, 1, 0], 3⟩
    I.FitsWidth 16 ∧ lcsBRLength I.v I.w I.B = 3 ∧
      ∃ M t, Executes 16 lcsBRApproxProgram (.init I.encode) M t ∧
        t ≤ 80 * (I.v.length * I.w.length) + 30 * I.v.length + 30 ∧
        1 ≤ M ∧ M ≤ lcsBRLength I.v I.w I.B ∧ lcsBRLength I.v I.w I.B ≤ 3 * M := by
  intro I
  have hFit : I.FitsWidth 16 := by
    change max (max 3 (brTotalSize 5 6 3))
      (max ([0, 1, 2, 0, 1].foldr max 0) ([2, 0, 1, 2, 1, 0].foldr max 0)) < 2 ^ 16
    simp only [brTotalSize, brBlockWorkSize_eq]; decide
  have hlcs : lcsBRLength I.v I.w I.B = 3 := by
    change lcsBRLength I.v I.w 3 = 3
    apply le_antisymm
    · obtain ⟨⟨p, _, q, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff I.v I.w 3 _).mp rfl
      rw [← hEq]
      have h1 := lcsLength_le_left ((I.v.drop p).take 3) ((I.w.drop q).take 3)
      have h2 : ((I.v.drop p).take 3).length ≤ 3 := List.length_take_le _ _
      omega
    · have h0 := ((lcsBRLength_eq_iff I.v I.w 3 _).mp rfl).2 0 1
      have hmatch : ((I.v.drop 0).take 3) = [0, 1, 2] ∧ ((I.w.drop 1).take 3) = [0, 1, 2] :=
        ⟨rfl, rfl⟩
      rw [hmatch.1, hmatch.2] at h0
      have hself : 3 ≤ lcsLength [0, 1, 2] [0, 1, 2] :=
        length_le_lcsLength (x := [0, 1, 2]) (List.Sublist.refl _) (List.Sublist.refl _)
      omega
  obtain ⟨t, hterm, htle⟩ := computesInTime_lcsBRApproxProgram I 16 hFit
    (I.inputFits_of_fitsWidth hFit)
  dsimp only at hterm htle
  have happrox := lcsBRLength_disjoint_approx_three I.v I.w (by decide : 0 < 3)
  set M := (Finset.range (I.v.length / 3 + 1)).sup fun i ↦
    (Finset.range (I.w.length / 3 + 1)).sup fun j ↦
      lcsLength (brDisjointBlock I.v 3 i) (brDisjointBlock I.w 3 j)
  have hEqM : (if I.B = 0 ∨ I.v.length = 0 ∨ I.w.length = 0 then 0
      else (Finset.range (I.v.length / I.B + 1)).sup fun i ↦
        (Finset.range (I.w.length / I.B + 1)).sup fun j ↦
          lcsLength (brDisjointBlock I.v I.B i) (brDisjointBlock I.w I.B j)) = M := by
    change (if 3 = 0 ∨ I.v.length = 0 ∨ I.w.length = 0 then 0 else M) = M
    rw [ite_eq_right (by simp [I])]
  rw [hEqM] at hterm
  refine ⟨hFit, hlcs, M, t, hterm, htle, ?_, happrox.1, happrox.2⟩
  have hle3 : lcsBRLength I.v I.w 3 ≤ 3 * M := happrox.2
  change lcsBRLength I.v I.w 3 = 3 at hlcs
  omega

end Papers.arxiv_2304_05270
