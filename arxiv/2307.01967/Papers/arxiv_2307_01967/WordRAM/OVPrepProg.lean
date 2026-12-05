module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.OVPrepKernels
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM OV-to-Generalized-MAW Reduction Preprocessor (`ovPrepProg`)

Assembles the kernels from `OVPrepKernels` into the `realize`-certified `O(N · d)` Word-RAM
preprocessor `ovPrepProg` that transforms `State.init (encodeOVInstance A B)` in place into
`(Data.init (encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * max |A| |B| + 2))).mem`
(with exact zero memory above the encoded words) and returns the step-budget descriptor for
`OVBarrierProg`.

## Main definitions

* `Papers.arxiv_2307_01967.ovPrepProg`, `Papers.arxiv_2307_01967.OVPrepSafe`.

## Main results

* `Papers.arxiv_2307_01967.ovPrepProg_realizes`, `Papers.arxiv_2307_01967.ovPrepProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Stage B helper: emits `S_{d+1}` (`ovLen2Killer`), `S_{d+2}` (`ovPKiller`), `S_{d+3}` -/

private structure OVPrepCleanupArgs where
  nA : ℕ
  nB : ℕ
  d : ℕ
  M : ℕ
  lensBase : ℕ
  ptr1 : ℕ

private word_enc_structure encOVPrepCleanupArgs : OVPrepCleanupArgs where
  nA : wordWords, nB : wordWords, d : wordWords, M : wordWords,
  lensBase : wordWords, ptr1 : wordWords

private instance : WordEncoding OVPrepCleanupArgs := ⟨6, encOVPrepCleanupArgs⟩

private def ovPrepCleanupProg (a : OVPrepCleanupArgs) : Memory.Prog ℕ := do
  Memory.write (a.lensBase + (a.d + 1)) (2 + 8 * a.M)
  let _ ← len2KillerProg (a.ptr1, a.M)
  let ptr2 := a.ptr1 + (2 + 8 * a.M)
  Memory.write (a.lensBase + (a.d + 2)) (6 * a.nA + 3 * a.nB)
  let _ ← linTripleProg ⟨ptr2, 1, 1, 0, 0, 2 + 8 * a.M, 1, a.nA⟩
  let _ ← linTripleProg ⟨ptr2 + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 2 + 9 * a.M, 1, a.nB⟩
  let _ ← linTripleProg
    ⟨ptr2 + 3 * a.nA + 3 * a.nB, 0, 0, 1 + 2 * a.M, 1, 2 + 10 * a.M, 1, a.nA⟩
  let ptr3 := ptr2 + 6 * a.nA + 3 * a.nB
  Memory.write (a.lensBase + (a.d + 3)) (6 * a.nB)
  let _ ← linTripleProg ⟨ptr3, 1 + 3 * a.M, 1, 0, 0, 2 + 8 * a.M, 1, a.nB⟩
  let _ ← linTripleProg ⟨ptr3 + 3 * a.nB, 0, 0, 1 + a.M, 1, 2 + 9 * a.M, 1, a.nB⟩
  pure (ptr3 + 6 * a.nB)

private def OVPrepCleanupSafe (w : ℕ) (a : OVPrepCleanupArgs) (s₀ : Memory.State) : Prop :=
  let s1 : Memory.State := ⟨Function.update s₀.mem (a.lensBase + (a.d + 1)) (2 + 8 * a.M),
    s₀.frontier⟩
  let s2 := (Memory.spec 0).clientState s1 (len2KillerProg (a.ptr1, a.M))
  let ptr2 := a.ptr1 + (2 + 8 * a.M)
  let s3 : Memory.State := ⟨Function.update s2.mem (a.lensBase + (a.d + 2))
    (6 * a.nA + 3 * a.nB), s2.frontier⟩
  let s4 := (Memory.spec 0).clientState s3
    (linTripleProg ⟨ptr2, 1, 1, 0, 0, 2 + 8 * a.M, 1, a.nA⟩)
  let s5 := (Memory.spec 0).clientState s4
    (linTripleProg ⟨ptr2 + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 2 + 9 * a.M, 1, a.nB⟩)
  let s6 := (Memory.spec 0).clientState s5
    (linTripleProg ⟨ptr2 + 3 * a.nA + 3 * a.nB, 0, 0, 1 + 2 * a.M, 1, 2 + 10 * a.M, 1, a.nA⟩)
  let ptr3 := ptr2 + 6 * a.nA + 3 * a.nB
  let s7 : Memory.State := ⟨Function.update s6.mem (a.lensBase + (a.d + 3)) (6 * a.nB),
    s6.frontier⟩
  let s8 := (Memory.spec 0).clientState s7
    (linTripleProg ⟨ptr3, 1 + 3 * a.M, 1, 0, 0, 2 + 8 * a.M, 1, a.nB⟩)
  Fits w (a.lensBase + (a.d + 3)) ∧
    Fits w (ptr3 + 6 * a.nB) ∧
    Fits w (2 + 10 * a.M) ∧
    Fits w 10 ∧
    Len2KillerSafe w (a.ptr1, a.M) s1 ∧
    LinTripleSafe w ⟨ptr2, 1, 1, 0, 0, 2 + 8 * a.M, 1, a.nA⟩ s3 ∧
    LinTripleSafe w ⟨ptr2 + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 2 + 9 * a.M, 1, a.nB⟩ s4 ∧
    LinTripleSafe w ⟨ptr2 + 3 * a.nA + 3 * a.nB, 0, 0, 1 + 2 * a.M, 1, 2 + 10 * a.M, 1, a.nA⟩ s5 ∧
    LinTripleSafe w ⟨ptr3, 1 + 3 * a.M, 1, 0, 0, 2 + 8 * a.M, 1, a.nB⟩ s7 ∧
    LinTripleSafe w ⟨ptr3 + 3 * a.nB, 0, 0, 1 + a.M, 1, 2 + 9 * a.M, 1, a.nB⟩ s8

private theorem ovPrepCleanupProg_realizes :
    Realizes .exact ovPrepCleanupProg encOVPrepCleanupArgs wordWords
      OVPrepCleanupSafe (fun _ _ => 0) := by
  unfold ovPrepCleanupProg
  realize [len2KillerProg_realizes, linTripleProg_realizes]
  all_goals
    rcases h with ⟨hL, hP, hM, h10, hk2, ht1, ht2, ht3, ht4, ht5⟩
    first
      | exact hL | exact hP | exact hM | exact h10
      | exact hk2 | exact ht1 | exact ht2 | exact ht3 | exact ht4 | exact ht5
      | exact hL.of_le (by omega) | exact hP.of_le (by omega)
      | exact hM.of_le (by omega) | exact h10.of_le (by omega)

private theorem ovPrepCleanupProg_spec {w : ℕ} (A B : List (List Bool))
    (lensBase ptr1 : ℕ) {s₀ : Memory.State}
    (hdisj_L_p : lensBase + (Cslib.Complexity.OV.dim (A, B) + 4) ≤ ptr1)
    (hfr_end : ptr1 + (2 + 8 * max A.length B.length) +
      (6 * A.length + 3 * B.length) + 6 * B.length ≤ s₀.frontier)
    (hfit_end : Fits w (ptr1 + (2 + 8 * max A.length B.length) +
      (6 * A.length + 3 * B.length) + 6 * B.length))
    (hfit_sig : Fits w (11 * max A.length B.length + 2))
    (hfit10 : Fits w 10) :
    let d := Cslib.Complexity.OV.dim (A, B)
    let M := max A.length B.length
    let a : OVPrepCleanupArgs := ⟨A.length, B.length, d, M, lensBase, ptr1⟩
    let ptrEnd := ptr1 + (2 + 8 * M) + (6 * A.length + 3 * B.length) + 6 * B.length
    let s' := (Memory.spec 0).clientState s₀ (ovPrepCleanupProg a)
    OVPrepCleanupSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (ovPrepCleanupProg a)) ∧
      memoryCost (ovPrepCleanupProg a) s₀ ≤ 8 * M + 18 * A.length + 27 * B.length + 5 ∧
      (Memory.spec 0).clientResult s₀ (ovPrepCleanupProg a) = ptrEnd ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(lensBase + (d + 1) ≤ addr ∧ addr < lensBase + (d + 4)) →
        ¬(ptr1 ≤ addr ∧ addr < ptrEnd) → s'.mem addr = s₀.mem addr) ∧
      MemSliceEq s'.mem (lensBase + (d + 1))
        [(ovLen2Killer M).length, (ovPKiller A B).length, (ovQKiller A B).length] ∧
      MemSliceEq s'.mem ptr1 (ovLen2Killer M ++ ovPKiller A B ++ ovQKiller A B) := by
  dsimp only
  set d := Cslib.Complexity.OV.dim (A, B)
  set M := max A.length B.length
  have hAM : A.length ≤ M := le_max_left _ _
  have hBM : B.length ≤ M := le_max_right _ _
  let a : OVPrepCleanupArgs := ⟨A.length, B.length, d, M, lensBase, ptr1⟩
  set ptr2 := ptr1 + (2 + 8 * M)
  set ptr3 := ptr2 + 6 * A.length + 3 * B.length
  set ptrEnd := ptr3 + 6 * B.length
  have hlen_k2 : (ovLen2Killer M).length = 2 + 8 * M := by
    rw [ovLen2Killer_val]
    have haux : ∀ m, ((List.range m).flatMap (fun t => [t, ovSepG M t])).length = 2 * m := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
        simp; omega
    rw [haux]; omega
  have hlen_P : (ovPKiller A B).length = 6 * A.length + 3 * B.length := by
    rw [ovPKiller_val]; rw [List.length_append, List.length_append]
    have h1 := length_flatMap_triple (n := A.length)
      (fun r => (ovLeft r, ovPivot, ovSepD (max A.length B.length) r))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot,
        ovSepD (max A.length B.length) (max A.length B.length + s)))
    have h3 := length_flatMap_triple (n := A.length)
      (fun r => (ovPivot, ovSepP (max A.length B.length) r,
        ovSepD (max A.length B.length) (2 * max A.length B.length + r)))
    rw [h1, h2, h3]; omega
  have hlen_Q : (ovQKiller A B).length = 6 * B.length := by
    rw [ovQKiller_val]; rw [List.length_append]
    have h1 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot, ovSepD (max A.length B.length) s))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovPivot, ovRight (max A.length B.length) s,
        ovSepD (max A.length B.length) (max A.length B.length + s)))
    rw [h1, h2]; omega
  -- Execute the 6 subcalls
  let s1 : Memory.State := ⟨Function.update s₀.mem (lensBase + (d + 1)) (2 + 8 * M), s₀.frontier⟩
  obtain ⟨hsf_k2, hv_k2, hmc_k2, hfr_k2, hmod_k2, hsl_k2⟩ :=
    len2KillerProg_spec (w := w) ptr1 M (s₀ := s1)
      (by dsimp only [s1]; omega) (hfit_end.of_le (by omega))
      (hfit_sig.of_le (by omega)) (hfit10.of_le (by omega))
  set s2 := (Memory.spec 0).clientState s1 (len2KillerProg (ptr1, M))
  let s3 : Memory.State :=
    ⟨Function.update s2.mem (lensBase + (d + 2)) (6 * A.length + 3 * B.length), s2.frontier⟩
  let tP1 : LinTripleArgs := ⟨ptr2, 1, 1, 0, 0, 2 + 8 * M, 1, A.length⟩
  obtain ⟨hsf_t1, hv_t1, hmc_t1, hfr_t1, hmod_t1, hsl_t1⟩ :=
    linTripleProg_spec (w := w) tP1 (s₀ := s3)
      (by dsimp only [tP1, s3]; rw [hfr_k2]; dsimp only [s1]; omega)
      (hfit_end.of_le (by dsimp only [tP1]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP1] at hi ⊢; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tP1]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP1] at hi ⊢; omega))
  set s4 := (Memory.spec 0).clientState s3 (linTripleProg tP1)
  let tP2 : LinTripleArgs := ⟨ptr2 + 3 * A.length, 1 + 3 * M, 1, 0, 0, 2 + 9 * M, 1, B.length⟩
  obtain ⟨hsf_t2, hv_t2, hmc_t2, hfr_t2, hmod_t2, hsl_t2⟩ :=
    linTripleProg_spec (w := w) tP2 (s₀ := s4)
      (by dsimp only [tP2]; rw [hfr_t1]; dsimp only [s3]; rw [hfr_k2]; dsimp only [s1]; omega)
      (hfit_end.of_le (by dsimp only [tP2]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP2] at hi ⊢; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tP2]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP2] at hi ⊢; omega))
  set s5 := (Memory.spec 0).clientState s4 (linTripleProg tP2)
  let tP3 : LinTripleArgs :=
    ⟨ptr2 + 3 * A.length + 3 * B.length, 0, 0, 1 + 2 * M, 1, 2 + 10 * M, 1, A.length⟩
  obtain ⟨hsf_t3, hv_t3, hmc_t3, hfr_t3, hmod_t3, hsl_t3⟩ :=
    linTripleProg_spec (w := w) tP3 (s₀ := s5)
      (by dsimp only [tP3]; rw [hfr_t2, hfr_t1]; dsimp only [s3]; rw [hfr_k2]; dsimp only [s1]
          omega)
      (hfit_end.of_le (by dsimp only [tP3]; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tP3]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP3] at hi ⊢; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tP3] at hi ⊢; omega))
  set s6 := (Memory.spec 0).clientState s5 (linTripleProg tP3)
  let s7 : Memory.State :=
    ⟨Function.update s6.mem (lensBase + (d + 3)) (6 * B.length), s6.frontier⟩
  let tQ1 : LinTripleArgs := ⟨ptr3, 1 + 3 * M, 1, 0, 0, 2 + 8 * M, 1, B.length⟩
  obtain ⟨hsf_t4, hv_t4, hmc_t4, hfr_t4, hmod_t4, hsl_t4⟩ :=
    linTripleProg_spec (w := w) tQ1 (s₀ := s7)
      (by dsimp only [tQ1, s7]; rw [hfr_t3, hfr_t2, hfr_t1]; dsimp only [s3]; rw [hfr_k2]
          dsimp only [s1]; omega)
      (hfit_end.of_le (by dsimp only [tQ1]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tQ1] at hi ⊢; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tQ1]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tQ1] at hi ⊢; omega))
  set s8 := (Memory.spec 0).clientState s7 (linTripleProg tQ1)
  let tQ2 : LinTripleArgs := ⟨ptr3 + 3 * B.length, 0, 0, 1 + M, 1, 2 + 9 * M, 1, B.length⟩
  obtain ⟨hsf_t5, hv_t5, hmc_t5, hfr_t5, hmod_t5, hsl_t5⟩ :=
    linTripleProg_spec (w := w) tQ2 (s₀ := s8)
      (by dsimp only [tQ2]; rw [hfr_t4]; dsimp only [s7]; rw [hfr_t3, hfr_t2, hfr_t1]
          dsimp only [s3]; rw [hfr_k2]; dsimp only [s1]; omega)
      (hfit_end.of_le (by dsimp only [tQ2]; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tQ2]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tQ2] at hi ⊢; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tQ2] at hi ⊢; omega))
  set s9 := (Memory.spec 0).clientState s8 (linTripleProg tQ2)
  have hst : (Memory.spec 0).clientState s₀ (ovPrepCleanupProg a) = s9 := by
    unfold ovPrepCleanupProg; dsimp only [a]
    rw [clientState_bind_write]
    change (Memory.spec 0).clientState s1 _ = s9
    rw [clientState_bind, clientState_bind_write]
    change (Memory.spec 0).clientState s3 _ = s9
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind_write]
    change (Memory.spec 0).clientState s7 _ = s9
    rw [clientState_bind, clientState_bind, clientState_pure]
  have hres : (Memory.spec 0).clientResult s₀ (ovPrepCleanupProg a) = ptrEnd := by
    unfold ovPrepCleanupProg; dsimp only [a]
    rw [clientResult_bind_write]
    change (Memory.spec 0).clientResult s1 _ = ptrEnd
    rw [clientResult_bind, clientResult_bind_write]
    change (Memory.spec 0).clientResult s3 _ = ptrEnd
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind_write]
    change (Memory.spec 0).clientResult s7 _ = ptrEnd
    rw [clientResult_bind, clientResult_bind, clientResult_pure]
  have hfr9 : s9.frontier = s₀.frontier := by
    rw [hfr_t5, hfr_t4]; dsimp only [s7]; rw [hfr_t3, hfr_t2, hfr_t1]; dsimp only [s3]; exact hfr_k2
  have hframe9 : ∀ addr, ¬(lensBase + (d + 1) ≤ addr ∧ addr < lensBase + (d + 4)) →
      ¬(ptr1 ≤ addr ∧ addr < ptrEnd) → s9.mem addr = s₀.mem addr := fun addr h1 h2 => by
    rw [hmod_t5 addr (by dsimp only [tQ2]; omega), hmod_t4 addr (by dsimp only [tQ1]; omega)]
    dsimp only [s7]; rw [Function.update_of_ne (by omega),
      hmod_t3 addr (by dsimp only [tP3]; omega), hmod_t2 addr (by dsimp only [tP2]; omega),
      hmod_t1 addr (by dsimp only [tP1]; omega)]
    dsimp only [s3]; rw [Function.update_of_ne (by omega), hmod_k2 addr (by omega)]
    dsimp only [s1]; rw [Function.update_of_ne (by omega)]
  have hlens9 : MemSliceEq s9.mem (lensBase + (d + 1))
      [(ovLen2Killer M).length, (ovPKiller A B).length, (ovQKiller A B).length] := by
    intro q hq
    have hq3 : q < 3 := by simpa using hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [Nat.add_zero, hmod_t5 _ (by dsimp only [tQ2]; omega),
        hmod_t4 _ (by dsimp only [tQ1]; omega)]
      dsimp only [s7]; rw [Function.update_of_ne (by omega),
        hmod_t3 _ (by dsimp only [tP3]; omega), hmod_t2 _ (by dsimp only [tP2]; omega),
        hmod_t1 _ (by dsimp only [tP1]; omega)]
      dsimp only [s3]; rw [Function.update_of_ne (by omega), hmod_k2 _ (by omega)]
      dsimp only [s1]; rw [Function.update_self, hlen_k2]; rfl
    · rw [show lensBase + (d + 1) + 1 = lensBase + (d + 2) by omega,
        hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
      dsimp only [s7]; rw [Function.update_of_ne (by omega),
        hmod_t3 _ (by dsimp only [tP3]; omega), hmod_t2 _ (by dsimp only [tP2]; omega),
        hmod_t1 _ (by dsimp only [tP1]; omega)]
      dsimp only [s3]; rw [Function.update_self, hlen_P]; rfl
    · rw [show lensBase + (d + 1) + 2 = lensBase + (d + 3) by omega,
        hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
      dsimp only [s7]; rw [Function.update_self, hlen_Q]; rfl
  have hSk2 : MemSliceEq s9.mem ptr1 (ovLen2Killer M) :=
    memSliceEq_congr hsl_k2 fun addr ha1 ha2 => by
      rw [hlen_k2] at ha2
      rw [hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
      dsimp only [s7]; rw [Function.update_of_ne (by omega),
        hmod_t3 _ (by dsimp only [tP3]; omega), hmod_t2 _ (by dsimp only [tP2]; omega),
        hmod_t1 _ (by dsimp only [tP1]; omega)]
      dsimp only [s3]; rw [Function.update_of_ne (by omega)]
  have hSP : MemSliceEq s9.mem ptr2 (ovPKiller A B) := by
    rw [ovPKiller_val]
    refine memSliceEq_append (memSliceEq_append ?_ ?_) ?_
    · have heq1 : (List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepD M r]) =
          (List.range tP1.len).flatMap (fun i =>
            [tP1.a0 + tP1.da * i, tP1.b0 + tP1.db * i, tP1.c0 + tP1.dc * i]) := by
        apply List.flatMap_congr; intro r _; simp [tP1, ovLeft_val, ovPivot_val, ovSepD_val]
      rw [heq1]
      exact memSliceEq_congr hsl_t1 fun addr ha1 ha2 => by
        have hl := length_flatMap_triple (n := A.length)
          (fun r => (1 + 1 * r, 0 + 0 * r, 2 + 8 * M + 1 * r))
        dsimp only [tP1] at ha2 ⊢; rw [hl] at ha2
        rw [hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
        dsimp only [s7]; rw [Function.update_of_ne (by omega),
          hmod_t3 _ (by dsimp only [tP3]; omega), hmod_t2 _ (by dsimp only [tP2]; omega)]
    · have hl1 := length_flatMap_triple (n := A.length)
        (fun r => (ovLeft r, ovPivot, ovSepD M r))
      rw [hl1]
      have heq2 : (List.range B.length).flatMap
          (fun s => [ovSepQ M s, ovPivot, ovSepD M (M + s)]) =
          (List.range tP2.len).flatMap (fun i =>
            [tP2.a0 + tP2.da * i, tP2.b0 + tP2.db * i, tP2.c0 + tP2.dc * i]) := by
        apply List.flatMap_congr; intro s _
        have h9 : 2 + 8 * M + (M + s) = 2 + 9 * M + s := by omega
        simp [tP2, ovSepQ_val, ovPivot_val, ovSepD_val, h9]
      rw [heq2]
      exact memSliceEq_congr hsl_t2 fun addr ha1 ha2 => by
        have hl := length_flatMap_triple (n := B.length)
          (fun s => (1 + 3 * M + 1 * s, 0 + 0 * s, 2 + 9 * M + 1 * s))
        dsimp only [tP2] at ha2 ⊢; rw [hl] at ha2
        rw [hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
        dsimp only [s7]; rw [Function.update_of_ne (by omega),
          hmod_t3 _ (by dsimp only [tP3]; omega)]
    · have hl1 := length_flatMap_triple (n := A.length)
        (fun r => (ovLeft r, ovPivot, ovSepD M r))
      have hl2 := length_flatMap_triple (n := B.length)
        (fun s => (ovSepQ M s, ovPivot, ovSepD M (M + s)))
      rw [List.length_append, hl1, hl2, ← Nat.add_assoc]
      have heq3 : (List.range A.length).flatMap
          (fun r => [ovPivot, ovSepP M r, ovSepD M (2 * M + r)]) =
          (List.range tP3.len).flatMap (fun i =>
            [tP3.a0 + tP3.da * i, tP3.b0 + tP3.db * i, tP3.c0 + tP3.dc * i]) := by
        apply List.flatMap_congr; intro r _
        have h10 : 2 + 8 * M + (2 * M + r) = 2 + 10 * M + r := by omega
        simp [tP3, ovPivot_val, ovSepP_val, ovSepD_val, h10]
      rw [heq3]
      exact memSliceEq_congr hsl_t3 fun addr ha1 ha2 => by
        have hl := length_flatMap_triple (n := A.length)
          (fun r => (0 + 0 * r, 1 + 2 * M + 1 * r, 2 + 10 * M + 1 * r))
        dsimp only [tP3] at ha2 ⊢; rw [hl] at ha2
        rw [hmod_t5 _ (by dsimp only [tQ2]; omega), hmod_t4 _ (by dsimp only [tQ1]; omega)]
        dsimp only [s7]; rw [Function.update_of_ne (by omega)]
  have hSQ : MemSliceEq s9.mem ptr3 (ovQKiller A B) := by
    rw [ovQKiller_val]
    refine memSliceEq_append ?_ ?_
    · have heq1 : (List.range B.length).flatMap (fun s => [ovSepQ M s, ovPivot, ovSepD M s]) =
          (List.range tQ1.len).flatMap (fun i =>
            [tQ1.a0 + tQ1.da * i, tQ1.b0 + tQ1.db * i, tQ1.c0 + tQ1.dc * i]) := by
        apply List.flatMap_congr; intro s _; simp [tQ1, ovSepQ_val, ovPivot_val, ovSepD_val]
      rw [heq1]
      exact memSliceEq_congr hsl_t4 fun addr ha1 ha2 => by
        have hl := length_flatMap_triple (n := B.length)
          (fun s => (1 + 3 * M + 1 * s, 0 + 0 * s, 2 + 8 * M + 1 * s))
        dsimp only [tQ1] at ha2 ⊢; rw [hl] at ha2
        rw [hmod_t5 _ (by dsimp only [tQ2]; omega)]
    · have hl1 := length_flatMap_triple (n := B.length)
        (fun s => (ovSepQ M s, ovPivot, ovSepD M s))
      rw [hl1]
      have heq2 : (List.range B.length).flatMap
          (fun s => [ovPivot, ovRight M s, ovSepD M (M + s)]) =
          (List.range tQ2.len).flatMap (fun i =>
            [tQ2.a0 + tQ2.da * i, tQ2.b0 + tQ2.db * i, tQ2.c0 + tQ2.dc * i]) := by
        apply List.flatMap_congr; intro s _
        have h9 : 2 + 8 * M + (M + s) = 2 + 9 * M + s := by omega
        simp [tQ2, ovPivot_val, ovRight_val, ovSepD_val, h9]
      rw [heq2]
      exact hsl_t5
  have htxt9 : MemSliceEq s9.mem ptr1 (ovLen2Killer M ++ ovPKiller A B ++ ovQKiller A B) := by
    have h12 := memSliceEq_append hSk2 (by rw [hlen_k2]; exact hSP)
    exact memSliceEq_append h12 (by
      rw [List.length_append, hlen_k2, hlen_P, show ptr1 + (2 + 8 * M +
        (6 * A.length + 3 * B.length)) = ptr3 by omega]
      exact hSQ)
  refine ⟨by dsimp only [OVPrepCleanupSafe, a]
             exact ⟨hfit_end.of_le (by omega), hfit_end.of_le (by omega),
               hfit_sig.of_le (by omega), hfit10, hsf_k2, hsf_t1, hsf_t2, hsf_t3, hsf_t4, hsf_t5⟩,
    by unfold ovPrepCleanupProg; dsimp only [a]
       refine validHistory_write_bind (by omega) (hfit_sig.of_le (by omega)) ?_
       change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
       refine validHistory_bind_step hv_k2 ?_
       refine validHistory_write_bind (by rw [hfr_k2]; dsimp only [s1]; omega)
         (hfit_sig.of_le (by omega)) ?_
       change (Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 _)
       refine validHistory_bind_step hv_t1 ?_
       refine validHistory_bind_step hv_t2 ?_
       refine validHistory_bind_step hv_t3 ?_
       refine validHistory_write_bind
         (by rw [hfr_t3, hfr_t2, hfr_t1]; dsimp only [s3]; rw [hfr_k2]; dsimp only [s1]; omega)
         (hfit_sig.of_le (by omega)) ?_
       change (Memory.spec w).ValidHistory s7 ((Memory.spec w).clientHistory s7 _)
       refine validHistory_bind_step hv_t4 ?_
       exact validHistory_bind_step hv_t5 (validHistory_pure w _ _),
    by unfold ovPrepCleanupProg; dsimp only [a]
       rw [memoryCost_bind', memoryCost_write, clientState_write]
       change 1 + memoryCost _ s1 ≤ _
       rw [memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write]
       change 1 + (memoryCost (len2KillerProg (ptr1, M)) s1 + (1 + memoryCost _ s3)) ≤ _
       rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
         memoryCost_write, clientState_write]
       change 1 + (memoryCost (len2KillerProg (ptr1, M)) s1 +
         (1 + (memoryCost (linTripleProg tP1) s3 +
         (memoryCost (linTripleProg tP2) s4 + (memoryCost (linTripleProg tP3) s5 +
         (1 + memoryCost _ s7)))))) ≤ _
       rw [memoryCost_bind', memoryCost_bind', memoryCost_pure]
       change 1 + (memoryCost (len2KillerProg (ptr1, M)) s1 +
         (1 + (memoryCost (linTripleProg tP1) s3 +
         (memoryCost (linTripleProg tP2) s4 + (memoryCost (linTripleProg tP3) s5 +
         (1 + (memoryCost (linTripleProg tQ1) s7 + (memoryCost (linTripleProg tQ2) s8 +
         0)))))))) ≤ _
       have hc1 : memoryCost (linTripleProg tP1) s3 ≤ 3 * A.length := hmc_t1
       have hc2 : memoryCost (linTripleProg tP2) s4 ≤ 3 * B.length := hmc_t2
       have hc3 : memoryCost (linTripleProg tP3) s5 ≤ 3 * A.length := hmc_t3
       have hc4 : memoryCost (linTripleProg tQ1) s7 ≤ 3 * B.length := hmc_t4
       have hc5 : memoryCost (linTripleProg tQ2) s8 ≤ 3 * B.length := hmc_t5
       omega,
    by rw [hres]; dsimp only [ptrEnd, ptr3, ptr2]; omega,
    by rw [hst]; exact hfr9,
    fun addr h1 h2 => by
      rw [hst]
      exact hframe9 addr h1 (fun h => h2 ⟨h.1, by dsimp only [ptrEnd, ptr3, ptr2] at h; omega⟩),
    by rw [hst]; exact hlens9, by rw [hst]; exact htxt9⟩

/-! ### Stage A+B combined emitter (`ovPrepEmitProg`) and top-level `ovPrepProg` -/

private structure OVPrepEmitArgs where
  nA : ℕ
  nB : ℕ
  d : ℕ
  M : ℕ
  bufBase : ℕ

private word_enc_structure encOVPrepEmitArgs : OVPrepEmitArgs where
  nA : wordWords, nB : wordWords, d : wordWords, M : wordWords, bufBase : wordWords

private instance : WordEncoding OVPrepEmitArgs := ⟨5, encOVPrepEmitArgs⟩

private def ovPrepEmitProg (a : OVPrepEmitArgs) : Memory.Prog ℕ := do
  let k := a.d + 4
  Memory.write a.bufBase (11 * a.M + 2)
  Memory.write (a.bufBase + 1) k
  Memory.write (a.bufBase + 2) 1
  let _ ← zeroFillProg ⟨a.bufBase + 3, a.d + 3⟩
  let lensBase := a.bufBase + 2 + k
  let textBase := a.bufBase + 2 + 2 * k
  Memory.write lensBase (3 * a.nA + 3 * a.nB)
  let _ ← linTripleProg ⟨textBase, 1, 1, 0, 0, 1 + 2 * a.M, 1, a.nA⟩
  let _ ← linTripleProg ⟨textBase + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 1 + a.M, 1, a.nB⟩
  let ptr1 ← allCoordsProg (⟨a.nA, a.nB, a.d, a.M, lensBase⟩, textBase + 3 * a.nA + 3 * a.nB)
  ovPrepCleanupProg ⟨a.nA, a.nB, a.d, a.M, lensBase, ptr1⟩

private def OVPrepEmitSafe (w : ℕ) (a : OVPrepEmitArgs) (s₀ : Memory.State) : Prop :=
  let k := a.d + 4
  let lensBase := a.bufBase + 2 + k
  let textBase := a.bufBase + 2 + 2 * k
  let s1 : Memory.State := ⟨Function.update (Function.update (Function.update s₀.mem
    a.bufBase (11 * a.M + 2)) (a.bufBase + 1) k) (a.bufBase + 2) 1, s₀.frontier⟩
  let s2 := (Memory.spec 0).clientState s1 (zeroFillProg ⟨a.bufBase + 3, a.d + 3⟩)
  let s3 : Memory.State := ⟨Function.update s2.mem lensBase (3 * a.nA + 3 * a.nB), s2.frontier⟩
  let s4 := (Memory.spec 0).clientState s3
    (linTripleProg ⟨textBase, 1, 1, 0, 0, 1 + 2 * a.M, 1, a.nA⟩)
  let s5 := (Memory.spec 0).clientState s4
    (linTripleProg ⟨textBase + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 1 + a.M, 1, a.nB⟩)
  let ptr1 := (Memory.spec 0).clientResult s5
    (allCoordsProg (⟨a.nA, a.nB, a.d, a.M, lensBase⟩, textBase + 3 * a.nA + 3 * a.nB))
  let s6 := (Memory.spec 0).clientState s5
    (allCoordsProg (⟨a.nA, a.nB, a.d, a.M, lensBase⟩, textBase + 3 * a.nA + 3 * a.nB))
  Fits w (textBase + 3 * a.nA + 3 * a.nB) ∧ Fits w (11 * a.M + 2) ∧ Fits w 11 ∧
    ZeroFillSafe w ⟨a.bufBase + 3, a.d + 3⟩ s1 ∧
    LinTripleSafe w ⟨textBase, 1, 1, 0, 0, 1 + 2 * a.M, 1, a.nA⟩ s3 ∧
    LinTripleSafe w ⟨textBase + 3 * a.nA, 1 + 3 * a.M, 1, 0, 0, 1 + a.M, 1, a.nB⟩ s4 ∧
    AllCoordsSafe w (⟨a.nA, a.nB, a.d, a.M, lensBase⟩, textBase + 3 * a.nA + 3 * a.nB) s5 ∧
    OVPrepCleanupSafe w ⟨a.nA, a.nB, a.d, a.M, lensBase, ptr1⟩ s6

private theorem ovPrepEmitProg_realizes :
    Realizes .exact ovPrepEmitProg encOVPrepEmitArgs wordWords
      OVPrepEmitSafe (fun _ _ => 0) := by
  unfold ovPrepEmitProg
  realize [zeroFillProg_realizes, linTripleProg_realizes, allCoordsProg_realizes,
    ovPrepCleanupProg_realizes]
  all_goals
    rcases h with ⟨hT, hsig, h11, hz1, ht1, ht2, hac, hcl⟩
    first
      | exact hT | exact hsig | exact h11 | exact hz1
      | exact ht1 | exact ht2 | exact hac | exact hcl
      | exact hT.of_le (by omega) | exact hsig.of_le (by omega)

private theorem ovPrepEmitProg_spec {w : ℕ} (A B : List (List Bool)) (bufBase : ℕ)
    {s0A : Memory.State} (hd0 : Cslib.Complexity.OV.dim (A, B) ≠ 0)
    (hs0_A : ∀ r < A.length, ∀ j < Cslib.Complexity.OV.dim (A, B),
      s0A.mem (4 + r * Cslib.Complexity.OV.dim (A, B) + j) =
        if (A.getD r []).getD j false then 1 else 0)
    (hs0_B : ∀ q < B.length, ∀ j < Cslib.Complexity.OV.dim (A, B),
      s0A.mem (4 + A.length * Cslib.Complexity.OV.dim (A, B) + q * Cslib.Complexity.OV.dim (A, B) +
          j) =
        if (B.getD q []).getD j false then 1 else 0)
    (hbuf_ge : 4 + (A.length + B.length) * Cslib.Complexity.OV.dim (A, B) ≤ bufBase)
    (hfr_ge : bufBase + (2 + 2 * (Cslib.Complexity.OV.dim (A, B) + 4) +
        ((6 * Cslib.Complexity.OV.dim (A, B) + 29) * max A.length B.length + 2)) ≤ s0A.frontier)
    (hfit_fr : Fits w s0A.frontier)
    (hfit_sig : Fits w (11 * max A.length B.length + 2))
    (hfit_11 : Fits w 11) :
    let d := Cslib.Complexity.OV.dim (A, B)
    let M := max A.length B.length
    let N := A.length + B.length
    let emA : OVPrepEmitArgs := ⟨A.length, B.length, d, M, bufBase⟩
    let ptrEnd := (Memory.spec 0).clientResult s0A (ovPrepEmitProg emA)
    let s7 := (Memory.spec 0).clientState s0A (ovPrepEmitProg emA)
    let words' := encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2)
    OVPrepEmitSafe w emA s0A ∧
      (Memory.spec w).ValidHistory s0A ((Memory.spec w).clientHistory s0A (ovPrepEmitProg emA)) ∧
      memoryCost (ovPrepEmitProg emA) s0A ≤
        4 + (d + 3) + 3 * A.length + 3 * B.length + (4 * (N * d) + d) +
        (8 * M + 18 * A.length + 27 * B.length + 5) ∧
      ptrEnd = bufBase + words'.length ∧
      s7.frontier = s0A.frontier ∧
      (∀ a, a < bufBase ∨ ptrEnd ≤ a → s7.mem a = s0A.mem a) ∧
      MemSliceEq s7.mem bufBase words' := by
  dsimp only
  set d := Cslib.Complexity.OV.dim (A, B)
  set M := max A.length B.length
  set N := A.length + B.length
  set k := d + 4
  set lensBase := bufBase + 2 + k
  set textBase := bufBase + 2 + 2 * k
  set emA : OVPrepEmitArgs := ⟨A.length, B.length, d, M, bufBase⟩
  have hd_def : Cslib.Complexity.OV.dim (A, B) = d := rfl
  have hM_def : max A.length B.length = M := rfl
  have hN_def : A.length + B.length = N := rfl
  have hAM : A.length ≤ M := le_max_left _ _
  have hBM : B.length ≤ M := le_max_right _ _
  have h6d : (6 * d + 29) * M = 6 * M * d + 29 * M := by ring
  let s1 : Memory.State := ⟨Function.update (Function.update (Function.update s0A.mem
    bufBase (11 * M + 2)) (bufBase + 1) k) (bufBase + 2) 1, s0A.frontier⟩
  obtain ⟨hsf_z1, hv_z1, hmc_z1, hfr_z1, hmod_z1, hzero_z1⟩ :=
    zeroFillProg_spec (w := w) (base := bufBase + 3) (len := d + 3) (s₀ := s1)
      (by dsimp only [s1]; omega)
      (hfit_fr.of_le (by omega))
  set s2 := (Memory.spec 0).clientState s1 (zeroFillProg ⟨bufBase + 3, d + 3⟩)
  let s3 : Memory.State :=
    ⟨Function.update s2.mem lensBase (3 * A.length + 3 * B.length), s2.frontier⟩
  let tA0 : LinTripleArgs := ⟨textBase, 1, 1, 0, 0, 1 + 2 * M, 1, A.length⟩
  obtain ⟨hsf_t1, hv_t1, hmc_t1, hfr_t1, hmod_t1, hsl_t1⟩ :=
    linTripleProg_spec (w := w) tA0 (s₀ := s3)
      (by dsimp only [tA0, s3, textBase, k]; rw [hfr_z1]; dsimp only [s1]; omega)
      (hfit_fr.of_le (by dsimp only [tA0, textBase, k]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tA0] at hi ⊢; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tA0]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tA0] at hi ⊢; omega))
  set s4 := (Memory.spec 0).clientState s3 (linTripleProg tA0)
  let tB0 : LinTripleArgs := ⟨textBase + 3 * A.length, 1 + 3 * M, 1, 0, 0, 1 + M, 1, B.length⟩
  obtain ⟨hsf_t2, hv_t2, hmc_t2, hfr_t2, hmod_t2, hsl_t2⟩ :=
    linTripleProg_spec (w := w) tB0 (s₀ := s4)
      (by dsimp only [tB0, textBase, k]; rw [hfr_t1]; dsimp only [s3]
          rw [hfr_z1]; dsimp only [s1]; omega)
      (hfit_fr.of_le (by dsimp only [tB0, textBase, k]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tB0] at hi ⊢; omega))
      (fun i _ => hfit_sig.of_le (by dsimp only [tB0]; omega))
      (fun i hi => hfit_sig.of_le (by dsimp only [tB0] at hi ⊢; omega))
  set s5 := (Memory.spec 0).clientState s4 (linTripleProg tB0)
  have hs5_below : ∀ a < bufBase, s5.mem a = s0A.mem a := fun a ha => by
    rw [hmod_t2 a (by dsimp only [tB0, textBase]; omega),
      hmod_t1 a (by dsimp only [tA0, textBase]; omega)]
    dsimp only [s3]
    rw [Function.update_of_ne (by dsimp only [lensBase]; omega),
      hmod_z1 a (by omega)]
    dsimp only [s1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hfr5_eq : s5.frontier = s0A.frontier := by
    rw [hfr_t2, hfr_t1]; dsimp only [s3]; rw [hfr_z1]
  have h6Md_le : textBase + 3 * A.length + 3 * B.length + 6 * M * d ≤
      s0A.frontier - (2 + 8 * M + 6 * A.length + 9 * B.length) := by
    dsimp only [textBase, k]; omega
  obtain ⟨hsf_ac, hv_ac, hmc_ac, hptr1_eq, hlstC_le, hfr_ac, hmod_ac, hsl_lensC, hsl_txtC⟩ :=
    allCoordsProg_spec (w := w) A B lensBase (textBase + 3 * A.length + 3 * B.length) (s₀ := s5)
      (by omega)
      (fun r hr j hj => by
        rw [hs5_below _ (by
          change 4 + r * d + j < bufBase
          have h1 : (r + 1) * d ≤ N * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega)]
        exact hs0_A r hr j hj)
      (fun q hq j hj => by
        rw [hs5_below _ (by
          change 4 + A.length * d + q * d + j < bufBase
          have h1 : (A.length + q + 1) * d ≤ N * d := Nat.mul_le_mul_right d (by omega)
          have h2 : (A.length + q + 1) * d = A.length * d + q * d + d := by ring
          omega)]
        exact hs0_B q hq j hj)
      (by rw [hd_def, hN_def]; dsimp only [lensBase]; omega)
      (by dsimp only [textBase, lensBase, k]; omega)
      (by rw [hfr5_eq, hd_def, hM_def]; omega)
      (hfit_fr.of_le (by rw [hd_def, hM_def]; omega))
      hfit_sig (hfit_11.of_le (by omega))
  simp only [hd_def, hM_def] at hmc_ac hptr1_eq hlstC_le hmod_ac
  set acA : AllCoordsArgs := ⟨A.length, B.length, d, M, lensBase⟩
  set ptr1 := (Memory.spec 0).clientResult s5
    (allCoordsProg (acA, textBase + 3 * A.length + 3 * B.length))
  set s6 := (Memory.spec 0).clientState s5
    (allCoordsProg (acA, textBase + 3 * A.length + 3 * B.length))
  let clA : OVPrepCleanupArgs := ⟨A.length, B.length, d, M, lensBase, ptr1⟩
  obtain ⟨hsf_cl, hv_cl, hmc_cl, hptrEnd_eq, hfr_cl, hmod_cl, hsl_ld123, hsl_tail⟩ :=
    ovPrepCleanupProg_spec (w := w) A B lensBase ptr1 (s₀ := s6)
      (by dsimp only [textBase, lensBase, k] at hptr1_eq ⊢; omega)
      (by rw [hfr_ac, hfr5_eq, hM_def]; omega)
      (hfit_fr.of_le (by rw [hM_def]; omega))
      hfit_sig (hfit_11.of_le (by omega))
  simp only [hd_def, hM_def] at hmc_cl hptrEnd_eq hmod_cl
  set ptrEnd := (Memory.spec 0).clientResult s6 (ovPrepCleanupProg clA)
  set s7 := (Memory.spec 0).clientState s6 (ovPrepCleanupProg clA)
  have hfr7_eq : s7.frontier = s0A.frontier := by rw [hfr_cl, hfr_ac, hfr5_eq]
  set words' := encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2)
  have hlen_main : (ovMainString A B).length = 3 * A.length + 3 * B.length := by
    rw [ovMainString_val]; rw [List.length_append]
    have h1 := length_flatMap_triple (n := A.length)
      (fun r => (ovLeft r, ovPivot, ovSepP (max A.length B.length) r))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot, ovRight (max A.length B.length) s))
    rw [h1, h2]
  have hlen_k2 : (ovLen2Killer M).length = 2 + 8 * M := by
    rw [ovLen2Killer_val]
    have haux : ∀ m, ((List.range m).flatMap (fun t => [t, ovSepG M t])).length = 2 * m := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
        simp; omega
    rw [haux]; omega
  have hlen_P : (ovPKiller A B).length = 6 * A.length + 3 * B.length := by
    rw [ovPKiller_val]; rw [List.length_append, List.length_append]
    have h1 := length_flatMap_triple (n := A.length)
      (fun r => (ovLeft r, ovPivot, ovSepD (max A.length B.length) r))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot,
        ovSepD (max A.length B.length) (max A.length B.length + s)))
    have h3 := length_flatMap_triple (n := A.length)
      (fun r => (ovPivot, ovSepP (max A.length B.length) r,
        ovSepD (max A.length B.length) (2 * max A.length B.length + r)))
    rw [h1, h2, h3]; omega
  have hlen_Q : (ovQKiller A B).length = 6 * B.length := by
    rw [ovQKiller_val]; rw [List.length_append]
    have h1 := length_flatMap_triple (n := B.length)
      (fun s => (ovSepQ (max A.length B.length) s, ovPivot, ovSepD (max A.length B.length) s))
    have h2 := length_flatMap_triple (n := B.length)
      (fun s => (ovPivot, ovRight (max A.length B.length) s,
        ovSepD (max A.length B.length) (max A.length B.length + s)))
    rw [h1, h2]; omega
  have hwords'_eq := encodeGeneralKQuery_ovStrings A B
  dsimp only at hwords'_eq
  simp only [hd_def, hM_def] at hwords'_eq
  have hptrEnd_words : ptrEnd = bufBase + words'.length := by
    have hwl : words'.length = 2 + 2 * k + ((ovMainString A B).length +
        ((List.range d).flatMap (ovCoordString A B)).length +
        (ovLen2Killer M).length + (ovPKiller A B).length + (ovQKiller A B).length) := by
      dsimp only [words']; rw [hwords'_eq]; simp [k]; omega
    dsimp only [textBase, k] at hptr1_eq ⊢; omega
  have hmod_em : ∀ a, a < bufBase ∨ ptrEnd ≤ a → s7.mem a = s0A.mem a := fun a ha => by
    rw [hmod_cl a (by dsimp only [lensBase, textBase, k] at hptr1_eq ⊢; omega) (by omega),
      hmod_ac a (by dsimp only [lensBase, textBase, k] at hptr1_eq ⊢; omega)
        (by dsimp only [textBase, k] at hptr1_eq ⊢; omega),
      hmod_t2 a (by dsimp only [tB0, textBase, k] at hptr1_eq ⊢; omega),
      hmod_t1 a (by dsimp only [tA0, textBase, k] at hptr1_eq ⊢; omega)]
    dsimp only [s3]
    rw [Function.update_of_ne (by dsimp only [lensBase, textBase, k] at hptr1_eq ⊢; omega),
      hmod_z1 a (by dsimp only [textBase, k] at hptr1_eq ⊢; omega)]
    dsimp only [s1]
    rw [Function.update_of_ne (by dsimp only [textBase, k] at hptr1_eq ⊢; omega),
      Function.update_of_ne (by dsimp only [textBase, k] at hptr1_eq ⊢; omega),
      Function.update_of_ne (by dsimp only [textBase, k] at hptr1_eq ⊢; omega)]
  have hbuf_slice : MemSliceEq s7.mem bufBase words' := by
    have hpres_low : ∀ addr, addr < ptr1 →
        ¬(lensBase + (d + 1) ≤ addr ∧ addr < lensBase + (d + 4)) →
        s7.mem addr = s6.mem addr := fun addr h1 h2 => hmod_cl addr h2 (by omega)
    have hhdr : MemSliceEq s7.mem bufBase [11 * M + 2, d + 4, 1] := by
      intro q hq
      have hq3 : q < 3 := by simpa using hq
      have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [Nat.add_zero, hpres_low _ (by dsimp only [textBase, k] at hptr1_eq; omega)
              (by dsimp only [lensBase, k]; omega),
          hmod_ac _ (by dsimp only [lensBase, k]; omega) (by dsimp only [textBase, k]; omega),
          hmod_t2 _ (by dsimp only [tB0, textBase, k]; omega),
          hmod_t1 _ (by dsimp only [tA0, textBase, k]; omega)]
        dsimp only [s3]; rw [Function.update_of_ne (by dsimp only [lensBase, k]; omega),
          hmod_z1 _ (by omega)]
        dsimp only [s1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]; rfl
      · rw [hpres_low _ (by dsimp only [textBase, k] at hptr1_eq; omega)
              (by dsimp only [lensBase, k]; omega),
          hmod_ac _ (by dsimp only [lensBase, k]; omega) (by dsimp only [textBase, k]; omega),
          hmod_t2 _ (by dsimp only [tB0, textBase, k]; omega),
          hmod_t1 _ (by dsimp only [tA0, textBase, k]; omega)]
        dsimp only [s3]; rw [Function.update_of_ne (by dsimp only [lensBase, k]; omega),
          hmod_z1 _ (by omega)]
        dsimp only [s1]; rw [Function.update_of_ne (by omega), Function.update_self]; rfl
      · rw [hpres_low _ (by dsimp only [textBase, k] at hptr1_eq; omega)
              (by dsimp only [lensBase, k]; omega),
          hmod_ac _ (by dsimp only [lensBase, k]; omega) (by dsimp only [textBase, k]; omega),
          hmod_t2 _ (by dsimp only [tB0, textBase, k]; omega),
          hmod_t1 _ (by dsimp only [tA0, textBase, k]; omega)]
        dsimp only [s3]; rw [Function.update_of_ne (by dsimp only [lensBase, k]; omega),
          hmod_z1 _ (by omega)]
        dsimp only [s1]; rw [Function.update_self]; rfl
    have hbv : MemSliceEq s7.mem (bufBase + 3) (List.replicate (d + 3) 0) := by
      intro q hq
      simp only [List.length_replicate] at hq
      rw [hpres_low _ (by dsimp only [textBase, k] at hptr1_eq; omega)
            (by dsimp only [lensBase, k]; omega),
        hmod_ac _ (by dsimp only [lensBase, k]; omega) (by dsimp only [textBase, k]; omega),
        hmod_t2 _ (by dsimp only [tB0, textBase, k]; omega),
        hmod_t1 _ (by dsimp only [tA0, textBase, k]; omega)]
      dsimp only [s3]; rw [Function.update_of_ne (by dsimp only [lensBase, k]; omega)]
      simpa [List.getElem_replicate] using hzero_z1 q hq
    have hl0 : MemSliceEq s7.mem lensBase [(ovMainString A B).length] :=
      memSliceEq_singleton (by
        rw [hpres_low _ (by dsimp only [textBase, lensBase, k] at hptr1_eq ⊢; omega) (by omega),
          hmod_ac _ (by omega) (by dsimp only [textBase, lensBase, k]; omega),
          hmod_t2 _ (by dsimp only [tB0, textBase, lensBase, k]; omega),
          hmod_t1 _ (by dsimp only [tA0, textBase, lensBase, k]; omega)]
        dsimp only [s3]; rw [Function.update_self, hlen_main])
    have hlC : MemSliceEq s7.mem (lensBase + 1)
        ((List.range d).map (fun j => (ovCoordString A B j).length)) :=
      memSliceEq_congr hsl_lensC fun addr ha1 ha2 => by
        simp only [List.length_map, List.length_range] at ha2
        exact hpres_low _ (by dsimp only [textBase, lensBase, k] at hptr1_eq ⊢; omega) (by omega)
    have hS0 : MemSliceEq s7.mem textBase (ovMainString A B) := by
      rw [ovMainString_val]
      refine memSliceEq_append ?_ ?_
      · have heq1 : (List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepP M r]) =
            (List.range tA0.len).flatMap (fun i =>
              [tA0.a0 + tA0.da * i, tA0.b0 + tA0.db * i, tA0.c0 + tA0.dc * i]) := by
          apply List.flatMap_congr; intro r _; simp [tA0, ovLeft_val, ovPivot_val, ovSepP_val]
        rw [heq1]
        exact memSliceEq_congr hsl_t1 fun addr ha1 ha2 => by
          have hl := length_flatMap_triple (n := A.length)
            (fun r => (1 + 1 * r, 0 + 0 * r, 1 + 2 * M + 1 * r))
          dsimp only [tA0] at ha2 ⊢; rw [hl] at ha2
          rw [hpres_low _ (by omega) (by dsimp only [textBase, lensBase, k]; omega),
            hmod_ac _ (by dsimp only [textBase, lensBase, k]; omega) (by omega),
            hmod_t2 _ (by dsimp only [tB0]; omega)]
      · have hl1 := length_flatMap_triple (n := A.length)
          (fun r => (ovLeft r, ovPivot, ovSepP M r))
        rw [hl1]
        have heq2 : (List.range B.length).flatMap
            (fun s => [ovSepQ M s, ovPivot, ovRight M s]) =
            (List.range tB0.len).flatMap (fun i =>
              [tB0.a0 + tB0.da * i, tB0.b0 + tB0.db * i, tB0.c0 + tB0.dc * i]) := by
          apply List.flatMap_congr; intro s _; simp [tB0, ovSepQ_val, ovPivot_val, ovRight_val]
        rw [heq2]
        exact memSliceEq_congr hsl_t2 fun addr ha1 ha2 => by
          have hl := length_flatMap_triple (n := B.length)
            (fun s => (1 + 3 * M + 1 * s, 0 + 0 * s, 1 + M + 1 * s))
          dsimp only [tB0] at ha2 ⊢; rw [hl] at ha2
          rw [hpres_low _ (by omega) (by dsimp only [textBase, lensBase, k]; omega),
            hmod_ac _ (by dsimp only [textBase, lensBase, k]; omega) (by omega)]
    have hSC : MemSliceEq s7.mem (textBase + 3 * A.length + 3 * B.length)
        ((List.range d).flatMap (ovCoordString A B)) :=
      memSliceEq_congr hsl_txtC fun addr ha1 ha2 =>
        hpres_low _ (by omega) (by dsimp only [textBase, lensBase, k]; omega)
    dsimp only [words']; rw [hwords'_eq]
    have h1 := memSliceEq_append hhdr hbv
    have h2 := memSliceEq_append h1 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        show bufBase + (3 + (d + 3)) = lensBase by dsimp only [lensBase, k]; omega] using hl0)
    have h3 := memSliceEq_append h2 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        show bufBase + (3 + (d + 3) + 1) = lensBase + 1 by dsimp only [lensBase, k]; omega]
        using hlC)
    have h4 := memSliceEq_append h3 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        List.length_map, List.length_range,
        show bufBase + (3 + (d + 3) + 1 + d) = lensBase + (d + 1) by
          dsimp only [lensBase, k]; omega] using hsl_ld123)
    have h5 := memSliceEq_append h4 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        List.length_map, List.length_range,
        show bufBase + (3 + (d + 3) + 1 + d + 3) = textBase by dsimp only [textBase, k]; omega]
        using hS0)
    have h6 := memSliceEq_append h5 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        List.length_map, List.length_range, hlen_main,
        show bufBase + (3 + (d + 3) + 1 + d + 3 + (3 * A.length + 3 * B.length)) =
          textBase + 3 * A.length + 3 * B.length by dsimp only [textBase, k]; omega] using hSC)
    have h7 := memSliceEq_append h6 (by
      simpa only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        List.length_map, List.length_range, hlen_main,
        show bufBase + (3 + (d + 3) + 1 + d + 3 + (3 * A.length + 3 * B.length) +
          ((List.range d).flatMap (ovCoordString A B)).length) = ptr1 by
            dsimp only [textBase, k] at hptr1_eq ⊢; omega] using hsl_tail)
    simpa only [List.append_assoc] using h7
  have hem_st : (Memory.spec 0).clientState s0A (ovPrepEmitProg emA) = s7 := by
    unfold ovPrepEmitProg; dsimp only [emA]
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write]
    change (Memory.spec 0).clientState s1 _ = s7
    rw [clientState_bind, clientState_bind_write]
    change (Memory.spec 0).clientState s3 _ = s7
    rw [clientState_bind, clientState_bind, clientState_bind]
  have hem_res : (Memory.spec 0).clientResult s0A (ovPrepEmitProg emA) = ptrEnd := by
    unfold ovPrepEmitProg; dsimp only [emA]
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write]
    change (Memory.spec 0).clientResult s1 _ = ptrEnd
    rw [clientResult_bind, clientResult_bind_write]
    change (Memory.spec 0).clientResult s3 _ = ptrEnd
    rw [clientResult_bind, clientResult_bind, clientResult_bind]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [OVPrepEmitSafe, emA]
    exact ⟨hfit_fr.of_le (by omega), hfit_sig, hfit_11,
      hsf_z1, hsf_t1, hsf_t2, hsf_ac, hsf_cl⟩
  · unfold ovPrepEmitProg; dsimp only [emA]
    refine validHistory_write_bind (by omega) hfit_sig ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit_fr.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit_sig.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
    refine validHistory_bind_step hv_z1 ?_
    refine validHistory_write_bind
      (by rw [hfr_z1]; dsimp only [s1, lensBase, k]; omega)
      (hfit_sig.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 _)
    refine validHistory_bind_step hv_t1 ?_
    refine validHistory_bind_step hv_t2 ?_
    exact validHistory_bind_step hv_ac hv_cl
  · unfold ovPrepEmitProg; dsimp only [emA]
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write]
    change 1 + (1 + (1 + memoryCost _ s1)) ≤ _
    rw [memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write]
    change 1 + (1 + (1 + (memoryCost (zeroFillProg ⟨bufBase + 3, d + 3⟩) s1 +
      (1 + memoryCost _ s3)))) ≤ _
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind']
    change 1 + (1 + (1 + (memoryCost (zeroFillProg ⟨bufBase + 3, d + 3⟩) s1 +
      (1 + (memoryCost (linTripleProg tA0) s3 + (memoryCost (linTripleProg tB0) s4 +
      (memoryCost (allCoordsProg (acA, textBase + 3 * A.length + 3 * B.length)) s5 +
      memoryCost (ovPrepCleanupProg clA) s6))))))) ≤ _
    have hmc_t1' : memoryCost (linTripleProg tA0) s3 ≤ 3 * A.length := hmc_t1
    have hmc_t2' : memoryCost (linTripleProg tB0) s4 ≤ 3 * B.length := hmc_t2
    have hmc_ac' : memoryCost (allCoordsProg (acA, textBase + 3 * A.length + 3 * B.length)) s5 ≤
        4 * (N * d) + d := by
      have h1 : (4 * A.length + 4 * B.length + 1) * d = 4 * (N * d) + d := by ring
      omega
    have hmc_cl' : memoryCost (ovPrepCleanupProg clA) s6 ≤
        8 * M + 18 * A.length + 27 * B.length + 5 := hmc_cl
    rw [hd_def]; omega
  · rw [hem_res]; exact hptrEnd_words
  · rw [hem_st]; exact hfr7_eq
  · rw [hem_st, hem_res]; exact hmod_em
  · rw [hem_st]; exact hbuf_slice

private structure OVPrepTailArgs where
  bufBase : ℕ
  textBase : ℕ
  k : ℕ
  ptrEnd : ℕ
  allocEnd : ℕ

private word_enc_structure encOVPrepTailArgs : OVPrepTailArgs where
  bufBase : wordWords, textBase : wordWords, k : wordWords,
  ptrEnd : wordWords, allocEnd : wordWords

private instance : WordEncoding OVPrepTailArgs := ⟨5, encOVPrepTailArgs⟩

private def ovPrepTailProg (C_t : ℕ) (a : OVPrepTailArgs) : Memory.Prog ℕ := do
  let len' := a.ptrEnd - a.bufBase
  let n := a.ptrEnd - a.textBase
  Memory.write 0 len'
  let _ ← copySliceProg ⟨1, a.bufBase, len'⟩
  let _ ← zeroFillProg ⟨1 + len', a.allocEnd - (1 + len')⟩
  pure (C_t * (3 * (n + a.k) + (n + a.k) * a.k) + 3)

private def OVPrepTailSafe (C_t w : ℕ) (a : OVPrepTailArgs) (s₀ : Memory.State) : Prop :=
  let len' := a.ptrEnd - a.bufBase
  let n := a.ptrEnd - a.textBase
  let s8 : Memory.State := ⟨Function.update s₀.mem 0 len', s₀.frontier⟩
  let s9 := (Memory.spec 0).clientState s8 (copySliceProg ⟨1, a.bufBase, len'⟩)
  Fits w a.allocEnd ∧ Fits w C_t ∧
    Fits w (3 * (n + a.k) + (n + a.k) * a.k) ∧
    Fits w (C_t * (3 * (n + a.k) + (n + a.k) * a.k) + 3) ∧
    a.bufBase ≤ a.ptrEnd ∧ a.textBase ≤ a.ptrEnd ∧ a.ptrEnd ≤ a.allocEnd ∧
    1 + len' ≤ a.allocEnd ∧
    CopySliceSafe w ⟨1, a.bufBase, len'⟩ s8 ∧
    ZeroFillSafe w ⟨1 + len', a.allocEnd - (1 + len')⟩ s9

private theorem ovPrepTailProg_realizes (C_t : ℕ) :
    Realizes .exact (ovPrepTailProg C_t) encOVPrepTailArgs wordWords
      (OVPrepTailSafe C_t) (fun _ _ => 0) := by
  unfold ovPrepTailProg
  realize [copySliceProg_realizes, zeroFillProg_realizes]
  all_goals
    rcases h with ⟨hfr, hCt, hterm, hret, hle1, hle2, hleP, hle3, hcp, hz2⟩
    first
      | exact hCt | exact hterm | exact hret
      | exact hle1 | exact hle2 | exact hle3 | exact hcp | exact hz2
      | exact hfr.of_le (by omega) | exact hterm.of_le (by omega) | exact hret.of_le (by omega)

private structure OVPrepBodyArgs where
  nA : ℕ
  nB : ℕ
  d : ℕ
  M : ℕ

private word_enc_structure encOVPrepBodyArgs : OVPrepBodyArgs where
  nA : wordWords, nB : wordWords, d : wordWords, M : wordWords

private instance : WordEncoding OVPrepBodyArgs := ⟨4, encOVPrepBodyArgs⟩

private def ovPrepBodyProg (C_t : ℕ) (a : OVPrepBodyArgs) : Memory.Prog ℕ := do
  let k := a.d + 4
  let maxWords := 2 + 2 * k + ((6 * a.d + 29) * a.M + 2)
  let allocStart ← Memory.allocDirty (2 * maxWords)
  let bufBase := allocStart + maxWords
  let ptrEnd ← ovPrepEmitProg ⟨a.nA, a.nB, a.d, a.M, bufBase⟩
  ovPrepTailProg C_t ⟨bufBase, bufBase + 2 + 2 * k, k, ptrEnd, allocStart + 2 * maxWords⟩

private def OVPrepBodySafe (C_t w : ℕ) (a : OVPrepBodyArgs) (s₀ : Memory.State) : Prop :=
  let k := a.d + 4
  let maxWords := 2 + 2 * k + ((6 * a.d + 29) * a.M + 2)
  let allocStart := s₀.frontier
  let bufBase := allocStart + maxWords
  let s0A : Memory.State := ⟨s₀.mem, allocStart + 2 * maxWords⟩
  let ptrEnd := (Memory.spec 0).clientResult s0A (ovPrepEmitProg ⟨a.nA, a.nB, a.d, a.M, bufBase⟩)
  let s7 := (Memory.spec 0).clientState s0A (ovPrepEmitProg ⟨a.nA, a.nB, a.d, a.M, bufBase⟩)
  Fits w (allocStart + 2 * maxWords) ∧ Fits w (6 * a.d + 29) ∧
    OVPrepEmitSafe w ⟨a.nA, a.nB, a.d, a.M, bufBase⟩ s0A ∧
    OVPrepTailSafe C_t w ⟨bufBase, bufBase + 2 + 2 * k, k, ptrEnd, allocStart + 2 * maxWords⟩ s7

private theorem ovPrepBodyProg_realizes (C_t : ℕ) :
    Realizes .exact (ovPrepBodyProg C_t) encOVPrepBodyArgs wordWords
      (OVPrepBodySafe C_t) (fun _ _ => 0) := by
  unfold ovPrepBodyProg
  realize [ovPrepEmitProg_realizes, ovPrepTailProg_realizes C_t]
  all_goals
    rcases h with ⟨hfr, h6d, hem, htl⟩
    first
      | exact hfr | exact h6d | exact hem | exact htl
      | exact hfr.of_le (by omega)

public section

/-- `O(N · d)` Word-RAM preprocessor transforming `State.init (encodeOVInstance A B)` in place into
`encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * max |A| |B| + 2)` (with exact zero memory
above the encoded words). Returns `0` when `A = [] ∨ B = []`, `1` when `A ≠ [] ∧ B ≠ [] ∧ d = 0`,
and `C_t * (3 * (n + k) + (n + k) * k) + 3` (`= budget + 2`) otherwise. -/
def ovPrepProg (C_t : ℕ) (_ : Unit) : Memory.Prog ℕ := do
  let nA ← Memory.read 1
  let nB ← Memory.read 2
  let d ← Memory.read 3
  if nA = 0 then
    pure 0
  else if nB = 0 then
    pure 0
  else if d = 0 then
    pure 1
  else if nA ≤ nB then
    ovPrepBodyProg C_t ⟨nA, nB, d, nB⟩
  else
    ovPrepBodyProg C_t ⟨nA, nB, d, nA⟩

/-- Safety precondition for `ovPrepProg C_t`. -/
def OVPrepSafe (C_t w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  let nA := s₀.mem 1
  let nB := s₀.mem 2
  let d := s₀.mem 3
  Fits w 3 ∧
  (nA ≠ 0 → nB ≠ 0 → d ≠ 0 →
    if nA ≤ nB then
      OVPrepBodySafe C_t w ⟨nA, nB, d, nB⟩ s₀
    else
      OVPrepBodySafe C_t w ⟨nA, nB, d, nA⟩ s₀)

/-- `realize` certificate for `ovPrepProg C_t`. -/
theorem ovPrepProg_realizes (C_t : ℕ) :
    Realizes .exact (ovPrepProg C_t) unitWords wordWords (OVPrepSafe C_t) (fun _ _ => 0) := by
  unfold ovPrepProg
  realize [ovPrepBodyProg_realizes C_t]
  all_goals
    rcases h with ⟨h3, hbody⟩
    first
      | exact h3 | exact h3.of_le (by omega)
      | (have hb := hbody (by assumption) (by assumption) (by assumption)
         first
           | (rw [ite_eq_left (by omega)] at hb; exact hb)
           | (rw [ite_eq_right (by omega)] at hb; exact hb))

/-- **Complete `O(N · d)` Specification of `ovPrepProg C_t`**:
From `s₀ = Memory.State.init (encodeOVInstance A B)` with `N = |A| + |B|` and `d = OV.dim (A, B)`:
- If `A = [] ∨ B = []`, returns `0` in `≤ 3` ops.
- If `A ≠ [] ∧ B ≠ [] ∧ d = 0`, returns `1` in `≤ 3` ops.
- Otherwise (`1 ≤ |A|, |B|, d`), writes `encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11*M+2)`
  in place at `mem[0..len']` with exact zero memory above `len'` (so `s'.mem =
  (Data.init words').mem` on ALL `a : ℕ`), runs in `≤ 200 * ((N + 1) * (d + 1) + 1)` ops, and
  returns `C_t * (3 * (n + k) + (n + k) * k) + 3` (`n = totalLen (ovStrings A B)`, `k = d + 4`). -/
theorem ovPrepProg_spec {C_t w : ℕ} (A B : List (List Bool))
    (hfit : Fits w ((C_t + 1) * (300 * ((A.length + B.length + 1) *
      (Cslib.Complexity.OV.dim (A, B) + 1) + 1) ^ 2))) :
    let words := encodeOVInstance A B
    let s₀ := Memory.State.init words
    let d := Cslib.Complexity.OV.dim (A, B)
    let M := max A.length B.length
    let ret := (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ())
    let s' := (Memory.spec 0).clientState s₀ (ovPrepProg C_t ())
    OVPrepSafe C_t w () s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (ovPrepProg C_t ())) ∧
      memoryCost (ovPrepProg C_t ()) s₀ ≤
        200 * ((A.length + B.length + 1) * (d + 1) + 1) ∧
      (A = [] ∨ B = [] → ret = 0) ∧
      (A ≠ [] → B ≠ [] → d = 0 → ret = 1) ∧
      (A ≠ [] → B ≠ [] → d ≠ 0 →
        let words' := encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2)
        let n := totalLen (ovStrings A B)
        let k := d + 4
        s'.mem = (Data.init (r := 0) words').mem ∧
        ret = C_t * (3 * (n + k) + (n + k) * k) + 3) := by
  dsimp only
  set words := encodeOVInstance A B
  set s₀ := Memory.State.init words
  set d := Cslib.Complexity.OV.dim (A, B)
  set M := max A.length B.length
  set N := A.length + B.length
  have hAM : A.length ≤ M := le_max_left _ _
  have hBM : B.length ≤ M := le_max_right _ _
  have hMN : M ≤ N := by omega
  have hwords_len : words.length = 3 + N * d := length_encodeOVInstance A B
  have hs0_fr : s₀.frontier = 4 + N * d := by change words.length + 1 = _; omega
  have hs0_1 : s₀.mem 1 = A.length := by
    change words.getD 0 0 = _; simp [words, encodeOVInstance_val]
  have hs0_2 : s₀.mem 2 = B.length := by
    change words.getD 1 0 = _; simp [words, encodeOVInstance_val]
  have hs0_3 : s₀.mem 3 = d := by
    change words.getD 2 0 = _; simp [words, encodeOVInstance_val]; rfl
  have hs0_zero : ∀ a, s₀.frontier ≤ a → s₀.mem a = 0 := fun a ha => by
    cases a with
    | zero => omega
    | succ q =>
      change words.getD q 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hS_sq : ((N + 1) * (d + 1) + 1) ≤ ((N + 1) * (d + 1) + 1) ^ 2 :=
    Nat.le_self_pow (by omega) _
  have hS_pos : 2 ≤ (N + 1) * (d + 1) + 1 := by
    have : 1 ≤ (N + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos d); omega
  have hfit_lin : ∀ m ≤ 300 * ((N + 1) * (d + 1) + 1), Fits w m := fun m hm =>
    hfit.of_le (by
      have h1 : 300 * ((N + 1) * (d + 1) + 1) ≤ 300 * ((N + 1) * (d + 1) + 1) ^ 2 :=
        Nat.mul_le_mul_left _ hS_sq
      have h2 : 300 * ((N + 1) * (d + 1) + 1) ^ 2 ≤
          (C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos C_t)
      omega)
  -- Handle degenerate branches `A = []`, `B = []`, `d = 0` first
  by_cases hA0 : A.length = 0
  · have hAnil : A = [] := List.eq_nil_of_length_eq_zero hA0
    have hres : (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ()) = 0 := by
      unfold ovPrepProg
      rw [clientResult_bind_read, hs0_1, clientResult_bind_read, hs0_2, clientResult_bind_read,
        hs0_3, ite_eq_left hA0, clientResult_pure]
    refine ⟨⟨hfit_lin 3 (by omega), fun h => absurd hA0 h⟩,
      by unfold ovPrepProg
         refine validHistory_read_bind (by omega) ?_; rw [hs0_1]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_2]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_3, ite_eq_left hA0]
         exact validHistory_pure w _ _,
      by unfold ovPrepProg
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_2,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_3,
           ite_eq_left hA0, memoryCost_pure]; omega,
      fun _ => hres, fun h => absurd hAnil h, fun h => absurd hAnil h⟩
  by_cases hB0 : B.length = 0
  · have hBnil : B = [] := List.eq_nil_of_length_eq_zero hB0
    have hres : (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ()) = 0 := by
      unfold ovPrepProg
      rw [clientResult_bind_read, hs0_1, clientResult_bind_read, hs0_2, clientResult_bind_read,
        hs0_3, ite_eq_right hA0, ite_eq_left hB0, clientResult_pure]
    refine ⟨⟨hfit_lin 3 (by omega), fun _ h => absurd hB0 h⟩,
      by unfold ovPrepProg
         refine validHistory_read_bind (by omega) ?_; rw [hs0_1]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_2]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_3, ite_eq_right hA0, ite_eq_left hB0]
         exact validHistory_pure w _ _,
      by unfold ovPrepProg
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_2,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_3,
           ite_eq_right hA0, ite_eq_left hB0, memoryCost_pure]; omega,
      fun _ => hres, fun _ h => absurd hBnil h, fun _ h => absurd hBnil h⟩
  by_cases hd0 : d = 0
  · have hres : (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ()) = 1 := by
      unfold ovPrepProg
      rw [clientResult_bind_read, hs0_1, clientResult_bind_read, hs0_2, clientResult_bind_read,
        hs0_3, ite_eq_right hA0, ite_eq_right hB0, ite_eq_left hd0, clientResult_pure]
    refine ⟨⟨hfit_lin 3 (by omega), fun _ _ h => absurd hd0 h⟩,
      by unfold ovPrepProg
         refine validHistory_read_bind (by omega) ?_; rw [hs0_1]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_2]
         refine validHistory_read_bind (by omega) ?_; rw [hs0_3, ite_eq_right hA0,
           ite_eq_right hB0, ite_eq_left hd0]
         exact validHistory_pure w _ _,
      by unfold ovPrepProg
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_2,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_3,
           ite_eq_right hA0, ite_eq_right hB0, ite_eq_left hd0, memoryCost_pure]; omega,
      fun h => by rcases h with rfl | rfl <;> simp at hA0 hB0,
      fun _ _ _ => hres, fun _ _ h => absurd hd0 h⟩
  -- Non-degenerate branch: `1 ≤ A.length`, `1 ≤ B.length`, `1 ≤ d`
  have hbody_ite :
      (if A.length ≤ B.length then ovPrepBodyProg C_t ⟨A.length, B.length, d, B.length⟩
       else ovPrepBodyProg C_t ⟨A.length, B.length, d, A.length⟩) =
      ovPrepBodyProg C_t ⟨A.length, B.length, d, M⟩ := by
    dsimp only [M]; split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (by omega)]
  have hflat_len : ∀ (m : ℕ) (f : ℕ → ℕ → ℕ),
      ((List.range m).flatMap (fun i => (List.range d).map (f i))).length = m * d := by
    intro m f; induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        List.length_map, List.length_range, Nat.succ_mul]
  have hs0_A : ∀ r < A.length, ∀ j < d,
      s₀.mem (4 + r * d + j) = if (A.getD r []).getD j false then 1 else 0 := fun r hr j hj => by
    have hidx : 4 + r * d + j = (3 + (r * d + j)) + 1 := by omega
    rw [hidx]; change (words[3 + (r * d + j)]?).getD 0 = _
    have hlenA := hflat_len A.length (fun i j => if (A.getD i []).getD j false then 1 else 0)
    have hltA : r * d + j < A.length * d := by
      have h1 : (r + 1) * d ≤ A.length * d := Nat.mul_le_mul_right d hr
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hw_eq : words = [A.length, B.length, d] ++
        (List.range A.length).flatMap (fun i =>
          (List.range d).map (fun j => if (A.getD i []).getD j false then 1 else 0)) ++
        (List.range B.length).flatMap (fun i =>
          (List.range d).map (fun j => if (B.getD i []).getD j false then 1 else 0)) := rfl
    have hlen_lt : 3 + (r * d + j) < ([A.length, B.length, d] ++
        (List.range A.length).flatMap (fun i => (List.range d).map
          (fun j => if (A.getD i []).getD j false then 1 else 0))).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlenA]; omega
    rw [hw_eq, List.getElem?_append_left hlen_lt, List.getElem?_append_right (by simp),
      show 3 + (r * d + j) - [A.length, B.length, d].length = r * d + j by simp,
      List.getElem?_eq_getElem (by rw [hlenA]; exact hltA), Option.getD_some]
    exact flatMap_range_getElem_eq A.length d
      (fun i j => if (A.getD i []).getD j false then 1 else 0) r j hr hj
  have hs0_B : ∀ q < B.length, ∀ j < d,
      s₀.mem (4 + A.length * d + q * d + j) =
        if (B.getD q []).getD j false then 1 else 0 := fun q hq j hj => by
    have hidx : 4 + A.length * d + q * d + j = (3 + A.length * d + (q * d + j)) + 1 := by omega
    rw [hidx]; change (words[3 + A.length * d + (q * d + j)]?).getD 0 = _
    have hlenA := hflat_len A.length (fun i j => if (A.getD i []).getD j false then 1 else 0)
    have hlenB := hflat_len B.length (fun i j => if (B.getD i []).getD j false then 1 else 0)
    have hltB : q * d + j < B.length * d := by
      have h1 : (q + 1) * d ≤ B.length * d := Nat.mul_le_mul_right d hq
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hw_eq : words = [A.length, B.length, d] ++
        (List.range A.length).flatMap (fun i =>
          (List.range d).map (fun j => if (A.getD i []).getD j false then 1 else 0)) ++
        (List.range B.length).flatMap (fun i =>
          (List.range d).map (fun j => if (B.getD i []).getD j false then 1 else 0)) := rfl
    have hlen_ge : ([A.length, B.length, d] ++
        (List.range A.length).flatMap (fun i => (List.range d).map
          (fun j => if (A.getD i []).getD j false then 1 else 0))).length ≤
        3 + A.length * d + (q * d + j) := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlenA]; omega
    have hsub : 3 + A.length * d + (q * d + j) - ([A.length, B.length, d] ++
        (List.range A.length).flatMap (fun i => (List.range d).map
          (fun j => if (A.getD i []).getD j false then 1 else 0))).length = q * d + j := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlenA]; omega
    rw [hw_eq, List.getElem?_append_right hlen_ge, hsub,
      List.getElem?_eq_getElem (by rw [hlenB]; exact hltB), Option.getD_some]
    exact flatMap_range_getElem_eq B.length d
      (fun i j => if (B.getD i []).getD j false then 1 else 0) q j hq hj
  -- Bounds on buffer addresses and `words'` length
  set k := d + 4
  set maxWords := 2 + 2 * k + ((6 * d + 29) * M + 2)
  set allocStart := s₀.frontier
  set bufBase := allocStart + maxWords
  set textBase := bufBase + 2 + 2 * k
  have h6d : (6 * d + 29) * M = 6 * (M * d) + 29 * M := by ring
  have hmax_le : maxWords ≤ 35 * ((N + 1) * (d + 1) + 1) := by
    have hMd : M * d ≤ N * d := Nat.mul_le_mul_right d hMN
    have hNd : (N + 1) * (d + 1) = N * d + N + d + 1 := by ring
    dsimp only [maxWords, k]; omega
  have hfr_end_le : allocStart + 2 * maxWords ≤ 80 * ((N + 1) * (d + 1) + 1) := by
    have hNd : (N + 1) * (d + 1) = N * d + N + d + 1 := by ring
    rw [hs0_fr]; omega
  have hfit_end : Fits w (allocStart + 2 * maxWords) := hfit_lin _ (by omega)
  have hfit_sig : Fits w (11 * M + 2) := hfit_lin _ (by
    have : N ≤ (N + 1) * (d + 1) := by
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (N + 1) * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos d)
    omega)
  have hd_def : Cslib.Complexity.OV.dim (A, B) = d := rfl
  have hM_def : max A.length B.length = M := rfl
  have hN_def : A.length + B.length = N := rfl
  let s0A : Memory.State := ⟨s₀.mem, allocStart + 2 * maxWords⟩
  let emA : OVPrepEmitArgs := ⟨A.length, B.length, d, M, bufBase⟩
  obtain ⟨hem_sf, hem_vh, hem_mc, hptrEnd_words, hfr7_eq, hmod_em, hbuf_slice⟩ :=
    ovPrepEmitProg_spec (w := w) A B bufBase (s0A := s0A) hd0 hs0_A hs0_B
      (by rw [hd_def, hN_def]; dsimp only [bufBase]; rw [hs0_fr]; omega)
      (by rw [hd_def, hM_def]; dsimp only [s0A, bufBase, maxWords, k]; omega)
      hfit_end hfit_sig (hfit_lin 11 (by omega))
  simp only [hd_def, hM_def, hN_def] at hem_mc hptrEnd_words
  set ptrEnd := (Memory.spec 0).clientResult s0A (ovPrepEmitProg emA)
  set s7 := (Memory.spec 0).clientState s0A (ovPrepEmitProg emA)
  set words' := encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2)
  set len' := ptrEnd - bufBase
  set n := ptrEnd - textBase
  have hlen'_eq : len' = words'.length := by omega
  have hwords'_len : words'.length = 2 + 2 * k + totalLen (ovStrings A B) :=
    length_encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2)
  have hn_eq : n = totalLen (ovStrings A B) := by
    dsimp only [n, textBase]; omega
  have hlen'_le : len' ≤ maxWords := by
    have htot := ovStrings_totalLen_le A B
    simp only [hd_def, hM_def] at htot
    dsimp only [maxWords, k]; omega
  -- Copy `bufBase[0..len')` → `mem[1..1+len')` and zero-fill `[1+len'..allocStart+2*maxWords)`
  let s8 : Memory.State := ⟨Function.update s7.mem 0 len', s7.frontier⟩
  have hvals_fit : ∀ i < len', Fits w (s8.mem (bufBase + i)) := fun i hi => by
    dsimp only [s8]
    rw [Function.update_of_ne (by dsimp only [bufBase]; rw [hs0_fr]; omega),
      hbuf_slice i (by omega)]
    have hmem_w : words'[i]'(by omega) ∈ words' := List.getElem_mem _
    generalize hval : words'[i]'(by omega) = val at hmem_w ⊢
    have hlt_w : val ≤ max (11 * M + 2) maxWords := by
      dsimp only [words'] at hmem_w; rw [encodeGeneralKQuery_val] at hmem_w
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_finRange, true_and] at hmem_w
      rcases hmem_w with (((rfl | rfl) | ⟨idx, rfl⟩) | ⟨idx, rfl⟩) | hcat_mem
      · exact le_max_left _ _
      · exact le_trans (by dsimp only [maxWords, k]; omega) (le_max_right _ _)
      · split_ifs <;> exact le_trans (by omega) (le_max_left _ _)
      · have hle : (ovStrings A B idx).length ≤ totalLen (ovStrings A B) := by
          have := stringOffset_add_length_le (ovStrings A B) idx
          rw [length_concatStrings] at this; omega
        have htot := ovStrings_totalLen_le A B
        simp only [hd_def, hM_def] at htot
        exact le_trans (by dsimp only [maxWords, k]; omega) (le_max_right _ _)
      · obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hcat_mem
        obtain ⟨⟨idx, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate (ovStrings A B) hpos
        dsimp only at hr hsum
        have hch : val ∈ ovStrings A B idx := by
          rw [← hget]
          have h1 : (concatStrings (ovStrings A B))[pos]'hpos = (ovStrings A B idx)[r]'hr := by
            convert getElem_concatStrings_at (ovStrings A B) idx hr using 2; exact hsum.symm
          rw [h1]; exact List.getElem_mem hr
        have hlt := ovStrings_alphabet_lt A B idx _ hch
        exact le_trans (le_of_lt hlt) (le_max_left _ _)
    exact (hfit_lin _ (by
      rcases max_cases (11 * M + 2) maxWords with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
      · have : N ≤ (N + 1) * (d + 1) := by
          calc N ≤ N + 1 := Nat.le_succ N
            _ = (N + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (N + 1) * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos d)
        omega
      · omega)).of_le hlt_w
  obtain ⟨hsf_cp, hv_cp, hmc_cp, hfr_cp, hmod_cp, hdone_cp⟩ :=
    copySliceProg_spec (w := w) ⟨1, bufBase, len'⟩ (s₀ := s8)
      (Or.inl (by dsimp only [bufBase]; rw [hs0_fr]; omega))
      (by dsimp only [s8]; rw [hfr7_eq]; dsimp only [s0A, bufBase]; omega)
      (by dsimp only [s8]; rw [hfr7_eq]; dsimp only [s0A]; rw [hs0_fr]; omega)
      (hfit_end.of_le (by dsimp only [bufBase]; omega))
      (hfit_end.of_le (by dsimp only; rw [hs0_fr]; omega))
      hvals_fit
  set s9 := (Memory.spec 0).clientState s8 (copySliceProg ⟨1, bufBase, len'⟩)
  obtain ⟨hsf_z2, hv_z2, hmc_z2, hfr_z2, hmod_z2, hzero_z2⟩ :=
    zeroFillProg_spec (w := w) (base := 1 + len') (len := allocStart + 2 * maxWords - (1 + len'))
      (s₀ := s9)
      (by rw [hfr_cp]; dsimp only [s8]; rw [hfr7_eq]; dsimp only [s0A]; rw [hs0_fr]; omega)
      (hfit_end.of_le (by rw [hs0_fr]; omega))
  set s10 := (Memory.spec 0).clientState s9
    (zeroFillProg ⟨1 + len', allocStart + 2 * maxWords - (1 + len')⟩)
  have hs10_above : ∀ a, allocStart + 2 * maxWords ≤ a → s10.mem a = 0 := fun a ha => by
    rw [hmod_z2 a (by rw [hs0_fr] at ha ⊢; omega),
      hmod_cp a (by dsimp only; omega)]
    dsimp only [s8]
    rw [Function.update_of_ne (by omega),
      hmod_em a (Or.inr (by omega))]
    exact hs0_zero a (by omega)
  have hs10_init : s10.mem = (Data.init (r := 0) words').mem := by
    refine mem_eq_dataInit_of_slice ?_ ?_ ?_
    · rw [hmod_z2 0 (by omega), hmod_cp 0 (by dsimp only; omega)]
      dsimp only [s8]; rw [Function.update_self, hlen'_eq]
    · intro p hp
      rw [hmod_z2 (1 + p) (by omega), hdone_cp p (by dsimp only; omega)]
      dsimp only [s8]
      rw [Function.update_of_ne (by dsimp only [bufBase]; rw [hs0_fr]; omega)]
      exact hbuf_slice p hp
    · intro a ha
      by_cases hlt : a < allocStart + 2 * maxWords
      · have := hzero_z2 (a - (1 + len')) (by omega)
        rwa [show 1 + len' + (a - (1 + len')) = a by omega] at this
      · exact hs10_above a (by omega)
  have hterm_le : 3 * (n + k) + (n + k) * k ≤ 290 * ((N + 1) * (d + 1) + 1) ^ 2 := by
    have hnk_le : n + k ≤ maxWords := by dsimp only [n, textBase]; omega
    have h1 : n + k ≤ 35 * ((N + 1) * (d + 1) + 1) := le_trans hnk_le hmax_le
    have h2 : k + 3 ≤ 8 * ((N + 1) * (d + 1) + 1) := by
      have : d + 1 ≤ (N + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
      dsimp only [k]; omega
    calc 3 * (n + k) + (n + k) * k = (n + k) * (k + 3) := by ring
      _ ≤ (35 * ((N + 1) * (d + 1) + 1)) * (8 * ((N + 1) * (d + 1) + 1)) :=
          Nat.mul_le_mul h1 h2
      _ = 280 * ((N + 1) * (d + 1) + 1) ^ 2 := by ring
      _ ≤ 290 * ((N + 1) * (d + 1) + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hfit_term : Fits w (3 * (n + k) + (n + k) * k) := hfit.of_le (by
    have h1 : 290 * ((N + 1) * (d + 1) + 1) ^ 2 ≤ 300 * ((N + 1) * (d + 1) + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 300 * ((N + 1) * (d + 1) + 1) ^ 2 ≤
        (C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos C_t)
    omega)
  have hfit_ret : Fits w (C_t * (3 * (n + k) + (n + k) * k) + 3) := by
    refine hfit.of_le ?_
    calc C_t * (3 * (n + k) + (n + k) * k) + 3
        ≤ C_t * (290 * ((N + 1) * (d + 1) + 1) ^ 2) + 3 := by
            have := Nat.mul_le_mul_left C_t hterm_le; omega
      _ ≤ C_t * (300 * ((N + 1) * (d + 1) + 1) ^ 2) + 300 * ((N + 1) * (d + 1) + 1) ^ 2 := by
            have h1 := Nat.mul_le_mul_left C_t
              (Nat.mul_le_mul_right (((N + 1) * (d + 1) + 1) ^ 2) (show 290 ≤ 300 by omega))
            have h2 : 3 ≤ 300 * ((N + 1) * (d + 1) + 1) ^ 2 := by omega
            omega
      _ = (C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2) := by ring
  have hfit_6d : Fits w (6 * d + 29) := hfit_lin _ (by
    have : d + 1 ≤ (N + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    omega)
  let tlA : OVPrepTailArgs := ⟨bufBase, textBase, k, ptrEnd, allocStart + 2 * maxWords⟩
  have htail_sf : OVPrepTailSafe C_t w tlA s7 := by
    change Fits w (allocStart + 2 * maxWords) ∧ Fits w C_t ∧
      Fits w (3 * (n + k) + (n + k) * k) ∧
      Fits w (C_t * (3 * (n + k) + (n + k) * k) + 3) ∧
      bufBase ≤ ptrEnd ∧ textBase ≤ ptrEnd ∧ ptrEnd ≤ allocStart + 2 * maxWords ∧
      1 + len' ≤ allocStart + 2 * maxWords ∧
      CopySliceSafe w ⟨1, bufBase, len'⟩ s8 ∧
      ZeroFillSafe w ⟨1 + len', allocStart + 2 * maxWords - (1 + len')⟩ s9
    exact ⟨hfit_end, hfit.of_le (by
        calc C_t ≤ C_t + 1 := Nat.le_succ _
          _ = (C_t + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (C_t + 1) * (300 * ((N + 1) * (d + 1) + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (by omega)),
      hfit_term, hfit_ret, by omega, by dsimp only [textBase]; omega,
      by omega, by rw [hs0_fr]; omega, hsf_cp, hsf_z2⟩
  have hbody_sf : OVPrepBodySafe C_t w ⟨A.length, B.length, d, M⟩ s₀ := by
    change Fits w (allocStart + 2 * maxWords) ∧ Fits w (6 * d + 29) ∧
      OVPrepEmitSafe w emA s0A ∧ OVPrepTailSafe C_t w tlA s7
    exact ⟨hfit_end, hfit_6d, hem_sf, htail_sf⟩
  have hst_all : (Memory.spec 0).clientState s₀ (ovPrepProg C_t ()) = s10 := by
    unfold ovPrepProg
    rw [clientState_bind_read, hs0_1, clientState_bind_read, hs0_2, clientState_bind_read, hs0_3,
      ite_eq_right hA0, ite_eq_right hB0, ite_eq_right hd0, hbody_ite]
    unfold ovPrepBodyProg; dsimp only
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientState s0A _ = s10
    rw [clientState_bind]
    change (Memory.spec 0).clientState s7 (ovPrepTailProg C_t tlA) = s10
    unfold ovPrepTailProg; dsimp only [tlA]
    rw [clientState_bind_write]
    change (Memory.spec 0).clientState s8 _ = s10
    rw [clientState_bind, clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (ovPrepProg C_t ()) =
      C_t * (3 * (n + k) + (n + k) * k) + 3 := by
    unfold ovPrepProg
    rw [clientResult_bind_read, hs0_1, clientResult_bind_read, hs0_2, clientResult_bind_read, hs0_3,
      ite_eq_right hA0, ite_eq_right hB0, ite_eq_right hd0, hbody_ite]
    unfold ovPrepBodyProg; dsimp only
    rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s0A _ = _
    rw [clientResult_bind]
    change (Memory.spec 0).clientResult s7 (ovPrepTailProg C_t tlA) = _
    unfold ovPrepTailProg; dsimp only [tlA]
    rw [clientResult_bind_write]
    change (Memory.spec 0).clientResult s8 _ = _
    rw [clientResult_bind, clientResult_bind, clientResult_pure]
  refine ⟨⟨hfit_lin 3 (by omega), fun _ _ _ => by
      rw [hs0_1, hs0_2, hs0_3]
      split_ifs with hle
      · exact (show ({ nA := A.length, nB := B.length, d := d, M := B.length } : OVPrepBodyArgs) =
          ⟨A.length, B.length, d, M⟩ by congr; exact (max_eq_right hle).symm) ▸ hbody_sf
      · exact (show ({ nA := A.length, nB := B.length, d := d, M := A.length } : OVPrepBodyArgs) =
          ⟨A.length, B.length, d, M⟩ by congr; exact (max_eq_left (by omega)).symm) ▸ hbody_sf⟩,
    by unfold ovPrepProg
       refine validHistory_read_bind (by omega) ?_; rw [hs0_1]
       refine validHistory_read_bind (by omega) ?_; rw [hs0_2]
       refine validHistory_read_bind (by omega) ?_; rw [hs0_3, ite_eq_right hA0,
         ite_eq_right hB0, ite_eq_right hd0, hbody_ite]
       unfold ovPrepBodyProg; dsimp only
       refine validHistory_allocDirty_bind hfit_end ?_
       change (Memory.spec w).ValidHistory s0A ((Memory.spec w).clientHistory s0A _)
       refine validHistory_bind_step hem_vh ?_
       change (Memory.spec w).ValidHistory s7 ((Memory.spec w).clientHistory s7
         (ovPrepTailProg C_t tlA))
       unfold ovPrepTailProg; dsimp only [tlA]
       refine validHistory_write_bind (by rw [hfr7_eq]; dsimp only [s0A]; omega)
         (hfit_end.of_le (by omega)) ?_
       change (Memory.spec w).ValidHistory s8 ((Memory.spec w).clientHistory s8 _)
       refine validHistory_bind_step hv_cp ?_
       exact validHistory_bind_step hv_z2 (validHistory_pure w _ _),
    by unfold ovPrepProg
       rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1,
         memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_2,
         memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_3,
         ite_eq_right hA0, ite_eq_right hB0, ite_eq_right hd0, hbody_ite]
       unfold ovPrepBodyProg; dsimp only
       rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
       change 1 + (1 + (1 + (1 + memoryCost _ s0A))) ≤ _
       rw [memoryCost_bind']
       change 1 + (1 + (1 + (1 + (memoryCost (ovPrepEmitProg emA) s0A +
         memoryCost (ovPrepTailProg C_t tlA) s7)))) ≤ _
       unfold ovPrepTailProg; dsimp only [tlA]
       rw [memoryCost_bind', memoryCost_write, clientState_write]
       change 1 + (1 + (1 + (1 + (memoryCost (ovPrepEmitProg emA) s0A +
         (1 + memoryCost _ s8))))) ≤ _
       rw [memoryCost_bind', memoryCost_bind', memoryCost_pure]
       change 1 + (1 + (1 + (1 + (memoryCost (ovPrepEmitProg emA) s0A +
         (1 + (memoryCost (copySliceProg ⟨1, bufBase, len'⟩) s8 +
           (memoryCost (zeroFillProg ⟨1 + len', allocStart + 2 * maxWords - (1 + len')⟩) s9 +
             0))))))) ≤ _
       have hmc_em' : memoryCost (ovPrepEmitProg emA) s0A ≤
           4 + (d + 3) + 3 * A.length + 3 * B.length + (4 * (N * d) + d) +
           (8 * M + 18 * A.length + 27 * B.length + 5) := hem_mc
       have hmc_cp' : memoryCost (copySliceProg ⟨1, bufBase, len'⟩) s8 ≤ 2 * len' := hmc_cp
       have hNd : (N + 1) * (d + 1) = N * d + N + d + 1 := by ring
       rw [hd_def]; omega,
    fun h => by rcases h with rfl | rfl <;> simp at hA0 hB0,
    fun _ _ h => absurd h hd0,
    fun _ _ _ => ⟨by rw [hst_all]; exact hs10_init, by rw [hres_all, hn_eq]⟩⟩

end

end Papers.arxiv_2307_01967
