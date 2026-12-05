module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.Complexity

import Mathlib.Tactic.Linarith

/-!
# `URAM` Reduction Gadgets for Free-Connex Lower Bounds

Small, verified `URAM` building blocks used by the fine-grained complexity reductions in
`FreeConnexLowerCQ.lean`:
- `enumFirstProg` / `enumPairsProg`: running a shifted `URAMEnumAlg` for decision (Triangle /
  Hyperclique) or pair enumeration (SparseBMM).
- `fillConstOnesProg`, `fillSingletonOnesProg`, `fillKOnesProg`, `fillFromPairsProg`,
  `fillFromSinglesProg`, `extractPairCoordsProg`, `projectHyperProg`: linear-time database
  construction gadgets using only scratch registers `0 .. 19`.
-/

namespace Papers.arxiv_2310_04118

public section

local notation "opsB" => URAMOps.standard BoolSemiring

/-! ## 1. Shifted `EnumTrace` Drivers -/

/-- Run `A.next.shift shiftR shiftB` once and set `nReg ansReg := 1` iff `doneReg = 0`. -/
@[expose] public def enumFirstProg {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB ansReg : ℕ) : URAMStmt :=
  .seq (A.next.shift shiftR shiftB)
    (.ifnz (A.doneReg + shiftR) (.instr (.nConst ansReg 0)) (.instr (.nConst ansReg 1)))

public theorem enumFirstProg_valid {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB ansReg : ℕ) : (enumFirstProg A shiftR shiftB ansReg).Valid opsB :=
  ⟨URAMStmt.shift_valid shiftR shiftB A.next_valid, trivial, trivial⟩

public theorem enumFirstProg_exec {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB ansReg delayBound : ℕ) (_hans : ansReg < shiftR)
    {σ : URAMState BoolSemiring} {outs : List ((Fin outAr → ℕ+) × BoolSemiring)}
    (htr : EnumTrace opsB A.next A.doneReg A.outRegs A.outKReg delayBound
      (σ.shiftedView shiftR shiftB) outs) :
    ∃ σ' t, URAMExec opsB (enumFirstProg A shiftR shiftB ansReg) σ σ' t ∧
      t ≤ delayBound + 2 ∧ (σ'.nReg ansReg ≠ 0 ↔ outs ≠ []) := by
  cases htr with
  | @stop _ σ' t hex ht hdone =>
    have hsh := hex.shift_from shiftR shiftB
    let σ₁ := σ.spliceShift shiftR shiftB σ'
    have hd1 : σ₁.nReg (A.doneReg + shiftR) ≠ 0 := by
      simp only [σ₁, URAMState.spliceShift_eq, show ¬ A.doneReg + shiftR < shiftR by omega,
        ↓reduceIte, Nat.add_sub_cancel]; exact hdone
    refine ⟨(URAMInstr.nConst ansReg 0).step opsB σ₁, t + 2,
      .seq hsh (.ifnz_true hd1 (.instr _ _)), by omega, ?_⟩
    simp [URAMInstr.step_eq, URAMState.setNReg_eq]
  | @emit _ σ' t _ hex ht hnot _ _ =>
    have hsh := hex.shift_from shiftR shiftB
    let σ₁ := σ.spliceShift shiftR shiftB σ'
    have hd1 : σ₁.nReg (A.doneReg + shiftR) = 0 := by
      simp only [σ₁, URAMState.spliceShift_eq, show ¬ A.doneReg + shiftR < shiftR by omega,
        ↓reduceIte, Nat.add_sub_cancel]; exact hnot
    refine ⟨(URAMInstr.nConst ansReg 1).step opsB σ₁, t + 2,
      .seq hsh (.ifnz_false hd1 (.instr _ _)), by omega, ?_⟩
    simp [URAMInstr.step_eq, URAMState.setNReg_eq]

/-- Enumerate all answers of a shifted `URAMEnumAlg` and write the projected pairs
`(outRegs pos0, outRegs posLast)` into `outPairBank` and count into `outLenBank[0]`.
Uses scratch registers `0..5` (requires `6 ≤ shiftR` and `outLenBank, outPairBank < shiftB`). -/
@[expose] public def enumPairsProg {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB outLenBank outPairBank : ℕ) (pos0 posLast : Fin outAr) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 0), -- count `cnt`
    .instr (.nConst 1 1), -- loop flag `cont = 1`
    .whileNz 1 (URAMStmt.seqList [
      A.next.shift shiftR shiftB,
      .ifnz (A.doneReg + shiftR)
        (.instr (.nConst 1 0))
        (URAMStmt.seqList [
          .instr (.nConst 2 2),
          .instr (.nBin .mul 3 0 2),
          .instr (.nStore outPairBank 3 (A.outRegs pos0 + shiftR)),
          .instr (.nConst 2 1),
          .instr (.nBin .add 3 3 2),
          .instr (.nStore outPairBank 3 (A.outRegs posLast + shiftR)),
          .instr (.nBin .add 0 0 2)
        ])
    ]),
    .instr (.nConst 2 0),
    .instr (.nStore outLenBank 2 0)
  ]

public theorem enumPairsProg_valid {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB outLenBank outPairBank : ℕ) (pos0 posLast : Fin outAr) :
    (enumPairsProg A shiftR shiftB outLenBank outPairBank pos0 posLast).Valid opsB := by
  refine ⟨trivial, trivial, ⟨URAMStmt.shift_valid shiftR shiftB A.next_valid, trivial,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩, trivial, trivial⟩

public theorem enumPairsProg_exec {outAr : ℕ} (A : URAMEnumAlg opsB outAr)
    (shiftR shiftB outLenBank outPairBank : ℕ) (pos0 posLast : Fin outAr)
    (hR : 6 ≤ shiftR) (_hB1 : outLenBank < shiftB) (hB2 : outPairBank < shiftB)
    (hne : outLenBank ≠ outPairBank) (delayBound : ℕ)
    {σ : URAMState BoolSemiring} {outs : List ((Fin outAr → ℕ+) × BoolSemiring)}
    (htr : EnumTrace opsB A.next A.doneReg A.outRegs A.outKReg delayBound
      (σ.shiftedView shiftR shiftB) outs) :
    ∃ σ' t,
      URAMExec opsB (enumPairsProg A shiftR shiftB outLenBank outPairBank pos0 posLast) σ σ' t ∧
      t ≤ (outs.length + 1) * (delayBound + 15) + 5 ∧
      σ'.nMem outLenBank 0 = outs.length ∧
      ∀ idx : Fin outs.length,
        σ'.nMem outPairBank (idx.val * 2) = (outs[idx].1 pos0).val ∧
        σ'.nMem outPairBank (idx.val * 2 + 1) = (outs[idx].1 posLast).val := by
  let body := URAMStmt.seqList [
    A.next.shift shiftR shiftB,
    .ifnz (A.doneReg + shiftR)
      (.instr (.nConst 1 0))
      (URAMStmt.seqList [
        .instr (.nConst 2 2), .instr (.nBin .mul 3 0 2),
        .instr (.nStore outPairBank 3 (A.outRegs pos0 + shiftR)),
        .instr (.nConst 2 1), .instr (.nBin .add 3 3 2),
        .instr (.nStore outPairBank 3 (A.outRegs posLast + shiftR)),
        .instr (.nBin .add 0 0 2)
      ])
  ]
  have hloop : ∀ (τ : URAMState BoolSemiring)
      (rem : List ((Fin outAr → ℕ+) × BoolSemiring)),
      EnumTrace opsB A.next A.doneReg A.outRegs A.outKReg delayBound τ rem →
      ∀ (s : URAMState BoolSemiring) (pref : List (ℕ+ × ℕ+)),
        s.shiftedView shiftR shiftB = τ →
        s.nReg 0 = pref.length →
        s.nReg 1 = 1 →
        (∀ idx : Fin pref.length,
          s.nMem outPairBank (idx.val * 2) = pref[idx].1.val ∧
          s.nMem outPairBank (idx.val * 2 + 1) = pref[idx].2.val) →
        ∃ s' t,
          URAMExec opsB (.whileNz 1 body) s s' t ∧
          t ≤ (rem.length + 1) * (delayBound + 12) + 1 ∧
          s'.nReg 0 = pref.length + rem.length ∧
          let full := pref ++ rem.map fun p => (p.1 pos0, p.1 posLast)
          ∀ idx : Fin full.length,
            s'.nMem outPairBank (idx.val * 2) = full[idx].1.val ∧
            s'.nMem outPairBank (idx.val * 2 + 1) = full[idx].2.val := by
    intro τ rem htrace
    induction htrace with
    | @stop τ₀ τ₁ t₁ hex ht₁ hdone =>
      intro s pref hview h0 h1 hpref
      have hsh := (hview ▸ hex).shift_from shiftR shiftB
      let s₁ := s.spliceShift shiftR shiftB τ₁
      have hd1 : s₁.nReg (A.doneReg + shiftR) ≠ 0 := by
        simp only [s₁, URAMState.spliceShift_eq, show ¬ A.doneReg + shiftR < shiftR by omega,
          ↓reduceIte, Nat.add_sub_cancel]; exact hdone
      let s₂ := (URAMInstr.nConst 1 0).step opsB s₁
      have hbody : URAMExec opsB body s s₂ (t₁ + 2) :=
        .seq hsh (.ifnz_true hd1 (.instr _ _))
      have h1_s2 : s₂.nReg 1 = 0 := by simp [s₂, URAMInstr.step_eq, URAMState.setNReg_eq]
      have h0_s2 : s₂.nReg 0 = pref.length := by
        simp [s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
          show 0 < shiftR by omega, h0]
      refine ⟨s₂, (t₁ + 2) + 1 + 1, .while_true (by omega) hbody (.while_false h1_s2),
        by simp; omega, by simpa using h0_s2, fun idx => ?_⟩
      have hlt : idx.val < pref.length := by simpa using idx.isLt
      have hget : (pref ++ List.map (fun p : (Fin outAr → ℕ+) × BoolSemiring =>
          (p.1 pos0, p.1 posLast)) [])[idx] = pref[idx.val]'hlt := by simp
      rw [hget]
      have hmem_s2 : s₂.nMem outPairBank = s.nMem outPairBank := by
        funext a; simp [s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq,
          hB2]
      rw [hmem_s2]; exact hpref ⟨idx.val, hlt⟩
    | @emit τ₀ τ₁ t₁ rest hex ht₁ hnot hpos _ ih =>
      intro s pref hview h0 h1 hpref
      have hsh := (hview ▸ hex).shift_from shiftR shiftB
      let s₁ := s.spliceShift shiftR shiftB τ₁
      have hd1 : s₁.nReg (A.doneReg + shiftR) = 0 := by
        simp only [s₁, URAMState.spliceShift_eq, show ¬ A.doneReg + shiftR < shiftR by omega,
          ↓reduceIte, Nat.add_sub_cancel]; exact hnot
      let s₂ := (URAMInstr.nConst 2 2).step opsB s₁
      let s₃ := (URAMInstr.nBin .mul 3 0 2).step opsB s₂
      let s₄ := (URAMInstr.nStore outPairBank 3 (A.outRegs pos0 + shiftR)).step opsB s₃
      let s₅ := (URAMInstr.nConst 2 1).step opsB s₄
      let s₆ := (URAMInstr.nBin .add 3 3 2).step opsB s₅
      let s₇ := (URAMInstr.nStore outPairBank 3 (A.outRegs posLast + shiftR)).step opsB s₆
      let s₈ := (URAMInstr.nBin .add 0 0 2).step opsB s₇
      have hbr : URAMExec opsB (URAMStmt.seqList [
          .instr (.nConst 2 2), .instr (.nBin .mul 3 0 2),
          .instr (.nStore outPairBank 3 (A.outRegs pos0 + shiftR)),
          .instr (.nConst 2 1), .instr (.nBin .add 3 3 2),
          .instr (.nStore outPairBank 3 (A.outRegs posLast + shiftR)),
          .instr (.nBin .add 0 0 2)]) s₁ s₈ 7 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
      have hbody : URAMExec opsB body s s₈ (t₁ + 8) :=
        .seq hsh (.ifnz_false hd1 hbr)
      have hview8 : s₈.shiftedView shiftR shiftB = τ₁ := by
        ext r
        · simp only [URAMState.shiftedView_eq, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, URAMInstr.step_eq,
            URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.spliceShift_eq,
            Function.update_of_ne (show r + shiftR ≠ 0 by omega),
            Function.update_of_ne (show r + shiftR ≠ 2 by omega),
            Function.update_of_ne (show r + shiftR ≠ 3 by omega),
            show ¬ r + shiftR < shiftR by omega, ↓reduceIte, Nat.add_sub_cancel]
        · simp only [URAMState.shiftedView_eq, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, URAMInstr.step_eq,
            URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.spliceShift_eq,
            show ¬ r + shiftR < shiftR by omega, ↓reduceIte, Nat.add_sub_cancel]
        · simp only [URAMState.shiftedView_eq, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, URAMInstr.step_eq,
            URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.spliceShift_eq,
            Function.update_of_ne (show r + shiftB ≠ outPairBank by omega),
            show ¬ r + shiftB < shiftB by omega, ↓reduceIte, Nat.add_sub_cancel]
        · simp only [URAMState.shiftedView_eq, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, URAMInstr.step_eq,
            URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.spliceShift_eq,
            show ¬ r + shiftB < shiftB by omega, ↓reduceIte, Nat.add_sub_cancel]
      have hs1_0 : s₁.nReg 0 = pref.length := by
        simp [s₁, URAMState.spliceShift_eq, show 0 < shiftR by omega, h0]
      have hs1_1 : s₁.nReg 1 = 1 := by
        simp [s₁, URAMState.spliceShift_eq, show 1 < shiftR by omega, h1]
      have hs1_p0 : s₁.nReg (A.outRegs pos0 + shiftR) = τ₁.nReg (A.outRegs pos0) := by
        simp [s₁, URAMState.spliceShift_eq, show ¬ A.outRegs pos0 + shiftR < shiftR by omega]
      have hs1_pL : s₁.nReg (A.outRegs posLast + shiftR) = τ₁.nReg (A.outRegs posLast) := by
        simp [s₁, URAMState.spliceShift_eq, show ¬ A.outRegs posLast + shiftR < shiftR by omega]
      have hs8_0 : s₈.nReg 0 = pref.length + 1 := by
        simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          NBinOp.eval_eq, hs1_0]
      have hs8_1 : s₈.nReg 1 = 1 := by
        simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          hs1_1]
      have hs3_3 : s₃.nReg 3 = pref.length * 2 := by
        simp [s₃, s₂, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hs1_0]
      have hs3_p0 : s₃.nReg (A.outRegs pos0 + shiftR) = τ₁.nReg (A.outRegs pos0) := by
        simp only [s₃, s₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show A.outRegs pos0 + shiftR ≠ 3 by omega),
          Function.update_of_ne (show A.outRegs pos0 + shiftR ≠ 2 by omega), hs1_p0]
      have hs6_3 : s₆.nReg 3 = pref.length * 2 + 1 := by
        simp [s₆, s₅, s₄, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq, hs3_3]
      have hs6_pL : s₆.nReg (A.outRegs posLast + shiftR) = τ₁.nReg (A.outRegs posLast) := by
        simp only [s₆, s₅, s₄, s₃, s₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          Function.update_of_ne (show A.outRegs posLast + shiftR ≠ 3 by omega),
          Function.update_of_ne (show A.outRegs posLast + shiftR ≠ 2 by omega), hs1_pL]
      let pNew : ℕ+ × ℕ+ := (⟨τ₁.nReg (A.outRegs pos0), hpos pos0⟩,
        ⟨τ₁.nReg (A.outRegs posLast), hpos posLast⟩)
      have hpref8 : ∀ idx : Fin (pref ++ [pNew]).length,
          s₈.nMem outPairBank (idx.val * 2) = (pref ++ [pNew])[idx].1.val ∧
          s₈.nMem outPairBank (idx.val * 2 + 1) = (pref ++ [pNew])[idx].2.val := by
        intro idx
        have hmem_s8 : ∀ a, s₈.nMem outPairBank a =
            if a = pref.length * 2 + 1 then τ₁.nReg (A.outRegs posLast)
            else if a = pref.length * 2 then τ₁.nReg (A.outRegs pos0)
            else s.nMem outPairBank a := fun a => by
          have hm1 : s₁.nMem outPairBank a = s.nMem outPairBank a := by
            simp [s₁, URAMState.spliceShift_eq, hB2]
          have hstep : s₈.nMem outPairBank a =
              Function.update (Function.update (s₁.nMem outPairBank) (s₃.nReg 3)
                (s₃.nReg (A.outRegs pos0 + shiftR))) (s₆.nReg 3)
                (s₆.nReg (A.outRegs posLast + shiftR)) a := by
            simp only [s₈, s₇, s₆, s₅, s₄, URAMInstr.step_eq, URAMState.setNMem_eq,
              URAMState.setNReg_eq,
              Function.update_self]; rfl
          rw [hstep, hs3_3, hs3_p0, hs6_3, hs6_pL]
          by_cases ha1 : a = pref.length * 2 + 1
          · subst ha1; simp
          · by_cases ha0 : a = pref.length * 2
            · subst ha0; simp
            · simp [ha1, ha0, hm1]
        by_cases hlt : idx.val < pref.length
        · have hget : (pref ++ [pNew])[idx] = pref[idx.val]'hlt := List.getElem_append_left hlt
          rw [hget, hmem_s8, hmem_s8]
          have hne1 : idx.val * 2 ≠ pref.length * 2 + 1 := by omega
          have hne2 : idx.val * 2 ≠ pref.length * 2 := by omega
          have hne3 : idx.val * 2 + 1 ≠ pref.length * 2 + 1 := by omega
          have hne4 : idx.val * 2 + 1 ≠ pref.length * 2 := by omega
          simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
          exact hpref ⟨idx.val, hlt⟩
        · have heq : idx.val = pref.length := by have := idx.isLt; simp at this; omega
          have hget : (pref ++ [pNew])[idx] = pNew := by
            have h1 : (pref ++ [pNew])[idx.val]'idx.isLt =
                [pNew][idx.val - pref.length]'(by simp; omega) :=
              List.getElem_append_right (by omega)
            exact h1.trans (by simp [heq])
          rw [hget, hmem_s8, hmem_s8, heq]
          simp [pNew]
      rcases ih s₈ (pref ++ [pNew]) hview8 (by simpa using hs8_0) hs8_1 hpref8 with
        ⟨s', t_rest, hex_rest, ht_rest, h0', hmem'⟩
      refine ⟨s', (t₁ + 8) + t_rest + 1, .while_true (by omega) hbody hex_rest, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at ht_rest ⊢; nlinarith
      · simp only [List.length_append, List.length_singleton] at h0'
        simp only [List.length_cons]; omega
      · have hfull_eq : (pref ++ [pNew]) ++ rest.map (fun p => (p.1 pos0, p.1 posLast)) =
            pref ++ ((fun j => ⟨τ₁.nReg (A.outRegs j), hpos j⟩, τ₁.kReg A.outKReg) :: rest).map
              (fun p => (p.1 pos0, p.1 posLast)) := by
          simp [pNew]
        dsimp only at hmem' ⊢
        intro idx
        have hlt : idx.val < ((pref ++ [pNew]) ++
            rest.map (fun p => (p.1 pos0, p.1 posLast))).length := by
          rw [hfull_eq]; exact idx.isLt
        have h := hmem' ⟨idx.val, hlt⟩
        have hget : ((pref ++ [pNew]) ++ rest.map (fun p => (p.1 pos0, p.1 posLast)))[idx.val]'hlt =
            (pref ++ ((fun j => ⟨τ₁.nReg (A.outRegs j), hpos j⟩, τ₁.kReg A.outKReg) :: rest).map
              (fun p => (p.1 pos0, p.1 posLast)))[idx] := by
          simp [hfull_eq]
        simpa [hget] using h
  let σ₁ := (URAMInstr.nConst 0 0).step opsB σ
  let σ₂ := (URAMInstr.nConst 1 1).step opsB σ₁
  have hview2 : σ₂.shiftedView shiftR shiftB = σ.shiftedView shiftR shiftB := by
    ext r
    · simp only [URAMState.shiftedView_eq, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show r + shiftR ≠ 1 by omega),
        Function.update_of_ne (show r + shiftR ≠ 0 by omega)]
    · rfl
    · rfl
    · rfl
  rcases hloop _ outs htr σ₂ [] hview2 (by simp [σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]) (fun idx => nomatch idx) with
    ⟨σ₃, t_l, hex_l, ht_l, h0_3, hmem_3⟩
  let σ₄ := (URAMInstr.nConst 2 0).step opsB σ₃
  let σ₅ := (URAMInstr.nStore outLenBank 2 0).step opsB σ₄
  have hfull : URAMExec opsB (enumPairsProg A shiftR shiftB outLenBank outPairBank pos0 posLast)
      σ σ₅ (1 + (1 + (t_l + (1 + 1)))) :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq hex_l (.seq (.instr _ _) (.instr _ _))))
  refine ⟨σ₅, _, hfull, by nlinarith, ?_, ?_⟩
  · simp [σ₅, σ₄, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h0_3]
  · intro idx
    have hm : σ₅.nMem outPairBank = σ₃.nMem outPairBank := by
      simp [σ₅, σ₄, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hne.symm]
    rw [hm]
    have h1 := hmem_3 ⟨idx.val, by simp [idx.isLt]⟩
    simpa using h1

/-! ## 2. Constant-Bank and Singleton-Tuple Database Builders -/

/-- Fill `dstBank[0 .. count - 1]` with `1 : ℕ` using registers `0, 1, 2`. -/
@[expose] public def fillConstOnesProg (dstBank count : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 0),
    .instr (.nConst 1 1),
    .instr (.nConst 2 count),
    .instr (.nBin .lt 3 0 2),
    .whileNz 3 (URAMStmt.seqList [
      .instr (.nStore dstBank 0 1),
      .instr (.nBin .add 0 0 1),
      .instr (.nBin .lt 3 0 2)
    ])
  ]

public theorem fillConstOnesProg_eq (dstBank count : ℕ) :
    fillConstOnesProg dstBank count = URAMStmt.seqList [
      .instr (.nConst 0 0), .instr (.nConst 1 1), .instr (.nConst 2 count),
      .instr (.nBin .lt 3 0 2), .whileNz 3 (URAMStmt.seqList [
        .instr (.nStore dstBank 0 1), .instr (.nBin .add 0 0 1),
        .instr (.nBin .lt 3 0 2)])] := rfl

public theorem fillConstOnesProg_valid (dstBank count : ℕ) :
    (fillConstOnesProg dstBank count).Valid opsB := by
  repeat constructor

public theorem fillConstOnesProg_exec (dstBank count : ℕ) (σ : URAMState BoolSemiring) :
    ∃ σ' t, URAMExec opsB (fillConstOnesProg dstBank count) σ σ' t ∧
      t ≤ 4 * count + 6 ∧
      σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r ≥ 4, σ'.nReg r = σ.nReg r) ∧
      (∀ b ≠ dstBank, σ'.nMem b = σ.nMem b) ∧
      (∀ i < count, σ'.nMem dstBank i = 1) := by
  let body := URAMStmt.seqList [
    .instr (.nStore dstBank 0 1), .instr (.nBin .add 0 0 1), .instr (.nBin .lt 3 0 2)]
  have hloop : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 0 + rem = count → s.nReg 1 = 1 → s.nReg 2 = count →
      s.nReg 3 = (if s.nReg 0 < count then 1 else 0) →
      (∀ i < s.nReg 0, s.nMem dstBank i = 1) →
      ∃ s' t, URAMExec opsB (.whileNz 3 body) s s' t ∧
        t ≤ 4 * rem + 1 ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ r ≥ 4, s'.nReg r = s.nReg r) ∧
        (∀ b ≠ dstBank, s'.nMem b = s.nMem b) ∧
        (∀ i < count, s'.nMem dstBank i = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro s hsum _ _ h3 hprev
      have h0 : s.nReg 0 = count := by omega
      have h30 : s.nReg 3 = 0 := by rw [h3, h0]; simp
      exact ⟨s, 1, .while_false h30, by omega, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun i hi => hprev i (by omega)⟩
    | succ rem ih =>
      intro s hsum h1 h2 h3 hprev
      have hlt : s.nReg 0 < count := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [hlt]
      let s₁ := (URAMInstr.nStore dstBank 0 1).step opsB s
      let s₂ := (URAMInstr.nBin .add 0 0 1).step opsB s₁
      let s₃ := (URAMInstr.nBin .lt 3 0 2).step opsB s₂
      have hb : URAMExec opsB body s s₃ 3 := .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hs3_0 : s₃.nReg 0 = s.nReg 0 + 1 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq, h1]
      have hs3_1 : s₃.nReg 1 = 1 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, h1]
      have hs3_2 : s₃.nReg 2 = count := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, h2]
      have hs3_3 : s₃.nReg 3 = if s₃.nReg 0 < count then 1 else 0 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq, h1, h2]
      have hprev3 : ∀ i < s₃.nReg 0, s₃.nMem dstBank i = 1 := fun i hi => by
        rw [hs3_0] at hi
        simp only [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_self]
        by_cases heq : i = s.nReg 0
        · rw [heq, Function.update_self, h1]
        · rw [Function.update_of_ne heq]; exact hprev i (by omega)
      rcases ih s₃ (by omega) hs3_1 hs3_2 hs3_3 hprev3 with
        ⟨s', t_r, hex_r, ht_r, hkm, hkr, hrg, hnb, hdst⟩
      refine ⟨s', 3 + t_r + 1, .while_true h31 hb hex_r, by omega, hkm, hkr, fun r hr => ?_,
        fun b hb' => ?_, hdst⟩
      · rw [hrg r hr]; simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq,
          Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 0 by omega)]
      · rw [hnb b hb']; simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, hb']
  let σ₁ := (URAMInstr.nConst 0 0).step opsB σ
  let σ₂ := (URAMInstr.nConst 1 1).step opsB σ₁
  let σ₃ := (URAMInstr.nConst 2 count).step opsB σ₂
  let σ₄ := (URAMInstr.nBin .lt 3 0 2).step opsB σ₃
  have hpre : URAMExec opsB (URAMStmt.seqList [
      .instr (.nConst 0 0), .instr (.nConst 1 1), .instr (.nConst 2 count),
      .instr (.nBin .lt 3 0 2)]) σ σ₄ 4 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
  rcases hloop count σ₄ (by simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq])
      (fun i hi => by simp [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq] at hi) with
    ⟨σ', t_l, hex_l, ht_l, hkm, hkr, hrg, hnb, hdst⟩
  refine ⟨σ', 1 + (1 + (1 + (1 + t_l))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_l))),
    by omega, hkm, hkr, fun r hr => ?_, hnb, hdst⟩
  rw [hrg r hr]
  simp only [σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
    Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 2 by omega),
    Function.update_of_ne (show r ≠ 1 by omega), Function.update_of_ne (show r ≠ 0 by omega)]

/-- Set `kMem dstBank t := 1` for all `t < nMem cntBank cntAddr`, using registers `0..3` and
`kReg 0`. -/
@[expose] public def fillKOnesProg (cntBank cntAddr dstBank : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 cntAddr),
    .instr (.nLoad 2 cntBank 0),
    .instr (.nConst 0 0),
    .instr (.nConst 1 1),
    .instr (.kOne 0),
    .instr (.nBin .lt 3 0 2),
    .whileNz 3 (URAMStmt.seqList [
      .instr (.kStore dstBank 0 0),
      .instr (.nBin .add 0 0 1),
      .instr (.nBin .lt 3 0 2)
    ])
  ]

public theorem fillKOnesProg_valid (cntBank cntAddr dstBank : ℕ) :
    (fillKOnesProg cntBank cntAddr dstBank).Valid opsB := by
  repeat constructor

public theorem fillKOnesProg_exec (cntBank cntAddr dstBank : ℕ) (σ : URAMState BoolSemiring) :
    let m := σ.nMem cntBank cntAddr
    ∃ σ' t, URAMExec opsB (fillKOnesProg cntBank cntAddr dstBank) σ σ' t ∧
      t ≤ 4 * m + 8 ∧
      σ'.nMem = σ.nMem ∧
      (∀ r ≥ 4, σ'.nReg r = σ.nReg r) ∧
      (∀ r ≥ 1, σ'.kReg r = σ.kReg r) ∧
      (∀ b ≠ dstBank, σ'.kMem b = σ.kMem b) ∧
      (∀ i < m, σ'.kMem dstBank i = 1) := by
  intro m
  let body := URAMStmt.seqList [
    .instr (.kStore dstBank 0 0), .instr (.nBin .add 0 0 1), .instr (.nBin .lt 3 0 2)]
  have hloop : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 0 + rem = m → s.nReg 1 = 1 → s.nReg 2 = m → s.kReg 0 = 1 →
      s.nReg 3 = (if s.nReg 0 < m then 1 else 0) →
      (∀ i < s.nReg 0, s.kMem dstBank i = 1) →
      ∃ s' t, URAMExec opsB (.whileNz 3 body) s s' t ∧
        t ≤ 4 * rem + 1 ∧ s'.nMem = s.nMem ∧
        (∀ r ≥ 4, s'.nReg r = s.nReg r) ∧ (∀ r ≥ 1, s'.kReg r = s.kReg r) ∧
        (∀ b ≠ dstBank, s'.kMem b = s.kMem b) ∧ (∀ i < m, s'.kMem dstBank i = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro s hsum _ _ _ h3 hprev
      have h0 : s.nReg 0 = m := by omega
      have h30 : s.nReg 3 = 0 := by rw [h3, h0]; simp
      exact ⟨s, 1, .while_false h30, by omega, rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun i hi => hprev i (by omega)⟩
    | succ rem ih =>
      intro s hsum h1 h2 hk0 h3 hprev
      have hlt : s.nReg 0 < m := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [hlt]
      let s₁ := (URAMInstr.kStore dstBank 0 0).step opsB s
      let s₂ := (URAMInstr.nBin .add 0 0 1).step opsB s₁
      let s₃ := (URAMInstr.nBin .lt 3 0 2).step opsB s₂
      have hb : URAMExec opsB body s s₃ 3 := .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hs3_0 : s₃.nReg 0 = s.nReg 0 + 1 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKMem_eq,
          NBinOp.eval_eq, h1]
      have hs3_1 : s₃.nReg 1 = 1 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKMem_eq, h1]
      have hs3_2 : s₃.nReg 2 = m := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKMem_eq, h2]
      have hs3_k0 : s₃.kReg 0 = 1 := hk0
      have hs3_3 : s₃.nReg 3 = if s₃.nReg 0 < m then 1 else 0 := by
        simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKMem_eq,
          NBinOp.eval_eq, h1, h2]
      have hprev3 : ∀ i < s₃.nReg 0, s₃.kMem dstBank i = 1 := fun i hi => by
        rw [hs3_0] at hi
        simp only [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKMem_eq,
          Function.update_self]
        by_cases heq : i = s.nReg 0
        · rw [heq, Function.update_self, hk0]
        · rw [Function.update_of_ne heq]; exact hprev i (by omega)
      rcases ih s₃ (by omega) hs3_1 hs3_2 hs3_k0 hs3_3 hprev3 with
        ⟨s', t_r, hex_r, ht_r, hnm, hrg, hkr, hkb, hdst⟩
      refine ⟨s', 3 + t_r + 1, .while_true h31 hb hex_r, by omega, hnm, fun r hr => ?_, hkr,
        fun b hb' => ?_, hdst⟩
      · rw [hrg r hr]; simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKMem_eq,
          Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 0 by omega)]
      · rw [hkb b hb']; simp [s₃, s₂, s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKMem_eq, hb']
  let σ₁ := (URAMInstr.nConst 0 cntAddr).step opsB σ
  let σ₂ := (URAMInstr.nLoad 2 cntBank 0).step opsB σ₁
  let σ₃ := (URAMInstr.nConst 0 0).step opsB σ₂
  let σ₄ := (URAMInstr.nConst 1 1).step opsB σ₃
  let σ₅ := (URAMInstr.kOne 0).step opsB σ₄
  let σ₆ := (URAMInstr.nBin .lt 3 0 2).step opsB σ₅
  rcases hloop m σ₆ (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
    URAMState.setKReg_eq])
      (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKReg_eq])
      (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKReg_eq, m])
      (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKReg_eq])
      (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKReg_eq,
        NBinOp.eval_eq, m])
      (fun i hi => by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setKReg_eq] at hi) with
    ⟨σ', t_l, hex_l, ht_l, hnm, hrg, hkr, hkb, hdst⟩
  refine ⟨σ', 1 + (1 + (1 + (1 + (1 + (1 + t_l))))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_l))))),
    by omega, hnm, fun r hr => ?_, fun r hr => ?_, hkb, hdst⟩
  · rw [hrg r hr]
    simp only [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setKReg_eq,
      Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 2 by omega),
      Function.update_of_ne (show r ≠ 1 by omega), Function.update_of_ne (show r ≠ 0 by omega)]
  · rw [hkr r hr]
    simp only [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setKReg_eq,
      Function.update_of_ne (show r ≠ 0 by omega)]

/-- Write a single all-`1` tuple of arity `ar` into `dstBank` (weight `1` at `kMem dstBank 0`) and
store `1` into `cntBank[cntAddr]`. Uses registers `0..3` and `kReg 0`. -/
@[expose] public def fillSingletonOnesProg (cntBank cntAddr dstBank ar : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 cntAddr),
    .instr (.nConst 1 1),
    .instr (.nStore cntBank 0 1),
    .instr (.nConst 0 0),
    .instr (.kOne 0),
    .instr (.kStore dstBank 0 0),
    fillConstOnesProg dstBank ar
  ]

public theorem fillSingletonOnesProg_valid (cntBank cntAddr dstBank ar : ℕ) :
    (fillSingletonOnesProg cntBank cntAddr dstBank ar).Valid opsB := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, fillConstOnesProg_valid _ _⟩

public theorem fillSingletonOnesProg_exec (cntBank cntAddr dstBank ar : ℕ)
    (hne : cntBank ≠ dstBank) (σ : URAMState BoolSemiring) :
    ∃ σ' t, URAMExec opsB (fillSingletonOnesProg cntBank cntAddr dstBank ar) σ σ' t ∧
      t ≤ 4 * ar + 12 ∧
      (∀ r ≥ 4, σ'.nReg r = σ.nReg r) ∧
      (∀ r ≥ 1, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ cntBank → b ≠ dstBank → σ'.nMem b = σ.nMem b) ∧
      (∀ b ≠ dstBank, σ'.kMem b = σ.kMem b) ∧
      (∀ a ≠ cntAddr, σ'.nMem cntBank a = σ.nMem cntBank a) ∧
      σ'.nMem cntBank cntAddr = 1 ∧
      σ'.kMem dstBank 0 = 1 ∧
      (∀ j < ar, σ'.nMem dstBank j = 1) := by
  let σ₁ := (URAMInstr.nConst 0 cntAddr).step opsB σ
  let σ₂ := (URAMInstr.nConst 1 1).step opsB σ₁
  let σ₃ := (URAMInstr.nStore cntBank 0 1).step opsB σ₂
  let σ₄ := (URAMInstr.nConst 0 0).step opsB σ₃
  let σ₅ := (URAMInstr.kOne 0).step opsB σ₄
  let σ₆ := (URAMInstr.kStore dstBank 0 0).step opsB σ₅
  rcases fillConstOnesProg_exec dstBank ar σ₆ with ⟨σ', t_c, hex_c, ht_c, hkm, hkr, hrg, hnb, hdst⟩
  refine ⟨σ', 1 + (1 + (1 + (1 + (1 + (1 + t_c))))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_c))))),
    by omega, fun r hr => ?_, fun r hr => ?_, fun b hb1 hb2 => ?_, fun b hb => ?_,
    fun a ha => ?_, ?_, ?_, hdst⟩
  · rw [hrg r hr]
    simp only [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq,
      Function.update_of_ne (show r ≠ 1 by omega), Function.update_of_ne (show r ≠ 0 by omega)]
  · rw [hkr, show σ₆.kReg r = σ.kReg r by
      simp only [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq,
        URAMState.setKReg_eq, URAMState.setKMem_eq, Function.update_of_ne (show r ≠ 0 by omega)]]
  · rw [hnb b hb2]
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq, hb1]
  · rw [hkm]
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq, hb]
  · rw [hnb cntBank hne]
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq, ha]
  · rw [hnb cntBank hne]
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq]
  · rw [hkm]
    simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      URAMState.setKReg_eq, URAMState.setKMem_eq]

/-! ## 3. Linear-Time Tuple Projection & Coordinate Extraction Gadgets -/

/-- Helper: unrolled coordinate-write block for one tuple at row `nReg 0` into `dstBank`,
given input tuple starting at `nReg 5` in `srcBank` and coordinate map `slot : Fin ar → Option ℕ`
(`some offset` reads `srcBank[nReg 5 + offset]`; `none` writes `1`).
Uses scratch registers `6, 7, 8, 9`. -/
@[expose] public def writeProjectedRow (srcBank dstBank ar : ℕ) (slot : Fin ar → Option ℕ) :
    URAMStmt :=
  URAMStmt.seqList ((List.finRange ar).map fun j =>
    match slot j with
    | none => URAMStmt.seqList [
        .instr (.nConst 7 j.val),
        .instr (.nBin .add 7 6 7),
        .instr (.nConst 8 1),
        .instr (.nStore dstBank 7 8)
      ]
    | some off => URAMStmt.seqList [
        .instr (.nConst 7 off),
        .instr (.nBin .add 7 5 7),
        .instr (.nLoad 8 srcBank 7),
        .instr (.nConst 7 j.val),
        .instr (.nBin .add 7 6 7),
        .instr (.nStore dstBank 7 8)
      ])

public theorem writeProjectedRow_valid (srcBank dstBank ar : ℕ) (slot : Fin ar → Option ℕ) :
    (writeProjectedRow srcBank dstBank ar slot).Valid opsB := by
  apply URAMStmt.seqList_valid
  intro s hs
  rcases List.mem_map.mp hs with ⟨j, _, rfl⟩
  cases slot j <;> repeat constructor

/-- Project every `srcStride`-tuple in `srcBank` (count in `srcCntBank[srcCntAddr]`) via `slot`
into `dstBank` (with stride `ar`), storing the count in `dstCntBank[dstCntAddr]` and optionally
setting `kMem dstBank t := 1` (when `writeK = true`).
Uses scratch registers `0..9` and `kReg 0`. -/
@[expose] public def projectBankProg (srcCntBank srcCntAddr srcBank srcStride : ℕ)
    (dstCntBank dstCntAddr dstBank ar : ℕ) (writeK : Bool)
    (slot : Fin ar → Option ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 srcCntAddr),
    .instr (.nLoad 2 srcCntBank 0),
    .instr (.nConst 0 dstCntAddr),
    .instr (.nStore dstCntBank 0 2),
    .instr (.nConst 0 0),  -- row index `t`
    .instr (.nConst 1 1),
    .instr (.kOne 0),
    .instr (.nBin .lt 3 0 2),
    .whileNz 3 (URAMStmt.seqList [
      .instr (.nConst 4 srcStride),
      .instr (.nBin .mul 5 0 4),
      .instr (.nConst 4 ar),
      .instr (.nBin .mul 6 0 4),
      writeProjectedRow srcBank dstBank ar slot,
      if writeK then .instr (.kStore dstBank 0 0) else .skip,
      .instr (.nBin .add 0 0 1),
      .instr (.nBin .lt 3 0 2)
    ])
  ]

public theorem projectBankProg_valid (srcCntBank srcCntAddr srcBank srcStride : ℕ)
    (dstCntBank dstCntAddr dstBank ar : ℕ) (writeK : Bool)
    (slot : Fin ar → Option ℕ) :
    (projectBankProg srcCntBank srcCntAddr srcBank srcStride dstCntBank dstCntAddr dstBank ar
      writeK slot).Valid opsB := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨trivial, trivial, trivial, trivial, writeProjectedRow_valid _ _ _ _,
      by cases writeK <;> trivial, trivial, trivial⟩⟩

public theorem projectBankProg_exec (srcCntBank srcCntAddr srcBank srcStride : ℕ)
    (dstCntBank dstCntAddr dstBank ar : ℕ) (writeK : Bool)
    (slot : Fin ar → Option ℕ)
    (hne_cd : dstCntBank ≠ dstBank) (hne_sd : srcBank ≠ dstBank)
    (hne_sc : srcBank ≠ dstCntBank)
    (σ : URAMState BoolSemiring) :
    let m := σ.nMem srcCntBank srcCntAddr
    ∃ σ' t,
      URAMExec opsB (projectBankProg srcCntBank srcCntAddr srcBank srcStride
        dstCntBank dstCntAddr dstBank ar writeK slot) σ σ' t ∧
      t ≤ (6 * ar + 12) * (m + 1) + 10 ∧
      (∀ r ≥ 10, σ'.nReg r = σ.nReg r) ∧
      (∀ r ≥ 1, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ dstCntBank → b ≠ dstBank → σ'.nMem b = σ.nMem b) ∧
      (∀ b ≠ dstBank, σ'.kMem b = σ.kMem b) ∧
      (writeK = false → σ'.kMem = σ.kMem) ∧
      (∀ a ≠ dstCntAddr, σ'.nMem dstCntBank a = σ.nMem dstCntBank a) ∧
      σ'.nMem dstCntBank dstCntAddr = m ∧
      (writeK = true → ∀ row < m, σ'.kMem dstBank row = 1) ∧
      (∀ row < m, ∀ j : Fin ar,
        σ'.nMem dstBank (row * ar + j.val) =
          match slot j with
          | none => 1
          | some off => σ.nMem srcBank (row * srcStride + off)) := by
  intro m
  let rowStep : Fin ar → URAMStmt := fun j =>
    match slot j with
    | none => URAMStmt.seqList [
        .instr (.nConst 7 j.val), .instr (.nBin .add 7 6 7),
        .instr (.nConst 8 1), .instr (.nStore dstBank 7 8)]
    | some off => URAMStmt.seqList [
        .instr (.nConst 7 off), .instr (.nBin .add 7 5 7),
        .instr (.nLoad 8 srcBank 7), .instr (.nConst 7 j.val),
        .instr (.nBin .add 7 6 7), .instr (.nStore dstBank 7 8)]
  have hrow_exec : ∀ (js : List (Fin ar)) (s : URAMState BoolSemiring) (row : ℕ),
      js.Nodup → s.nReg 5 = row * srcStride → s.nReg 6 = row * ar →
      s.nMem srcBank = σ.nMem srcBank →
      ∃ s' t, URAMExec opsB (URAMStmt.seqList (js.map rowStep)) s s' t ∧
        t ≤ 6 * js.length ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ r, r ≠ 7 → r ≠ 8 → s'.nReg r = s.nReg r) ∧
        (∀ b ≠ dstBank, s'.nMem b = s.nMem b) ∧
        (∀ a, (∀ j ∈ js, a ≠ row * ar + j.val) → s'.nMem dstBank a = s.nMem dstBank a) ∧
        (∀ j ∈ js, s'.nMem dstBank (row * ar + j.val) =
          match slot j with | none => 1 | some off => σ.nMem srcBank (row * srcStride + off)) := by
    intro js
    induction js with
    | nil =>
      intro s _ _ _ _ _
      exact ⟨s, 0, .skip s, by omega, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ h => nomatch h⟩
    | cons j rest ih =>
      intro s row hnd h5 h6 hsrc
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      have h1step : ∃ s₁ t₁, URAMExec opsB (rowStep j) s s₁ t₁ ∧ t₁ ≤ 6 ∧
          s₁.kMem = s.kMem ∧ s₁.kReg = s.kReg ∧
          (∀ r, r ≠ 7 → r ≠ 8 → s₁.nReg r = s.nReg r) ∧
          (∀ b ≠ dstBank, s₁.nMem b = s.nMem b) ∧
          (∀ a ≠ row * ar + j.val, s₁.nMem dstBank a = s.nMem dstBank a) ∧
          s₁.nMem dstBank (row * ar + j.val) =
            match slot j with | none => 1 | some off => σ.nMem srcBank (row * srcStride + off) := by
        cases hslot : slot j with
        | none =>
          let a1 := (URAMInstr.nConst 7 j.val).step opsB s
          let a2 := (URAMInstr.nBin .add 7 6 7).step opsB a1
          let a3 := (URAMInstr.nConst 8 1).step opsB a2
          let a4 := (URAMInstr.nStore dstBank 7 8).step opsB a3
          have he : URAMExec opsB (rowStep j) s a4 4 := by
            simp only [rowStep, hslot]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
          refine ⟨a4, 4, he, by omega, rfl, rfl, fun r h7 h8 => ?_, fun b hb => ?_,
            fun a ha => ?_, ?_⟩
          · simp only [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq,
              Function.update_of_ne h8, Function.update_of_ne h7]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, hb]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
              NBinOp.eval_eq, h6, ha]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
              NBinOp.eval_eq, h6]
        | some off =>
          let a1 := (URAMInstr.nConst 7 off).step opsB s
          let a2 := (URAMInstr.nBin .add 7 5 7).step opsB a1
          let a3 := (URAMInstr.nLoad 8 srcBank 7).step opsB a2
          let a4 := (URAMInstr.nConst 7 j.val).step opsB a3
          let a5 := (URAMInstr.nBin .add 7 6 7).step opsB a4
          let a6 := (URAMInstr.nStore dstBank 7 8).step opsB a5
          have he : URAMExec opsB (rowStep j) s a6 6 := by
            simp only [rowStep, hslot]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
          refine ⟨a6, 6, he, by omega, rfl, rfl, fun r h7 h8 => ?_, fun b hb => ?_,
            fun a ha => ?_, ?_⟩
          · simp only [a6, a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq,
              Function.update_of_ne h8, Function.update_of_ne h7]
          · simp [a6, a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq, hb]
          · simp [a6, a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq,
              NBinOp.eval_eq, h6, ha]
          · simp [a6, a5, a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq,
              NBinOp.eval_eq, h5, h6, hsrc]
      rcases h1step with ⟨s₁, t₁, he₁, ht₁, hkm₁, hkr₁, hrg₁, hnb₁, hoth₁, hval₁⟩
      cases rest with
      | nil =>
        refine ⟨s₁, t₁, he₁, by simp; omega, hkm₁, hkr₁, hrg₁, hnb₁,
          fun a ha => hoth₁ a (ha j (List.mem_singleton_self _)),
          fun j' hj' => by simp only [List.mem_singleton] at hj'; subst hj'; exact hval₁⟩
      | cons j₂ rs =>
        rcases ih s₁ row hnd' ((hrg₁ 5 (by omega) (by omega)).trans h5)
            ((hrg₁ 6 (by omega) (by omega)).trans h6) ((hnb₁ srcBank hne_sd).trans hsrc) with
          ⟨s', t₂, he₂, ht₂, hkm₂, hkr₂, hrg₂, hnb₂, hoth₂, hval₂⟩
        refine ⟨s', t₁ + t₂, .seq he₁ he₂, by simp only [List.length_cons] at ht₂ ⊢; omega,
          hkm₂.trans hkm₁, hkr₂.trans hkr₁,
          fun r h7 h8 => (hrg₂ r h7 h8).trans (hrg₁ r h7 h8),
          fun b hb => (hnb₂ b hb).trans (hnb₁ b hb),
          fun a ha => (hoth₂ a fun k hk => ha k (List.mem_cons_of_mem _ hk)).trans
            (hoth₁ a (ha j List.mem_cons_self)),
          fun j' hj' => by
            rcases List.mem_cons.mp hj' with rfl | hrest
            · rw [hoth₂ _ (fun k hk heq => by
                have hkj : k = j' := Fin.ext (by omega)
                exact hnot (hkj ▸ hk))]
              exact hval₁
            · exact hval₂ j' hrest⟩
  let body := URAMStmt.seqList [
    .instr (.nConst 4 srcStride), .instr (.nBin .mul 5 0 4),
    .instr (.nConst 4 ar), .instr (.nBin .mul 6 0 4),
    writeProjectedRow srcBank dstBank ar slot,
    if writeK then .instr (.kStore dstBank 0 0) else .skip,
    .instr (.nBin .add 0 0 1), .instr (.nBin .lt 3 0 2)]
  have hloop : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 0 + rem = m → s.nReg 1 = 1 → s.nReg 2 = m → s.kReg 0 = 1 →
      s.nReg 3 = (if s.nReg 0 < m then 1 else 0) →
      s.nMem srcBank = σ.nMem srcBank →
      (writeK = true → ∀ row < s.nReg 0, s.kMem dstBank row = 1) →
      (∀ row < s.nReg 0, ∀ j : Fin ar, s.nMem dstBank (row * ar + j.val) =
        match slot j with | none => 1 | some off => σ.nMem srcBank (row * srcStride + off)) →
      ∃ s' t, URAMExec opsB (.whileNz 3 body) s s' t ∧
        t ≤ (6 * ar + 12) * rem + 1 ∧
        (∀ r ≥ 10, s'.nReg r = s.nReg r) ∧ (∀ r ≥ 1, s'.kReg r = s.kReg r) ∧
        (∀ b ≠ dstBank, s'.nMem b = s.nMem b) ∧
        (∀ b ≠ dstBank, s'.kMem b = s.kMem b) ∧
        (writeK = false → s'.kMem = s.kMem) ∧
        (writeK = true → ∀ row < m, s'.kMem dstBank row = 1) ∧
        (∀ row < m, ∀ j : Fin ar, s'.nMem dstBank (row * ar + j.val) =
          match slot j with | none => 1 | some off => σ.nMem srcBank (row * srcStride + off)) := by
    intro rem
    induction rem with
    | zero =>
      intro s hsum _ _ _ h3 _ hkprev hprev
      have h0 : s.nReg 0 = m := by omega
      have h30 : s.nReg 3 = 0 := by rw [h3, h0]; simp
      exact ⟨s, 1, .while_false h30, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ => rfl, fun hw row hrow => hkprev hw row (by omega),
        fun row hrow j => hprev row (by omega) j⟩
    | succ rem ih =>
      intro s hsum h1 h2 hk0 h3 hsrc hkprev hprev
      have hlt : s.nReg 0 < m := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [hlt]
      let s1 := (URAMInstr.nConst 4 srcStride).step opsB s
      let s2 := (URAMInstr.nBin .mul 5 0 4).step opsB s1
      let s3 := (URAMInstr.nConst 4 ar).step opsB s2
      let s4 := (URAMInstr.nBin .mul 6 0 4).step opsB s3
      have hs4_5 : s4.nReg 5 = s.nReg 0 * srcStride := by
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq]
      have hs4_6 : s4.nReg 6 = s.nReg 0 * ar := by
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq]
      rcases hrow_exec (List.finRange ar) s4 (s.nReg 0)
        (List.nodup_finRange _) hs4_5 hs4_6 hsrc with
        ⟨s5, t_row, hex_row, ht_row, hkm5, hkr5, hrg5, hnb5, hoth5, hval5⟩
      rw [List.length_finRange] at ht_row
      have hs5_0 : s5.nReg 0 = s.nReg 0 := by
        rw [hrg5 0 (by omega) (by omega)]; simp [s4, s3, s2, s1, URAMInstr.step_eq,
          URAMState.setNReg_eq]
      have hs5_1 : s5.nReg 1 = 1 := by
        rw [hrg5 1 (by omega) (by omega)]
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h1]
      have hs5_2 : s5.nReg 2 = m := by
        rw [hrg5 2 (by omega) (by omega)]
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
      have hs5_k0 : s5.kReg 0 = 1 := by rw [hkr5]; exact hk0
      let s6 := if writeK then (URAMInstr.kStore dstBank 0 0).step opsB s5 else s5
      have hex_k : ∃ tk, URAMExec opsB (if writeK then .instr (.kStore dstBank 0 0) else .skip)
          s5 s6 tk ∧ tk ≤ 1 := by
        cases writeK
        · exact ⟨0, .skip s5, by omega⟩
        · exact ⟨1, .instr _ _, by omega⟩
      rcases hex_k with ⟨tk, hek, htk⟩
      let s7 := (URAMInstr.nBin .add 0 0 1).step opsB s6
      let s8 := (URAMInstr.nBin .lt 3 0 2).step opsB s7
      have hbody : URAMExec opsB body s s8 (1 + (1 + (1 + (1 + (t_row + (tk + (1 + 1))))))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq hex_row (.seq hek (.seq (.instr _ _) (.instr _ _)))))))
      have hs6_nreg : s6.nReg = s5.nReg := by cases writeK <;> rfl
      have hs6_nmem : s6.nMem = s5.nMem := by cases writeK <;> rfl
      have hs6_kreg : s6.kReg = s5.kReg := by cases writeK <;> rfl
      have hs8_0 : s8.nReg 0 = s.nReg 0 + 1 := by
        simp [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hs6_nreg, hs5_0,
          hs5_1]
      have hs8_1 : s8.nReg 1 = 1 := by
        simp [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq, hs6_nreg, hs5_1]
      have hs8_2 : s8.nReg 2 = m := by
        simp [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq, hs6_nreg, hs5_2]
      have hs8_k0 : s8.kReg 0 = 1 := by
        simp [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq, hs6_kreg, hs5_k0]
      have hs8_3 : s8.nReg 3 = if s8.nReg 0 < m then 1 else 0 := by
        simp [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hs6_nreg, hs5_0,
          hs5_1, hs5_2]
      have hs8_src : s8.nMem srcBank = σ.nMem srcBank := by
        change s6.nMem srcBank = _; rw [hs6_nmem, hnb5 srcBank hne_sd]; exact hsrc
      have hkprev8 : writeK = true → ∀ row < s8.nReg 0, s8.kMem dstBank row = 1 := by
        intro hw row hrow; rw [hs8_0] at hrow
        change s6.kMem dstBank row = 1
        simp only [s6, hw, ↓reduceIte, URAMInstr.step_eq, URAMState.setKMem_eq, hs5_0, hs5_k0,
          Function.update_self]
        by_cases heq : row = s.nReg 0
        · rw [heq, Function.update_self]
        · rw [Function.update_of_ne heq, hkm5]; exact hkprev hw row (by omega)
      have hprev8 : ∀ row < s8.nReg 0, ∀ j : Fin ar, s8.nMem dstBank (row * ar + j.val) =
          match slot j with | none => 1 | some off => σ.nMem srcBank (row * srcStride + off) := by
        intro row hrow j; rw [hs8_0] at hrow
        change s6.nMem dstBank _ = _; rw [hs6_nmem]
        by_cases heq : row = s.nReg 0
        · subst heq; exact hval5 j (List.mem_finRange _)
        · rw [hoth5 (row * ar + j.val) (fun k _ hcoll => by
            have hj := j.isLt; have hk := k.isLt
            have : row * ar / ar = (row * ar + j.val) / ar := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj,
                Nat.zero_add,
                Nat.mul_div_cancel _ (by omega)]
            have : s.nReg 0 = (s.nReg 0 * ar + k.val) / ar := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk,
                Nat.zero_add]
            have : row = s.nReg 0 := by
              have hdiv := congrArg (· / ar) hcoll
              have har_pos : 0 < ar := by omega
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ har_pos, Nat.div_eq_of_lt hj,
                Nat.zero_add] at hdiv
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ har_pos, Nat.div_eq_of_lt hk,
                Nat.zero_add] at hdiv
              exact hdiv
            exact heq this)]
          exact hprev row (by omega) j
      rcases ih s8 (by omega) hs8_1 hs8_2 hs8_k0 hs8_3 hs8_src hkprev8 hprev8 with
        ⟨s', t_r, hex_r, ht_r, hrg_r, hkr_r, hnb_r, hkb_r, hkf_r, hkt_r, hdst_r⟩
      refine ⟨s', _ + t_r + 1, .while_true h31 hbody hex_r, by nlinarith, fun r hr => ?_,
        fun r hr => ?_, fun b hb => ?_, fun b hb => ?_, fun hf => ?_, hkt_r, hdst_r⟩
      · rw [hrg_r r hr]
        simp only [s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 0 by omega),
          hs6_nreg, hrg5 r (by omega) (by omega), s4, s3, s2, s1,
          Function.update_of_ne (show r ≠ 6 by omega), Function.update_of_ne (show r ≠ 4 by omega),
          Function.update_of_ne (show r ≠ 5 by omega)]
      · rw [hkr_r r hr]; change s6.kReg r = _; rw [hs6_kreg, hkr5]; rfl
      · rw [hnb_r b hb]; change s6.nMem b = _; rw [hs6_nmem, hnb5 b hb]; rfl
      · rw [hkb_r b hb]; change s6.kMem b = _; dsimp only [s6]; cases writeK
        · exact congrFun hkm5 b
        · simp [URAMInstr.step_eq, URAMState.setKMem_eq, hb, hkm5]; rfl
      · rw [hkf_r hf]; change s6.kMem = _; dsimp only [s6]; rw [hf]; exact hkm5
  let σ1 := (URAMInstr.nConst 0 srcCntAddr).step opsB σ
  let σ2 := (URAMInstr.nLoad 2 srcCntBank 0).step opsB σ1
  let σ3 := (URAMInstr.nConst 0 dstCntAddr).step opsB σ2
  let σ4 := (URAMInstr.nStore dstCntBank 0 2).step opsB σ3
  let σ5 := (URAMInstr.nConst 0 0).step opsB σ4
  let σ6 := (URAMInstr.nConst 1 1).step opsB σ5
  let σ7 := (URAMInstr.kOne 0).step opsB σ6
  let σ8 := (URAMInstr.nBin .lt 3 0 2).step opsB σ7
  have hσ8_src : σ8.nMem srcBank = σ.nMem srcBank := by
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, hne_sc]
  rcases hloop m σ8 (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq,
    URAMState.setNReg_eq,
        URAMState.setNMem_eq, URAMState.setKReg_eq])
      (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, URAMState.setKReg_eq])
      (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, URAMState.setKReg_eq, m])
      (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, URAMState.setKReg_eq])
      (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, URAMState.setKReg_eq, NBinOp.eval_eq, m])
      hσ8_src
      (fun _ row hrow => by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq,
        URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.setKReg_eq] at hrow)
      (fun row hrow => by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq,
        URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.setKReg_eq] at hrow) with
    ⟨σ', t_l, hex_l, ht_l, hrg, hkr, hnb, hkb, hkf, hkt, hdst⟩
  refine ⟨σ', 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + t_l))))))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_l))))))),
    by nlinarith, fun r hr => ?_, fun r hr => ?_, fun b hb1 hb2 => ?_, hkb, hkf,
    fun a ha => ?_, ?_, hkt, hdst⟩
  · rw [hrg r hr]
    simp only [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, Function.update_of_ne (show r ≠ 3 by omega),
      Function.update_of_ne (show r ≠ 2 by omega), Function.update_of_ne (show r ≠ 1 by omega),
      Function.update_of_ne (show r ≠ 0 by omega)]
  · rw [hkr r hr]
    simp only [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, Function.update_of_ne (show r ≠ 0 by omega)]
  · rw [hnb b hb2]
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, hb1]
  · rw [hnb dstCntBank hne_cd]
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, ha]
  · rw [hnb dstCntBank hne_cd]
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setNMem_eq,
      URAMState.setKReg_eq, m]

/-- Append one coordinate (column `col ∈ {0, 1}`) of all pairs in `srcBank` (count in
`srcCntBank[srcCntAddr]`) onto the 1-column list in `dstBank` whose current length is in
`dstCntBank[dstCntAddr]`, updating `dstCntBank[dstCntAddr]`. Uses registers `0..7`. -/
@[expose] public def appendPairColProg (srcCntBank srcCntAddr srcBank col : ℕ)
    (dstCntBank dstCntAddr dstBank : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 srcCntAddr),
    .instr (.nLoad 2 srcCntBank 0),
    .instr (.nConst 0 dstCntAddr),
    .instr (.nLoad 4 dstCntBank 0),
    .instr (.nConst 0 0),
    .instr (.nConst 1 1),
    .instr (.nBin .lt 3 0 2),
    .whileNz 3 (URAMStmt.seqList [
      .instr (.nConst 5 2),
      .instr (.nBin .mul 5 0 5),
      .instr (.nConst 6 col),
      .instr (.nBin .add 5 5 6),
      .instr (.nLoad 6 srcBank 5),
      .instr (.nStore dstBank 4 6),
      .instr (.nBin .add 4 4 1),
      .instr (.nBin .add 0 0 1),
      .instr (.nBin .lt 3 0 2)
    ]),
    .instr (.nConst 0 dstCntAddr),
    .instr (.nStore dstCntBank 0 4)
  ]

public theorem appendPairColProg_valid (srcCntBank srcCntAddr srcBank col : ℕ)
    (dstCntBank dstCntAddr dstBank : ℕ) :
    (appendPairColProg srcCntBank srcCntAddr srcBank col dstCntBank dstCntAddr dstBank).Valid
      opsB := by
  repeat constructor

public theorem appendPairColProg_exec (srcCntBank srcCntAddr srcBank col : ℕ)
    (dstCntBank dstCntAddr dstBank : ℕ)
    (hne_cd : dstCntBank ≠ dstBank) (hne_sd : srcBank ≠ dstBank)
    (σ : URAMState BoolSemiring) :
    let m := σ.nMem srcCntBank srcCntAddr
    let base := σ.nMem dstCntBank dstCntAddr
    ∃ σ' t,
      URAMExec opsB (appendPairColProg srcCntBank srcCntAddr srcBank col
        dstCntBank dstCntAddr dstBank) σ σ' t ∧
      t ≤ 10 * m + 12 ∧
      σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r ≥ 7, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b ≠ dstCntBank → b ≠ dstBank → σ'.nMem b = σ.nMem b) ∧
      (∀ a ≠ dstCntAddr, σ'.nMem dstCntBank a = σ.nMem dstCntBank a) ∧
      σ'.nMem dstCntBank dstCntAddr = base + m ∧
      (∀ a < base, σ'.nMem dstBank a = σ.nMem dstBank a) ∧
      (∀ i < m, σ'.nMem dstBank (base + i) = σ.nMem srcBank (i * 2 + col)) := by
  intro m base
  let body := URAMStmt.seqList [
    .instr (.nConst 5 2), .instr (.nBin .mul 5 0 5), .instr (.nConst 6 col),
    .instr (.nBin .add 5 5 6), .instr (.nLoad 6 srcBank 5), .instr (.nStore dstBank 4 6),
    .instr (.nBin .add 4 4 1), .instr (.nBin .add 0 0 1), .instr (.nBin .lt 3 0 2)]
  have hloop : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 0 + rem = m → s.nReg 1 = 1 → s.nReg 2 = m → s.nReg 4 = base + s.nReg 0 →
      s.nReg 3 = (if s.nReg 0 < m then 1 else 0) →
      s.nMem srcBank = σ.nMem srcBank →
      (∀ a < base, s.nMem dstBank a = σ.nMem dstBank a) →
      (∀ i < s.nReg 0, s.nMem dstBank (base + i) = σ.nMem srcBank (i * 2 + col)) →
      ∃ s' t, URAMExec opsB (.whileNz 3 body) s s' t ∧
        t ≤ 10 * rem + 1 ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        s'.nReg 4 = base + m ∧ (∀ r ≥ 7, s'.nReg r = s.nReg r) ∧
        (∀ b ≠ dstBank, s'.nMem b = s.nMem b) ∧
        (∀ a < base, s'.nMem dstBank a = σ.nMem dstBank a) ∧
        (∀ i < m, s'.nMem dstBank (base + i) = σ.nMem srcBank (i * 2 + col)) := by
    intro rem
    induction rem with
    | zero =>
      intro s hsum _ _ h4 h3 _ hpre hprev
      have h0 : s.nReg 0 = m := by omega
      have h30 : s.nReg 3 = 0 := by rw [h3, h0]; simp
      exact ⟨s, 1, .while_false h30, by omega, rfl, rfl, by omega, fun _ _ => rfl,
        fun _ _ => rfl, hpre, fun i hi => hprev i (by omega)⟩
    | succ rem ih =>
      intro s hsum h1 h2 h4 h3 hsrc hpre hprev
      have hlt : s.nReg 0 < m := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [hlt]
      let s1 := (URAMInstr.nConst 5 2).step opsB s
      let s2 := (URAMInstr.nBin .mul 5 0 5).step opsB s1
      let s3 := (URAMInstr.nConst 6 col).step opsB s2
      let s4 := (URAMInstr.nBin .add 5 5 6).step opsB s3
      let s5 := (URAMInstr.nLoad 6 srcBank 5).step opsB s4
      let s6 := (URAMInstr.nStore dstBank 4 6).step opsB s5
      let s7 := (URAMInstr.nBin .add 4 4 1).step opsB s6
      let s8 := (URAMInstr.nBin .add 0 0 1).step opsB s7
      let s9 := (URAMInstr.nBin .lt 3 0 2).step opsB s8
      have hb : URAMExec opsB body s s9 9 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq (.instr _ _) (.instr _ _))))))))
      have hs5_6 : s5.nReg 6 = σ.nMem srcBank (s.nReg 0 * 2 + col) := by
        simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hsrc]
      have hs5_4 : s5.nReg 4 = base + s.nReg 0 := by
        simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h4]
      have hs9_mem : ∀ a, s9.nMem dstBank a =
          if a = base + s.nReg 0 then σ.nMem srcBank (s.nReg 0 * 2 + col)
          else s.nMem dstBank a := fun a => by
        have hst : s9.nMem dstBank a =
          Function.update (s.nMem dstBank) (s5.nReg 4) (s5.nReg 6) a := by
          simp only [s9, s8, s7, s6, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
            Function.update_self]
          rfl
        rw [hst, hs5_4, hs5_6]
        by_cases ha : a = base + s.nReg 0
        · rw [ha, Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne ha, ite_eq_right ha]
      have hs9_0 : s9.nReg 0 = s.nReg 0 + 1 := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, NBinOp.eval_eq, h1]
      have hs9_1 : s9.nReg 1 = 1 := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, h1]
      have hs9_2 : s9.nReg 2 = m := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, h2]
      have hs9_4 : s9.nReg 4 = base + s9.nReg 0 := by
        rw [hs9_0]
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, NBinOp.eval_eq, h1, h4]; omega
      have hs9_3 : s9.nReg 3 = if s9.nReg 0 < m then 1 else 0 := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, NBinOp.eval_eq, h1, h2]
      have hs9_src : s9.nMem srcBank = σ.nMem srcBank := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, hne_sd, hsrc]
      rcases ih s9 (by omega) hs9_1 hs9_2 hs9_4 hs9_3 hs9_src
          (fun a ha => by rw [hs9_mem, ite_eq_right (by omega)]; exact hpre a ha)
          (fun i hi => by
            rw [hs9_0] at hi; rw [hs9_mem]
            by_cases heq : i = s.nReg 0
            · subst heq; rw [ite_eq_left rfl]
            · rw [ite_eq_right (by omega)]; exact hprev i (by omega)) with
        ⟨s', t_r, hex_r, ht_r, hkm, hkr, h4', hrg, hnb, hpre', hdst'⟩
      refine ⟨s', 9 + t_r + 1, .while_true h31 hb hex_r, by omega, hkm, hkr, h4', fun r hr => ?_,
        fun b hb' => ?_, hpre', hdst'⟩
      · rw [hrg r hr]
        simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, Function.update_of_ne (show r ≠ 3 by omega),
          Function.update_of_ne (show r ≠ 0 by omega), Function.update_of_ne (show r ≠ 4 by omega),
          Function.update_of_ne (show r ≠ 6 by omega), Function.update_of_ne (show r ≠ 5 by omega)]
      · rw [hnb b hb']
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, hb']
  let σ1 := (URAMInstr.nConst 0 srcCntAddr).step opsB σ
  let σ2 := (URAMInstr.nLoad 2 srcCntBank 0).step opsB σ1
  let σ3 := (URAMInstr.nConst 0 dstCntAddr).step opsB σ2
  let σ4 := (URAMInstr.nLoad 4 dstCntBank 0).step opsB σ3
  let σ5 := (URAMInstr.nConst 0 0).step opsB σ4
  let σ6 := (URAMInstr.nConst 1 1).step opsB σ5
  let σ7 := (URAMInstr.nBin .lt 3 0 2).step opsB σ6
  rcases hloop m σ7 (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, m])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, base])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        NBinOp.eval_eq, m])
      rfl (fun _ _ => rfl)
      (fun i hi => by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq,
        URAMState.setNReg_eq] at hi) with
    ⟨σ8, t_l, hex_l, ht_l, hkm, hkr, h4_8, hrg, hnb, hpre, hdst⟩
  let σ9 := (URAMInstr.nConst 0 dstCntAddr).step opsB σ8
  let σ10 := (URAMInstr.nStore dstCntBank 0 4).step opsB σ9
  refine ⟨σ10, 1 + (1 + (1 + (1 + (1 + (1 + (1 + (t_l + (1 + 1)))))))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq hex_l (.seq (.instr _ _) (.instr _ _))))))))),
    by omega, hkm, hkr, fun r hr => ?_, fun b hb1 hb2 => ?_, fun a ha => ?_, ?_,
    fun a ha => ?_, fun i hi => ?_⟩
  · have h1 : σ10.nReg r = σ8.nReg r := by
      simp only [σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
        Function.update_of_ne (show r ≠ 0 by omega)]
    rw [h1, hrg r hr]
    simp only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 1 by omega),
      Function.update_of_ne (show r ≠ 0 by omega), Function.update_of_ne (show r ≠ 4 by omega),
      Function.update_of_ne (show r ≠ 2 by omega)]
  · change Function.update σ8.nMem dstCntBank _ b = σ.nMem b
    rw [Function.update_of_ne hb1]; exact hnb b hb2
  · simp only [σ10, σ9, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
      Function.update_self, Function.update_of_ne ha,
      Function.update_of_ne (show (4 : ℕ) ≠ 0 by omega), hnb dstCntBank hne_cd]; rfl
  · simp only [σ10, σ9, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
      Function.update_self, Function.update_of_ne (show (4 : ℕ) ≠ 0 by omega), h4_8]
  · change Function.update σ8.nMem dstCntBank _ dstBank a = σ.nMem dstBank a
    rw [Function.update_of_ne hne_cd.symm]; exact hpre a ha
  · change Function.update σ8.nMem dstCntBank _ dstBank (base + i) = _
    rw [Function.update_of_ne hne_cd.symm]; exact hdst i hi

end

end Papers.arxiv_2310_04118
