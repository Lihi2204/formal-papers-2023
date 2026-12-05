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

public import Papers.arxiv_2310_04118.MatEncReduction
public import Papers.arxiv_2310_04118.FreeConnexLowerCQ

import Mathlib.Tactic.Linarith

/-!
# Free-Connex Matrix Query Conditional Lower Bound (`theo:lower-bound-free-connex-matrix`)

Linear-time `URAM` database-to-matrix filter (`dbToMatProg`) and conditional `CDoLin` lower bound
for `conj-MATLANG` queries with guarded dimensions and no repeated matrix symbols
(`theo_lower_bound_free_connex_matrix`, `cor_lower_bound_free_connex_matrix`).
-/

namespace Papers.arxiv_2310_04118

public section


/-! ## 3. Linear-Time `URAM` Database-to-Matrix Filter (`dbToMatProg`) -/

section DbToMat

variable {K M S : Type*} [CommSemiring K] [DecidableEq M] [DecidableEq S]

/-- Filtering mode for translating a relation in `esVoc Sch H` to its sparse matrix encoding:
`0` = scalar `(1,1)`, `1` = column vector `(α,1)`, `2` = row vector `(1,β)`, `3` = matrix. -/
@[expose] public def matFilterMode (Sch : MatSchema M S) (A : M) : Fin 4 :=
  if (Sch.typeOf A).1 = .one ∧ (Sch.typeOf A).2 = .one then 0
  else if (Sch.typeOf A).2 = .one then 1
  else if (Sch.typeOf A).1 = .one then 2
  else 3

/-- Filter one input relation bank `10 + mi` (count in `2[mi]`, dims in `1[ci1]`, `1[ci2]`) into
the shifted matrix bank `10 + mi + shiftB` (count in `(2 + shiftB)[mi]`), keeping only entries
whose coordinates `(x, y)` satisfy `x ≤ dim1 ∧ y ≤ dim2`. Uses `nReg 0..11`, `kReg 0`. -/
@[expose] public def filterMatRelProg (mode : Fin 4) (ci1 ci2 mi shiftB : ℕ) : URAMStmt :=
  let loadCoords : URAMStmt := match mode.val with
    | 0 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nConst 6 1)]
    | 1 => URAMStmt.seqList [.instr (.nLoad 5 (10 + mi) 1), .instr (.nConst 6 1)]
    | 2 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nLoad 6 (10 + mi) 1)]
    | _ => URAMStmt.seqList [
        .instr (.nBin .add 8 1 1), .instr (.nLoad 5 (10 + mi) 8),
        .instr (.nBin .add 8 8 11), .instr (.nLoad 6 (10 + mi) 8)]
  let emitEntry : URAMStmt := URAMStmt.seqList [
    .instr (.nBin .add 8 2 2),
    .instr (.nStore (10 + mi + shiftB) 8 5),
    .instr (.nBin .add 8 8 11),
    .instr (.nStore (10 + mi + shiftB) 8 6),
    .instr (.kLoad 0 (10 + mi) 1),
    .instr (.kStore (10 + mi + shiftB) 2 0),
    .instr (.nBin .add 2 2 11)]
  let body : URAMStmt := URAMStmt.seqList [
    loadCoords,
    .instr (.nBin .sub 7 5 3),
    .instr (.nBin .sub 8 6 4),
    .instr (.nBin .add 7 7 8),
    .ifnz 7 .skip emitEntry,
    .instr (.nBin .add 1 1 11),
    .instr (.nBin .sub 9 0 1)]
  URAMStmt.seqList [
    .instr (.nConst 10 ci1), .instr (.nLoad 3 1 10),
    .instr (.nConst 10 ci2), .instr (.nLoad 4 1 10),
    .instr (.nConst 10 mi), .instr (.nLoad 0 2 10),
    .instr (.nConst 1 0), .instr (.nConst 2 0), .instr (.nConst 11 1),
    .instr (.nBin .sub 9 0 1),
    .whileNz 9 body,
    .instr (.nConst 10 mi), .instr (.nStore (2 + shiftB) 10 2)]

public theorem filterMatRelProg_valid (ops : URAMOps K) (mode : Fin 4) (ci1 ci2 mi shiftB : ℕ) :
    (filterMatRelProg mode ci1 ci2 mi shiftB).Valid ops := by
  dsimp only [filterMatRelProg]
  have hlc : (match mode.val with
      | 0 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nConst 6 1)]
      | 1 => URAMStmt.seqList [.instr (.nLoad 5 (10 + mi) 1), .instr (.nConst 6 1)]
      | 2 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nLoad 6 (10 + mi) 1)]
      | _ => URAMStmt.seqList [
          .instr (.nBin .add 8 1 1), .instr (.nLoad 5 (10 + mi) 8),
          .instr (.nBin .add 8 8 11), .instr (.nLoad 6 (10 + mi) 8)]).Valid ops := by
    fin_cases mode <;> simp [URAMInstr.Valid_eq]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨hlc, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩, trivial, trivial⟩, trivial, trivial⟩

private theorem filterMatRelProg_exec (ops : URAMOps K) (mode : Fin 4) (ci1 ci2 mi shiftB : ℕ)
    (hsh : 10 + mi < shiftB) {ar : ℕ} (ts : List (Fin ar → ℕ+))
    (coordsOf : (Fin ar → ℕ+) → ℕ+ × ℕ+) (dim1 dim2 : ℕ+) (valOf : (Fin ar → ℕ+) → K)
    (σ : URAMState K)
    (hd1 : σ.nMem 1 ci1 = dim1.val) (hd2 : σ.nMem 1 ci2 = dim2.val)
    (hlen : σ.nMem 2 mi = ts.length)
    (hcoords : ∀ t : Fin ts.length,
      (mode.val = 0 → coordsOf ts[t] = (1, 1)) ∧
      (mode.val = 1 → σ.nMem (10 + mi) t.val = (coordsOf ts[t]).1.val ∧
        (coordsOf ts[t]).2 = 1) ∧
      (mode.val = 2 → (coordsOf ts[t]).1 = 1 ∧
        σ.nMem (10 + mi) t.val = (coordsOf ts[t]).2.val) ∧
      (mode.val = 3 → σ.nMem (10 + mi) (t.val * 2) = (coordsOf ts[t]).1.val ∧
        σ.nMem (10 + mi) (t.val * 2 + 1) = (coordsOf ts[t]).2.val))
    (hvals : ∀ t : Fin ts.length, σ.kMem (10 + mi) t.val = valOf ts[t]) :
    let outTs := ts.filter (fun d => decide ((coordsOf d).1 ≤ dim1 ∧ (coordsOf d).2 ≤ dim2))
    ∃ σ' t,
      URAMExec ops (filterMatRelProg mode ci1 ci2 mi shiftB) σ σ' t ∧
      t ≤ 22 * (ts.length + 1) ∧
      (∀ r ≥ 12, σ'.nReg r = σ.nReg r) ∧
      (∀ r ≥ 1, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ 2 + shiftB → b ≠ 10 + mi + shiftB → σ'.nMem b = σ.nMem b) ∧
      (∀ b, b ≠ 10 + mi + shiftB → σ'.kMem b = σ.kMem b) ∧
      (∀ a, a ≠ mi → σ'.nMem (2 + shiftB) a = σ.nMem (2 + shiftB) a) ∧
      σ'.nMem (2 + shiftB) mi = outTs.length ∧
      ∀ idx : Fin outTs.length,
        σ'.nMem (10 + mi + shiftB) (idx.val * 2) = (coordsOf outTs[idx]).1.val ∧
        σ'.nMem (10 + mi + shiftB) (idx.val * 2 + 1) = (coordsOf outTs[idx]).2.val ∧
        σ'.kMem (10 + mi + shiftB) idx.val = valOf outTs[idx] := by
  intro outTs
  let p : (Fin ar → ℕ+) → Bool := fun d => decide ((coordsOf d).1 ≤ dim1 ∧ (coordsOf d).2 ≤ dim2)
  let loadCoords : URAMStmt := match mode.val with
    | 0 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nConst 6 1)]
    | 1 => URAMStmt.seqList [.instr (.nLoad 5 (10 + mi) 1), .instr (.nConst 6 1)]
    | 2 => URAMStmt.seqList [.instr (.nConst 5 1), .instr (.nLoad 6 (10 + mi) 1)]
    | _ => URAMStmt.seqList [
        .instr (.nBin .add 8 1 1), .instr (.nLoad 5 (10 + mi) 8),
        .instr (.nBin .add 8 8 11), .instr (.nLoad 6 (10 + mi) 8)]
  let emitEntry : URAMStmt := URAMStmt.seqList [
    .instr (.nBin .add 8 2 2),
    .instr (.nStore (10 + mi + shiftB) 8 5),
    .instr (.nBin .add 8 8 11),
    .instr (.nStore (10 + mi + shiftB) 8 6),
    .instr (.kLoad 0 (10 + mi) 1),
    .instr (.kStore (10 + mi + shiftB) 2 0),
    .instr (.nBin .add 2 2 11)]
  let body : URAMStmt := URAMStmt.seqList [
    loadCoords,
    .instr (.nBin .sub 7 5 3), .instr (.nBin .sub 8 6 4), .instr (.nBin .add 7 7 8),
    .ifnz 7 .skip emitEntry,
    .instr (.nBin .add 1 1 11), .instr (.nBin .sub 9 0 1)]
  -- Step 1: Execute initialization (10 instructions)
  let s1 := (URAMInstr.nConst 10 ci1).step ops σ
  let s2 := (URAMInstr.nLoad 3 1 10).step ops s1
  let s3 := (URAMInstr.nConst 10 ci2).step ops s2
  let s4 := (URAMInstr.nLoad 4 1 10).step ops s3
  let s5 := (URAMInstr.nConst 10 mi).step ops s4
  let s6 := (URAMInstr.nLoad 0 2 10).step ops s5
  let s7 := (URAMInstr.nConst 1 0).step ops s6
  let s8 := (URAMInstr.nConst 2 0).step ops s7
  let s9 := (URAMInstr.nConst 11 1).step ops s8
  let s10 := (URAMInstr.nBin .sub 9 0 1).step ops s9
  -- Loop invariant after processing `i` rows (`0 ≤ i ≤ ts.length`)
  let Inv : ℕ → URAMState K → Prop := fun i τ =>
    let cur := (ts.take i).filter p
    τ.nReg 0 = ts.length ∧ τ.nReg 1 = i ∧ τ.nReg 2 = cur.length ∧
    τ.nReg 3 = dim1.val ∧ τ.nReg 4 = dim2.val ∧ τ.nReg 9 = ts.length - i ∧ τ.nReg 11 = 1 ∧
    (∀ r ≥ 12, τ.nReg r = σ.nReg r) ∧ (∀ r ≥ 1, τ.kReg r = σ.kReg r) ∧
    (∀ b, b ≠ 10 + mi + shiftB → τ.nMem b = σ.nMem b) ∧
    (∀ b, b ≠ 10 + mi + shiftB → τ.kMem b = σ.kMem b) ∧
    ∀ idx : Fin cur.length,
      τ.nMem (10 + mi + shiftB) (idx.val * 2) = (coordsOf cur[idx]).1.val ∧
      τ.nMem (10 + mi + shiftB) (idx.val * 2 + 1) = (coordsOf cur[idx]).2.val ∧
      τ.kMem (10 + mi + shiftB) idx.val = valOf cur[idx]
  have hInv0 : Inv 0 s10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun r _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun idx => nomatch idx⟩
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hlen]
    · simp [s10, s9, s8, s7, URAMInstr.step_eq, URAMState.setNReg_eq]
    · simp [s10, s9, s8, URAMInstr.step_eq, URAMState.setNReg_eq]
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hd1]
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hd2]
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        NBinOp.eval_eq, hlen]
    · simp [s10, s9, URAMInstr.step_eq, URAMState.setNReg_eq]
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        show r ≠ 9 by omega, show r ≠ 11 by omega, show r ≠ 2 by omega, show r ≠ 1 by omega,
        show r ≠ 0 by omega, show r ≠ 10 by omega, show r ≠ 4 by omega, show r ≠ 3 by omega]
  -- Loop execution by induction on remaining iterations `rem = ts.length - i`
  have hloop : ∀ rem i τ, i + rem = ts.length → Inv i τ →
      ∃ τ' t, URAMExec ops (.whileNz 9 body) τ τ' t ∧ t ≤ 22 * rem + 1 ∧ Inv ts.length τ' := by
    intro rem
    induction rem with
    | zero =>
      intro i τ hi hInv
      have hieq : i = ts.length := by omega
      subst hieq
      refine ⟨τ, 1, .while_false (by rw [hInv.2.2.2.2.2.1]; omega), by omega, hInv⟩
    | succ rem ih =>
      intro i τ hrem hInv
      rcases hInv with ⟨hr0, hr1, hr2, hr3, hr4, hr9, hr11, hnr, hkr, hnm, hkm, hcur⟩
      have hi_lt : i < ts.length := by omega
      let cur := (ts.take i).filter p
      let d := ts[i]'hi_lt
      have htake_succ : ts.take (i + 1) = ts.take i ++ [d] := List.take_succ_eq_append_getElem hi_lt
      have hne_bank : 10 + mi ≠ 10 + mi + shiftB := by omega
      -- Execute `loadCoords`: sets `r5 := (coordsOf d).1.val`, `r6 := (coordsOf d).2.val`
      have hlc_exec : ∃ τa ta, URAMExec ops loadCoords τ τa ta ∧ ta ≤ 4 ∧
          τa.nReg 0 = ts.length ∧ τa.nReg 1 = i ∧ τa.nReg 2 = cur.length ∧
          τa.nReg 3 = dim1.val ∧ τa.nReg 4 = dim2.val ∧
          τa.nReg 5 = (coordsOf d).1.val ∧ τa.nReg 6 = (coordsOf d).2.val ∧
          τa.nReg 11 = 1 ∧ (∀ r ≥ 12, τa.nReg r = σ.nReg r) ∧
          τa.kReg = τ.kReg ∧ τa.nMem = τ.nMem ∧ τa.kMem = τ.kMem := by
        have hcd := hcoords ⟨i, hi_lt⟩
        have hnm_src : τ.nMem (10 + mi) = σ.nMem (10 + mi) := hnm (10 + mi) hne_bank
        fin_cases mode
        · dsimp only [loadCoords]
          have h0 := hcd.1 rfl
          let a1 := (URAMInstr.nConst 5 1).step ops τ
          let a2 := (URAMInstr.nConst 6 1).step ops a1
          refine ⟨a2, 2, .seq (.instr _ _) (.instr _ _), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, fun r hr => ?_, rfl, rfl, rfl⟩
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr0]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr2, cur]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr3]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr4]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show coordsOf d = (1, 1) from h0]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show coordsOf d = (1, 1) from h0]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr11]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 6 by omega,
              show r ≠ 5 by omega, hnr r hr]
        · dsimp only [loadCoords]
          have h1 := hcd.2.1 rfl
          let a1 := (URAMInstr.nLoad 5 (10 + mi) 1).step ops τ
          let a2 := (URAMInstr.nConst 6 1).step ops a1
          refine ⟨a2, 2, .seq (.instr _ _) (.instr _ _), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, fun r hr => ?_, rfl, rfl, rfl⟩
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr0]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr2, cur]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr3]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr4]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1, hnm_src, h1.1, d]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            show (coordsOf d).2 = 1 from h1.2]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr11]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 6 by omega,
              show r ≠ 5 by omega, hnr r hr]
        · dsimp only [loadCoords]
          have h2 := hcd.2.2.1 rfl
          let a1 := (URAMInstr.nConst 5 1).step ops τ
          let a2 := (URAMInstr.nLoad 6 (10 + mi) 1).step ops a1
          refine ⟨a2, 2, .seq (.instr _ _) (.instr _ _), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, fun r hr => ?_, rfl, rfl, rfl⟩
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr0]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr2, cur]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr3]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr4]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq,
            show (coordsOf d).1 = 1 from h2.1]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1, hnm_src, h2.2, d]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr11]
          · simp [a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 6 by omega,
              show r ≠ 5 by omega, hnr r hr]
        · dsimp only [loadCoords]
          have h3 := hcd.2.2.2 rfl
          let a1 := (URAMInstr.nBin .add 8 1 1).step ops τ
          let a2 := (URAMInstr.nLoad 5 (10 + mi) 8).step ops a1
          let a3 := (URAMInstr.nBin .add 8 8 11).step ops a2
          let a4 := (URAMInstr.nLoad 6 (10 + mi) 8).step ops a3
          refine ⟨a4, 4, .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))),
            by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr0]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr1]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr2, cur]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr3]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr4]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hr1,
            hnm_src,
              show i + i = i * 2 by omega, h3.1, d]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hr1,
            hr11,
              hnm_src, show i + i = i * 2 by omega, h3.2, d]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, hr11]
          · simp [a4, a3, a2, a1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 6 by omega,
              show r ≠ 8 by omega, show r ≠ 5 by omega, hnr r hr]
      rcases hlc_exec with ⟨τa, ta, hexa, hta, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha11, hanr,
        hakr, hanm, hakm⟩
      -- Bounds check: `r7 := (x - dim1) + (y - dim2)`
      let τb1 := (URAMInstr.nBin .sub 7 5 3).step ops τa
      let τb2 := (URAMInstr.nBin .sub 8 6 4).step ops τb1
      let τb3 := (URAMInstr.nBin .add 7 7 8).step ops τb2
      have hb7 : τb3.nReg 7 =
          ((coordsOf d).1.val - dim1.val) + ((coordsOf d).2.val - dim2.val) := by
        simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, ha3, ha4,
          ha5, ha6]
      have hflag_iff : τb3.nReg 7 = 0 ↔ p d = true := by
        rw [hb7]; simp only [p, decide_eq_true_eq, ← PNat.coe_le_coe]; omega
      -- Execute `ifnz 7 .skip emitEntry`
      have hif_exec : ∃ τc tc, URAMExec ops (.ifnz 7 .skip emitEntry) τb3 τc tc ∧ tc ≤ 8 ∧
          τc.nReg 0 = ts.length ∧ τc.nReg 1 = i ∧
          τc.nReg 2 = ((ts.take (i + 1)).filter p).length ∧
          τc.nReg 3 = dim1.val ∧ τc.nReg 4 = dim2.val ∧ τc.nReg 11 = 1 ∧
          (∀ r ≥ 12, τc.nReg r = σ.nReg r) ∧ (∀ r ≥ 1, τc.kReg r = σ.kReg r) ∧
          (∀ b, b ≠ 10 + mi + shiftB → τc.nMem b = σ.nMem b) ∧
          (∀ b, b ≠ 10 + mi + shiftB → τc.kMem b = σ.kMem b) ∧
          ∀ idx : Fin ((ts.take (i + 1)).filter p).length,
            τc.nMem (10 + mi + shiftB) (idx.val * 2) =
              (coordsOf ((ts.take (i + 1)).filter p)[idx]).1.val ∧
            τc.nMem (10 + mi + shiftB) (idx.val * 2 + 1) =
              (coordsOf ((ts.take (i + 1)).filter p)[idx]).2.val ∧
            τc.kMem (10 + mi + shiftB) idx.val =
              valOf ((ts.take (i + 1)).filter p)[idx] := by
        have hlist_get : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (j : ℕ)
            (h1 : j < l₁.length) (h2 : j < l₂.length), l₁[j]'h1 = l₂[j]'h2 := by
          rintro _ _ _ rfl _ _ _; rfl
        by_cases hpd : p d = true
        · have hz : τb3.nReg 7 = 0 := hflag_iff.mpr hpd
          have hcur' : (ts.take (i + 1)).filter p = cur ++ [d] := by
            rw [htake_succ, List.filter_append]; simp [cur, hpd]
          let e1 := (URAMInstr.nBin .add 8 2 2).step ops τb3
          let e2 := (URAMInstr.nStore (10 + mi + shiftB) 8 5).step ops e1
          let e3 := (URAMInstr.nBin .add 8 8 11).step ops e2
          let e4 := (URAMInstr.nStore (10 + mi + shiftB) 8 6).step ops e3
          let e5 := (URAMInstr.kLoad 0 (10 + mi) 1).step ops e4
          let e6 := (URAMInstr.kStore (10 + mi + shiftB) 2 0).step ops e5
          let e7 := (URAMInstr.nBin .add 2 2 11).step ops e6
          have he_exec : URAMExec ops emitEntry τb3 e7 7 :=
            .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
          refine ⟨e7, 8, .ifnz_false hz he_exec, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
            fun r hr => ?_, fun r hr => ?_, fun b hb => ?_, fun b hb => ?_, fun idx => ?_⟩
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha0]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha1]
          · rw [hcur', List.length_append, List.length_singleton]
            simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
              URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, NBinOp.eval_eq,
                ha2, ha11]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha3]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha4]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha11]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq,
              show r ≠ 2 by omega, show r ≠ 8 by omega, show r ≠ 7 by omega, hanr r hr]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq,
              show r ≠ 0 by omega, hakr, hkr r hr]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, hb, hanm, hnm b hb]
          · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
            URAMState.setNReg_eq,
              URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, hb, hakm, hkm b hb]
          · have hlen_eq : ((ts.take (i + 1)).filter p).length = (cur ++ [d]).length :=
              congrArg List.length hcur'
            have hlt' : idx.val < (cur ++ [d]).length := hlen_eq ▸ idx.isLt
            have hget_eq : ((ts.take (i + 1)).filter p)[idx] = (cur ++ [d])[idx.val]'hlt' :=
              hlist_get hcur' idx.val idx.isLt hlt'
            rw [hget_eq]
            by_cases hlt : idx.val < cur.length
            · rw [List.getElem_append_left hlt]
              have hne1 : idx.val * 2 ≠ cur.length * 2 + 1 := by omega
              have hne2 : idx.val * 2 ≠ cur.length * 2 := by omega
              have hne3 : idx.val * 2 + 1 ≠ cur.length * 2 + 1 := by omega
              have hne4 : idx.val * 2 + 1 ≠ cur.length * 2 := by omega
              have hne5 : idx.val ≠ cur.length := by omega
              dsimp only [cur] at hne1 hne2 hne3 hne4 hne5
              have hprev := hcur ⟨idx.val, hlt⟩
              refine ⟨?_, ?_, ?_⟩
              · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                  URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, NBinOp.eval_eq,
                    ha2, ha11,
                  show cur.length + cur.length = cur.length * 2 by omega, cur, hne1, hne2, hanm,
                  hprev.1]
              · suffices Function.update
                    (Function.update (τ.nMem (10 + mi + shiftB))
                      (((ts.take i).filter p).length * 2) (τa.nReg 5))
                    (((ts.take i).filter p).length * 2 + 1) (τa.nReg 6)
                    (idx.val * 2 + 1) = (coordsOf cur[idx.val]).2.val by
                  simpa [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                    URAMState.setNReg_eq, URAMState.setNMem_eq, URAMState.setKReg_eq,
                      URAMState.setKMem_eq,
                    NBinOp.eval_eq, ha2, ha11,
                      show cur.length + cur.length = cur.length * 2 by omega,
                    cur, hanm] using this
                rw [Function.update_of_ne hne3, Function.update_of_ne hne4]
                exact hprev.2.1
              · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                  URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha2, cur, hne5,
                    hakm,
                  hprev.2.2]
            · have heq_idx : idx.val = cur.length := by
                have hlt'' : idx.val < cur.length + 1 := by simpa using hlt'
                omega
              have hget_d : (cur ++ [d])[idx.val]'hlt' = d := by
                rw [List.getElem_append_right (by omega)]; simp [heq_idx]
              rw [hget_d]
              have hkm_src : τ.kMem (10 + mi) = σ.kMem (10 + mi) := hkm (10 + mi) hne_bank
              refine ⟨?_, ?_, ?_⟩
              · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                  URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, NBinOp.eval_eq,
                    ha2, ha5,
                  ha11, heq_idx, show cur.length + cur.length = cur.length * 2 by omega]
              · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                  URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, NBinOp.eval_eq,
                    ha2, ha6,
                  ha11, heq_idx, show cur.length + cur.length = cur.length * 2 by omega]
              · simp [e7, e6, e5, e4, e3, e2, e1, τb3, τb2, τb1, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                  URAMState.setNMem_eq, URAMState.setKReg_eq, URAMState.setKMem_eq, ha1, ha2,
                    heq_idx,
                  hakm, hkm_src, hvals ⟨i, hi_lt⟩, d]
        · have hnz : τb3.nReg 7 ≠ 0 := fun h => hpd (hflag_iff.mp h)
          have hpdf : p d = false := Bool.eq_false_iff.mpr hpd
          have hcur' : (ts.take (i + 1)).filter p = cur := by
            rw [htake_succ, List.filter_append]; simp [cur, hpdf]
          refine ⟨τb3, 1, .ifnz_true hnz (.skip τb3), by omega, ?_, ?_, ?_, ?_, ?_, ?_,
            fun r hr => ?_, fun r hr => ?_, fun b hb => ?_, fun b hb => ?_, fun idx => ?_⟩
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha0]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha1]
          · rw [hcur']; simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha2]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha3]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha4]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, ha11]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 7 by omega,
              show r ≠ 8 by omega, hanr r hr]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, hakr, hkr r hr]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, hanm, hnm b hb]
          · simp [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, hakm, hkm b hb]
          · have hlt' : idx.val < cur.length := (congrArg List.length hcur') ▸ idx.isLt
            have hget_eq : ((ts.take (i + 1)).filter p)[idx] = cur[idx.val]'hlt' :=
              hlist_get hcur' idx.val idx.isLt hlt'
            rw [hget_eq]
            simpa [τb3, τb2, τb1, URAMInstr.step_eq, URAMState.setNReg_eq, hanm, hakm] using
              hcur ⟨idx.val, hlt'⟩
      rcases hif_exec with ⟨τc, tc, hexc, htc, hc0, hc1, hc2, hc3, hc4, hc11, hcnr, hckr, hcnm,
        hckm, hccur⟩
      -- Loop increment: `r1 := r1 + 1; r9 := r0 - r1`
      let τd1 := (URAMInstr.nBin .add 1 1 11).step ops τc
      let τd2 := (URAMInstr.nBin .sub 9 0 1).step ops τd1
      have hbody_exec : URAMExec ops body τ τd2 (ta + (1 + (1 + (1 + (tc + (1 + 1)))))) :=
        .seq hexa (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq hexc (.seq (.instr _ _) (.instr _ _))))))
      have hInv_next : Inv (i + 1) τd2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_,
          fun b hb => ?_, fun b hb => ?_, fun idx => ?_⟩
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, hc0]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hc1, hc11]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, hc2]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, hc3]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, hc4]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hc0, hc1, hc11]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, hc11]
        · simp [τd2, τd1, URAMInstr.step_eq, URAMState.setNReg_eq, show r ≠ 9 by omega,
            show r ≠ 1 by omega, hcnr r hr]
        · exact hckr r hr
        · exact hcnm b hb
        · exact hckm b hb
        · exact hccur idx
      rcases ih (i + 1) τd2 (by linarith) hInv_next with
        ⟨τ_end, t_rest, hex_rest, ht_rest, hInv_end⟩
      have hne9 : τ.nReg 9 ≠ 0 := by rw [hr9]; exact Nat.sub_ne_zero_of_lt hi_lt
      exact ⟨τ_end, _, .while_true hne9 hbody_exec hex_rest, by linarith, hInv_end⟩
  rcases hloop ts.length 0 s10 (by linarith) hInv0 with
    ⟨τ_loop, t_loop, hex_loop, ht_loop, hInv_end⟩
  rcases hInv_end with ⟨_, _, h2_end, _, _, _, _, hnr_e, hkr_e, hnm_e, hkm_e, hcur_e⟩
  -- Final store of count into `(2 + shiftB)[mi]`
  let sf1 := (URAMInstr.nConst 10 mi).step ops τ_loop
  let sf2 := (URAMInstr.nStore (2 + shiftB) 10 2).step ops sf1
  have htake_all : ts.take ts.length = ts := List.take_length
  have hcur_eq : (ts.take ts.length).filter p = outTs := by rw [htake_all]
  have hfull_exec : URAMExec ops (filterMatRelProg mode ci1 ci2 mi shiftB) σ sf2
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (t_loop + (1 + 1)))))))))))) :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex_loop
          (.seq (.instr _ _) (.instr _ _))))))))))))
  refine ⟨sf2, _, hfull_exec, by linarith, fun r hr => ?_, fun r hr => ?_,
    fun b hb1 hb2 => ?_, fun b hb => ?_, fun a ha => ?_, ?_, fun idx => ?_⟩
  · simp [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
      show r ≠ 10 by omega, hnr_e r hr]
  · exact hkr_e r hr
  · simp [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, hb1, hnm_e b hb2]
  · exact hkm_e b hb
  · simp [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, ha,
      hnm_e (2 + shiftB) (by omega)]
  · rw [← hcur_eq]
    simp [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq, h2_end]
  · have hlt' : idx.val < ((ts.take ts.length).filter p).length :=
      (congrArg List.length hcur_eq.symm) ▸ idx.isLt
    have hlist_get : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (j : ℕ)
        (h1 : j < l₁.length) (h2 : j < l₂.length), l₁[j]'h1 = l₂[j]'h2 := by
      rintro _ _ _ rfl _ _ _; rfl
    have hget_eq : outTs[idx] = ((ts.take ts.length).filter p)[idx.val]'hlt' :=
      hlist_get hcur_eq.symm idx.val idx.isLt hlt'
    rw [hget_eq]
    have h := hcur_e ⟨idx.val, hlt'⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
      rw [Function.update_of_ne (by omega)]; exact h.1
    · simp only [sf2, sf1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
      rw [Function.update_of_ne (by omega)]; exact h.2.1
    · exact h.2.2

/-- Full `URAM` program converting a sparse `Database K (esVoc Sch H)` (under `esLayout LM H`)
into the sparse `MatInstance K Sch` encoding of `(esEncBase Sch hH).toMatInstance db` (under `LM`)
in the shifted region `(16, shiftB)`. -/
@[expose] public noncomputable def dbToMatProg {Sch : MatSchema M S} (LM : MatSchemaLayout Sch)
    (shiftB : ℕ) : URAMStmt :=
  URAMStmt.seqList (
    copyConstsProg LM.sizes.length (1 + shiftB) ::
    (List.finRange LM.mats.length).map fun mi =>
      let A := LM.mats[mi]
      let ty := Sch.typeOf A
      filterMatRelProg (matFilterMode Sch A) (LM.sizes.idxOf ty.1) (LM.sizes.idxOf ty.2)
        mi.val shiftB)

public theorem dbToMatProg_valid {Sch : MatSchema M S} (ops : URAMOps K)
    (LM : MatSchemaLayout Sch) (shiftB : ℕ) : (dbToMatProg LM shiftB).Valid ops := by
  classical
  dsimp only [dbToMatProg]
  refine URAMStmt.seqList_valid ops fun s hs => ?_
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact copyConstsProg_valid ops ..
  · rcases List.mem_map.mp hs' with ⟨mi, _, rfl⟩
    exact filterMatRelProg_valid ops ..

private theorem es_tupleToCoords_coordsToTuple {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    {A : M} (hA : A ∈ Sch.mats) (i j : ℕ+)
    (h1 : (Sch.typeOf A).1 = .one → i = 1) (h2 : (Sch.typeOf A).2 = .one → j = 1) :
    (esEncBase Sch hH).tupleToCoords A ((esEncBase Sch hH).coordsToTuple A i j) = (i, j) := by
  have hneH : A ≠ H := fun h => hH (h ▸ hA)
  by_cases hs1 : (Sch.typeOf A).1 = .one <;> by_cases hs2 : (Sch.typeOf A).2 = .one
  · have har0 : esArity Sch H A = 0 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_zero har0]
    exact Prod.ext (h1 hs1).symm (h2 hs2).symm
  · have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_one har1]
    simp only [SchemaEncoding.coordsToTuple_eq, esEncBase_matOf,
      id_eq, har1, hs2, ↓reduceIte]
    exact Prod.ext (h1 hs1).symm rfl
  · have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_one har1]
    simp only [SchemaEncoding.coordsToTuple_eq, esEncBase_matOf,
      id_eq, har1, hs2, ↓reduceIte]
    exact Prod.ext rfl (h2 hs2).symm
  · have har2 : esArity Sch H A = 2 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_two har2]
    simp [SchemaEncoding.coordsToTuple_eq, har2]

private theorem es_coordsToTuple_tupleToCoords {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    {A : M} (hA : A ∈ Sch.mats) (t : Fin (esArity Sch H A) → ℕ+) :
    (esEncBase Sch hH).coordsToTuple A ((esEncBase Sch hH).tupleToCoords A t).1
      ((esEncBase Sch hH).tupleToCoords A t).2 = t := by
  have hneH : A ≠ H := fun h => hH (h ▸ hA)
  funext k
  by_cases hs1 : (Sch.typeOf A).1 = .one <;> by_cases hs2 : (Sch.typeOf A).2 = .one
  · have har0 : esArity Sch H A = 0 := by simp [esArity_eq, hneH, hs1, hs2]
    exact Fin.elim0 (har0 ▸ k)
  · have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_one har1]
    simp only [SchemaEncoding.coordsToTuple_eq, esEncBase_matOf,
      id_eq, har1, hs2, ↓reduceIte]
    congr 1; apply Fin.ext; have := k.isLt; omega
  · have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_one har1]
    simp only [SchemaEncoding.coordsToTuple_eq, esEncBase_matOf,
      id_eq, har1, hs2, ↓reduceIte]
    congr 1; apply Fin.ext; have := k.isLt; omega
  · have har2 : esArity Sch H A = 2 := by simp [esArity_eq, hneH, hs1, hs2]
    rw [(esEncBase Sch hH).tupleToCoords_two har2]
    simp only [SchemaEncoding.coordsToTuple_eq, har2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    split_ifs with hk
    · congr 1; exact Fin.ext hk.symm
    · congr 1; apply Fin.ext; dsimp only; have := k.isLt; omega

/-- Size of `(esEncBase Sch hH).toMatInstance db` is bounded by `3 * db.size`. -/
public theorem size_toMatInstance_le {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    (db : Database K (esVoc Sch H)) :
    ((esEncBase Sch hH).toMatInstance db).size ≤ 3 * db.size := by
  classical
  let enc := esEncBase Sch hH
  let I := enc.toMatInstance db
  have hsz_c : Sch.sizes.card = (esVoc Sch H).consts.card := by
    simp only [esVoc_consts]
    rw [Finset.card_image_of_injective _ fun a b h => by
      have := congrArg ConstSym.toSizeSym h
      rwa [sizeToConst_leftInv, sizeToConst_leftInv] at this]
  have hsum : (Sch.mats.attach.sum fun s => I.matSize s.1 s.2) ≤
      (esVoc Sch H).rels.attach.sum fun s =>
        (esArity Sch H s.1 + 1) * (db.relVal s.1 s.2).support.card := by
    apply Finset.sum_le_sum
    intro ⟨A, hA⟩ _
    have hcard : I.matSize A hA ≤ (db.relVal A hA).support.card := by
      simp only [MatInstance.matSize_eq]
      let f : Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
              Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) →
              (Fin (esArity Sch H A) → ℕ+) :=
        fun p => enc.coordsToTuple A (succPNat p.1.val) (succPNat p.2.val)
      have hmaps : ∀ p ∈ Finset.univ.filter (fun p :
          Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
          Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) => I.matVal A hA p.1 p.2 ≠ 0),
          f p ∈ (db.relVal A hA).support := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finsupp.mem_support_iff]
        exact (SchemaEncoding.toMatInstance_matVal enc db A hA p.1 p.2) ▸ hp.2
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun p :
          Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
          Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) => I.matVal A hA p.1 p.2 ≠ 0) := by
        intro p₁ _ p₂ _ heq
        have h1 : enc.tupleToCoords A (f p₁) = enc.tupleToCoords A (f p₂) := congrArg _ heq
        have htc : ∀ p : Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
            Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2),
            enc.tupleToCoords A (f p) = (succPNat p.1.val, succPNat p.2.val) := by
          intro p
          have h1eq : (Sch.typeOf A).1 = .one → succPNat p.1.val = 1 := fun h1 => by
            have hdim : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
              simp only [I, MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal,
                h1]
              have : enc.constOf .one = .one := rfl
              simpa [this] using db.constVal_one
            have hlt1 : p.1.val < 1 :=
              lt_of_lt_of_eq p.1.isLt (congrArg PNat.val hdim)
            apply PNat.eq; simp only [succPNat_val, PNat.val_ofNat]; omega
          have h2eq : (Sch.typeOf A).2 = .one → succPNat p.2.val = 1 := fun h2 => by
            have hdim : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
              simp only [I, MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal,
                h2]
              have : enc.constOf .one = .one := rfl
              simpa [this] using db.constVal_one
            have hlt2 : p.2.val < 1 :=
              lt_of_lt_of_eq p.2.isLt (congrArg PNat.val hdim)
            apply PNat.eq; simp only [succPNat_val, PNat.val_ofNat]; omega
          exact es_tupleToCoords_coordsToTuple hH hA _ _ h1eq h2eq
        rw [htc p₁, htc p₂] at h1
        have hp1 : p₁.1.val = p₂.1.val := by
          have := congrArg (fun q => q.1.val) h1; simp only [succPNat_val] at this; omega
        have hp2 : p₁.2.val = p₂.2.val := by
          have := congrArg (fun q => q.2.val) h1; simp only [succPNat_val] at this; omega
        exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
      exact Finset.card_le_card_of_injOn f hmaps hinj
    exact le_trans hcard (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  change (Sch.mats.attach.sum fun s => I.matSize s.1 s.2) + Sch.sizes.card ≤
    3 * ((esVoc Sch H).rels.attach.sum (fun s =>
      (esArity Sch H s.1 + 1) * (db.relVal s.1 s.2).support.card) + (esVoc Sch H).consts.card)
  omega

private theorem seqList_snoc_exec (ops : URAMOps K)
    {ss : List URAMStmt} {s : URAMStmt} {σ σ₁ σ₂ : URAMState K} {t₁ t₂ : ℕ}
    (h₁ : URAMExec ops (URAMStmt.seqList ss) σ σ₁ t₁)
    (h₂ : URAMExec ops s σ₁ σ₂ t₂) :
    URAMExec ops (URAMStmt.seqList (ss ++ [s])) σ σ₂ (t₁ + t₂) := by
  induction ss generalizing σ t₁ with
  | nil => cases h₁; simpa  using h₂
  | cons a rest ih =>
    cases rest with
    | nil => exact .seq h₁ h₂
    | cons b bs =>
      cases h₁ with
      | seq ha hrest =>
        rw [Nat.add_assoc]; exact .seq ha (ih hrest)

private theorem seqList_cons_exec (ops : URAMOps K)
    {s : URAMStmt} {ss : List URAMStmt} {σ σ₁ σ₂ : URAMState K} {t₁ t₂ : ℕ}
    (h₁ : URAMExec ops s σ σ₁ t₁)
    (h₂ : URAMExec ops (URAMStmt.seqList ss) σ₁ σ₂ t₂) :
    URAMExec ops (URAMStmt.seqList (s :: ss)) σ σ₂ (t₁ + t₂) := by
  cases ss with
  | nil => cases h₂; simpa  using h₁
  | cons a rest => exact .seq h₁ h₂

/-- Execution theorem for `dbToMatProg`: produces a valid `MatInstance.sparseEncoding LM` of
`(esEncBase Sch hH).toMatInstance db` in the shifted view `(16, shiftB)` in `O(db.size + 1)`
steps. -/
public theorem dbToMatProg_exec {Sch : MatSchema M S} (ops : URAMOps K)
    (LM : MatSchemaLayout Sch) {H : M} (hH : H ∉ Sch.mats) (shiftB : ℕ)
    (hsh : 10 + LM.mats.length ≤ shiftB)
    (db : Database K (esVoc Sch H)) (σ_in : URAMState K)
    (hEnc : (Database.sparseEncoding (esLayout LM H)).Encodes db σ_in) :
    ∃ σ' t,
      URAMExec ops (dbToMatProg LM shiftB) σ_in σ' t ∧
      t ≤ (3 * LM.sizes.length + 22 * LM.mats.length + 22) * (db.size + 1) ∧
      (MatInstance.sparseEncoding LM).Encodes ((esEncBase Sch hH).toMatInstance db)
        (σ'.shiftedView 16 shiftB) := by
  classical
  let enc := esEncBase Sch hH
  let I := enc.toMatInstance db
  rcases hEnc with ⟨hnr0, hkr0, hhi0, hconsts0, hrels0⟩
  simp only [esLayout_rels] at hhi0 hrels0
  have hconst_congr : ∀ {c₁ c₂ : ConstSym S} (h₁ : c₁ ∈ (esVoc Sch H).consts)
      (h₂ : c₂ ∈ (esVoc Sch H).consts), c₁ = c₂ → db.constVal c₁ h₁ = db.constVal c₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  -- Step 1: Copy constants into bank `1 + shiftB`
  rcases copyConstsProg_exec ops LM.sizes.length (1 + shiftB) (by omega) σ_in with
    ⟨σ1, t1, hex1, ht1, hkm1, hkr1, hrg1, hnb1, hdst1, _⟩
  -- Step 2: Run `filterMatRelProg` across all matrices `mi : Fin LM.mats.length`
  let stepProg : Fin LM.mats.length → URAMStmt := fun mi =>
    let A := LM.mats[mi]
    let ty := Sch.typeOf A
    filterMatRelProg (matFilterMode Sch A) (LM.sizes.idxOf ty.1) (LM.sizes.idxOf ty.2)
      mi.val shiftB
  have hrun : ∀ (k : ℕ) (hk : k ≤ LM.mats.length),
      ∃ τ t,
        URAMExec ops (URAMStmt.seqList (((List.finRange LM.mats.length).take k).map stepProg))
          σ1 τ t ∧
        t ≤ 22 * k * (db.size + 1) ∧
        (∀ r ≥ 16, τ.nReg r = 0) ∧ (∀ r ≥ 16, τ.kReg r = 0) ∧
        (∀ b < shiftB, τ.nMem b = σ_in.nMem b ∧ τ.kMem b = σ_in.kMem b) ∧
        (∀ b ≥ 10 + LM.mats.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) ∧
        (∀ si : Fin LM.sizes.length, τ.nMem (1 + shiftB) si.val =
          (I.sizeVal LM.sizes[si] ((LM.sizes_mem _).mp (List.getElem_mem _))).val) ∧
        (∀ mi : Fin LM.mats.length, mi.val < k →
          let A := LM.mats[mi]
          let hA := (LM.mats_mem A).mp (List.getElem_mem _)
          ∃ ps : List (ℕ+ × ℕ+), ps.Nodup ∧ (∀ p, p ∈ ps ↔ I.entry A hA p.1 p.2 ≠ 0) ∧
            τ.nMem (2 + shiftB) mi.val = ps.length ∧
            ∀ idx : Fin ps.length,
              τ.nMem (10 + mi.val + shiftB) (idx.val * 2) = ps[idx].1.val ∧
              τ.nMem (10 + mi.val + shiftB) (idx.val * 2 + 1) = ps[idx].2.val ∧
              τ.kMem (10 + mi.val + shiftB) idx.val = I.entry A hA ps[idx].1 ps[idx].2) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨σ1, 0, .skip σ1, Nat.zero_le _,
        fun r hr => by rw [hrg1 r (by omega), hnr0 r],
        fun r _ => by rw [hkr1, hkr0 r],
        fun b hb => ⟨hnb1 b (by omega), by rw [hkm1]⟩,
        fun b hb a => ⟨by rw [hnb1 _ (by omega)]; exact (hhi0 _ (by omega) a).1,
          by rw [hkm1]; exact (hhi0 _ (by omega) a).2⟩,
        fun si => by
          rw [hdst1 si.val si.isLt]
          have hlt : si.val < (esLayout LM H).consts.length := by
            simp [esLayout_consts, si.isLt]
          rw [hconsts0 ⟨si.val, hlt⟩]
          have hget : (esLayout LM H).consts[si.val]'hlt = (LM.sizes[si]).toConstSym :=
            List.getElem_map ..
          exact congrArg PNat.val (hconst_congr _ _ hget),
        fun mi hlt => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨τ, t_prev, hex_prev, ht_prev, hnr_p, hkr_p, hlo_p, hhi_p,
        hsz_p, hdone_p⟩
      let mi : Fin LM.mats.length := ⟨k, hk⟩
      let A := LM.mats[mi]
      have hA : A ∈ Sch.mats := (LM.mats_mem A).mp (List.getElem_mem _)
      have hneH : A ≠ H := fun h => hH (h ▸ hA)
      let ty := Sch.typeOf A
      have hty1 : ty.1 ∈ Sch.sizes := (Sch.type_mem A hA).1
      have hty2 : ty.2 ∈ Sch.sizes := (Sch.type_mem A hA).2
      have hidx1_lt : LM.sizes.idxOf ty.1 < LM.sizes.length :=
        List.idxOf_lt_length_of_mem ((LM.sizes_mem _).mpr hty1)
      have hidx2_lt : LM.sizes.idxOf ty.2 < LM.sizes.length :=
        List.idxOf_lt_length_of_mem ((LM.sizes_mem _).mpr hty2)
      have hidx1_get : LM.sizes[LM.sizes.idxOf ty.1]'hidx1_lt = ty.1 :=
        List.getElem_idxOf hidx1_lt
      have hidx2_get : LM.sizes[LM.sizes.idxOf ty.2]'hidx2_lt = ty.2 :=
        List.getElem_idxOf hidx2_lt
      let dim1 : ℕ+ := I.sizeVal ty.1 hty1
      let dim2 : ℕ+ := I.sizeVal ty.2 hty2
      have hd1 : τ.nMem 1 (LM.sizes.idxOf ty.1) = dim1.val := by
        rw [(hlo_p 1 (by omega)).1]
        have hlt : LM.sizes.idxOf ty.1 < (esLayout LM H).consts.length := by
          simpa [esLayout_rels, esLayout_consts] using hidx1_lt
        rw [hconsts0 ⟨LM.sizes.idxOf ty.1, hlt⟩]
        have hget : (esLayout LM H).consts[LM.sizes.idxOf ty.1]'hlt = ty.1.toConstSym := by
          rw [show (esLayout LM H).consts[LM.sizes.idxOf ty.1]'hlt =
            (LM.sizes[LM.sizes.idxOf ty.1]'hidx1_lt).toConstSym from List.getElem_map .., hidx1_get]
        exact congrArg PNat.val (hconst_congr _ _ hget)
      have hd2 : τ.nMem 1 (LM.sizes.idxOf ty.2) = dim2.val := by
        rw [(hlo_p 1 (by omega)).1]
        have hlt : LM.sizes.idxOf ty.2 < (esLayout LM H).consts.length := by
          simpa [esLayout_rels, esLayout_consts] using hidx2_lt
        rw [hconsts0 ⟨LM.sizes.idxOf ty.2, hlt⟩]
        have hget : (esLayout LM H).consts[LM.sizes.idxOf ty.2]'hlt = ty.2.toConstSym := by
          rw [show (esLayout LM H).consts[LM.sizes.idxOf ty.2]'hlt =
            (LM.sizes[LM.sizes.idxOf ty.2]'hidx2_lt).toConstSym from List.getElem_map .., hidx2_get]
        exact congrArg PNat.val (hconst_congr _ _ hget)
      rcases hrels0 mi with ⟨ts, hts_nd, hts_mem, hts_len, hts_tups⟩
      have hts_len' : τ.nMem 2 k = ts.length := by rw [(hlo_p 2 (by omega)).1]; exact hts_len
      have hcoords_ok : ∀ t : Fin ts.length,
          ((matFilterMode Sch A).val = 0 → enc.tupleToCoords A ts[t] = (1, 1)) ∧
          ((matFilterMode Sch A).val = 1 →
            τ.nMem (10 + k) t.val = (enc.tupleToCoords A ts[t]).1.val ∧
            (enc.tupleToCoords A ts[t]).2 = 1) ∧
          ((matFilterMode Sch A).val = 2 → (enc.tupleToCoords A ts[t]).1 = 1 ∧
            τ.nMem (10 + k) t.val = (enc.tupleToCoords A ts[t]).2.val) ∧
          ((matFilterMode Sch A).val = 3 →
            τ.nMem (10 + k) (t.val * 2) = (enc.tupleToCoords A ts[t]).1.val ∧
            τ.nMem (10 + k) (t.val * 2 + 1) = (enc.tupleToCoords A ts[t]).2.val) := by
        intro t
        have hlo_k : τ.nMem (10 + k) = σ_in.nMem (10 + k) := (hlo_p (10 + k) (by omega)).1
        by_cases hs1 : (Sch.typeOf A).1 = .one <;> by_cases hs2 : (Sch.typeOf A).2 = .one
        · have hm : (matFilterMode Sch A).val = 0 := by simp [matFilterMode, hs1, hs2]
          have har0 : esArity Sch H A = 0 := by simp [esArity_eq, hneH, hs1, hs2]
          refine ⟨fun _ => enc.tupleToCoords_zero har0 ts[t],
            fun h => by omega, fun h => by omega, fun h => by omega⟩
        · have hm : (matFilterMode Sch A).val = 2 := by simp [matFilterMode, hs1, hs2]
          have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
          refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_, fun h => by omega⟩
          rw [enc.tupleToCoords_one har1]
          simp only [enc, esEncBase_matOf,
            id_eq, hs2, ↓reduceIte, true_and]
          have har1' : esArity Sch H LM.mats[mi] = 1 := har1
          have h := (hts_tups t).2 ⟨0, by omega⟩
          have haddr : t.val = t.val * esArity Sch H LM.mats[mi] + 0 := by rw [har1']; omega
          rw [hlo_k]; exact (congrArg (σ_in.nMem (10 + k)) haddr).trans h
        · have hm : (matFilterMode Sch A).val = 1 := by simp [matFilterMode, hs1, hs2]
          have har1 : esArity Sch H A = 1 := by simp [esArity_eq, hneH, hs1, hs2]
          refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega, fun h => by omega⟩
          rw [enc.tupleToCoords_one har1]
          simp only [enc, esEncBase_matOf,
            id_eq, hs2, ↓reduceIte, and_true]
          have har1' : esArity Sch H LM.mats[mi] = 1 := har1
          have h := (hts_tups t).2 ⟨0, by omega⟩
          have haddr : t.val = t.val * esArity Sch H LM.mats[mi] + 0 := by rw [har1']; omega
          rw [hlo_k]; exact (congrArg (σ_in.nMem (10 + k)) haddr).trans h
        · have hm : (matFilterMode Sch A).val = 3 := by simp [matFilterMode, hs1, hs2]
          have har2 : esArity Sch H A = 2 := by simp [esArity_eq, hneH, hs1, hs2]
          refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ?_⟩
          rw [enc.tupleToCoords_two har2]
          have har2' : esArity Sch H LM.mats[mi] = 2 := har2
          have h0' := (hts_tups t).2 ⟨0, by omega⟩
          have h1' := (hts_tups t).2 ⟨1, by omega⟩
          have ha0 : t.val * 2 = t.val * esArity Sch H LM.mats[mi] + 0 := by rw [har2']; omega
          have ha1 : t.val * 2 + 1 = t.val * esArity Sch H LM.mats[mi] + 1 := by rw [har2']
          rw [hlo_k]; exact ⟨by rw [ha0]; exact h0', by rw [ha1]; exact h1'⟩
      rcases filterMatRelProg_exec ops (matFilterMode Sch A) (LM.sizes.idxOf ty.1)
          (LM.sizes.idxOf ty.2) k shiftB (by omega) ts (enc.tupleToCoords A) dim1 dim2
          (db.relVal A hA) τ hd1 hd2 hts_len' hcoords_ok
          (fun t => by rw [(hlo_p (10 + k) (by omega)).2]; exact (hts_tups t).1) with
        ⟨τ', t_step, hex_step, ht_step, hnr_s, hkr_s, hnb_s, hkb_s, hco_s, hlen_s, hout_s⟩
      have hts_mem' : ∀ d : Fin (esArity Sch H A) → ℕ+, d ∈ ts ↔ db.relVal A hA d ≠ 0 := hts_mem
      have hts_card : ts.length = (db.relVal A hA).support.card := by
        rw [← List.toFinset_card_of_nodup hts_nd]
        congr 1; ext d; simp [hts_mem', Finsupp.mem_support_iff]
      have htake_k : (List.finRange LM.mats.length).take (k + 1) =
          (List.finRange LM.mats.length).take k ++ [mi] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk)]
        simp [mi]
      have hseq_k : URAMExec ops
          (URAMStmt.seqList (((List.finRange LM.mats.length).take (k + 1)).map stepProg))
          σ1 τ' (t_prev + t_step) := by
        rw [htake_k, List.map_append, List.map_singleton]
        exact seqList_snoc_exec ops hex_prev hex_step
      let outTs := ts.filter (fun d =>
        decide ((enc.tupleToCoords A d).1 ≤ dim1 ∧ (enc.tupleToCoords A d).2 ≤ dim2))
      let ps : List (ℕ+ × ℕ+) := outTs.map (enc.tupleToCoords A)
      have htc_inj : Function.Injective (enc.tupleToCoords A) := fun d₁ d₂ h => by
        have h1 := es_coordsToTuple_tupleToCoords hH hA d₁
        have h2 := es_coordsToTuple_tupleToCoords hH hA d₂
        rw [← h1, ← h2, h]
      have hps_nd : ps.Nodup := (hts_nd.filter _).map htc_inj
      have hps_mem : ∀ p, p ∈ ps ↔ I.entry A hA p.1 p.2 ≠ 0 := by
        intro p
        simp only [ps, outTs, List.mem_map, List.mem_filter, hts_mem', decide_eq_true_eq]
        constructor
        · rintro ⟨d, ⟨hd_nz, h1, h2⟩, rfl⟩
          simp only [I, MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
            SchemaEncoding.toMatInstance_matVal,
            MatInstance.dim_eq]
          have h1' : (enc.tupleToCoords A d).1.val - 1 < dim1.val := by
            have := (enc.tupleToCoords A d).1.pos
            have : (enc.tupleToCoords A d).1.val ≤ dim1.val := h1
            omega
          have h2' : (enc.tupleToCoords A d).2.val - 1 < dim2.val := by
            have := (enc.tupleToCoords A d).2.pos
            have : (enc.tupleToCoords A d).2.val ≤ dim2.val := h2
            omega
          simp only [show (enc.tupleToCoords A d).1.val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf A).1) _).val from h1',
            show (enc.tupleToCoords A d).2.val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf A).2) _).val from h2',
            ↓reduceDIte, succPNat_pred]
          change db.relVal A hA (enc.coordsToTuple A (enc.tupleToCoords A d).1
            (enc.tupleToCoords A d).2) ≠ 0
          rw [es_coordsToTuple_tupleToCoords hH hA d]; exact hd_nz
        · intro hnz
          simp only [I, MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
            SchemaEncoding.toMatInstance_matVal,
            MatInstance.dim_eq] at hnz
          by_cases h1 : p.1.val - 1 < dim1.val
          · by_cases h2 : p.2.val - 1 < dim2.val
            · simp only [show p.1.val - 1 <
                  (db.constVal (enc.constOf (Sch.typeOf A).1) _).val from h1,
                show p.2.val - 1 < (db.constVal (enc.constOf (Sch.typeOf A).2) _).val from h2,
                ↓reduceDIte, succPNat_pred] at hnz
              have h1eq : (Sch.typeOf A).1 = .one → p.1 = 1 := fun ho => by
                have hd1_1 : dim1 = 1 := by
                  have hco : enc.constOf ty.1 = .one := by
                    simp [enc, esEncBase_constOf,
                      SizeSym.toConstSym_one, ty, ho]
                  exact (hconst_congr _ _ hco).trans db.constVal_one
                have hp1 : p.1.val ≤ 1 := by
                  have := p.1.pos; have hd1v : dim1.val = 1 := congrArg PNat.val hd1_1; omega
                exact Subtype.ext (by change p.1.val = 1; have := p.1.pos; omega)
              have h2eq : (Sch.typeOf A).2 = .one → p.2 = 1 := fun ho => by
                have hd2_1 : dim2 = 1 := by
                  have hco : enc.constOf ty.2 = .one := by
                    simp [enc, esEncBase_constOf,
                      SizeSym.toConstSym_one, ty, ho]
                  exact (hconst_congr _ _ hco).trans db.constVal_one
                have hp2 : p.2.val ≤ 1 := by
                  have := p.2.pos; have hd2v : dim2.val = 1 := congrArg PNat.val hd2_1; omega
                exact Subtype.ext (by change p.2.val = 1; have := p.2.pos; omega)
              have htc_p : enc.tupleToCoords A (enc.coordsToTuple A p.1 p.2) = p :=
                es_tupleToCoords_coordsToTuple hH hA p.1 p.2 h1eq h2eq
              refine ⟨enc.coordsToTuple A p.1 p.2, ⟨hnz, ?_, ?_⟩, htc_p⟩
              · rw [htc_p]; change p.1.val ≤ dim1.val; have := p.1.pos; omega
              · rw [htc_p]; change p.2.val ≤ dim2.val; have := p.2.pos; omega
            · simp only [show p.1.val - 1 <
                  (db.constVal (enc.constOf (Sch.typeOf A).1) _).val from h1,
                show ¬ (p.2.val - 1 <
                  (db.constVal (enc.constOf (Sch.typeOf A).2) _).val) from h2,
                ↓reduceDIte] at hnz
              exact absurd rfl hnz
          · simp only [show ¬ (p.1.val - 1 <
                (db.constVal (enc.constOf (Sch.typeOf A).1) _).val) from h1,
              ↓reduceDIte] at hnz
            exact absurd rfl hnz
      have hterm_le : ts.length ≤ db.size := by
        rw [hts_card]
        have hmem_att : (⟨A, hA⟩ : { r // r ∈ (esVoc Sch H).rels }) ∈ (esVoc Sch H).rels.attach :=
          Finset.mem_attach _ _
        have hsum : (db.relVal A hA).support.card ≤
            (esVoc Sch H).rels.attach.sum fun s =>
              (esArity Sch H s.1 + 1) * (db.relVal s.1 s.2).support.card :=
          le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            (Finset.single_le_sum (f := fun s : { r // r ∈ (esVoc Sch H).rels } =>
              (esArity Sch H s.1 + 1) * (db.relVal s.1 s.2).support.card)
              (fun _ _ => Nat.zero_le _) hmem_att)
        dsimp only [Database.size_eq]; omega
      refine ⟨τ', t_prev + t_step, hseq_k, ?_,
        fun r hr => by rw [hnr_s r (by omega), hnr_p r hr],
        fun r hr => by rw [hkr_s r (by omega), hkr_p r hr],
        fun b hb => ⟨by rw [hnb_s b (by omega) (by omega), (hlo_p b hb).1],
          by rw [hkb_s b (by omega), (hlo_p b hb).2]⟩,
        fun b hb a => ⟨by rw [hnb_s _ (by omega) (by omega)]; exact (hhi_p b hb a).1,
          by rw [hkb_s _ (by omega)]; exact (hhi_p b hb a).2⟩,
        fun si => by rw [hnb_s _ (by omega) (by omega)]; exact hsz_p si,
        fun mi' hlt' => ?_⟩
      · have hstep_bd : t_step ≤ 22 * (db.size + 1) :=
          le_trans ht_step (Nat.mul_le_mul_left 22 (by omega))
        nlinarith
      · by_cases heq : mi'.val = k
        · have hmi_eq : mi' = mi := Fin.ext heq
          subst hmi_eq
          refine ⟨ps, hps_nd, hps_mem, by rw [List.length_map]; exact hlen_s, fun idx => ?_⟩
          have hlt_out : idx.val < outTs.length := by simpa [ps] using idx.isLt
          have hget_ps : ps[idx] = enc.tupleToCoords A (outTs[idx.val]'hlt_out) :=
            List.getElem_map ..
          have h := hout_s ⟨idx.val, hlt_out⟩
          refine ⟨by rw [hget_ps]; exact h.1, by rw [hget_ps]; exact h.2.1, ?_⟩
          rw [hget_ps, h.2.2]
          have hmem_o := List.mem_filter.mp (List.getElem_mem hlt_out)
          have hbd := of_decide_eq_true hmem_o.2
          simp only [I, MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
            SchemaEncoding.toMatInstance_matVal,
            MatInstance.dim_eq]
          have h1' : (enc.tupleToCoords A outTs[idx.val]).1.val - 1 < dim1.val := by
            have := (enc.tupleToCoords A outTs[idx.val]).1.pos
            have : (enc.tupleToCoords A outTs[idx.val]).1.val ≤ dim1.val := hbd.1; omega
          have h2' : (enc.tupleToCoords A outTs[idx.val]).2.val - 1 < dim2.val := by
            have := (enc.tupleToCoords A outTs[idx.val]).2.pos
            have : (enc.tupleToCoords A outTs[idx.val]).2.val ≤ dim2.val := hbd.2; omega
          have h1'' : (enc.tupleToCoords A outTs[idx.val]).1.val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf LM.mats[mi]).1)
                (enc.constOf_mem (Sch.type_mem LM.mats[mi] hA).1)).val := h1'
          have h2'' : (enc.tupleToCoords A outTs[idx.val]).2.val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf LM.mats[mi]).2)
                (enc.constOf_mem (Sch.type_mem LM.mats[mi] hA).2)).val := h2'
          simp only [h1'', h2'', ↓reduceDIte, succPNat_pred]
          exact congrArg (db.relVal A hA) (es_coordsToTuple_tupleToCoords hH hA _).symm
        · rcases hdone_p mi' (by omega) with ⟨ps', hnd', hmem', hlen', htups'⟩
          refine ⟨ps', hnd', hmem', by rw [hco_s mi'.val heq]; exact hlen', fun idx => ?_⟩
          have hnb' := hnb_s (10 + mi'.val + shiftB) (by omega) (by omega)
          have hkb' := hkb_s (10 + mi'.val + shiftB) (by omega)
          rw [hnb', hkb']; exact htups' idx
  rcases hrun LM.mats.length le_rfl with ⟨σ', t2, hex2, ht2, hnr', hkr', _, hhi', hsz', hdone'⟩
  have htake_all : (List.finRange LM.mats.length).take LM.mats.length =
      List.finRange LM.mats.length := by simp
  rw [htake_all] at hex2
  refine ⟨σ', t1 + t2, seqList_cons_exec ops hex1 hex2, ?_, ?_⟩
  · nlinarith
  · refine ⟨fun r => hnr' (r + 16) (by omega), fun r => hkr' (r + 16) (by omega),
      fun b hb a => hhi' b hb a, hsz', fun mi => ?_⟩
    rcases hdone' mi mi.isLt with ⟨ps, hnd, hmem, hlen, htups⟩
    refine ⟨ps, hnd, fun p => ?_, hlen, fun idx =>
      ⟨(htups idx).2.2, (htups idx).1, (htups idx).2.1⟩⟩
    rw [hmem]
    constructor
    · intro hnz
      dsimp only [MatInstance.entry_eq] at hnz
      have hmi_mem : LM.mats[mi] ∈ Sch.mats := (LM.mats_mem _).mp (List.getElem_mem mi.isLt)
      by_cases h1 : p.1.val - 1 <
          (I.dim (Sch.typeOf LM.mats[mi]).1 (Sch.type_mem LM.mats[mi] hmi_mem).1).val
      · by_cases h2 : p.2.val - 1 <
            (I.dim (Sch.typeOf LM.mats[mi]).2 (Sch.type_mem LM.mats[mi] hmi_mem).2).val
        · exact ⟨by dsimp only [I, enc] at h1; have := p.1.pos; omega,
            by dsimp only [I, enc] at h2; have := p.2.pos; omega, hnz⟩
        · simp only [h1, h2, ↓reduceDIte] at hnz; exact absurd rfl hnz
      · simp only [h1, ↓reduceDIte] at hnz; exact absurd rfl hnz
    · rintro ⟨_, _, hnz⟩; exact hnz

end DbToMat

/-! ## 4. Free-Connex Matrix Query Conditional Lower Bound -/

section MatrixLower

variable {K M S : Type} [CommSemiring K] [DecidableEq M] [DecidableEq S]

private theorem enumTrace_shift {ops : URAMOps K} {outAr : ℕ} {next : URAMStmt}
    {doneReg : ℕ} {outRegs : Fin outAr → ℕ} {outKReg delayBound shiftR shiftB : ℕ}
    {σ : URAMState K} {outs : List ((Fin outAr → ℕ+) × K)}
    (htr : EnumTrace ops next doneReg outRegs outKReg delayBound
      (σ.shiftedView shiftR shiftB) outs) :
    EnumTrace ops (next.shift shiftR shiftB) (doneReg + shiftR) (fun j => outRegs j + shiftR)
      (outKReg + shiftR) delayBound σ outs := by
  generalize hview : σ.shiftedView shiftR shiftB = σv at htr
  induction htr generalizing σ with
  | stop hex ht hdone =>
    subst hview
    have hsh := hex.shift_from shiftR shiftB
    refine .stop hsh ht ?_
    simpa [URAMState.spliceShift_eq, show ¬ (doneReg + shiftR < shiftR) by omega] using hdone
  | @emit _ σ_mid _ _ hex ht hnot hpos _ ih =>
    subst hview
    have hsh := hex.shift_from shiftR shiftB
    let σ' := σ.spliceShift shiftR shiftB σ_mid
    have hview' : σ'.shiftedView shiftR shiftB = σ_mid := by
      ext r <;> simp [σ', URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hnot' : σ'.nReg (doneReg + shiftR) = 0 := by
      simpa [σ', URAMState.spliceShift_eq] using hnot
    have hpos' : ∀ j : Fin outAr, 0 < σ'.nReg (outRegs j + shiftR) := fun j => by
      simpa [σ', URAMState.spliceShift_eq] using hpos j
    have hrest := ih hview'
    have hemit := EnumTrace.emit hsh ht hnot' hpos' hrest
    convert hemit using 2
    exact Prod.ext
      (funext fun j => Subtype.ext (by simp [URAMState.spliceShift_eq]))
      (by simp [URAMState.spliceShift_eq])

omit [CommSemiring K] in
private theorem mat_mpr_apply {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h : Matrix (Fin m₁) (Fin n₁) K = Matrix (Fin m₂) (Fin n₂) K)
    (mat : Matrix (Fin m₁) (Fin n₁) K) (i : Fin m₂) (j : Fin n₂) :
    (cast h mat) i j = mat ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩ := by
  subst hm; subst hn; rfl

/-- Transfer `MatEvalInCDOLIN` for `mQ` to `CQEvalInCDOLIN` for its domain-bound completion `Q'`
over `esLayout LM mQ.head`. -/
public theorem matEvalInCDOLIN_to_cqEvalInCDOLIN {Sch : MatSchema M S}
    (ops : URAMOps K) (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (Q Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (hHq : Q.head = mQ.head)
    (hHq' : Q'.head = Q.head)
    (hsim : Q.toFOQuery.SimulatesMat K mQ
      ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
      (esEncBase Sch mQ.head_not_mem))
    (heval : ∀ (db : Database K (esVoc Sch mQ.head))
      (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
      Q'.toFOQuery.evalHead db d =
        Q.toFOQuery.evalHead
          ((esEncBase Sch mQ.head_not_mem).toDatabase
            ((esEncBase Sch mQ.head_not_mem).toMatInstance db))
          (cast (by simp [CQ.toFOQuery, hHq']) d))
    (hM : MatEvalInCDOLIN ops LM mQ) :
    CQEvalInCDOLIN ops (esLayout LM mQ.head) Q' := by
  classical
  rcases hM with ⟨A, C_p, C_d, hA⟩
  let shiftR : ℕ := 16
  let shiftB : ℕ := 10 + LM.mats.length
  have harQ : esArity Sch mQ.head Q.head = 2 := by rw [hHq]; simp [esArity_eq]
  have harQ' : esArity Sch mQ.head Q'.head = 2 := by rw [hHq', hHq]; simp [esArity_eq]
  let A' : URAMEnumAlg ops (esArity Sch mQ.head Q'.head) :=
    { preproc := .seq (dbToMatProg LM shiftB) (A.preproc.shift shiftR shiftB)
      next := A.next.shift shiftR shiftB
      preproc_valid :=
        ⟨dbToMatProg_valid ops LM shiftB, URAMStmt.shift_valid shiftR shiftB A.preproc_valid⟩
      next_valid := URAMStmt.shift_valid shiftR shiftB A.next_valid
      doneReg := A.doneReg + shiftR
      outRegs := fun j => A.outRegs ⟨j.val, by omega⟩ + shiftR
      outKReg := A.outKReg + shiftR }
  let C_conv : ℕ := 3 * LM.sizes.length + 22 * LM.mats.length + 22
  refine ⟨A', C_conv + 3 * C_p, C_d, fun db σ_in hEnc => ?_⟩
  rcases dbToMatProg_exec ops LM mQ.head_not_mem shiftB le_rfl db σ_in hEnc with
    ⟨σ1, t1, hex1, ht1, hEncI⟩
  let I := (esEncBase Sch mQ.head_not_mem).toMatInstance db
  rcases hA I (σ1.shiftedView shiftR shiftB) hEncI with
    ⟨σ₀, t2, outs, hex2, ht2, htr, hnd, hmem⟩
  have hsh2 := hex2.shift_from shiftR shiftB
  let σ2 := σ1.spliceShift shiftR shiftB σ₀
  have hview2 : σ2.shiftedView shiftR shiftB = σ₀ := by
    ext r <;> simp [σ2, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  have htr_sh := enumTrace_shift (hview2.symm ▸ htr)
  let castTup : (Fin 2 → ℕ+) → (Fin (esArity Sch mQ.head Q'.head) → ℕ+) :=
    fun d j => d ⟨j.val, by omega⟩
  have hcast_inj : Function.Injective castTup := fun d₁ d₂ h => by
    funext j
    have := congrFun h ⟨j.val, by omega⟩
    exact this
  let outs' : List ((Fin (esArity Sch mQ.head Q'.head) → ℕ+) × K) :=
    outs.map fun p => (castTup p.1, p.2)
  have htr' : EnumTrace ops A'.next A'.doneReg A'.outRegs A'.outKReg (C_d * (1 + 1)) σ2 outs' := by
    have haux : ∀ (τ : URAMState K) (l : List ((Fin 2 → ℕ+) × K)),
        EnumTrace ops (A.next.shift shiftR shiftB) (A.doneReg + shiftR)
          (fun j => A.outRegs j + shiftR) (A.outKReg + shiftR) (C_d * (1 + 1)) τ l →
        EnumTrace ops A'.next A'.doneReg A'.outRegs A'.outKReg (C_d * (1 + 1)) τ
          (l.map fun p => (castTup p.1, p.2)) := by
      intro τ l h
      induction h with
      | stop hex ht hdone => exact .stop hex ht hdone
      | emit hex ht hnot hpos _ ih =>
        exact .emit hex ht hnot (fun j => hpos ⟨j.val, by omega⟩) ih
    exact haux σ2 outs htr_sh
  have hnd' : outs'.Nodup :=
    hnd.map fun p₁ p₂ h => Prod.ext (hcast_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hmem' : ∀ p, p ∈ outs' ↔ p ∈ Q'.ansEnum db := by
    intro ⟨d, v⟩
    have hmQ_mem : mQ.head ∈ (Sch.extend mQ.head mQ.outType mQ.wellTyped.sizes_mem.1
        mQ.wellTyped.sizes_mem.2).mats := Finset.mem_insert_self _ _
    have hhead_eq : Q'.toFOQuery.evalHead db d =
        (mQ.eval I).entry mQ.head hmQ_mem (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) := by
      rw [heval db d]
      let encExt := (esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm)
      let dQ : Fin (esArity Sch mQ.head Q.head) → ℕ+ := fun j => d ⟨j.val, by omega⟩
      have hsimI := hsim I
      have hrel := congrFun (congrArg (fun D => D.relVal Q.head (Finset.mem_insert_self _ _)) hsimI)
        dQ
      have h1 : (Q.toFOQuery.eval ((esEncBase Sch mQ.head_not_mem).toDatabase I)).relVal Q.head
          (Finset.mem_insert_self _ _) dQ =
          Q.toFOQuery.evalHead ((esEncBase Sch mQ.head_not_mem).toDatabase I) dQ := by
        rw [FOQuery.eval_eq, Database.extend_eq]; simp only [CQ.toFOQuery_head, ↓reduceDIte]; rfl
      have h2 : (encExt.toDatabase (mQ.eval I)).relVal Q.head (Finset.mem_insert_self _ _) dQ =
          (mQ.eval I).entry mQ.head hmQ_mem (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) := by
        refine (SchemaEncoding.toDatabase_relVal_apply encExt (mQ.eval I)
          (Finset.mem_insert_self _ _) dQ).trans ?_
        rw [encExt.tupleToCoords_two harQ]
        have hmat : encExt.matOf Q.head = mQ.head := by
          simp only [encExt, SchemaEncoding.castVoc_matOf, esEncExt_matOf, id_eq, hHq]
        have hentry_congr : ∀ {A₁ A₂ : M} (h₁ : A₁ ∈ mQ.extSchema.mats)
            (h₂ : A₂ ∈ mQ.extSchema.mats) (i j : ℕ+),
            A₁ = A₂ → (mQ.eval I).entry A₁ h₁ i j = (mQ.eval I).entry A₂ h₂ i j := by
          rintro _ _ _ _ _ _ rfl; rfl
        exact hentry_congr _ _ _ _ hmat
      have hcast_gen : ∀ {n m : ℕ} (h : n = m) (f : Fin n → ℕ+) (j : Fin m),
          cast (congrArg (fun k => Fin k → ℕ+) h) f j = f ⟨j.val, h ▸ j.isLt⟩ := by
        rintro _ _ rfl _ _; rfl
      have harg_eq :
          cast (by simp [hHq']; rfl :
              (Fin (esArity Sch mQ.head Q'.head) → ℕ+) =
                (Fin (esArity Sch mQ.head Q.toFOQuery.head) → ℕ+)) d = dQ := by
        funext j
        exact hcast_gen (congrArg (esArity Sch mQ.head) hHq') d j
      exact (congrArg (Q.toFOQuery.evalHead
        ((esEncBase Sch mQ.head_not_mem).toDatabase I)) harg_eq).trans
        ((h1.symm.trans hrel.symm).trans h2)
    have hans_iff : ∀ (i j : ℕ+) (w : K),
        ((i, j), w) ∈ mQ.ansEnum I ↔
          (mQ.eval I).entry mQ.head hmQ_mem i j = w ∧ w ≠ 0 := by
      intro i j w
      have hentry_eval : (mQ.eval I).entry mQ.head hmQ_mem i j =
          if i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val then
            if j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val then
              SumMatlangExpr.evalEntry I (SumMatlangExpr.emptyVecVal K S) mQ.body i j
            else 0
          else 0 := by
        have hdim1 :
            ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
              (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val =
            (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
          simp [SumMatlangQuery.eval_eq, MatInstance.dim_eq, MatInstance.extend_sizeVal,
            SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
        have hdim2 :
            ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
              (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val =
            (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
          simp [SumMatlangQuery.eval_eq, MatInstance.dim_eq, MatInstance.extend_sizeVal,
            SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
        refine (MatInstance.entry_eq (mQ.eval I) mQ.head hmQ_mem i j).trans ?_
        by_cases hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val
        · have hi'' : i.val - 1 <
              ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
                (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val := hdim1.symm ▸ hi'
          by_cases hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val
          · have hj'' : j.val - 1 <
                ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
                  (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val := hdim2.symm ▸ hj'
            simp only [hi'', hj'', hi', hj', ↓reduceDIte, ↓reduceIte]
            simp only [SumMatlangQuery.eval_eq, MatInstance.extend_matVal_self,
              SumMatlangExpr.evalMat_eq]
            refine (mat_mpr_apply hdim1.symm hdim2.symm _ _ _ _).trans ?_
            change SumMatlangExpr.evalEntry I (SumMatlangExpr.emptyVecVal K S) mQ.body
              (succPNat (i.val - 1)) (succPNat (j.val - 1)) = _
            rw [succPNat_pred, succPNat_pred]
          · have hj'' : ¬ j.val - 1 <
                ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
                  (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val := hdim2.symm ▸ hj'
            simp only [hi'', hj'', hi', hj', ↓reduceDIte, ↓reduceIte]
        · have hi'' : ¬ i.val - 1 <
              ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
                (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val := hdim1.symm ▸ hi'
          simp only [hi'', hi', ↓reduceDIte, ↓reduceIte]
      rw [hentry_eval]
      simp only [SumMatlangQuery.ansEnum_eq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hi, hj, hv, hnz⟩
        have hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
          have := i.pos; change i.val ≤ (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val at hi
          omega
        have hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
          have := j.pos; change j.val ≤ (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val at hj
          omega
        simp only [hi', hj', ↓reduceIte]
        exact ⟨hv, hnz⟩
      · rintro ⟨hv, hnz⟩
        by_cases hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val
        · by_cases hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val
          · simp only [hi', hj', ↓reduceIte] at hv
            have hi : i.val ≤ (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
              have := i.pos; omega
            have hj : j.val ≤ (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
              have := j.pos; omega
            exact ⟨hi, hj, hv, hnz⟩
          · simp only [hi', hj', ↓reduceIte] at hv; exact absurd hv.symm hnz
        · simp only [hi', ↓reduceIte] at hv; exact absurd hv.symm hnz
    simp only [outs', List.mem_map, hmem, Set.mem_ofPred_eq, CQ.ansEnum_eq, FOQuery.ansEnum_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨d₀, v₀⟩, hp, rfl, rfl⟩
      rcases (hans_iff (d₀ 0) (d₀ 1) v₀).mp hp with ⟨hv₀, hnz₀⟩
      exact ⟨hhead_eq.trans hv₀, hnz₀⟩
    · rintro ⟨hv, hnz⟩
      refine ⟨(fun j => d ⟨j.val, by omega⟩, v), ?_, ?_, rfl⟩
      · exact (hans_iff (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) v).mpr
          ⟨hhead_eq.symm.trans hv, hnz⟩
      · funext j; rfl
  have hszI : I.size ≤ 3 * db.size := size_toMatInstance_le mQ.head_not_mem db
  refine ⟨σ2, t1 + t2, outs', .seq hex1 hsh2, ?_, htr', hnd', hmem'⟩
  change t2 ≤ C_p * (I.size + 1) at ht2
  have h2_le : t2 ≤ C_p * (3 * db.size + 1) :=
    le_trans ht2 (Nat.mul_le_mul_left C_p (by omega))
  have h3_le : C_p * (3 * db.size + 1) ≤ (3 * C_p) * (db.size + 1) := by
    calc C_p * (3 * db.size + 1) ≤ C_p * (3 * (db.size + 1)) :=
          Nat.mul_le_mul_left C_p (by omega)
      _ = (3 * C_p) * (db.size + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm C_p 3]
  have hsum : t1 + t2 ≤ C_conv * (db.size + 1) + (3 * C_p) * (db.size + 1) :=
    Nat.add_le_add ht1 (le_trans h2_le h3_le)
  rwa [← Nat.add_mul] at hsum

/-- **Theorem (`theo:lower-bound-free-connex-matrix`, Appendix B)**: Let `mQ` be a `conj-MATLANG`
query over `Sch` with guarded dimensions and no repeated matrix symbols, and let `K` be a
nontrivial commutative semiring with a zero-sum-free prime subsemiring and `ops.extraBin = []`.
Under the Sparse BMM, Triangle Detection, and `(k, k+1)`-Hyperclique conjectures, if
`Eval(mQ, Sch, K) ∈ CDoLin`, then `mQ` is equivalent (over every `CommSemiring`) to an
`fc-MATLANG` query. -/
public theorem theo_lower_bound_free_connex_matrix
    [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {Sch : MatSchema M S} (ops : URAMOps K) (hextra : ops.extraBin = [])
    (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    (hBMM : SparseBMMConjecture) (hTri : TriangleDetectionConjecture)
    (hHyp : ∀ k (hk : 3 ≤ k), HypercliqueConjecture k hk)
    (hM : MatEvalInCDOLIN ops LM mQ) :
    ∃ (mQ' : MatlangQuery M S Sch) (heqH : mQ'.head = mQ.head) (heqt : mQ'.outType = mQ.outType),
      mQ'.IsFc ∧
      ∀ (K' : Type) [CommSemiring K'] (I : MatInstance K' Sch),
        mQ'.toSumQuery.eval I =
          (by
            have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
              simp only [MatlangQuery.toSumQuery, SumMatlangQuery.extSchema, heqH, heqt]
            exact hsch.symm ▸ mQ.eval I) := by
  classical
  rcases cq_domIneq_completion mQ hconj hguard hnr with
    ⟨Q, Q', hHq, hHq', τ, hbinQ, hwtQ, _, hQ'_sjf, hQ'_cd, hfc_iff, _, hsimQ, hevalQ'⟩
  have hQ'_cdolin : CQEvalInCDOLIN ops (esLayout LM mQ.head) Q' :=
    matEvalInCDOLIN_to_cqEvalInCDOLIN ops LM mQ Q Q' hHq hHq' (hsimQ K) (hevalQ' K) hM
  have hQ'_fc : Q'.IsFreeConnex :=
    thm_cq_semiring_lower_bound hzsf ops hextra (esLayout LM mQ.head) Q'
      hQ'_sjf hQ'_cd hBMM hTri hHyp hQ'_cdolin
  have hQ_fc : Q.IsFreeConnex := hfc_iff.mp hQ'_fc
  let encBase := esEncBase Sch mQ.head_not_mem
  let encExt := (esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm)
  have hmatOf_head : encExt.matOf Q.head = mQ.head := by
    have haux : ∀ (H' : M) (h : H' = mQ.head),
        ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) h.symm)).matOf H' =
          mQ.head := by
      rintro _ rfl; rfl
    exact haux Q.head hHq
  rcases (cor_fcLang_equiv_free_connex_cq (Sch := Sch) (Voc := esVoc Sch mQ.head)).2
      Q hbinQ hQ_fc mQ.head mQ.outType mQ.wellTyped.sizes_mem.1 mQ.wellTyped.sizes_mem.2
      mQ.head_not_mem encExt encBase (SchemaEncoding.castVoc_hres _ ⟨rfl, rfl, rfl, rfl⟩)
      hmatOf_head τ hwtQ with
    ⟨mQ', heqH, heqt, hmQ'_fc, hsimM'⟩
  refine ⟨mQ', heqH, heqt, hmQ'_fc, fun K' _ I => ?_⟩
  have h1 := hsimQ K' I
  have h2 := hsimM' K' (encBase.toDatabase I) (encBase.toDatabase_isConsistent I)
  rw [← h1, encBase.toMatInstance_toDatabase I] at h2
  have htrans : ∀ {Sch₁ Sch₂ : MatSchema M S} (h : Sch₁ = Sch₂)
      (e : SchemaEncoding Sch₂ Q.toFOQuery.extVoc) (J : MatInstance K' Sch₂),
      (h.symm ▸ e).toMatInstance (e.toDatabase J) = h.symm ▸ J := by
    rintro _ _ rfl e J; exact e.toMatInstance_toDatabase J
  have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
    simp only [MatlangQuery.toSumQuery_head, MatlangQuery.toSumQuery_outType,
      SumMatlangQuery.extSchema_eq, heqH, heqt]
  exact h2.symm.trans (htrans hsch encExt (mQ.eval I))

/-- **Corollary (`cor:lower-bound-free-connex-matrix`, Section 6.1)**: Conditional `CDoLin`
lower bound for `conj-MATLANG` queries with guarded dimensions and no repeated matrix symbols. -/
public theorem cor_lower_bound_free_connex_matrix
    [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {Sch : MatSchema M S} (ops : URAMOps K) (hextra : ops.extraBin = [])
    (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    (hBMM : SparseBMMConjecture) (hTri : TriangleDetectionConjecture)
    (hHyp : ∀ k (hk : 3 ≤ k), HypercliqueConjecture k hk)
    (hM : MatEvalInCDOLIN ops LM mQ) :
    ∃ (mQ' : MatlangQuery M S Sch) (heqH : mQ'.head = mQ.head) (heqt : mQ'.outType = mQ.outType),
      mQ'.IsFc ∧
      ∀ (K' : Type) [CommSemiring K'] (I : MatInstance K' Sch),
        mQ'.toSumQuery.eval I =
          (by
            have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
              simp only [MatlangQuery.toSumQuery, SumMatlangQuery.extSchema, heqH, heqt]
            exact hsch.symm ▸ mQ.eval I) :=
  theo_lower_bound_free_connex_matrix hzsf ops hextra LM mQ hconj hguard hnr hBMM hTri hHyp hM

public theorem matFilterMode_eq (Sch : MatSchema M S) (A : M) :
    matFilterMode Sch A =
      if (Sch.typeOf A).1 = .one ∧ (Sch.typeOf A).2 = .one then 0
      else if (Sch.typeOf A).2 = .one then 1
      else if (Sch.typeOf A).1 = .one then 2
      else 3 := rfl

end MatrixLower

end

end Papers.arxiv_2310_04118
