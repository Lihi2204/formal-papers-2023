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

public import Papers.arxiv_2310_04118.FreeConnexPlanEval
public import Papers.arxiv_2310_04118.PureIneqEnum

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Relation Filtering & `ProdBox` Combination for CQ Splitting

This module provides the `URAM` database-reduction primitives and the unified `ProdBox`
combination theorem used by `FreeConnexUpper.lean`:

1. `copyConstsProg`, `clearRegsProg`, `eqCheckProg`, `ineqCheckProg`, `copyTupleProg`, and
   `filterRelProg`: linear-time `URAM` relation filtering supporting both `CQ.atomicReduce`
   (`requireMatch = false`) and `CQ.atomSplitReduce` (`requireMatch = true`).
2. `prodBox_combine_spec`: composes a linear-time database reduction `redProg`, a `CDoLin`
   enumerator for `Qrel`, and the `ProdBoxLayout` inequality odometer for `Qineq`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Generic Relation-Filtering and Reduction `URAM` Helpers -/

section FilterHelpers

variable {K : Type*} [CommSemiring K]

/-- Copy `nConsts` constant values from bank `1` to bank `dstBank`, using `nReg 0, 1`. -/
@[expose] public def copyConstsProg (nConsts dstBank : ℕ) : URAMStmt :=
  URAMStmt.seqList ((List.range nConsts).map fun ci =>
    URAMStmt.seqList [
      .instr (.nConst 0 ci),
      .instr (.nLoad 1 1 0),
      .instr (.nStore dstBank 0 1)
    ])

public theorem copyConstsProg_valid (ops : URAMOps K) (nConsts dstBank : ℕ) :
    (copyConstsProg nConsts dstBank).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact ⟨trivial, trivial, trivial⟩

public theorem copyConstsProg_exec (ops : URAMOps K) (nConsts dstBank : ℕ) (hdst : dstBank ≠ 1)
    (σ : URAMState K) :
    ∃ σ' t,
      URAMExec ops (copyConstsProg nConsts dstBank) σ σ' t ∧
      t ≤ 3 * nConsts ∧
      σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r > 6, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b ≠ dstBank → σ'.nMem b = σ.nMem b) ∧
      (∀ ci < nConsts, σ'.nMem dstBank ci = σ.nMem 1 ci) ∧
      (∀ a ≥ nConsts, σ'.nMem dstBank a = σ.nMem dstBank a) := by
  have haux : ∀ (l : List ℕ), l.Nodup → ∀ τ : URAMState K,
      τ.nMem 1 = σ.nMem 1 →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (l.map fun ci =>
          URAMStmt.seqList [.instr (.nConst 0 ci), .instr (.nLoad 1 1 0),
            .instr (.nStore dstBank 0 1)])) τ τ' t ∧
        t ≤ 3 * l.length ∧
        τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ r > 6, τ'.nReg r = τ.nReg r) ∧
        (∀ b, b ≠ dstBank → τ'.nMem b = τ.nMem b) ∧
        (∀ ci ∈ l, τ'.nMem dstBank ci = σ.nMem 1 ci) ∧
        (∀ a, a ∉ l → τ'.nMem dstBank a = τ.nMem dstBank a) := by
    intro l
    induction l with
    | nil =>
      intro _ τ _
      exact ⟨τ, 0, .skip τ, by simp, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
        (fun _ h => nomatch h), fun _ _ => rfl⟩
    | cons ci rest ih =>
      intro hnd τ h1
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let τ₁ := (URAMInstr.nConst 0 ci).step ops τ
      let τ₂ := (URAMInstr.nLoad 1 1 0).step ops τ₁
      let τ₃ := (URAMInstr.nStore dstBank 0 1).step ops τ₂
      have hex1 : URAMExec ops (URAMStmt.seqList [.instr (.nConst 0 ci), .instr (.nLoad 1 1 0),
          .instr (.nStore dstBank 0 1)]) τ τ₃ (1 + (1 + 1)) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hreg3 : ∀ r > 6, τ₃.nReg r = τ.nReg r := fun r hr => by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
          Function.update_of_ne (show r ≠ 1 by omega), Function.update_of_ne (show r ≠ 0 by omega)]
      have hmem3_ne : ∀ b, b ≠ dstBank → τ₃.nMem b = τ.nMem b := fun b hb => by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_of_ne hb]
      have hmem3_ci : τ₃.nMem dstBank ci = σ.nMem 1 ci := by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h1]
      have hmem3_o : ∀ a, a ≠ ci → τ₃.nMem dstBank a = τ.nMem dstBank a := fun a ha => by
        simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_of_ne ha]
      cases rest with
      | nil =>
        refine ⟨τ₃, 3, hex1, by simp, rfl, rfl, hreg3, hmem3_ne, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hmem3_ci
        · intro a ha; exact hmem3_o a (fun h => ha (h ▸ List.mem_singleton_self ci))
      | cons c₂ rs =>
        have h1' : τ₃.nMem 1 = σ.nMem 1 := (hmem3_ne 1 hdst.symm).trans h1
        rcases ih hnd' τ₃ h1' with ⟨τ', t₂, hex₂, ht₂, hkm', hkr', hrg', hne', hci', ho'⟩
        refine ⟨τ', 3 + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; omega, hkm', hkr',
          fun r hr => (hrg' r hr).trans (hreg3 r hr),
          fun b hb => (hne' b hb).trans (hmem3_ne b hb), ?_, ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex1 hex₂
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · rw [ho' x hnot]; exact hmem3_ci
          · exact hci' x hxr
        · intro a ha
          have ha1 : a ≠ ci := fun h => ha (h ▸ List.mem_cons_self)
          have ha2 : a ∉ c₂ :: rs := fun h => ha (List.mem_cons_of_mem ci h)
          rw [ho' a ha2, hmem3_o a ha1]
  rcases haux (List.range nConsts) List.nodup_range σ rfl with
    ⟨σ', t, hex, ht, hkm, hkr, hrg, hne, hci, ho⟩
  rw [List.length_range] at ht
  exact ⟨σ', t, hex, ht, hkm, hkr, hrg, hne,
    fun ci hlt => hci ci (List.mem_range.mpr hlt),
    fun a hge => ho a (by simp [List.mem_range]; omega)⟩

/-- Zero scratch regs `nReg 0..6` and `kReg 0, 1`, preserving all memory and higher regs. -/
@[expose] public def clearRegsProg : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 0), .instr (.nConst 1 0), .instr (.nConst 2 0),
    .instr (.nConst 3 0), .instr (.nConst 4 0), .instr (.nConst 5 0),
    .instr (.nConst 6 0), .instr (.kZero 0), .instr (.kZero 1)
  ]

public theorem clearRegsProg_valid (ops : URAMOps K) : clearRegsProg.Valid ops := by
  repeat constructor

public theorem clearRegsProg_exec (ops : URAMOps K) (σ : URAMState K)
    (hn : ∀ r > 6, σ.nReg r = 0) (hk : ∀ r > 1, σ.kReg r = 0) :
    ∃ σ', URAMExec ops clearRegsProg σ σ' 9 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      (∀ r, σ'.nReg r = 0) ∧ (∀ r, σ'.kReg r = 0) := by
  let σ₁ := (URAMInstr.nConst 0 0).step ops σ
  let σ₂ := (URAMInstr.nConst 1 0).step ops σ₁
  let σ₃ := (URAMInstr.nConst 2 0).step ops σ₂
  let σ₄ := (URAMInstr.nConst 3 0).step ops σ₃
  let σ₅ := (URAMInstr.nConst 4 0).step ops σ₄
  let σ₆ := (URAMInstr.nConst 5 0).step ops σ₅
  let σ₇ := (URAMInstr.nConst 6 0).step ops σ₆
  let σ₈ := (URAMInstr.kZero 0).step ops σ₇
  let σ₉ := (URAMInstr.kZero 1).step ops σ₈
  refine ⟨σ₉, .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
    (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
    (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))), rfl, rfl, ?_, ?_⟩
  · intro r
    simp only [σ₉, σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setKReg_eq]
    by_cases h6 : r = 6; · subst h6; simp
    by_cases h5 : r = 5; · subst h5; simp [h6]
    by_cases h4 : r = 4; · subst h4; simp [h6, h5]
    by_cases h3 : r = 3; · subst h3; simp [h6, h5, h4]
    by_cases h2 : r = 2; · subst h2; simp [h6, h5, h4, h3]
    by_cases h1 : r = 1; · subst h1; simp [h6, h5, h4, h3, h2]
    by_cases h0 : r = 0; · subst h0; simp [h6, h5, h4, h3, h2, h1]
    simp only [Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4,
      Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1,
      Function.update_of_ne h0]
    exact hn r (by omega)
  · intro r
    simp only [σ₉, σ₈, σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.setKReg_eq]
    by_cases h1 : r = 1; · subst h1; simp
    by_cases h0 : r = 0; · subst h0; simp [h1]
    simp only [Function.update_of_ne h1, Function.update_of_ne h0]
    exact hk r (by omega)

/-- Check coordinate-equality constraints `eqPairs` on tuple `idx = nReg 0` stored in `srcBank`
(arity `ar`). Sets `nReg 4 := 1` if all hold, `0` otherwise. Modifies only `nReg 3, 4, 5, 6`. -/
@[expose] public def eqCheckProg (srcBank ar : ℕ) (eqPairs : List (Fin ar × Fin ar)) : URAMStmt :=
  .seq (.instr (.nConst 4 1))
    (URAMStmt.seqList (eqPairs.map fun p =>
      URAMStmt.seqList [
        .instr (.nConst 6 ar),
        .instr (.nBin .mul 6 0 6),
        .instr (.nConst 5 p.1.val),
        .instr (.nBin .add 6 6 5),
        .instr (.nLoad 5 srcBank 6),
        .instr (.nConst 6 ar),
        .instr (.nBin .mul 6 0 6),
        .instr (.nConst 3 p.2.val),
        .instr (.nBin .add 6 6 3),
        .instr (.nLoad 6 srcBank 6),
        .instr (.nBin .eq 5 5 6),
        .instr (.nBin .mul 4 4 5)
      ]))

/-- Check inequality constraints `ineqChecks` (`(j, ci)` meaning `d j ≤ nMem 1 ci`) on tuple
`idx = nReg 0` in `srcBank`. Sets `nReg 5 := 1` if all hold, `0` otherwise. Modifies only
`nReg 3, 5, 6`. -/
@[expose] public def ineqCheckProg (srcBank ar : ℕ) (ineqChecks : List (Fin ar × ℕ)) : URAMStmt :=
  .seq (.instr (.nConst 5 1))
    (URAMStmt.seqList (ineqChecks.map fun p =>
      URAMStmt.seqList [
        .instr (.nConst 6 ar),
        .instr (.nBin .mul 6 0 6),
        .instr (.nConst 3 p.1.val),
        .instr (.nBin .add 6 6 3),
        .instr (.nLoad 3 srcBank 6),
        .instr (.nConst 6 p.2),
        .instr (.nLoad 6 1 6),
        .instr (.nBin .le 6 3 6),
        .instr (.nBin .mul 5 5 6)
      ]))

/-- Copy tuple `idx = nReg 0` from `srcBank` to position `outIdx = nReg 2` in `dstBank`
(both coordinates and weight). Modifies only `nReg 4, 5, 6`, `kReg 0`, and `dstBank`. -/
@[expose] public def copyTupleProg (srcBank dstBank ar : ℕ) : URAMStmt :=
  .seq
    (URAMStmt.seqList ((List.finRange ar).map fun j =>
      URAMStmt.seqList [
        .instr (.nConst 6 ar),
        .instr (.nBin .mul 6 0 6),
        .instr (.nConst 5 j.val),
        .instr (.nBin .add 6 6 5),
        .instr (.nLoad 4 srcBank 6),
        .instr (.nConst 6 ar),
        .instr (.nBin .mul 6 2 6),
        .instr (.nConst 5 j.val),
        .instr (.nBin .add 6 6 5),
        .instr (.nStore dstBank 6 4)
      ]))
    (.seq (.instr (.kLoad 0 srcBank 0)) (.instr (.kStore dstBank 2 0)))

/-- Filter relation tuples from `srcBank` (count at `nMem countSrcBank srcIdx`) into `dstBank`
(writing output count to `nMem countDstBank dstIdx`):
- if `requireMatch = true`, keep tuples satisfying `eqOk ∧ ineqOk` (`CQ.atomSplitReduce`);
- if `requireMatch = false`, keep tuples satisfying `eqOk → ineqOk` (`CQ.atomicReduce`).
Touches ONLY `nReg 0..6`, `kReg 0`, `dstBank`, and `nMem countDstBank dstIdx`. -/
@[expose] public def filterRelProg (srcBank dstBank countSrcBank countDstBank srcIdx dstIdx ar : ℕ)
    (requireMatch : Bool) (eqPairs : List (Fin ar × Fin ar))
    (ineqChecks : List (Fin ar × ℕ)) : URAMStmt :=
  let keepStmt : URAMStmt :=
    if requireMatch then .instr (.nBin .mul 3 4 5)
    else .ifnz 4 (.instr (.nCopy 3 5)) (.instr (.nConst 3 1))
  URAMStmt.seqList [
    .instr (.nConst 0 0),
    .instr (.nConst 6 srcIdx),
    .instr (.nLoad 1 countSrcBank 6),
    .instr (.nConst 2 0),
    .instr (.nBin .lt 3 0 1),
    .whileNz 3 (URAMStmt.seqList [
      eqCheckProg srcBank ar eqPairs,
      ineqCheckProg srcBank ar ineqChecks,
      keepStmt,
      .ifnz 3
        (URAMStmt.seqList [
          copyTupleProg srcBank dstBank ar,
          .instr (.nConst 6 1),
          .instr (.nBin .add 2 2 6)
        ])
        .skip,
      .instr (.nConst 6 1),
      .instr (.nBin .add 0 0 6),
      .instr (.nBin .lt 3 0 1)
    ]),
    .instr (.nConst 6 dstIdx),
    .instr (.nStore countDstBank 6 2)
  ]

public theorem eqCheckProg_valid (ops : URAMOps K) (srcBank ar : ℕ)
    (eqPairs : List (Fin ar × Fin ar)) : (eqCheckProg srcBank ar eqPairs).Valid ops :=
  ⟨trivial, URAMStmt.seqList_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; repeat constructor⟩

public theorem ineqCheckProg_valid (ops : URAMOps K) (srcBank ar : ℕ)
    (ineqChecks : List (Fin ar × ℕ)) : (ineqCheckProg srcBank ar ineqChecks).Valid ops :=
  ⟨trivial, URAMStmt.seqList_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; repeat constructor⟩

public theorem copyTupleProg_valid (ops : URAMOps K) (srcBank dstBank ar : ℕ) :
    (copyTupleProg srcBank dstBank ar).Valid ops :=
  ⟨URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; repeat constructor,
    trivial, trivial⟩

public theorem filterRelProg_valid (ops : URAMOps K)
    (srcBank dstBank countSrcBank countDstBank srcIdx dstIdx ar : ℕ)
    (requireMatch : Bool) (eqPairs : List (Fin ar × Fin ar))
    (ineqChecks : List (Fin ar × ℕ)) :
    (filterRelProg srcBank dstBank countSrcBank countDstBank srcIdx dstIdx ar
      requireMatch eqPairs ineqChecks).Valid ops := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial⟩
  refine ⟨eqCheckProg_valid ops _ _ _, ineqCheckProg_valid ops _ _ _, ?_,
    ⟨⟨copyTupleProg_valid ops _ _ _, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩
  cases requireMatch <;> repeat constructor

private theorem eqCheckProg_exec (ops : URAMOps K) (srcBank ar : ℕ)
    (eqPairs : List (Fin ar × Fin ar)) {σ : URAMState K} {idx : ℕ} {d : Fin ar → ℕ+}
    (hidx : σ.nReg 0 = idx)
    (htup : ∀ j : Fin ar, σ.nMem srcBank (idx * ar + j.val) = (d j).val) :
    ∃ σ' t,
      URAMExec ops (eqCheckProg srcBank ar eqPairs) σ σ' t ∧
      t ≤ 12 * eqPairs.length + 1 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → σ'.nReg r = σ.nReg r) ∧
      σ'.nReg 4 = if ∀ p ∈ eqPairs, d p.1 = d p.2 then 1 else 0 := by
  classical
  have hloop : ∀ (ps : List (Fin ar × Fin ar)) (τ : URAMState K) (acc : Bool),
      τ.nMem = σ.nMem → τ.kMem = σ.kMem → τ.kReg = σ.kReg →
      τ.nReg 0 = idx → τ.nReg 4 = (if acc then 1 else 0) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (ps.map fun p =>
          URAMStmt.seqList [
            .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
            .instr (.nConst 5 p.1.val), .instr (.nBin .add 6 6 5),
            .instr (.nLoad 5 srcBank 6),
            .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
            .instr (.nConst 3 p.2.val), .instr (.nBin .add 6 6 3),
            .instr (.nLoad 6 srcBank 6),
            .instr (.nBin .eq 5 5 6), .instr (.nBin .mul 4 4 5)
          ])) τ τ' t ∧
        t ≤ 12 * ps.length ∧
        τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧ τ'.kReg = σ.kReg ∧
        (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → τ'.nReg r = τ.nReg r) ∧
        τ'.nReg 4 = if (acc = true ∧ ∀ p ∈ ps, d p.1 = d p.2) then 1 else 0 := by
    intro ps
    induction ps with
    | nil =>
      intro τ acc hnm hkm hkr _ h4
      refine ⟨τ, 0, .skip τ, by simp, hnm, hkm, hkr, fun _ _ _ _ _ => rfl, ?_⟩
      cases acc <;> simp [h4]
    | cons p rest ih =>
      intro τ acc hnm hkm hkr h0 h4
      let s1 := (URAMInstr.nConst 6 ar).step ops τ
      let s2 := (URAMInstr.nBin .mul 6 0 6).step ops s1
      let s3 := (URAMInstr.nConst 5 p.1.val).step ops s2
      let s4 := (URAMInstr.nBin .add 6 6 5).step ops s3
      let s5 := (URAMInstr.nLoad 5 srcBank 6).step ops s4
      let s6 := (URAMInstr.nConst 6 ar).step ops s5
      let s7 := (URAMInstr.nBin .mul 6 0 6).step ops s6
      let s8 := (URAMInstr.nConst 3 p.2.val).step ops s7
      let s9 := (URAMInstr.nBin .add 6 6 3).step ops s8
      let s10 := (URAMInstr.nLoad 6 srcBank 6).step ops s9
      let s11 := (URAMInstr.nBin .eq 5 5 6).step ops s10
      let s12 := (URAMInstr.nBin .mul 4 4 5).step ops s11
      have hex1 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
          .instr (.nConst 5 p.1.val), .instr (.nBin .add 6 6 5),
          .instr (.nLoad 5 srcBank 6),
          .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
          .instr (.nConst 3 p.2.val), .instr (.nBin .add 6 6 3),
          .instr (.nLoad 6 srcBank 6),
          .instr (.nBin .eq 5 5 6), .instr (.nBin .mul 4 4 5)
        ]) τ s12 12 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))))))
      have hs12_fr : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → s12.nReg r = τ.nReg r := by
        intro r h3 h4' h5 h6
        simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq,
          URAMState.setNReg_eq, Function.update_of_ne h3, Function.update_of_ne h4',
          Function.update_of_ne h5, Function.update_of_ne h6]
      have hs5_5 : s5.nReg 5 = (d p.1).val := by
        simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0, hnm,
          htup p.1]
      have hs10_6 : s10.nReg 6 = (d p.2).val := by
        simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          NBinOp.eval_eq, h0, hnm, htup p.2]
      have hs10_5 : s10.nReg 5 = (d p.1).val := by
        simp [s10, s9, s8, s7, s6, URAMInstr.step_eq, URAMState.setNReg_eq, hs5_5]
      have hs11_4 : s11.nReg 4 = if acc then 1 else 0 := by
        simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq,
          URAMState.setNReg_eq, h4]
      have hs11_5 : s11.nReg 5 = if d p.1 = d p.2 then 1 else 0 := by
        simp only [s11, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hs10_5, hs10_6, PNat.coe_inj]
      let acc' : Bool := acc && decide (d p.1 = d p.2)
      have hs12_4 : s12.nReg 4 = if acc' then 1 else 0 := by
        simp only [s12, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hs11_4, hs11_5, acc']
        cases acc <;> by_cases hdp : d p.1 = d p.2 <;> simp [hdp]
      cases rest with
      | nil =>
        refine ⟨s12, 12, hex1, by simp, hnm, hkm, hkr, hs12_fr, ?_⟩
        rw [hs12_4]; simp [acc']
      | cons p₂ rs =>
        have hs12_0 : s12.nReg 0 = idx :=
          (hs12_fr 0 (by omega) (by omega) (by omega) (by omega)).trans h0
        rcases ih s12 acc' hnm hkm hkr hs12_0 hs12_4 with
          ⟨τ', t₂, hex₂, ht₂, hnm', hkm', hkr', hfr', h4'⟩
        refine ⟨τ', 12 + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; omega,
          hnm', hkm', hkr',
          fun r h3 h4r h5 h6 => (hfr' r h3 h4r h5 h6).trans (hs12_fr r h3 h4r h5 h6), ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex1 hex₂
        · rw [h4']
          have hiff : (acc' = true ∧ ∀ q ∈ p₂ :: rs, d q.1 = d q.2) ↔
              (acc = true ∧ ∀ q ∈ p :: p₂ :: rs, d q.1 = d q.2) := by
            simp only [acc', Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
            tauto
          simp only [hiff]
  let σ₁ := (URAMInstr.nConst 4 1).step ops σ
  rcases hloop eqPairs σ₁ true rfl rfl rfl (by simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
    hidx])
      (by simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]) with
    ⟨σ', t', hex', ht', hnm', hkm', hkr', hfr', h4'⟩
  refine ⟨σ', 1 + t', .seq (.instr _ _) hex', by omega, hnm', hkm', hkr', ?_, ?_⟩
  · intro r h3 h4 h5 h6
    rw [hfr' r h3 h4 h5 h6]; simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne h4]
  · simpa using h4'

private theorem ineqCheckProg_exec (ops : URAMOps K) (srcBank ar : ℕ)
    (ineqChecks : List (Fin ar × ℕ)) {σ : URAMState K} {idx : ℕ} {d : Fin ar → ℕ+}
    (hidx : σ.nReg 0 = idx)
    (htup : ∀ j : Fin ar, σ.nMem srcBank (idx * ar + j.val) = (d j).val) :
    ∃ σ' t,
      URAMExec ops (ineqCheckProg srcBank ar ineqChecks) σ σ' t ∧
      t ≤ 9 * ineqChecks.length + 1 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r ≠ 3 → r ≠ 5 → r ≠ 6 → σ'.nReg r = σ.nReg r) ∧
      σ'.nReg 5 = if ∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2 then 1 else 0 := by
  classical
  have hloop : ∀ (ps : List (Fin ar × ℕ)) (τ : URAMState K) (acc : Bool),
      τ.nMem = σ.nMem → τ.kMem = σ.kMem → τ.kReg = σ.kReg →
      τ.nReg 0 = idx → τ.nReg 5 = (if acc then 1 else 0) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (ps.map fun p =>
          URAMStmt.seqList [
            .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
            .instr (.nConst 3 p.1.val), .instr (.nBin .add 6 6 3),
            .instr (.nLoad 3 srcBank 6),
            .instr (.nConst 6 p.2), .instr (.nLoad 6 1 6),
            .instr (.nBin .le 6 3 6), .instr (.nBin .mul 5 5 6)
          ])) τ τ' t ∧
        t ≤ 9 * ps.length ∧
        τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧ τ'.kReg = σ.kReg ∧
        (∀ r, r ≠ 3 → r ≠ 5 → r ≠ 6 → τ'.nReg r = τ.nReg r) ∧
        τ'.nReg 5 = if (acc = true ∧ ∀ p ∈ ps, (d p.1).val ≤ σ.nMem 1 p.2) then 1 else 0 := by
    intro ps
    induction ps with
    | nil =>
      intro τ acc hnm hkm hkr _ h5
      refine ⟨τ, 0, .skip τ, by simp, hnm, hkm, hkr, fun _ _ _ _ => rfl, ?_⟩
      cases acc <;> simp [h5]
    | cons p rest ih =>
      intro τ acc hnm hkm hkr h0 h5
      let s1 := (URAMInstr.nConst 6 ar).step ops τ
      let s2 := (URAMInstr.nBin .mul 6 0 6).step ops s1
      let s3 := (URAMInstr.nConst 3 p.1.val).step ops s2
      let s4 := (URAMInstr.nBin .add 6 6 3).step ops s3
      let s5 := (URAMInstr.nLoad 3 srcBank 6).step ops s4
      let s6 := (URAMInstr.nConst 6 p.2).step ops s5
      let s7 := (URAMInstr.nLoad 6 1 6).step ops s6
      let s8 := (URAMInstr.nBin .le 6 3 6).step ops s7
      let s9 := (URAMInstr.nBin .mul 5 5 6).step ops s8
      have hex1 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
          .instr (.nConst 3 p.1.val), .instr (.nBin .add 6 6 3),
          .instr (.nLoad 3 srcBank 6),
          .instr (.nConst 6 p.2), .instr (.nLoad 6 1 6),
          .instr (.nBin .le 6 3 6), .instr (.nBin .mul 5 5 6)
        ]) τ s9 9 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.instr _ _))))))))
      have hs9_fr : ∀ r, r ≠ 3 → r ≠ 5 → r ≠ 6 → s9.nReg r = τ.nReg r := by
        intro r h3 h5' h6
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne h3, Function.update_of_ne h5', Function.update_of_ne h6]
      have hs5_3 : s5.nReg 3 = (d p.1).val := by
        simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0, hnm,
          htup p.1]
      have hs7_6 : s7.nReg 6 = σ.nMem 1 p.2 := by
        simp [s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hnm]
      have hs7_3 : s7.nReg 3 = (d p.1).val := by
        simp [s7, s6, URAMInstr.step_eq, URAMState.setNReg_eq, hs5_3]
      have hs8_5 : s8.nReg 5 = if acc then 1 else 0 := by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h5]
      have hs8_6 : s8.nReg 6 = if (d p.1).val ≤ σ.nMem 1 p.2 then 1 else 0 := by
        simp only [s8, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hs7_3, hs7_6]
      let acc' : Bool := acc && decide ((d p.1).val ≤ σ.nMem 1 p.2)
      have hs9_5 : s9.nReg 5 = if acc' then 1 else 0 := by
        simp only [s9, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hs8_5, hs8_6, acc']
        cases acc <;> by_cases hle : (d p.1).val ≤ σ.nMem 1 p.2 <;> simp [hle]
      cases rest with
      | nil =>
        refine ⟨s9, 9, hex1, by simp, hnm, hkm, hkr, hs9_fr, ?_⟩
        rw [hs9_5]; simp [acc']
      | cons p₂ rs =>
        have hs9_0 : s9.nReg 0 = idx := (hs9_fr 0 (by omega) (by omega) (by omega)).trans h0
        rcases ih s9 acc' hnm hkm hkr hs9_0 hs9_5 with
          ⟨τ', t₂, hex₂, ht₂, hnm', hkm', hkr', hfr', h5'⟩
        refine ⟨τ', 9 + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; omega,
          hnm', hkm', hkr',
          fun r h3 h5r h6 => (hfr' r h3 h5r h6).trans (hs9_fr r h3 h5r h6), ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex1 hex₂
        · rw [h5']
          have hiff : (acc' = true ∧ ∀ q ∈ p₂ :: rs, (d q.1).val ≤ σ.nMem 1 q.2) ↔
              (acc = true ∧ ∀ q ∈ p :: p₂ :: rs, (d q.1).val ≤ σ.nMem 1 q.2) := by
            simp only [acc', Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
            tauto
          simp only [hiff]
  let σ₁ := (URAMInstr.nConst 5 1).step ops σ
  rcases hloop ineqChecks σ₁ true rfl rfl rfl
      (by simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hidx])
      (by simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]) with
    ⟨σ', t', hex', ht', hnm', hkm', hkr', hfr', h5'⟩
  refine ⟨σ', 1 + t', .seq (.instr _ _) hex', by omega, hnm', hkm', hkr', ?_, ?_⟩
  · intro r h3 h5 h6
    rw [hfr' r h3 h5 h6]; simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne h5]
  · simpa using h5'

private theorem copyTupleProg_exec (ops : URAMOps K) (srcBank dstBank ar : ℕ)
    (hne : dstBank ≠ srcBank) {σ : URAMState K} {idx outIdx : ℕ}
    (h0 : σ.nReg 0 = idx) (h2 : σ.nReg 2 = outIdx) :
    ∃ σ' t,
      URAMExec ops (copyTupleProg srcBank dstBank ar) σ σ' t ∧
      t ≤ 10 * ar + 2 ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → σ'.nReg r = σ.nReg r) ∧
      (∀ r, r ≠ 0 → σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ dstBank → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      (∀ j : Fin ar, σ'.nMem dstBank (outIdx * ar + j.val) = σ.nMem srcBank (idx * ar + j.val)) ∧
      (∀ a, (∀ j : Fin ar, a ≠ outIdx * ar + j.val) → σ'.nMem dstBank a = σ.nMem dstBank a) ∧
      σ'.kMem dstBank outIdx = σ.kMem srcBank idx ∧
      (∀ a, a ≠ outIdx → σ'.kMem dstBank a = σ.kMem dstBank a) := by
  have hloop : ∀ (js : List (Fin ar)), js.Nodup → ∀ τ : URAMState K,
      τ.nReg 0 = idx → τ.nReg 2 = outIdx → τ.nMem srcBank = σ.nMem srcBank →
      τ.kMem = σ.kMem → τ.kReg = σ.kReg →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (js.map fun j =>
          URAMStmt.seqList [
            .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
            .instr (.nConst 5 j.val), .instr (.nBin .add 6 6 5),
            .instr (.nLoad 4 srcBank 6),
            .instr (.nConst 6 ar), .instr (.nBin .mul 6 2 6),
            .instr (.nConst 5 j.val), .instr (.nBin .add 6 6 5),
            .instr (.nStore dstBank 6 4)
          ])) τ τ' t ∧
        t ≤ 10 * js.length ∧
        (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → τ'.nReg r = τ.nReg r) ∧
        τ'.kReg = σ.kReg ∧ τ'.kMem = σ.kMem ∧
        (∀ b, b ≠ dstBank → τ'.nMem b = τ.nMem b) ∧
        (∀ j ∈ js, τ'.nMem dstBank (outIdx * ar + j.val) = σ.nMem srcBank (idx * ar + j.val)) ∧
        (∀ a, (∀ j ∈ js, a ≠ outIdx * ar + j.val) → τ'.nMem dstBank a = τ.nMem dstBank a) := by
    intro js
    induction js with
    | nil =>
      intro _ τ _ _ _ hkm hkr
      exact ⟨τ, 0, .skip τ, by simp, fun _ _ _ _ => rfl, hkr, hkm, fun _ _ => rfl,
        (fun _ h => nomatch h), fun _ _ => rfl⟩
    | cons j rest ih =>
      intro hnd τ h0τ h2τ hsrc hkm hkr
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let s1 := (URAMInstr.nConst 6 ar).step ops τ
      let s2 := (URAMInstr.nBin .mul 6 0 6).step ops s1
      let s3 := (URAMInstr.nConst 5 j.val).step ops s2
      let s4 := (URAMInstr.nBin .add 6 6 5).step ops s3
      let s5 := (URAMInstr.nLoad 4 srcBank 6).step ops s4
      let s6 := (URAMInstr.nConst 6 ar).step ops s5
      let s7 := (URAMInstr.nBin .mul 6 2 6).step ops s6
      let s8 := (URAMInstr.nConst 5 j.val).step ops s7
      let s9 := (URAMInstr.nBin .add 6 6 5).step ops s8
      let s10 := (URAMInstr.nStore dstBank 6 4).step ops s9
      have hex1 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst 6 ar), .instr (.nBin .mul 6 0 6),
          .instr (.nConst 5 j.val), .instr (.nBin .add 6 6 5),
          .instr (.nLoad 4 srcBank 6),
          .instr (.nConst 6 ar), .instr (.nBin .mul 6 2 6),
          .instr (.nConst 5 j.val), .instr (.nBin .add 6 6 5),
          .instr (.nStore dstBank 6 4)
        ]) τ s10 10 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.instr _ _)))))))))
      have hs10_fr : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → s10.nReg r = τ.nReg r := fun r h4 h5 h6 => by
        simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq, Function.update_of_ne h4, Function.update_of_ne h5,
          Function.update_of_ne h6]
      have hs10_bne : ∀ b, b ≠ dstBank → s10.nMem b = τ.nMem b := fun b hb => by
        simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNMem_eq,
          URAMState.setNReg_eq, Function.update_of_ne hb]
      have hs5_4 : s5.nReg 4 = σ.nMem srcBank (idx * ar + j.val) := by
        simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0τ,
          hsrc]
      have hs9_6 : s9.nReg 6 = outIdx * ar + j.val := by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          NBinOp.eval_eq,
          h2τ]
      have hs9_4 : s9.nReg 4 = σ.nMem srcBank (idx * ar + j.val) := by
        simp [s9, s8, s7, s6, URAMInstr.step_eq, URAMState.setNReg_eq, hs5_4]
      have hs10_j : s10.nMem dstBank (outIdx * ar + j.val) = σ.nMem srcBank (idx * ar + j.val) := by
        simp [s10, URAMInstr.step_eq, URAMState.setNMem_eq, hs9_6, hs9_4]
      have hs10_o : ∀ a, a ≠ outIdx * ar + j.val → s10.nMem dstBank a = τ.nMem dstBank a :=
        fun a ha => by
          have h1 : s10.nMem dstBank a = s9.nMem dstBank a := by
            simp [s10, URAMInstr.step_eq, URAMState.setNMem_eq, hs9_6, Function.update_of_ne ha]
          exact h1
      cases rest with
      | nil =>
        refine ⟨s10, 10, hex1, by simp, hs10_fr, hkr, hkm, hs10_bne, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hs10_j
        · intro a ha; exact hs10_o a (ha j List.mem_cons_self)
      | cons j₂ rs =>
        have hs10_0 : s10.nReg 0 = idx := (hs10_fr 0 (by omega) (by omega) (by omega)).trans h0τ
        have hs10_2 : s10.nReg 2 = outIdx := (hs10_fr 2 (by omega) (by omega) (by omega)).trans h2τ
        have hs10_src : s10.nMem srcBank = σ.nMem srcBank := (hs10_bne srcBank hne.symm).trans hsrc
        rcases ih hnd' s10 hs10_0 hs10_2 hs10_src hkm hkr with
          ⟨τ', t₂, hex₂, ht₂, hfr', hkr', hkm', hne', hj', ho'⟩
        refine ⟨τ', 10 + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; omega,
          fun r h4 h5 h6 => (hfr' r h4 h5 h6).trans (hs10_fr r h4 h5 h6),
          hkr', hkm', fun b hb => (hne' b hb).trans (hs10_bne b hb), ?_, ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex1 hex₂
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · rw [ho' (outIdx * ar + x.val) (fun x' hx' heq =>
              hnot ((show x' = x from Fin.ext (by omega)) ▸ hx'))]
            exact hs10_j
          · exact hj' x hxr
        · intro a ha
          rw [ho' a (fun x' hx' => ha x' (List.mem_cons_of_mem j hx'))]
          exact hs10_o a (ha j List.mem_cons_self)
  rcases hloop (List.finRange ar) (List.nodup_finRange ar) σ h0 h2 rfl rfl rfl with
    ⟨σ₁, t₁, hex₁, ht₁, hfr₁, hkr₁, hkm₁, hne₁, hj₁, ho₁⟩
  rw [List.length_finRange] at ht₁
  let σ₂ := (URAMInstr.kLoad 0 srcBank 0).step ops σ₁
  let σ₃ := (URAMInstr.kStore dstBank 2 0).step ops σ₂
  have h1_0 : σ₁.nReg 0 = idx := (hfr₁ 0 (by omega) (by omega) (by omega)).trans h0
  have h1_2 : σ₁.nReg 2 = outIdx := (hfr₁ 2 (by omega) (by omega) (by omega)).trans h2
  refine ⟨σ₃, t₁ + (1 + 1), .seq hex₁ (.seq (.instr _ _) (.instr _ _)), by omega, hfr₁,
    fun r hr => by simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setKMem_eq,
      Function.update_of_ne hr, hkr₁],
    fun b hb => ⟨hne₁ b hb, by
      simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
        Function.update_of_ne hb,
        hkm₁]⟩,
    fun j => hj₁ j (List.mem_finRange j),
    fun a ha => ho₁ a (fun j _ => ha j),
    by simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq, h1_0, h1_2,
      hkm₁],
    fun a ha => by
      simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq, h1_2,
        Function.update_of_ne ha, hkm₁]⟩

/-- Full specification of `filterRelProg`: filters `ts` from `srcBank` into `dstBank` in linear
time `O(ts.length + 1)`, preserving all other banks and higher registers. -/
public theorem filterRelProg_exec (ops : URAMOps K)
    (srcBank dstBank countSrcBank countDstBank srcIdx dstIdx ar : ℕ)
    (hdst_src : dstBank ≠ srcBank) (hdst_1 : dstBank ≠ 1) (hdst_cs : dstBank ≠ countSrcBank)
    (hdst_cd : dstBank ≠ countDstBank)
    (hcd_src : countDstBank ≠ srcBank) (hcd_1 : countDstBank ≠ 1)
    (requireMatch : Bool) (eqPairs : List (Fin ar × Fin ar))
    (ineqChecks : List (Fin ar × ℕ))
    {σ : URAMState K} {ts : List (Fin ar → ℕ+)} {w : (Fin ar → ℕ+) → K}
    (hcnt : σ.nMem countSrcBank srcIdx = ts.length)
    (htups : ∀ t : Fin ts.length,
      σ.kMem srcBank t.val = w ts[t] ∧
      ∀ j : Fin ar, σ.nMem srcBank (t.val * ar + j.val) = (ts[t] j).val) :
    let pred : (Fin ar → ℕ+) → Bool := fun d =>
      if requireMatch then
        decide (∀ p ∈ eqPairs, d p.1 = d p.2) &&
          decide (∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2)
      else
        (!decide (∀ p ∈ eqPairs, d p.1 = d p.2)) ||
          decide (∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2)
    let outTs := ts.filter pred
    let C_step := 12 * eqPairs.length + 9 * ineqChecks.length + 10 * ar + 20
    ∃ σ' t,
      URAMExec ops (filterRelProg srcBank dstBank countSrcBank countDstBank srcIdx dstIdx ar
        requireMatch eqPairs ineqChecks) σ σ' t ∧
      t ≤ C_step * ts.length + 12 ∧
      (∀ r > 6, σ'.nReg r = σ.nReg r) ∧
      (∀ r > 0, σ'.kReg r = σ.kReg r) ∧
      (∀ b, b ≠ dstBank → b ≠ countDstBank → σ'.nMem b = σ.nMem b) ∧
      (∀ b, b ≠ dstBank → σ'.kMem b = σ.kMem b) ∧
      (∀ a, a ≠ dstIdx → σ'.nMem countDstBank a = σ.nMem countDstBank a) ∧
      σ'.nMem countDstBank dstIdx = outTs.length ∧
      (∀ t : Fin outTs.length,
        σ'.kMem dstBank t.val = w outTs[t] ∧
        ∀ j : Fin ar, σ'.nMem dstBank (t.val * ar + j.val) = (outTs[t] j).val) := by
  classical
  intro pred outTs C_step
  have _ := hdst_cs; have _ := hcd_src; have _ := hcd_1
  let keepStmt : URAMStmt :=
    if requireMatch then .instr (.nBin .mul 3 4 5)
    else .ifnz 4 (.instr (.nCopy 3 5)) (.instr (.nConst 3 1))
  let body : URAMStmt := URAMStmt.seqList [
    eqCheckProg srcBank ar eqPairs,
    ineqCheckProg srcBank ar ineqChecks,
    keepStmt,
    .ifnz 3
      (URAMStmt.seqList [
        copyTupleProg srcBank dstBank ar,
        .instr (.nConst 6 1),
        .instr (.nBin .add 2 2 6)
      ])
      .skip,
    .instr (.nConst 6 1),
    .instr (.nBin .add 0 0 6),
    .instr (.nBin .lt 3 0 1)
  ]
  let s1 := (URAMInstr.nConst 0 0).step ops σ
  let s2 := (URAMInstr.nConst 6 srcIdx).step ops s1
  let s3 := (URAMInstr.nLoad 1 countSrcBank 6).step ops s2
  let s4 := (URAMInstr.nConst 2 0).step ops s3
  let s5 := (URAMInstr.nBin .lt 3 0 1).step ops s4
  have hs5_0 : s5.nReg 0 = 0 := by simp [s5, s4, s3, s2, s1, URAMInstr.step_eq,
    URAMState.setNReg_eq]
  have hs5_1 : s5.nReg 1 = ts.length := by
    simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hcnt]
  have hs5_2 : s5.nReg 2 = 0 := by simp [s5, s4, s3, s2, s1, URAMInstr.step_eq,
    URAMState.setNReg_eq]
  have hs5_3 : s5.nReg 3 = if 0 < ts.length then 1 else 0 := by
    simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hcnt]
  have hs5_rg : ∀ r > 6, s5.nReg r = σ.nReg r := fun r hr => by
    simp [s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 2 by omega),
      Function.update_of_ne (show r ≠ 1 by omega), Function.update_of_ne (show r ≠ 6 by omega),
      Function.update_of_ne (show r ≠ 0 by omega)]
  have hwhile : ∀ (rem k : ℕ) (τ : URAMState K),
      k + rem = ts.length →
      τ.nReg 0 = k → τ.nReg 1 = ts.length →
      τ.nReg 2 = ((ts.take k).filter pred).length →
      τ.nReg 3 = (if k < ts.length then 1 else 0) →
      (∀ r > 6, τ.nReg r = σ.nReg r) →
      (∀ r > 0, τ.kReg r = σ.kReg r) →
      (∀ b, b ≠ dstBank → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
      (∀ t : Fin ((ts.take k).filter pred).length,
        τ.kMem dstBank t.val = w ((ts.take k).filter pred)[t] ∧
        ∀ j : Fin ar, τ.nMem dstBank (t.val * ar + j.val) = (((ts.take k).filter pred)[t] j).val) →
      ∃ τ' t,
        URAMExec ops (.whileNz 3 body) τ τ' t ∧
        t ≤ C_step * rem + 1 ∧
        τ'.nReg 2 = outTs.length ∧
        (∀ r > 6, τ'.nReg r = σ.nReg r) ∧
        (∀ r > 0, τ'.kReg r = σ.kReg r) ∧
        (∀ b, b ≠ dstBank → τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
        (∀ t : Fin outTs.length,
          τ'.kMem dstBank t.val = w outTs[t] ∧
          ∀ j : Fin ar, τ'.nMem dstBank (t.val * ar + j.val) = (outTs[t] j).val) := by
    intro rem
    induction rem with
    | zero =>
      intro k τ hkr _ _ h2 h3 hrg hkrg hmem hdst
      have hk_eq : k = ts.length := by omega
      subst hk_eq
      have h30 : τ.nReg 3 = 0 := by simp [h3]
      have htake : ts.take ts.length = ts := List.take_length
      refine ⟨τ, 1, .while_false h30, by simp, ?_, hrg, hkrg, hmem, ?_⟩
      · simpa [outTs, htake] using h2
      · have htr : ∀ (l₁ l₂ : List (Fin ar → ℕ+)), l₁ = l₂ →
            (∀ t : Fin l₁.length, τ.kMem dstBank t.val = w l₁[t] ∧
              ∀ j : Fin ar, τ.nMem dstBank (t.val * ar + j.val) = (l₁[t] j).val) →
            (∀ t : Fin l₂.length, τ.kMem dstBank t.val = w l₂[t] ∧
              ∀ j : Fin ar, τ.nMem dstBank (t.val * ar + j.val) = (l₂[t] j).val) := by
          rintro _ _ rfl; exact id
        exact htr _ _ (by simp [outTs, htake]) hdst
    | succ rem ih =>
      intro k τ hkr h0 h1 h2 h3 hrg hkrg hmem hdst
      have hk_lt : k < ts.length := by omega
      have h3_ne : τ.nReg 3 ≠ 0 := by simp [h3, hk_lt]
      let cur := (ts.take k).filter pred
      let d := ts[k]'hk_lt
      have hsrc_mem : τ.nMem srcBank = σ.nMem srcBank := (hmem srcBank hdst_src.symm).1
      have h1_mem : τ.nMem 1 = σ.nMem 1 := (hmem 1 hdst_1.symm).1
      have htups_τ : ∀ j : Fin ar, τ.nMem srcBank (k * ar + j.val) = (d j).val := fun j => by
        rw [hsrc_mem]; exact (htups ⟨k, hk_lt⟩).2 j
      rcases eqCheckProg_exec ops srcBank ar eqPairs h0 htups_τ with
        ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hfr₁, h4₁⟩
      have h0₁ : τ₁.nReg 0 = k :=
        (hfr₁ 0 (by omega) (by omega) (by omega) (by omega)).trans h0
      have htups_τ₁ : ∀ j : Fin ar, τ₁.nMem srcBank (k * ar + j.val) = (d j).val := fun j => by
        rw [hnm₁]; exact htups_τ j
      rcases ineqCheckProg_exec ops srcBank ar ineqChecks h0₁ htups_τ₁ with
        ⟨τ₂, t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hfr₂, h5₂⟩
      have h2_nm : τ₂.nMem = τ.nMem := hnm₂.trans hnm₁
      have h2_km : τ₂.kMem = τ.kMem := hkm₂.trans hkm₁
      have h2_kr : τ₂.kReg = τ.kReg := hkr₂.trans hkr₁
      have h2_0 : τ₂.nReg 0 = k := (hfr₂ 0 (by omega) (by omega) (by omega)).trans h0₁
      have h2_1 : τ₂.nReg 1 = ts.length :=
        (hfr₂ 1 (by omega) (by omega) (by omega)).trans
          ((hfr₁ 1 (by omega) (by omega) (by omega) (by omega)).trans h1)
      have h2_2 : τ₂.nReg 2 = cur.length :=
        (hfr₂ 2 (by omega) (by omega) (by omega)).trans
          ((hfr₁ 2 (by omega) (by omega) (by omega) (by omega)).trans h2)
      have h2_4 : τ₂.nReg 4 = if ∀ p ∈ eqPairs, d p.1 = d p.2 then 1 else 0 :=
        (hfr₂ 4 (by omega) (by omega) (by omega)).trans h4₁
      have h2_5 : τ₂.nReg 5 = if ∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2 then 1 else 0 := by
        rw [h5₂, hnm₁, h1_mem]
      have hkeep : ∃ τ₃ t₃,
          URAMExec ops keepStmt τ₂ τ₃ t₃ ∧ t₃ ≤ 2 ∧
          τ₃.nMem = τ.nMem ∧ τ₃.kMem = τ.kMem ∧ τ₃.kReg = τ.kReg ∧
          (∀ r, r ≠ 3 → τ₃.nReg r = τ₂.nReg r) ∧
          τ₃.nReg 3 = if pred d then 1 else 0 := by
        cases hrm : requireMatch with
        | true =>
          let τ₃ := (URAMInstr.nBin .mul 3 4 5).step ops τ₂
          refine ⟨τ₃, 1, by
              dsimp only [keepStmt]; rw [hrm]; simp only [↓reduceIte]
              exact .instr _ _,
            by omega, h2_nm, h2_km, h2_kr,
            fun r hr => by simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            ?_⟩
          simp only [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
            NBinOp.eval_eq,
            h2_4, h2_5, pred, hrm, ↓reduceIte]
          by_cases hA : ∀ p ∈ eqPairs, d p.1 = d p.2
          · by_cases hB : ∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2
            · simp only [ite_eq_left hA, ite_eq_left hB, decide_eq_true hA, decide_eq_true hB,
                Bool.and_true, ↓reduceIte, mul_one]
            · simp only [ite_eq_left hA, ite_eq_right hB, decide_eq_true hA, decide_eq_false hB,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          · by_cases hB : ∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2
            · simp only [ite_eq_right hA, ite_eq_left hB, decide_eq_false hA, decide_eq_true hB,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
            · simp only [ite_eq_right hA, ite_eq_right hB, decide_eq_false hA, decide_eq_false hB,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
        | false =>
          by_cases hA : ∀ p ∈ eqPairs, d p.1 = d p.2
          · have h4ne : τ₂.nReg 4 ≠ 0 := by rw [h2_4, ite_eq_left hA]; decide
            let τ₃ := (URAMInstr.nCopy 3 5).step ops τ₂
            refine ⟨τ₃, 2, by
                dsimp only [keepStmt]; rw [hrm]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact .ifnz_true h4ne (.instr _ _),
              by omega, h2_nm, h2_km, h2_kr,
              fun r hr => by simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne hr],
              ?_⟩
            simp only [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, h2_5,
              pred,
              hrm, Bool.false_eq_true, decide_eq_true hA, Bool.not_true, Bool.false_or]
            by_cases hB : ∀ p ∈ ineqChecks, (d p.1).val ≤ σ.nMem 1 p.2
            · simp only [ite_eq_left hB, decide_eq_true hB, ↓reduceIte]
            · simp only [ite_eq_right hB, decide_eq_false hB, Bool.false_eq_true, ↓reduceIte]
          · have h40 : τ₂.nReg 4 = 0 := by rw [h2_4, ite_eq_right hA]
            let τ₃ := (URAMInstr.nConst 3 1).step ops τ₂
            refine ⟨τ₃, 2, by
                dsimp only [keepStmt]; rw [hrm]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact .ifnz_false h40 (.instr _ _),
              by omega, h2_nm, h2_km, h2_kr,
              fun r hr => by simp [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne hr],
              ?_⟩
            simp only [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, pred, hrm,
              Bool.false_eq_true, ↓reduceIte, decide_eq_false hA, Bool.not_false, Bool.true_or]
      rcases hkeep with ⟨τ₃, t₃, hex₃, ht₃, hnm₃, hkm₃, hkr₃, hfr₃, h3₃⟩
      have htake_succ : (ts.take (k + 1)).filter pred =
          if pred d then cur ++ [d] else cur := by
        rw [List.take_succ_eq_append_getElem hk_lt, List.filter_append, List.filter_cons,
          List.filter_nil]
        cases hp : pred d <;> simp [cur, d]
      have hcopy : ∃ τ₄ t₄,
          URAMExec ops (.ifnz 3 (URAMStmt.seqList [
              copyTupleProg srcBank dstBank ar, .instr (.nConst 6 1), .instr (.nBin .add 2 2 6)
            ]) .skip) τ₃ τ₄ t₄ ∧
          t₄ ≤ 10 * ar + 6 ∧
          τ₄.nReg 0 = k ∧ τ₄.nReg 1 = ts.length ∧
          τ₄.nReg 2 = ((ts.take (k + 1)).filter pred).length ∧
          (∀ r > 6, τ₄.nReg r = σ.nReg r) ∧
          (∀ r > 0, τ₄.kReg r = σ.kReg r) ∧
          (∀ b, b ≠ dstBank → τ₄.nMem b = σ.nMem b ∧ τ₄.kMem b = σ.kMem b) ∧
          (∀ t : Fin ((ts.take (k + 1)).filter pred).length,
            τ₄.kMem dstBank t.val = w ((ts.take (k + 1)).filter pred)[t] ∧
            ∀ j : Fin ar, τ₄.nMem dstBank (t.val * ar + j.val) =
              (((ts.take (k + 1)).filter pred)[t] j).val) := by
        have h3_0 : τ₃.nReg 0 = k := (hfr₃ 0 (by omega)).trans h2_0
        have h3_1 : τ₃.nReg 1 = ts.length := (hfr₃ 1 (by omega)).trans h2_1
        have h3_2 : τ₃.nReg 2 = cur.length := (hfr₃ 2 (by omega)).trans h2_2
        have h3_rg : ∀ r > 6, τ₃.nReg r = σ.nReg r := fun r hr =>
          (hfr₃ r (by omega)).trans ((hfr₂ r (by omega) (by omega) (by omega)).trans
            ((hfr₁ r (by omega) (by omega) (by omega) (by omega)).trans (hrg r hr)))
        cases hpd : pred d with
        | false =>
          have h30 : τ₃.nReg 3 = 0 := by simp [h3₃, hpd]
          refine ⟨τ₃, 1, .ifnz_false h30 (.skip _), by omega, h3_0, h3_1,
            by rw [htake_succ, hpd]; simpa using h3_2, h3_rg,
            fun r hr => by rw [hkr₃]; exact hkrg r hr,
            fun b hb => by rw [hnm₃, hkm₃]; exact hmem b hb, ?_⟩
          have htr : ∀ (l₁ l₂ : List (Fin ar → ℕ+)), l₁ = l₂ →
              (∀ t : Fin l₁.length, τ₃.kMem dstBank t.val = w l₁[t] ∧
                ∀ j : Fin ar, τ₃.nMem dstBank (t.val * ar + j.val) = (l₁[t] j).val) →
              (∀ t : Fin l₂.length, τ₃.kMem dstBank t.val = w l₂[t] ∧
                ∀ j : Fin ar, τ₃.nMem dstBank (t.val * ar + j.val) = (l₂[t] j).val) := by
            rintro _ _ rfl; exact id
          exact htr cur _ (by rw [htake_succ, hpd]; rfl) (by simpa [hnm₃, hkm₃] using hdst)
        | true =>
          have h3ne : τ₃.nReg 3 ≠ 0 := by simp [h3₃, hpd]
          rcases copyTupleProg_exec ops srcBank dstBank ar hdst_src h3_0 h3_2 with
            ⟨s_c, t_c, hex_c, ht_c, hfr_c, hkr_c, hne_c, hcopy_n, ho_n, hcopy_k, ho_k⟩
          let s_c1 := (URAMInstr.nConst 6 1).step ops s_c
          let s_c2 := (URAMInstr.nBin .add 2 2 6).step ops s_c1
          refine ⟨s_c2, (t_c + (1 + 1)) + 1,
            .ifnz_true h3ne (.seq hex_c (.seq (.instr _ _) (.instr _ _))), by omega,
            by simp [s_c2, s_c1, URAMInstr.step_eq, URAMState.setNReg_eq,
              hfr_c 0 (by omega) (by omega) (by omega), h3_0],
            by simp [s_c2, s_c1, URAMInstr.step_eq, URAMState.setNReg_eq,
              hfr_c 1 (by omega) (by omega) (by omega), h3_1],
            by rw [htake_succ, hpd]; simp [s_c2, s_c1, URAMInstr.step_eq, URAMState.setNReg_eq,
              NBinOp.eval_eq, hfr_c 2 (by omega) (by omega) (by omega), h3_2],
            fun r hr => by
              simp [s_c2, s_c1, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show r ≠ 2 by omega),
                Function.update_of_ne (show r ≠ 6 by omega),
                hfr_c r (by omega) (by omega) (by omega), h3_rg r hr],
            fun r hr => by
              change s_c.kReg r = σ.kReg r
              rw [hkr_c r (by omega), hkr₃]; exact hkrg r hr,
            fun b hb => ⟨by
                change s_c.nMem b = σ.nMem b
                rw [(hne_c b hb).1, hnm₃]; exact (hmem b hb).1,
              by
                change s_c.kMem b = σ.kMem b
                rw [(hne_c b hb).2, hkm₃]; exact (hmem b hb).2⟩, ?_⟩
          intro t
          have hlen_eq : ((ts.take (k + 1)).filter pred).length = cur.length + 1 := by
            rw [htake_succ, hpd]; simp
          by_cases ht_lt : t.val < cur.length
          · have hget_eq : ((ts.take (k + 1)).filter pred)[t] = cur[t.val]'ht_lt := by
              have h1 : ∀ (l : List (Fin ar → ℕ+)) (h : l = cur ++ [d]) (ht' : t.val < l.length),
                  l[t.val]'ht' = cur[t.val]'ht_lt := by
                rintro _ rfl _; exact List.getElem_append_left ht_lt
              exact h1 _ (by rw [htake_succ, hpd]; rfl) t.isLt
            rw [hget_eq]
            refine ⟨?_, fun j => ?_⟩
            · change s_c.kMem dstBank t.val = _
              rw [ho_k t.val (by omega), hkm₃]
              exact (hdst ⟨t.val, ht_lt⟩).1
            · change s_c.nMem dstBank (t.val * ar + j.val) = _
              rw [ho_n (t.val * ar + j.val) (fun j' => by
                have hjlt : j.val < ar := j.isLt
                have hmul : (t.val + 1) * ar ≤ cur.length * ar :=
                  Nat.mul_le_mul_right ar (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega), hnm₃]
              exact (hdst ⟨t.val, ht_lt⟩).2 j
          · have ht_eq : t.val = cur.length := by omega
            have hget_eq : ((ts.take (k + 1)).filter pred)[t] = d := by
              have h1 : ∀ (l : List (Fin ar → ℕ+)) (h : l = cur ++ [d]) (ht' : t.val < l.length),
                  l[t.val]'ht' = d := by
                rintro _ rfl _; simp [ht_eq]
              exact h1 _ (by rw [htake_succ, hpd]; rfl) t.isLt
            rw [hget_eq]
            refine ⟨?_, fun j => ?_⟩
            · change s_c.kMem dstBank t.val = w d
              rw [ht_eq, hcopy_k, hkm₃, (hmem srcBank hdst_src.symm).2]
              exact (htups ⟨k, hk_lt⟩).1
            · change s_c.nMem dstBank (t.val * ar + j.val) = (d j).val
              rw [ht_eq, hcopy_n j, hnm₃, hsrc_mem]
              exact (htups ⟨k, hk_lt⟩).2 j
      rcases hcopy with ⟨τ₄, t₄, hex₄, ht₄, h4_0, h4_1, h4_2, h4_rg, h4_kr, h4_mem, h4_dst⟩
      let τ₅ := (URAMInstr.nConst 6 1).step ops τ₄
      let τ₆ := (URAMInstr.nBin .add 0 0 6).step ops τ₅
      let τ₇ := (URAMInstr.nBin .lt 3 0 1).step ops τ₆
      have hex_body : URAMExec ops body τ τ₇ (t₁ + (t₂ + (t₃ + (t₄ + (1 + (1 + 1)))))) :=
        .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq hex₄ (.seq (.instr _ _) (.seq (.instr _ _)
          (.instr _ _))))))
      have h7_0 : τ₇.nReg 0 = k + 1 := by
        simp [τ₇, τ₆, τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h4_0]
      have h7_1 : τ₇.nReg 1 = ts.length := by
        simp [τ₇, τ₆, τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, h4_1]
      have h7_2 : τ₇.nReg 2 = ((ts.take (k + 1)).filter pred).length := by
        simp [τ₇, τ₆, τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, h4_2]
      have h7_3 : τ₇.nReg 3 = if k + 1 < ts.length then 1 else 0 := by
        simp [τ₇, τ₆, τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h4_0, h4_1]
      have h7_rg : ∀ r > 6, τ₇.nReg r = σ.nReg r := fun r hr => by
        simp [τ₇, τ₆, τ₅, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 0 by omega),
          Function.update_of_ne (show r ≠ 6 by omega), h4_rg r hr]
      rcases ih (k + 1) τ₇ (by omega) h7_0 h7_1 h7_2 h7_3 h7_rg h4_kr h4_mem h4_dst with
        ⟨τ', t_rest, hex_rest, ht_rest, h2', hrg', hkr', hmem', hdst'⟩
      refine ⟨τ', (t₁ + (t₂ + (t₃ + (t₄ + (1 + (1 + 1)))))) + t_rest + 1,
        .while_true h3_ne hex_body hex_rest, ?_, h2', hrg', hkr', hmem', hdst'⟩
      have hstep : t₁ + (t₂ + (t₃ + (t₄ + (1 + (1 + 1))))) + 1 ≤ C_step := by
        dsimp only [C_step]; omega
      rw [Nat.mul_succ]; omega
  rcases hwhile ts.length 0 s5 (by omega) hs5_0 hs5_1 (by simpa using hs5_2) hs5_3 hs5_rg
      (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun t => nomatch t.isLt) with
    ⟨s6, t_w, hex_w, ht_w, h6_2, h6_rg, h6_kr, h6_mem, h6_dst⟩
  let s7 := (URAMInstr.nConst 6 dstIdx).step ops s6
  let s8 := (URAMInstr.nStore countDstBank 6 2).step ops s7
  refine ⟨s8, 1 + (1 + (1 + (1 + (1 + (t_w + (1 + 1)))))),
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq hex_w (.seq (.instr _ _) (.instr _ _))))))),
    by omega,
    fun r hr => by
      simp [s8, s7, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show r ≠ 6 by omega), h6_rg r hr],
    h6_kr,
    fun b hb1 hb2 => by
      simp [s8, s7, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne hb2, (h6_mem b hb1).1],
    fun b hb1 => (h6_mem b hb1).2,
    fun a ha => by
      simp [s8, s7, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne ha,
        (h6_mem countDstBank hdst_cd.symm).1],
    by simp [s8, s7, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h6_2],
    fun t => ⟨(h6_dst t).1, fun j => by
      simp [s8, s7, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne hdst_cd, (h6_dst t).2 j]⟩⟩

end FilterHelpers

end

end Papers.arxiv_2310_04118
