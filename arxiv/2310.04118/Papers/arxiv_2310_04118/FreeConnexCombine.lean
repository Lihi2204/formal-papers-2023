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

public import Papers.arxiv_2310_04118.FreeConnexFilter

import Mathlib.Tactic.Linarith

/-!
# Unified `ProdBox` Combination for CQ Splitting (`prop:relational-enum-implies-withIneq-enum`)

This module proves `prodBox_combine_spec`, which composes:
1. a linear-time `URAM` database reduction `redProg` writing `redDb db` into shifted banks
   `≥ shiftB`,
2. a `CDoLin` enumeration algorithm for the relational part `Qrel` on `redDb db` (executed in
   shifted registers `≥ L_box.shiftR` and shifted banks `≥ shiftB`), and
3. the constant-delay box odometer `ProdBoxLayout` for the pure-inequality part `Qineq`,

into a `CDoLin` enumeration algorithm for the split query `Q_s` on `redDb db`.
-/

namespace Papers.arxiv_2310_04118

public section

section ProdBoxCombine

variable {K R C R' : Type*} [CommSemiring K] {arity : R → ℕ} {arity' : R' → ℕ}
  [DecidableEq R] [DecidableEq C] [DecidableEq R']
  {Voc : Vocab arity C} {Voc' : Vocab arity' C}

/-- Helper: execute `computeIneqWeightProg` preserving memory and higher registers (`nReg > 6`,
`kReg > 1`), computing `Qineq.ineqWeight db'` into `kReg 0`. -/
private theorem computeIneqWeight_exec_full (ops : URAMOps K) (L' : VocLayout Voc')
    (Qineq : CQ arity' C Voc') (useNatCast : Bool)
    (hnc : useNatCast = true → ops.allowNatCast = true)
    {db' : Database K Voc'} {σ : URAMState K}
    (hbool : useNatCast = false → Qineq.ineqWeight db' = 1)
    (hconsts : ∀ ci : Fin L'.consts.length,
      σ.nMem 1 ci.val =
        (db'.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val) :
    ∃ σ' t,
      URAMExec ops (computeIneqWeightProg L' Qineq useNatCast 0 1 0 1 2) σ σ' t ∧
      t ≤ Qineq.activeBoundVars.length * (6 * Qineq.atoms.length + 5) + 2 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      σ'.kReg 0 = Qineq.ineqWeight db' ∧
      (∀ r > 6, σ'.nReg r = σ.nReg r) ∧
      (∀ r > 1, σ'.kReg r = σ.kReg r) := by
  cases useNatCast with
  | false =>
    let σ' := (URAMInstr.kOne 0).step ops σ
    refine ⟨σ', 1, .instr _ _, by omega, rfl, rfl, ?_, fun _ _ => rfl, fun r hr => ?_⟩
    · simp [σ', URAMInstr.step_eq, URAMState.setKReg_eq, hbool rfl]
    · simp [σ', URAMInstr.step_eq, URAMState.setKReg_eq,
      Function.update_of_ne (show r ≠ 0 by omega)]
  | true =>
    have _ := hnc rfl
    have hcs_over : ∀ y (c : ConstSym C), c ∈ Qineq.ineqConstsOf y → c ∈ Voc'.consts := by
      intro y c hc
      rcases List.mem_filterMap.mp hc with ⟨a, ha, hsome⟩
      cases a with
      | rel _ _ => simp at hsome
      | le z c' =>
        by_cases hzy : z = y
        · subst hzy
          have : c' = c := by simpa using hsome
          subst this; exact Qineq.atoms_overVoc _ ha
        · simp [hzy] at hsome
    have hcs_len : ∀ y, (Qineq.ineqConstsOf y).length ≤ Qineq.atoms.length :=
      fun y => List.length_filterMap_le _ _
    have hloop : ∀ (ys : List Var) (τ : URAMState K) (acc : K),
        τ.nMem = σ.nMem → τ.kMem = σ.kMem → τ.kReg 0 = acc →
        ∃ τ' t,
          URAMExec ops (URAMStmt.seqList (ys.map fun y =>
            URAMStmt.seqList [
              computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf y),
              .instr (.kNatCast 1 0),
              .instr (.kMul 0 0 1)
            ])) τ τ' t ∧
          t ≤ ys.length * (6 * Qineq.atoms.length + 5) ∧
          τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧
          τ'.kReg 0 = acc * (ys.map fun y => ((Qineq.ineqVarMin db' y).val : K)).prod ∧
          (∀ r > 6, τ'.nReg r = τ.nReg r) ∧
          (∀ r > 1, τ'.kReg r = τ.kReg r) := by
      intro ys
      induction ys with
      | nil =>
        intro τ acc hnm hkm hk0
        exact ⟨τ, 0, .skip τ, by simp, hnm, hkm, by simp [hk0],
          fun _ _ => rfl, fun _ _ => rfl⟩
      | cons y rest ih =>
        intro τ acc hnm hkm hk0
        have hc_τ : ∀ ci : Fin L'.consts.length,
            τ.nMem 1 ci.val =
              (db'.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val :=
          fun ci => by rw [hnm]; exact hconsts ci
        rcases computeConstMinProg_exec ops L' (dst := 0) (s0 := 1) (s1 := 2)
            (by omega) (by omega) (by omega) hc_τ (Qineq.ineqConstsOf y) (hcs_over y) with
          ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hdst₁, hrg₁⟩
        let τ₂ := (URAMInstr.kNatCast 1 0).step ops τ₁
        let τ₃ := (URAMInstr.kMul 0 0 1).step ops τ₂
        have hex123 : URAMExec ops (URAMStmt.seqList [
            computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf y),
            .instr (.kNatCast 1 0),
            .instr (.kMul 0 0 1)
          ]) τ τ₃ (t₁ + (1 + 1)) :=
          .seq hex₁ (.seq (.instr _ _) (.instr _ _))
        have hnm₃ : τ₃.nMem = σ.nMem := hnm₁.trans hnm
        have hkm₃ : τ₃.kMem = σ.kMem := hkm₁.trans hkm
        have hrg₃ : ∀ r > 6, τ₃.nReg r = τ.nReg r := fun r hr =>
          hrg₁ r (by omega) (by omega) (by omega)
        have hkr₃ : ∀ r > 1, τ₃.kReg r = τ.kReg r := fun r hr => by
          have h1 : τ₃.kReg r = τ₁.kReg r := by
            simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setKReg_eq,
              Function.update_of_ne (show r ≠ 0 by omega),
              Function.update_of_ne (show r ≠ 1 by omega)]
          rw [h1, hkr₁]
        have hk0₃ : τ₃.kReg 0 = acc * ((Qineq.ineqVarMin db' y).val : K) := by
          have h1 : τ₂.kReg 0 = acc := by
            simp [τ₂, URAMInstr.step_eq, URAMState.setKReg_eq, hkr₁, hk0]
          have h2 : τ₂.kReg 1 = ((Qineq.ineqVarMin db' y).val : K) := by
            simp only [τ₂, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_self, hdst₁]
            rfl
          simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq, h1, h2]
        have ht₁' : t₁ ≤ 6 * Qineq.atoms.length + 2 := by
          have := hcs_len y; omega
        cases rest with
        | nil =>
          refine ⟨τ₃, t₁ + (1 + 1), hex123, by simp; omega, hnm₃, hkm₃, by simp [hk0₃],
            hrg₃, hkr₃⟩
        | cons y₂ rs =>
          rcases ih τ₃ (acc * ((Qineq.ineqVarMin db' y).val : K)) hnm₃ hkm₃ hk0₃ with
            ⟨τ', t₂, hex₂, ht₂, hnm', hkm', hk0', hrg', hkr'⟩
          refine ⟨τ', (t₁ + (1 + 1)) + t₂, ?_, ?_, hnm', hkm', ?_,
            fun r hr => (hrg' r hr).trans (hrg₃ r hr),
            fun r hr => (hkr' r hr).trans (hkr₃ r hr)⟩
          · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
            exact .seq hex123 hex₂
          · simp only [List.length_cons] at ht₂ ⊢; nlinarith
          · simp only [List.map_cons, List.prod_cons] at hk0' ⊢
            rw [hk0', mul_assoc]
    let σ₁ := (URAMInstr.kOne 0).step ops σ
    have hk1 : σ₁.kReg 0 = 1 := by simp [σ₁, URAMInstr.step_eq, URAMState.setKReg_eq]
    rcases hloop Qineq.activeBoundVars σ₁ 1 rfl rfl hk1 with
      ⟨σ', t_l, hex_l, ht_l, hnm', hkm', hk0', hrg', hkr'⟩
    refine ⟨σ', 1 + t_l, .seq (.instr _ _) hex_l, by omega, hnm', hkm', ?_, hrg', fun r hr => ?_⟩
    · rw [hk0', one_mul]; rfl
    · rw [hkr' r hr]
      simp [σ₁, URAMInstr.step_eq, URAMState.setKReg_eq,
        Function.update_of_ne (show r ≠ 0 by omega)]

/-- Helper: fill box bank `B_box` (`nMem B_box j := (Qineq.ineqVarMin db' uncovList[j]).val`
and `kMem B_box 0 := Qineq.ineqWeight db'`), preserving all other banks and higher registers. -/
public theorem fillBox_exec (ops : URAMOps K) (L' : VocLayout Voc') (Qineq : CQ arity' C Voc')
    (uncovList : List Var) (B_box : ℕ) (hB_ne1 : B_box ≠ 1)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    {db' : Database K Voc'} {σ : URAMState K}
    (hbool : useNatCast = false → Qineq.ineqWeight db' = 1)
    (hconsts : ∀ ci : Fin L'.consts.length,
      σ.nMem 1 ci.val =
        (db'.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val) :
    let fillBounds : URAMStmt := URAMStmt.seqList ((List.finRange uncovList.length).map fun j =>
      URAMStmt.seqList [
        computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf uncovList[j]),
        .instr (.nConst 3 j.val),
        .instr (.nStore B_box 3 0)
      ])
    let fillWeight : URAMStmt :=
      .seq (computeIneqWeightProg L' Qineq useNatCast 0 1 0 1 2)
        (.seq (.instr (.nConst 0 0)) (.instr (.kStore B_box 0 0)))
    ∃ σ' t,
      URAMExec ops (.seq fillBounds fillWeight) σ σ' t ∧
      t ≤ uncovList.length * (6 * Qineq.atoms.length + 5) +
          Qineq.activeBoundVars.length * (6 * Qineq.atoms.length + 5) + 10 ∧
      (∀ b, b ≠ B_box → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      (∀ j : Fin uncovList.length,
        σ'.nMem B_box j.val = (Qineq.ineqVarMin db' uncovList[j]).val) ∧
      σ'.kMem B_box 0 = Qineq.ineqWeight db' ∧
      (∀ r > 6, σ'.nReg r = σ.nReg r) ∧
      (∀ r > 1, σ'.kReg r = σ.kReg r) := by
  intro fillBounds fillWeight
  have hcs_over : ∀ x (c : ConstSym C), c ∈ Qineq.ineqConstsOf x → c ∈ Voc'.consts := by
    intro x c hc
    rcases List.mem_filterMap.mp hc with ⟨a, ha, hsome⟩
    cases a with
    | rel _ _ => simp at hsome
    | le z c' =>
      by_cases hzx : z = x
      · subst hzx; have : c' = c := by simpa using hsome
        subst this; exact Qineq.atoms_overVoc _ ha
      · simp [hzx] at hsome
  have hcs_len : ∀ x, (Qineq.ineqConstsOf x).length ≤ Qineq.atoms.length :=
    fun x => List.length_filterMap_le _ _
  have hfb : ∀ (js : List (Fin uncovList.length)), js.Nodup → ∀ τ : URAMState K,
      (∀ b, b ≠ B_box → τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (js.map fun j =>
          URAMStmt.seqList [
            computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf uncovList[j]),
            .instr (.nConst 3 j.val),
            .instr (.nStore B_box 3 0)
          ])) τ τ' t ∧
        t ≤ js.length * (6 * Qineq.atoms.length + 5) ∧
        (∀ b, b ≠ B_box → τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
        (∀ j, j ∉ js → τ'.nMem B_box j.val = τ.nMem B_box j.val) ∧
        (∀ j ∈ js, τ'.nMem B_box j.val = (Qineq.ineqVarMin db' uncovList[j]).val) ∧
        (∀ r > 6, τ'.nReg r = τ.nReg r) ∧
        (∀ r > 1, τ'.kReg r = τ.kReg r) := by
    intro js
    induction js with
    | nil =>
      intro _ τ hmem
      exact ⟨τ, 0, .skip τ, by simp, hmem, fun _ _ => rfl, (fun _ h => nomatch h),
        fun _ _ => rfl, fun _ _ => rfl⟩
    | cons j rest ih =>
      intro hnd τ hmem
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      have hc_τ : ∀ ci : Fin L'.consts.length,
          τ.nMem 1 ci.val =
            (db'.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val :=
        fun ci => by rw [(hmem 1 hB_ne1.symm).1]; exact hconsts ci
      rcases computeConstMinProg_exec ops L' (dst := 0) (s0 := 1) (s1 := 2)
          (by omega) (by omega) (by omega) hc_τ
          (Qineq.ineqConstsOf uncovList[j]) (hcs_over _) with
        ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hdst₁, hrg₁⟩
      let τ₂ := (URAMInstr.nConst 3 j.val).step ops τ₁
      let τ₃ := (URAMInstr.nStore B_box 3 0).step ops τ₂
      have hex123 : URAMExec ops (URAMStmt.seqList [
          computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf uncovList[j]),
          .instr (.nConst 3 j.val),
          .instr (.nStore B_box 3 0)
        ]) τ τ₃ (t₁ + (1 + 1)) :=
        .seq hex₁ (.seq (.instr _ _) (.instr _ _))
      have ht₁' : t₁ ≤ 6 * Qineq.atoms.length + 2 := by
        have := hcs_len uncovList[j]; omega
      have hmem₃ : ∀ b, b ≠ B_box → τ₃.nMem b = σ.nMem b ∧ τ₃.kMem b = σ.kMem b := fun b hb =>
        ⟨by simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              Function.update_of_ne hb, hnm₁, (hmem b hb).1],
         by rw [show τ₃.kMem = τ₁.kMem from rfl, hkm₁]; exact (hmem b hb).2⟩
      have hB_j : τ₃.nMem B_box j.val = (Qineq.ineqVarMin db' uncovList[j]).val := by
        have h2_3 : τ₂.nReg 3 = j.val := by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq]
        have h2_0 : τ₂.nReg 0 = τ₁.nReg 0 := by
          simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq]
        have h3 : τ₃.nMem B_box j.val = τ₂.nReg 0 := by
          simp [τ₃, URAMInstr.step_eq, URAMState.setNMem_eq, h2_3]
        rw [h3, h2_0, hdst₁]; rfl
      have hB_oth : ∀ j' : Fin uncovList.length, j' ≠ j →
          τ₃.nMem B_box j'.val = τ.nMem B_box j'.val := fun j' hne => by
        have hv : j'.val ≠ j.val := fun h => hne (Fin.ext h)
        have h2_3 : τ₂.nReg 3 = j.val := by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq]
        have h1 : τ₃.nMem B_box j'.val = τ₂.nMem B_box j'.val := by
          simp [τ₃, URAMInstr.step_eq, URAMState.setNMem_eq, h2_3, Function.update_of_ne hv]
        rw [h1]; exact congrFun (congrFun hnm₁ B_box) j'.val
      have hrg₃ : ∀ r > 6, τ₃.nReg r = τ.nReg r := fun r hr => by
        have h2 : τ₂.nReg r = τ₁.nReg r := by
          simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show r ≠ 3 by omega)]
        exact h2.trans (hrg₁ r (by omega) (by omega) (by omega))
      have hkr₃ : ∀ r > 1, τ₃.kReg r = τ.kReg r := fun r _ => by
        rw [show τ₃.kReg = τ₁.kReg from rfl, hkr₁]
      cases rest with
      | nil =>
        refine ⟨τ₃, t₁ + (1 + 1), hex123, by simp; omega, hmem₃,
          fun j' hnm => hB_oth j' (fun h => hnm (h ▸ List.mem_singleton_self _)),
          fun j' hjm => by simp only [List.mem_singleton] at hjm; subst hjm; exact hB_j,
          hrg₃, hkr₃⟩
      | cons j₂ rs =>
        rcases ih hnd' τ₃ hmem₃ with ⟨τ', t₂, hex₂, ht₂, hmem', hoth', hspec', hrg', hkr'⟩
        refine ⟨τ', (t₁ + (1 + 1)) + t₂, ?_, ?_, hmem', ?_, ?_,
          fun r hr => (hrg' r hr).trans (hrg₃ r hr),
          fun r hr => (hkr' r hr).trans (hkr₃ r hr)⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex123 hex₂
        · simp only [List.length_cons] at ht₂ ⊢; nlinarith
        · intro j' hnm
          have h1 : j' ≠ j := fun h => hnm (h ▸ List.mem_cons_self)
          have h2 : j' ∉ j₂ :: rs := fun h => hnm (List.mem_cons_of_mem j h)
          rw [hoth' j' h2, hB_oth j' h1]
        · intro j' hjm
          rcases List.mem_cons.mp hjm with rfl | hrest
          · rw [hoth' j' hnot]; exact hB_j
          · exact hspec' j' hrest
  rcases hfb (List.finRange uncovList.length) (List.nodup_finRange _) σ
      (fun _ _ => ⟨rfl, rfl⟩) with
    ⟨σ₁, t₁, hex₁, ht₁, hmem₁, _, hB₁, hrg₁, hkr₁⟩
  rw [List.length_finRange] at ht₁
  have hc₁ : ∀ ci : Fin L'.consts.length,
      σ₁.nMem 1 ci.val =
        (db'.constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val :=
    fun ci => by rw [(hmem₁ 1 hB_ne1.symm).1]; exact hconsts ci
  rcases computeIneqWeight_exec_full ops L' Qineq useNatCast hnc hbool hc₁ with
    ⟨σ₂, t₂, hex₂, ht₂, hnm₂, hkm₂, hk0₂, hrg₂, hkr₂⟩
  let σ₃ := (URAMInstr.nConst 0 0).step ops σ₂
  let σ₄ := (URAMInstr.kStore B_box 0 0).step ops σ₃
  refine ⟨σ₄, t₁ + (t₂ + (1 + 1)),
    .seq hex₁ (.seq hex₂ (.seq (.instr _ _) (.instr _ _))), by omega,
    fun b hb => ⟨by rw [show σ₄.nMem = σ₂.nMem from rfl, hnm₂]; exact (hmem₁ b hb).1,
      by simp [σ₄, σ₃, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setNReg_eq,
           Function.update_of_ne hb, hkm₂, (hmem₁ b hb).2]⟩,
    fun j => by rw [show σ₄.nMem = σ₂.nMem from rfl, hnm₂]; exact hB₁ j (List.mem_finRange j),
    by simp [σ₄, σ₃, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setNReg_eq, hk0₂],
    fun r hr => by
      have h3 : σ₃.nReg r = σ₂.nReg r := by
        simp [σ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show r ≠ 0 by omega)]
      exact h3.trans ((hrg₂ r hr).trans (hrg₁ r hr)),
    fun r hr => (hkr₂ r hr).trans (hkr₁ r hr)⟩

/-- Helper: algebraic correctness (`Nodup` + membership) of the `ProdBox` Cartesian product list
`prodOuts` against `Q_s.ansEnum db'` on an atomically consistent database `db'`. -/
public theorem prodOuts_nodup_mem [NoZeroDivisors K]
    (Q_s Qrel Qineq : CQ arity' C Voc')
    (hrel : IsRelPart Q_s Qrel) (hineq : IsIneqPart Q_s Qineq)
    (uncovList : List Var) (huncov_nd : uncovList.Nodup)
    (huncov_mem : ∀ x, x ∈ uncovList ↔ x ∈ Q_s.freeVars ∧ ¬ Q_s.IsCoveredVar x)
    (L_box : ProdBoxLayout (arity' Qrel.head) uncovList.length (arity' Q_s.head))
    (hmerge_var : ∀ j : Fin (arity' Q_s.head),
      match L_box.mergePos j with
      | .inl i => Qrel.headVars i = Q_s.headVars j
      | .inr i => uncovList[i] = Q_s.headVars j)
    (db' : Database K Voc') (hcons : Q_s.IsAtomConsistent db')
    (outs₁ : List ((Fin (arity' Qrel.head) → ℕ+) × K))
    (hnd₁ : outs₁.Nodup) (hmem₁ : ∀ p, p ∈ outs₁ ↔ p ∈ Qrel.ansEnum db') :
    let b : Fin uncovList.length → ℕ+ := fun j => Qineq.ineqVarMin db' uncovList[j]
    let w : K := Qineq.ineqWeight db'
    let prodOuts : List ((Fin (arity' Q_s.head) → ℕ+) × K) :=
      @ite _ (w = 0) (Classical.propDecidable _) []
        (outs₁.flatMap fun p₁ => (boxList b).map fun t₂ => (L_box.mergeTuple p₁.1 t₂, p₁.2 * w))
    prodOuts.Nodup ∧ ∀ q, q ∈ prodOuts ↔ q ∈ Q_s.ansEnum db' := by
  classical
  intro b w prodOuts
  have hQineq_only : Qineq.HasOnlyIneq := hineq.1
  have huncov_eq_ineqFv : ∀ x, x ∈ uncovList ↔ x ∈ Qineq.freeVars := fun x =>
    (huncov_mem x).trans (hineq.2.1 x).symm
  have hmatch_rel : ∀ t₁ v₁, (t₁, v₁) ∈ Qrel.ansEnum db' →
      TupleMatchesVars t₁ Qrel.headVars := by
    intro t₁ v₁ hmem i₁ i₂ heq
    have hne : Qrel.toFOQuery.evalHead db' t₁ ≠ 0 := by
      rcases hmem with ⟨he, hv⟩; rw [he]; exact hv
    by_contra hne_t
    apply hne
    have hnt : ¬ TupleMatchesVars t₁ Qrel.headVars := fun h => hne_t (h i₁ i₂ heq)
    exact (FOQuery.evalHead_apply Qrel.toFOQuery db' t₁).trans (ite_eq_right hnt)
  have hmatch_s : ∀ d v, (d, v) ∈ Q_s.ansEnum db' → TupleMatchesVars d Q_s.headVars := by
    intro d v hmem j₁ j₂ heq
    have hne : Q_s.toFOQuery.evalHead db' d ≠ 0 := by
      rcases hmem with ⟨he, hv⟩; rw [he]; exact hv
    by_contra hne_d
    apply hne
    have hnt : ¬ TupleMatchesVars d Q_s.headVars := fun h => hne_d (h j₁ j₂ heq)
    exact (FOQuery.evalHead_apply Q_s.toFOQuery db' d).trans (ite_eq_right hnt)
  have hmerge_inj : ∀ {t₁ t₁' : Fin (arity' Qrel.head) → ℕ+} {t₂ t₂' : Fin uncovList.length → ℕ+},
      TupleMatchesVars t₁ Qrel.headVars → TupleMatchesVars t₁' Qrel.headVars →
      L_box.mergeTuple t₁ t₂ = L_box.mergeTuple t₁' t₂' → t₁ = t₁' ∧ t₂ = t₂' := by
    intro t₁ t₁' t₂ t₂' htm htm' hmeq
    constructor
    · funext i
      have hi_fv : Qrel.headVars i ∈ Q_s.freeVars :=
        ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).1
      have hi_cov : Q_s.IsCoveredVar (Qrel.headVars i) :=
        ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hi_fv
      rcases hi_fv with ⟨j, hj⟩
      have hm := hmerge_var j
      have heval := congrFun hmeq j
      cases hmp : L_box.mergePos j with
      | inl i' =>
        rw [hmp] at hm
        simp only [ProdBoxLayout.mergeTuple_apply, hmp] at heval
        have hveq : Qrel.headVars i = Qrel.headVars i' := by rw [← hj, hm]
        rw [htm i i' hveq, heval, htm' i i' hveq]
      | inr k =>
        rw [hmp] at hm; dsimp only at hm
        have hnc : ¬ Q_s.IsCoveredVar uncovList[k] :=
          ((huncov_mem uncovList[k]).mp (List.getElem_mem k.isLt)).2
        rw [hm, hj] at hnc
        exact absurd hi_cov hnc
    · funext k
      have hk_fv : uncovList[k] ∈ Q_s.freeVars :=
        ((huncov_mem _).mp (List.getElem_mem k.isLt)).1
      have hk_nc : ¬ Q_s.IsCoveredVar uncovList[k] :=
        ((huncov_mem _).mp (List.getElem_mem k.isLt)).2
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hk_fv
      rcases hk_fv with ⟨j, hj⟩
      have hm := hmerge_var j
      have heval := congrFun hmeq j
      cases hmp : L_box.mergePos j with
      | inl i =>
        rw [hmp] at hm; dsimp only at hm
        have hcov : Q_s.IsCoveredVar (Qrel.headVars i) :=
          ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
        rw [hm, hj] at hcov
        exact absurd hcov hk_nc
      | inr k' =>
        rw [hmp] at hm; dsimp only at hm
        simp only [ProdBoxLayout.mergeTuple_apply, hmp] at heval
        have hk_eq : k' = k := Fin.ext ((List.Nodup.getElem_inj_iff huncov_nd).mp (hm.trans hj))
        subst hk_eq; exact heval
  have heval_prod : ∀ (d : Fin (arity' Q_s.head) → ℕ+) (t₁ : Fin (arity' Qrel.head) → ℕ+)
      (t₂ : Fin uncovList.length → ℕ+),
      TupleMatchesVars t₁ Qrel.headVars →
      d = L_box.mergeTuple t₁ t₂ →
      Q_s.toFOQuery.evalHead db' d =
        Qrel.toFOQuery.evalHead db' t₁ *
          (if ∀ k : Fin uncovList.length, t₂ k ≤ b k then w else 0) := by
    intro d t₁ t₂ htm₁ hd
    have htm_d : TupleMatchesVars d Q_s.headVars := by
      intro j₁ j₂ hjeq
      rw [hd]
      have hm₁ := hmerge_var j₁; have hm₂ := hmerge_var j₂
      cases hmp₁ : L_box.mergePos j₁ with
      | inl i₁ =>
        rw [hmp₁] at hm₁; dsimp only at hm₁
        cases hmp₂ : L_box.mergePos j₂ with
        | inl i₂ =>
          rw [hmp₂] at hm₂; dsimp only at hm₂
          simp only [ProdBoxLayout.mergeTuple_apply, hmp₁, hmp₂]
          exact htm₁ i₁ i₂ (by rw [hm₁, hjeq, ← hm₂])
        | inr k₂ =>
          rw [hmp₂] at hm₂; dsimp only at hm₂
          have hcov : Q_s.IsCoveredVar (Qrel.headVars i₁) :=
            ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
          have hnc : ¬ Q_s.IsCoveredVar uncovList[k₂] :=
            ((huncov_mem _).mp (List.getElem_mem k₂.isLt)).2
          rw [hm₁, hjeq, ← hm₂] at hcov
          exact absurd hcov hnc
      | inr k₁ =>
        rw [hmp₁] at hm₁; dsimp only at hm₁
        cases hmp₂ : L_box.mergePos j₂ with
        | inl i₂ =>
          rw [hmp₂] at hm₂; dsimp only at hm₂
          have hcov : Q_s.IsCoveredVar (Qrel.headVars i₂) :=
            ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
          have hnc : ¬ Q_s.IsCoveredVar uncovList[k₁] :=
            ((huncov_mem _).mp (List.getElem_mem k₁.isLt)).2
          rw [hm₂, ← hjeq, ← hm₁] at hcov
          exact absurd hcov hnc
        | inr k₂ =>
          rw [hmp₂] at hm₂; dsimp only at hm₂
          have hk_eq : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff huncov_nd).mp
            (show uncovList[k₁] = uncovList[k₂] by rw [hm₁, hjeq, ← hm₂]))
          subst hk_eq; simp [ProdBoxLayout.mergeTuple_apply, hmp₁, hmp₂]
    let ν : Var → ℕ+ := fun x =>
      if h : ∃ j : Fin (arity' Q_s.head), Q_s.headVars j = x then d (Classical.choose h) else 1
    have hν_s : ∀ j : Fin (arity' Q_s.head), ν (Q_s.headVars j) = d j := fun j => by
      have hex : ∃ j', Q_s.headVars j' = Q_s.headVars j := ⟨j, rfl⟩
      simp only [ν, hex, ↓reduceDIte]
      exact htm_d (Classical.choose hex) j (Classical.choose_spec hex)
    have hν_rel : ∀ i : Fin (arity' Qrel.head), ν (Qrel.headVars i) = t₁ i := fun i => by
      have hi_fv : Qrel.headVars i ∈ Q_s.freeVars :=
        ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).1
      have hi_cov : Q_s.IsCoveredVar (Qrel.headVars i) :=
        ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hi_fv
      rcases hi_fv with ⟨j, hj⟩
      rw [← hj, hν_s j, hd]
      have hm := hmerge_var j
      cases hmp : L_box.mergePos j with
      | inl i' =>
        rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp]
        exact htm₁ i' i (hm.trans hj)
      | inr k =>
        rw [hmp] at hm; dsimp only at hm
        have hnc : ¬ Q_s.IsCoveredVar uncovList[k] :=
          ((huncov_mem _).mp (List.getElem_mem k.isLt)).2
        rw [hm, hj] at hnc; exact absurd hi_cov hnc
    have hν_uncov : ∀ k : Fin uncovList.length, ν uncovList[k] = t₂ k := fun k => by
      have hk_fv : uncovList[k] ∈ Q_s.freeVars :=
        ((huncov_mem _).mp (List.getElem_mem k.isLt)).1
      have hk_nc : ¬ Q_s.IsCoveredVar uncovList[k] :=
        ((huncov_mem _).mp (List.getElem_mem k.isLt)).2
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hk_fv
      rcases hk_fv with ⟨j, hj⟩
      rw [← hj, hν_s j, hd]
      have hm := hmerge_var j
      cases hmp : L_box.mergePos j with
      | inl i =>
        rw [hmp] at hm; dsimp only at hm
        have hcov : Q_s.IsCoveredVar (Qrel.headVars i) :=
          ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).2
        rw [hm, hj] at hcov; exact absurd hcov hk_nc
      | inr k' =>
        rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp]
        have hk_eq : k' = k := Fin.ext ((List.Nodup.getElem_inj_iff huncov_nd).mp (hm.trans hj))
        subst hk_eq; rfl
    have hev_s : Q_s.toFOQuery.evalHead db' d = Q_s.bodyFormula.eval db' ν := by
      refine (FOQuery.evalHead_apply Q_s.toFOQuery db' d).trans ((ite_eq_left htm_d).trans ?_)
      apply FOFormula.eval_congr db'
      intro x hx
      have hx' : x ∈ Q_s.freeVars := by
        have h := Q_s.toFOQuery.headVars_eq_freeVars
        change x ∈ Q_s.toFOQuery.body.freeVars at hx
        rw [← h] at hx
        exact hx
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hx'
      rcases hx' with ⟨j, rfl⟩
      rw [hν_s j]
      change valuationOfTuple Q_s.headVars d (Q_s.headVars j) = d j
      rw [valuationOfTuple_eq]
      have hex : ∃ j', Q_s.headVars j' = Q_s.headVars j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact htm_d _ _ (Classical.choose_spec hex)
    have hev_rel : Qrel.toFOQuery.evalHead db' t₁ = Qrel.bodyFormula.eval db' ν := by
      refine (FOQuery.evalHead_apply Qrel.toFOQuery db' t₁).trans ((ite_eq_left htm₁).trans ?_)
      apply FOFormula.eval_congr db'
      intro x hx
      have hx' : x ∈ Qrel.freeVars := by
        have h := Qrel.toFOQuery.headVars_eq_freeVars
        change x ∈ Qrel.toFOQuery.body.freeVars at hx
        rw [← h] at hx
        exact hx
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hx'
      rcases hx' with ⟨i, rfl⟩
      rw [hν_rel i]
      change valuationOfTuple Qrel.headVars t₁ (Qrel.headVars i) = t₁ i
      rw [valuationOfTuple_eq]
      have hex : ∃ i', Qrel.headVars i' = Qrel.headVars i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact htm₁ _ _ (Classical.choose_spec hex)
    rw [hev_s, claim_cq_is_cart_prod_on_consistent_db Q_s Qrel Qineq hrel hineq db' hcons ν,
      ← hev_rel, Qineq.eval_hasOnlyIneq hQineq_only db' ν]
    congr 1
    have hcond : (∀ x ∈ Qineq.freeVars, ν x ≤ Qineq.ineqVarMin db' x) ↔
        (∀ k : Fin uncovList.length, t₂ k ≤ b k) := by
      constructor
      · intro h k
        rw [← hν_uncov k]
        exact h uncovList[k] ((huncov_eq_ineqFv _).mp (List.getElem_mem k.isLt))
      · intro h x hx
        have hx' := (huncov_eq_ineqFv x).mpr hx
        rcases List.getElem_of_mem hx' with ⟨k, hk, rfl⟩
        have h1 : ν uncovList[k] = t₂ ⟨k, hk⟩ := hν_uncov ⟨k, hk⟩
        rw [h1]; exact h ⟨k, hk⟩
    simp only [hcond]; rfl
  have hex_i : ∀ i : Fin (arity' Qrel.head), ∃ j : Fin (arity' Q_s.head),
      Q_s.headVars j = Qrel.headVars i := fun i => by
    have hm : Qrel.headVars i ∈ Q_s.freeVars := ((hrel.2 _).mp (by simp [CQ.freeVars_eq])).1
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  have hex_k : ∀ k : Fin uncovList.length, ∃ j : Fin (arity' Q_s.head),
      Q_s.headVars j = uncovList[k] := fun k => by
    have hm : uncovList[k] ∈ Q_s.freeVars := ((huncov_mem _).mp (List.getElem_mem k.isLt)).1
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  by_cases hw0 : w = 0
  · refine ⟨by simp [prodOuts, hw0], fun ⟨d, v⟩ => ?_⟩
    simp only [prodOuts, hw0, ↓reduceIte, List.not_mem_nil, false_iff]
    intro hmem
    have htm_d := hmatch_s d v hmem
    let t₁ : Fin (arity' Qrel.head) → ℕ+ := fun i => d (Classical.choose (hex_i i))
    let t₂ : Fin uncovList.length → ℕ+ := fun k => d (Classical.choose (hex_k k))
    have htm₁ : TupleMatchesVars t₁ Qrel.headVars := fun i₁ i₂ heq =>
      htm_d _ _ ((Classical.choose_spec (hex_i i₁)).trans (heq.trans
        (Classical.choose_spec (hex_i i₂)).symm))
    have hd_eq : d = L_box.mergeTuple t₁ t₂ := by
      funext j
      have hm := hmerge_var j
      cases hmp : L_box.mergePos j with
      | inl i =>
        rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp, t₁]
        exact htm_d _ _ (hm.symm.trans (Classical.choose_spec (hex_i i)).symm)
      | inr k =>
        rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp, t₂]
        exact htm_d _ _ (hm.symm.trans (Classical.choose_spec (hex_k k)).symm)
    rcases hmem with ⟨heval, hv⟩
    rw [heval_prod d t₁ t₂ htm₁ hd_eq, hw0] at heval
    simp at heval; exact hv heval.symm
  · refine ⟨?_, fun ⟨d, v⟩ => ?_⟩
    · simp only [prodOuts, hw0, ↓reduceIte]
      rw [List.nodup_flatMap]
      refine ⟨fun p₁ hp₁ => ?_, ?_⟩
      · refine (boxList_nodup b).map fun t₂ t₂' heq => ?_
        have htm₁ := hmatch_rel p₁.1 p₁.2 ((hmem₁ p₁).mp hp₁)
        exact (hmerge_inj htm₁ htm₁ (Prod.mk.inj heq).1).2
      · refine hnd₁.imp_of_mem fun {p₁ p₁'} hp₁ hp₁' hne q hq₁ hq₂ => ?_
        rcases List.mem_map.mp hq₁ with ⟨t₂, _, rfl⟩
        rcases List.mem_map.mp hq₂ with ⟨t₂', _, heq⟩
        have htm₁ := hmatch_rel p₁.1 p₁.2 ((hmem₁ p₁).mp hp₁)
        have htm₁' := hmatch_rel p₁'.1 p₁'.2 ((hmem₁ p₁').mp hp₁')
        have ht1_eq : p₁.1 = p₁'.1 := (hmerge_inj htm₁' htm₁ (Prod.mk.inj heq).1).1.symm
        have hv1_eq : p₁.2 = p₁'.2 := by
          have hm1 := (hmem₁ p₁).mp hp₁
          have hm1' := (hmem₁ p₁').mp hp₁'
          rw [← hm1.1, ← hm1'.1, ht1_eq]
        exact hne (Prod.ext ht1_eq hv1_eq)
    · simp only [prodOuts, hw0, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨t₁, v₁⟩, hp₁, t₂, ht₂, rfl, rfl⟩
        have h1 := (hmem₁ (t₁, v₁)).mp hp₁
        have htm₁ := hmatch_rel t₁ v₁ h1
        have hbox : ∀ k : Fin uncovList.length, t₂ k ≤ b k :=
          fun k => (mem_boxList_iff b t₂).mp ht₂ k
        refine ⟨?_, mul_ne_zero h1.2 hw0⟩
        rw [heval_prod _ t₁ t₂ htm₁ rfl, ite_eq_left hbox, h1.1]
      · intro hmem
        have htm_d := hmatch_s d v hmem
        let t₁ : Fin (arity' Qrel.head) → ℕ+ := fun i => d (Classical.choose (hex_i i))
        let t₂ : Fin uncovList.length → ℕ+ := fun k => d (Classical.choose (hex_k k))
        have htm₁ : TupleMatchesVars t₁ Qrel.headVars := fun i₁ i₂ heq =>
          htm_d _ _ ((Classical.choose_spec (hex_i i₁)).trans (heq.trans
            (Classical.choose_spec (hex_i i₂)).symm))
        have hd_eq : d = L_box.mergeTuple t₁ t₂ := by
          funext j
          have hm := hmerge_var j
          cases hmp : L_box.mergePos j with
          | inl i =>
            rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp, t₁]
            exact htm_d _ _ (hm.symm.trans (Classical.choose_spec (hex_i i)).symm)
          | inr k =>
            rw [hmp] at hm; dsimp only at hm; simp only [ProdBoxLayout.mergeTuple_apply, hmp, t₂]
            exact htm_d _ _ (hm.symm.trans (Classical.choose_spec (hex_k k)).symm)
        rcases hmem with ⟨heval, hv⟩
        rw [heval_prod d t₁ t₂ htm₁ hd_eq] at heval
        by_cases hbox : ∀ k : Fin uncovList.length, t₂ k ≤ b k
        · rw [ite_eq_left hbox] at heval
          have hv1_ne : Qrel.toFOQuery.evalHead db' t₁ ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at heval; exact hv heval.symm
          exact ⟨(t₁, Qrel.toFOQuery.evalHead db' t₁),
            (hmem₁ _).mpr ⟨rfl, hv1_ne⟩,
            t₂, (mem_boxList_iff b t₂).mpr (fun k => hbox k), hd_eq.symm, heval⟩
        · rw [ite_eq_right hbox, mul_zero] at heval
          exact absurd heval.symm hv

/-- **Unified `ProdBox` Combination Theorem**: given a linear-time database reduction `redProg`
writing `redDb db` into banks `≥ shiftB := 10 + L.rels.length + 1`, and a `CDoLin` enumerator for
`Qrel` on `L'`, builds a `CDoLin` enumerator for `Q_s` evaluating on `redDb db`. -/
public theorem prodBox_combine_spec [NoZeroDivisors K]
    (ops : URAMOps K) (L : VocLayout Voc) (L' : VocLayout Voc')
    (hconsts_eq : L'.consts = L.consts)
    (Q_s Qrel Qineq : CQ arity' C Voc')
    (hrel : IsRelPart Q_s Qrel) (hineq : IsIneqPart Q_s Qineq)
    (hrel_cdolin : CQEvalInCDOLIN ops L' Qrel)
    (redDb : Database K Voc → Database K Voc')
    (hred_consts : ∀ db c (hc : c ∈ Voc.consts) (hc' : c ∈ Voc'.consts),
      (redDb db).constVal c hc' = db.constVal c hc)
    (hred_cons : ∀ db, Q_s.IsAtomConsistent (redDb db))
    {M_sz C_red : ℕ}
    (hred_size : ∀ db, (redDb db).size ≤ M_sz * (db.size + 1))
    (redProg : URAMStmt) (hred_valid : redProg.Valid ops)
    (hred_exec : ∀ (db : Database K Voc) (σ : URAMState K),
      (∀ ci : Fin L.consts.length,
        σ.nMem 1 ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
      (∀ ri : Fin L.rels.length,
        let r := L.rels[ri]
        let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
        ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
          σ.nMem 2 ri.val = ts.length ∧
          ∀ t : Fin ts.length,
            σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
            ∀ j : Fin (arity r), σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val) →
      (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
      (∀ r > 6, σ.nReg r = 0) → (∀ r > 1, σ.kReg r = 0) →
      let shiftB := 10 + L.rels.length + 1
      ∃ σ' t,
        URAMExec ops redProg σ σ' t ∧
        t ≤ C_red * (db.size + 1) ∧
        (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
        (∀ r > 6, σ'.nReg r = 0) ∧ (∀ r > 1, σ'.kReg r = 0) ∧
        (∀ b ≥ 10 + L'.rels.length, ∀ a,
          σ'.nMem (b + shiftB) a = 0 ∧ σ'.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L'.consts.length, σ'.nMem (1 + shiftB) ci.val =
          ((redDb db).constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val) ∧
        (∀ ri : Fin L'.rels.length,
          let s := L'.rels[ri]
          let hs : s ∈ Voc'.rels := (L'.rels_mem s).mp (List.getElem_mem _)
          ∃ ts : List (Fin (arity' s) → ℕ+), ts.Nodup ∧
            (∀ d, d ∈ ts ↔ (redDb db).relVal s hs d ≠ 0) ∧
            σ'.nMem (2 + shiftB) ri.val = ts.length ∧
            ∀ t : Fin ts.length,
              σ'.kMem ((10 + ri.val) + shiftB) t.val = (redDb db).relVal s hs ts[t] ∧
              ∀ j : Fin (arity' s),
                σ'.nMem ((10 + ri.val) + shiftB) (t.val * arity' s + j.val) = (ts[t] j).val))
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false → ∀ db : Database K Voc, Qineq.ineqWeight (redDb db) = 1) :
    CDOLIN ops (Database.sparseEncoding L) (fun db => Q_s.ansEnum (redDb db)) := by
  classical
  rcases hrel_cdolin with ⟨A₁, C_p1, C_d1, hA₁⟩
  let shiftB := 10 + L.rels.length + 1
  let B_box := 10 + L.rels.length
  let uncovList : List Var := varList (Q_s.freeVars.filter fun x => ¬ Q_s.IsCoveredVar x)
  have huncov_nd : uncovList.Nodup := varList_nodup _
  have huncov_mem : ∀ x, x ∈ uncovList ↔ x ∈ Q_s.freeVars ∧ ¬ Q_s.IsCoveredVar x := fun x => by
    simp [uncovList, mem_varList]
  have hmerge_ex : ∀ j : Fin (arity' Q_s.head),
      ∃ m : Fin (arity' Qrel.head) ⊕ Fin uncovList.length,
        match m with
        | .inl i => Qrel.headVars i = Q_s.headVars j
        | .inr k => uncovList[k] = Q_s.headVars j := fun j => by
    have hj_fv : Q_s.headVars j ∈ Q_s.freeVars := by simp [CQ.freeVars_eq]
    by_cases hcov : Q_s.IsCoveredVar (Q_s.headVars j)
    · have hm : Q_s.headVars j ∈ Qrel.freeVars := (hrel.2 _).mpr ⟨hj_fv, hcov⟩
      simp only [CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨i, hi⟩; exact ⟨.inl i, hi⟩
    · have hm : Q_s.headVars j ∈ uncovList := (huncov_mem _).mpr ⟨hj_fv, hcov⟩
      exact ⟨.inr ⟨uncovList.idxOf (Q_s.headVars j), List.idxOf_lt_length_of_mem hm⟩,
        List.getElem_idxOf _⟩
  let L_box : ProdBoxLayout (arity' Qrel.head) uncovList.length (arity' Q_s.head) :=
    { B_box := B_box
      mergePos := fun j => Classical.choose (hmerge_ex j) }
  have hmerge_var : ∀ j : Fin (arity' Q_s.head),
      match L_box.mergePos j with
      | .inl i => Qrel.headVars i = Q_s.headVars j
      | .inr k => uncovList[k] = Q_s.headVars j := fun j => Classical.choose_spec (hmerge_ex j)
  let fillBounds : URAMStmt := URAMStmt.seqList ((List.finRange uncovList.length).map fun j =>
    URAMStmt.seqList [
      computeConstMinProg L' 0 1 2 (Qineq.ineqConstsOf uncovList[j]),
      .instr (.nConst 3 j.val),
      .instr (.nStore B_box 3 0)
    ])
  let fillWeight : URAMStmt :=
    .seq (computeIneqWeightProg L' Qineq useNatCast 0 1 0 1 2)
      (.seq (.instr (.nConst 0 0)) (.instr (.kStore B_box 0 0)))
  let A : URAMEnumAlg ops (arity' Q_s.head) :=
    { preproc := .seq redProg
        (.seq (.seq fillBounds fillWeight)
          (.seq clearRegsProg
            (.seq (A₁.preproc.shift L_box.shiftR shiftB)
              (L_box.initProg A₁.next A₁.doneReg A₁.outRegs A₁.outKReg shiftB))))
      next := L_box.nextProg A₁.next A₁.doneReg A₁.outRegs A₁.outKReg shiftB
      doneReg := L_box.doneReg
      outRegs := L_box.outReg
      outKReg := L_box.outKReg
      preproc_valid := ⟨hred_valid,
        ⟨URAMStmt.seqList_valid ops fun s hs => by
            rcases List.mem_map.mp hs with ⟨j, _, rfl⟩
            exact ⟨computeConstMinProg_valid ops L' _ _ _ _, trivial, trivial⟩,
          ⟨computeIneqWeightProg_valid ops L' Qineq useNatCast hnc _ _ _ _ _, trivial, trivial⟩⟩,
        clearRegsProg_valid ops,
        URAMStmt.shift_valid L_box.shiftR shiftB A₁.preproc_valid,
        L_box.initProg_valid ops A₁.next_valid A₁.doneReg A₁.outRegs A₁.outKReg shiftB⟩
      next_valid := L_box.nextProg_valid ops A₁.next_valid A₁.doneReg A₁.outRegs A₁.outKReg shiftB }
  let C_fill := uncovList.length * (6 * Qineq.atoms.length + 5) +
    Qineq.activeBoundVars.length * (6 * Qineq.atoms.length + 5) + 10
  let C_d := C_d1 + arity' Q_s.head + arity' Qrel.head + 10 * uncovList.length + 12
  let C_p := C_red + C_fill + 9 + C_p1 * (M_sz + 1) +
    (2 * C_d1 + arity' Qrel.head + uncovList.length + 10)
  refine ⟨A, C_p, C_d, fun db σ_in hEnc => ?_⟩
  rcases hEnc with ⟨hnr_in, hkr_in, hhi_in, hconsts_in, hrels_in⟩
  rcases hred_exec db σ_in hconsts_in hrels_in hhi_in
      (fun r _ => hnr_in r) (fun r _ => hkr_in r) with
    ⟨σ₁, t_red, hex_red, ht_red, hlt₁, hrg₁, hkr₁, hhi₁, hc₁, hrels₁⟩
  have hconsts_σ₁ : ∀ ci : Fin L'.consts.length,
      σ₁.nMem 1 ci.val =
        ((redDb db).constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val := by
    intro ci
    rw [(hlt₁ 1 (by omega)).1]
    have hlt_c : ci.val < L.consts.length := by rw [← hconsts_eq]; exact ci.isLt
    have hget_c : L'.consts[ci] = L.consts[ci.val]'hlt_c := by
      have : ∀ (l₁ l₂ : List (ConstSym C)) (h : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length)
          (hk₂ : k < l₂.length), l₁[k]'hk₁ = l₂[k]'hk₂ := by
        rintro _ _ rfl _ _ _; rfl
      exact this L'.consts L.consts hconsts_eq ci.val ci.isLt hlt_c
    have hc_orig : L'.consts[ci] ∈ Voc.consts := by
      rw [hget_c]; exact (L.consts_mem _).mp (List.getElem_mem hlt_c)
    have hval_eq : (redDb db).constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _)) =
        db.constVal L'.consts[ci] hc_orig := hred_consts db _ hc_orig _
    rw [hval_eq]
    have h1 := hconsts_in ⟨ci.val, hlt_c⟩
    simpa [hget_c] using h1
  rcases fillBox_exec ops L' Qineq uncovList B_box (by omega) useNatCast hnc
      (fun hf => hbool hf db) hconsts_σ₁ with
    ⟨σ₂, t_fill, hex_fill, ht_fill, hmem₂, hB₂, hW₂, hrg₂, hkr₂⟩
  rcases clearRegsProg_exec ops σ₂ (fun r hr => (hrg₂ r hr).trans (hrg₁ r hr))
      (fun r hr => (hkr₂ r hr).trans (hkr₁ r hr)) with
    ⟨σ₃, hex_clr, hnm₃, hkm₃, hnr₃, hkr₃⟩
  let τ_in : URAMState K := σ₃.shiftedView L_box.shiftR shiftB
  have hEnc_red : (Database.sparseEncoding L').Encodes (redDb db) τ_in := by
    refine ⟨fun r => hnr₃ _, fun r => hkr₃ _, fun b hb a => ?_, fun ci => ?_, fun ri => ?_⟩
    · simp only [τ_in, URAMState.shiftedView_eq, hnm₃, hkm₃]
      have hne_B : b + shiftB ≠ B_box := by omega
      rw [(hmem₂ (b + shiftB) hne_B).1, (hmem₂ (b + shiftB) hne_B).2]
      exact hhi₁ b hb a
    · simp only [τ_in, URAMState.shiftedView_eq, hnm₃]
      rw [(hmem₂ (1 + shiftB) (by omega)).1]
      exact hc₁ ci
    · simp only [τ_in, URAMState.shiftedView_eq, hnm₃, hkm₃]
      rcases hrels₁ ri with ⟨ts, hnd, hmem, hlen, htups⟩
      refine ⟨ts, hnd, hmem, by rw [(hmem₂ (2 + shiftB) (by omega)).1]; exact hlen,
        fun t => ⟨by rw [(hmem₂ ((10 + ri.val) + shiftB) (by omega)).2]; exact (htups t).1,
          fun j => by rw [(hmem₂ ((10 + ri.val) + shiftB) (by omega)).1]; exact (htups t).2 j⟩⟩
  rcases hA₁ (redDb db) τ_in hEnc_red with ⟨τ₀, t_p1, outs₁, hex_p1, ht_p1, htr₁, hnd₁, hmem₁⟩
  have hsplice_eq : σ₃.spliceShift L_box.shiftR shiftB τ_in = σ₃ := by
    ext r <;> simp only [τ_in, URAMState.spliceShift_eq, URAMState.shiftedView_eq] <;>
      split_ifs <;> first | rfl | (congr 1; omega)
  have hex_p1_sh : URAMExec ops (A₁.preproc.shift L_box.shiftR shiftB)
      σ₃ (σ₃.spliceShift L_box.shiftR shiftB τ₀) t_p1 := by
    have h := hex_p1.shift L_box.shiftR shiftB σ₃
    rwa [hsplice_eq] at h
  have hB₃ : ∀ j : Fin uncovList.length,
      σ₃.nMem L_box.B_box j.val = (Qineq.ineqVarMin (redDb db) uncovList[j]).val := fun j => by
    rw [hnm₃]; exact hB₂ j
  have hW₃ : σ₃.kMem L_box.B_box 0 = Qineq.ineqWeight (redDb db) := by
    rw [hkm₃]; exact hW₂
  rcases L_box.prodBox_spec ops
      (show L_box.B_box < shiftB by dsimp only [L_box, B_box, shiftB]; omega) htr₁ hB₃ hW₃ with
    ⟨σ_init, t_init, hex_init, ht_init, htr_prod⟩
  rcases prodOuts_nodup_mem Q_s Qrel Qineq hrel hineq uncovList huncov_nd huncov_mem L_box
      hmerge_var (redDb db) (hred_cons db) outs₁ hnd₁ hmem₁ with ⟨hprod_nd, hprod_mem⟩
  refine ⟨σ_init, t_red + (t_fill + (9 + (t_p1 + t_init))), _,
    .seq hex_red (.seq hex_fill (.seq hex_clr (.seq hex_p1_sh hex_init))),
    ?_, htr_prod.mono (by dsimp only [C_d]; omega),
    hprod_nd, hprod_mem⟩
  have hsz := hred_size db
  have ht_p1' : t_p1 ≤ C_p1 * (M_sz + 1) * (db.size + 1) := by
    calc t_p1 ≤ C_p1 * ((redDb db).size + 1) := ht_p1
      _ ≤ C_p1 * (M_sz * (db.size + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ C_p1 * ((M_sz + 1) * (db.size + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = C_p1 * (M_sz + 1) * (db.size + 1) := (Nat.mul_assoc ..).symm
  have hC_fill' : t_fill ≤ C_fill := ht_fill
  have ht_init' : t_init ≤ 2 * C_d1 + arity' Qrel.head + uncovList.length + 10 := by
    dsimp only at ht_init; omega
  change t_red + (t_fill + (9 + (t_p1 + t_init))) ≤ C_p * (db.size + 1)
  dsimp only [C_p, C_fill] at hC_fill' ⊢
  nlinarith

end ProdBoxCombine

end

end Papers.arxiv_2310_04118
