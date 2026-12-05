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

public import Papers.arxiv_2310_04118.QHierarchicalCombine

import Mathlib.Tactic.Linarith

/-!
# Dynamic `ProdBox` Combination & Unconditional q-Hierarchical CQ Upper Bound

Proves `prodBox_dyn_combine_spec` and the unconditional q-hierarchical CQ maintainability theorems
`theo_q_hierarchical_upper_bound_covered`, `theo_q_hierarchical_upper_bound`, and their
`BoolSemiring` variants.
-/

namespace Papers.arxiv_2310_04118

public section

section DynCombine

variable {K R C R' : Type*} [CommSemiring K] {arity : R → ℕ} {arity' : R' → ℕ}
  [DecidableEq R] [DecidableEq C] [DecidableEq R']
  {Voc : Vocab arity C} {Voc' : Vocab arity' C}

public theorem prodBox_dyn_combine_spec [NoZeroDivisors K]
    (ops : URAMOps K) (L : VocLayout Voc) (L' : VocLayout Voc')
    (hconsts_eq : L'.consts = L.consts)
    {maxRelAr maxRelAr' : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (hmax' : ∀ r ∈ Voc'.rels, arity' r ≤ maxRelAr')
    (Q_s Qrel Qineq : CQ arity' C Voc')
    (hrel : IsRelPart Q_s Qrel) (hineq : IsIneqPart Q_s Qineq)
    (hrel_maint : CQMaintainable ops L' maxRelAr' hmax' Qrel)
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
    (rules : List (UpdFwdRule Voc Voc'))
    (hrules_eq : ∀ db u,
      rules.foldl (fun acc rule => rule.applyTo db acc u) (redDb db) = redDb (db.applyUpdate u))
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false → ∀ db : Database K Voc, Qineq.ineqWeight (redDb db) = 1) :
    DynEvalClass ops L maxRelAr hmax (fun _ => True) (fun _ => True)
      (fun db => Q_s.ansEnum (redDb db)) (fun n => n) (fun _ => 1) (fun _ => 1) := by
  classical
  let pad := 2 + maxRelAr + 10
  rcases hrel_maint with ⟨A₀, C_p1, C_u1, C_d1, Inv₀, hp₀, hu₀, he₀, hpres₀⟩
  let A₁ : URAMDynAlg ops (arity' Qrel.head) maxRelAr' :=
    { preproc := A₀.preproc.shift pad 0
      update := A₀.update.shift pad 0
      enumInit := A₀.enumInit.shift pad 0
      enumNext := A₀.enumNext.shift pad 0
      preproc_valid := URAMStmt.shift_valid pad 0 A₀.preproc_valid
      update_valid := URAMStmt.shift_valid pad 0 A₀.update_valid
      enumInit_valid := URAMStmt.shift_valid pad 0 A₀.enumInit_valid
      enumNext_valid := URAMStmt.shift_valid pad 0 A₀.enumNext_valid
      updKindReg := A₀.updKindReg + pad
      updRelReg := A₀.updRelReg + pad
      updArgRegs := fun j => A₀.updArgRegs j + pad
      updKReg := A₀.updKReg + pad
      doneReg := A₀.doneReg + pad
      outRegs := fun j => A₀.outRegs j + pad
      outKReg := A₀.outKReg + pad }
  let Inv₁ : Database K Voc' → URAMState K → Prop := fun db' τ => Inv₀ db' (τ.shiftedView pad 0)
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
    { B_box := B_box, mergePos := fun j => Classical.choose (hmerge_ex j) }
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
  let s0 := 2 + maxRelAr
  let s1 := 2 + maxRelAr + 1
  let s2 := 2 + maxRelAr + 2
  let res := 2 + maxRelAr + 3
  let rflag := 2 + maxRelAr + 4
  let ruleStep : UpdFwdRule Voc Voc' → URAMStmt := fun rule =>
    URAMStmt.seqList [
      .instr (.nConst rflag (L.rels.idxOf rule.srcRel)),
      .instr (.nBin .eq rflag 1 rflag),
      .ifnz rflag
        (.seq (updFilterCheckProg L rule s0 s1 s2 res)
          (.ifnz res
            (.seq (loadUpdIntoProg L' hmax' rule.dstRel rule.dstMem
                A₁.updKindReg A₁.updRelReg A₁.updArgRegs A₁.updKReg L_box.shiftR)
              (A₁.update.shift L_box.shiftR shiftB))
            .skip))
        .skip
    ]
  let A : URAMDynAlg ops (arity' Q_s.head) maxRelAr :=
    { preproc := .seq redProg
        (.seq (.seq fillBounds fillWeight)
          (.seq clearRegsProg (A₁.preproc.shift L_box.shiftR shiftB)))
      update := URAMStmt.seqList (rules.map ruleStep)
      enumInit := .seq (A₁.enumInit.shift L_box.shiftR shiftB)
        (L_box.initProg A₁.enumNext A₁.doneReg A₁.outRegs A₁.outKReg shiftB)
      enumNext := L_box.nextProg A₁.enumNext A₁.doneReg A₁.outRegs A₁.outKReg shiftB
      preproc_valid := ⟨hred_valid,
        ⟨URAMStmt.seqList_valid ops fun s hs => by
            rcases List.mem_map.mp hs with ⟨j, _, rfl⟩
            exact ⟨computeConstMinProg_valid ops L' _ _ _ _, trivial, trivial⟩,
          ⟨computeIneqWeightProg_valid ops L' Qineq useNatCast hnc _ _ _ _ _, trivial, trivial⟩⟩,
        clearRegsProg_valid ops,
        URAMStmt.shift_valid L_box.shiftR shiftB A₁.preproc_valid⟩
      update_valid := URAMStmt.seqList_valid ops fun s hs => by
        rcases List.mem_map.mp hs with ⟨rule, _, rfl⟩
        exact ⟨trivial, trivial, ⟨updFilterCheckProg_valid ops L rule s0 s1 s2 res,
          ⟨loadUpdIntoProg_valid ops L' hmax' rule.dstRel rule.dstMem _ _ _ _ _,
            URAMStmt.shift_valid L_box.shiftR shiftB A₁.update_valid⟩, trivial⟩, trivial⟩
      enumInit_valid := ⟨URAMStmt.shift_valid L_box.shiftR shiftB A₁.enumInit_valid,
        L_box.initProg_valid ops A₁.enumNext_valid A₁.doneReg A₁.outRegs A₁.outKReg shiftB⟩
      enumNext_valid :=
        L_box.nextProg_valid ops A₁.enumNext_valid A₁.doneReg A₁.outRegs A₁.outKReg shiftB
      updKindReg := 0
      updRelReg := 1
      updArgRegs := fun j => 2 + j.val
      updKReg := 0
      doneReg := L_box.doneReg
      outRegs := L_box.outReg
      outKReg := L_box.outKReg }
  let Inv : Database K Voc → URAMState K → Prop := fun db σ =>
    (∀ ci : Fin L.consts.length,
      σ.nMem 1 ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
    (∀ j : Fin uncovList.length,
      σ.nMem B_box j.val = (Qineq.ineqVarMin (redDb db) uncovList[j]).val) ∧
    σ.kMem B_box 0 = Qineq.ineqWeight (redDb db) ∧
    Inv₁ (redDb db) (σ.shiftedView L_box.shiftR shiftB)
  let C_fill := uncovList.length * (6 * Qineq.atoms.length + 5) +
    Qineq.activeBoundVars.length * (6 * Qineq.atoms.length + 5) + 10
  let C_p := C_red + C_fill + 9 + C_p1 * (M_sz + 1)
  let maxRuleCost := rules.foldl (fun acc r =>
    max acc (2 * r.eqPairs.length + 4 * r.ineqChecks.length + arity' r.dstRel + 2 * C_u1 + 20)) 0
  let C_u := rules.length * maxRuleCost + 1
  let C_d := 3 * C_d1 + arity' Q_s.head + arity' Qrel.head + 10 * uncovList.length + 20
  have hsplice_self : ∀ (r b : ℕ) (σ : URAMState K),
      σ.spliceShift r b (σ.shiftedView r b) = σ := fun r b σ => by
    ext q <;> simp only [URAMState.spliceShift_eq, URAMState.shiftedView_eq] <;>
      split_ifs <;> first | rfl | (congr 1; omega)
  have hsh_splice : ∀ (r b : ℕ) (σ τ : URAMState K),
      (σ.spliceShift r b τ).shiftedView r b = τ := fun r b σ τ => by
    ext q <;> simp [URAMState.spliceShift_eq, URAMState.shiftedView_eq]
  refine ⟨A, C_p, C_u, C_d, Inv, ?_, ?_, ?_, ?_⟩
  · -- 1. Preprocessing
    intro db σ_in _ hEnc
    rcases hEnc with ⟨hnr_in, hkr_in, hhi_in, hconsts_in, hrels_in⟩
    rcases hred_exec db σ_in hconsts_in hrels_in hhi_in
        (fun r _ => hnr_in r) (fun r _ => hkr_in r) with
      ⟨σ₁, t_red, hex_red, ht_red, hlt₁, hrg₁, hkr₁, hhi₁, hc₁, hrels₁⟩
    have hconsts_σ₁ : ∀ ci : Fin L'.consts.length,
        σ₁.nMem 1 ci.val =
          ((redDb db).constVal L'.consts[ci] ((L'.consts_mem _).mp (List.getElem_mem _))).val := by
      intro ci; rw [(hlt₁ 1 (by omega)).1]
      have hlt_c : ci.val < L.consts.length := by rw [← hconsts_eq]; exact ci.isLt
      have hget_c : L'.consts[ci] = L.consts[ci.val]'hlt_c := by
        have : ∀ (l₁ l₂ : List (ConstSym C)) (h : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length)
            (hk₂ : k < l₂.length), l₁[k]'hk₁ = l₂[k]'hk₂ := by rintro _ _ rfl _ _ _; rfl
        exact this L'.consts L.consts hconsts_eq ci.val ci.isLt hlt_c
      have hc_orig : L'.consts[ci] ∈ Voc.consts := by
        rw [hget_c]; exact (L.consts_mem _).mp (List.getElem_mem hlt_c)
      rw [hred_consts db _ hc_orig _]; simpa [hget_c] using hconsts_in ⟨ci.val, hlt_c⟩
    rcases fillBox_exec ops L' Qineq uncovList B_box (by omega) useNatCast hnc
        (fun hf => hbool hf db) hconsts_σ₁ with
      ⟨σ₂, t_fill, hex_fill, ht_fill, hmem₂, hB₂, hW₂, hrg₂, hkr₂⟩
    rcases clearRegsProg_exec ops σ₂ (fun r hr => (hrg₂ r hr).trans (hrg₁ r hr))
        (fun r hr => (hkr₂ r hr).trans (hkr₁ r hr)) with
      ⟨σ₃, hex_clr, hnm₃, hkm₃, hnr₃, hkr₃⟩
    let τ_in : URAMState K := σ₃.shiftedView (pad + L_box.shiftR) shiftB
    have hEnc_red : (Database.sparseEncoding L').Encodes (redDb db) τ_in := by
      refine ⟨fun r => hnr₃ _, fun r => hkr₃ _, fun b hb a => ?_, fun ci => ?_, fun ri => ?_⟩
      · simp only [τ_in, URAMState.shiftedView_eq, hnm₃, hkm₃]
        rw [(hmem₂ (b + shiftB) (by omega)).1, (hmem₂ (b + shiftB) (by omega)).2]
        exact hhi₁ b hb a
      · simp only [τ_in, URAMState.shiftedView_eq, hnm₃]
        rw [(hmem₂ (1 + shiftB) (by omega)).1]; exact hc₁ ci
      · simp only [τ_in, URAMState.shiftedView_eq, hnm₃, hkm₃]
        rcases hrels₁ ri with ⟨ts, hnd, hmem, hlen, htups⟩
        refine ⟨ts, hnd, hmem, by rw [(hmem₂ (2 + shiftB) (by omega)).1]; exact hlen,
          fun t => ⟨by rw [(hmem₂ ((10 + ri.val) + shiftB) (by omega)).2]; exact (htups t).1,
            fun j => by rw [(hmem₂ ((10 + ri.val) + shiftB) (by omega)).1]; exact (htups t).2 j⟩⟩
    rcases hp₀ (redDb db) τ_in trivial hEnc_red with ⟨τ₀, t_p1, hex_p1, ht_p1, hinv₀⟩
    have hex_p1_sh : URAMExec ops (A₁.preproc.shift L_box.shiftR shiftB)
        σ₃ (σ₃.spliceShift (pad + L_box.shiftR) shiftB τ₀) t_p1 := by
      have h := hex_p1.shift (pad + L_box.shiftR) shiftB σ₃
      rw [hsplice_self] at h
      simpa only [A₁, URAMStmt.shift_shift, Nat.zero_add] using h
    refine ⟨σ₃.spliceShift (pad + L_box.shiftR) shiftB τ₀,
      t_red + (t_fill + (9 + t_p1)),
      .seq hex_red (.seq hex_fill (.seq hex_clr hex_p1_sh)), ?_, ?_, ?_, ?_, ?_⟩
    · have hsz := hred_size db
      have ht_p1' : t_p1 ≤ C_p1 * (M_sz + 1) * (db.size + 1) := by
        calc t_p1 ≤ C_p1 * ((redDb db).size + 1) := ht_p1
          _ ≤ C_p1 * (M_sz * (db.size + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ C_p1 * ((M_sz + 1) * (db.size + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = C_p1 * (M_sz + 1) * (db.size + 1) := (Nat.mul_assoc ..).symm
      dsimp only [C_p, C_fill] at ht_fill ⊢; nlinarith
    · intro ci
      simp only [URAMState.spliceShift_eq, show 1 < shiftB by omega, ↓reduceIte, hnm₃]
      rw [(hmem₂ 1 (by omega)).1, (hlt₁ 1 (by omega)).1]; exact hconsts_in ci
    · intro j
      simp only [URAMState.spliceShift_eq, show B_box < shiftB by omega, ↓reduceIte, hnm₃]
      exact hB₂ j
    · simp only [URAMState.spliceShift_eq, show B_box < shiftB by omega, ↓reduceIte, hkm₃]
      exact hW₂
    · dsimp only [Inv₁]
      rw [URAMState.shiftedView_shiftedView, Nat.zero_add, hsh_splice]; exact hinv₀
  · -- 2. Dynamic update
    intro db σ u _ _ ⟨hconsts_σ, hB_σ, hW_σ, hinv₁_σ⟩
    let σ_u := loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ
    have hmem_u : σ_u.nMem = σ.nMem ∧ σ_u.kMem = σ.kMem := by cases u <;> exact ⟨rfl, rfl⟩
    have hinv₁_u : Inv₁ (redDb db) (σ_u.shiftedView L_box.shiftR shiftB) := by
      have hsh_eq : (σ_u.shiftedView L_box.shiftR shiftB).shiftedView pad 0 =
          (σ.shiftedView L_box.shiftR shiftB).shiftedView pad 0 := by
        rw [URAMState.shiftedView_shiftedView, URAMState.shiftedView_shiftedView, Nat.zero_add]
        cases u with
        | insert r hr t k =>
          ext q
          · simp only [URAMState.shiftedView_eq, σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq,
              URAMState.setKReg_eq,
                Function.update_of_ne (show q + (pad + L_box.shiftR) ≠ 1 by omega),
              Function.update_of_ne (show q + (pad + L_box.shiftR) ≠ 0 by omega)]
            have hne : ¬ ∃ j : Fin (arity r), 2 + j.val = q + (pad + L_box.shiftR) := by
              rintro ⟨j, hj⟩; have := lt_of_lt_of_le j.isLt (hmax r hr); omega
            simp [hne]
          · simp [URAMState.shiftedView_eq, σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq,
            URAMState.setKReg_eq]
          · rfl
          · rfl
        | delete r hr t =>
          ext q
          · simp only [URAMState.shiftedView_eq, σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq,
              URAMState.setKReg_eq,
                Function.update_of_ne (show q + (pad + L_box.shiftR) ≠ 1 by omega),
              Function.update_of_ne (show q + (pad + L_box.shiftR) ≠ 0 by omega)]
            have hne : ¬ ∃ j : Fin (arity r), 2 + j.val = q + (pad + L_box.shiftR) := by
              rintro ⟨j, hj⟩; have := lt_of_lt_of_le j.isLt (hmax r hr); omega
            simp [hne]
          · simp [URAMState.shiftedView_eq, σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq,
            URAMState.setKReg_eq]
          · rfl
          · rfl
      change Inv₀ (redDb db) _
      rw [hsh_eq]; exact hinv₁_σ
    have hu_regs : match u with
        | .insert r _ t k => σ_u.nReg 0 = 1 ∧ σ_u.nReg 1 = L.rels.idxOf r ∧
            σ_u.kReg 0 = k ∧ ∀ j : Fin (arity r), σ_u.nReg (2 + j.val) = (t j).val
        | .delete r _ t => σ_u.nReg 0 = 0 ∧ σ_u.nReg 1 = L.rels.idxOf r ∧
            σ_u.kReg 0 = 0 ∧ ∀ j : Fin (arity r), σ_u.nReg (2 + j.val) = (t j).val := by
      cases u with
      | insert r hr t k =>
        refine ⟨by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
            fun j => ?_⟩
        simp only [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne (show 2 + j.val ≠ 1 by omega),
          Function.update_of_ne (show 2 + j.val ≠ 0 by omega)]
        have hex : ∃ j' : Fin (arity r), 2 + j'.val = 2 + j.val := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        rw [show Classical.choose hex = j from
          Fin.ext (by have := Classical.choose_spec hex; omega)]
      | delete r hr t =>
        refine ⟨by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
          by simp [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq],
            fun j => ?_⟩
        simp only [σ_u, loadDbUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne (show 2 + j.val ≠ 1 by omega),
          Function.update_of_ne (show 2 + j.val ≠ 0 by omega)]
        have hex : ∃ j' : Fin (arity r), 2 + j'.val = 2 + j.val := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte]
        rw [show Classical.choose hex = j from
          Fin.ext (by have := Classical.choose_spec hex; omega)]
    have hstep_rule : ∀ (rule : UpdFwdRule Voc Voc') (acc : Database K Voc') (τ : URAMState K),
        (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        (∀ r < 2 + maxRelAr, τ.nReg r = σ_u.nReg r) →
        τ.kReg 0 = σ_u.kReg 0 →
        Inv₁ acc (τ.shiftedView L_box.shiftR shiftB) →
        ∃ τ' t,
          URAMExec ops (ruleStep rule) τ τ' t ∧
          t ≤ 2 * rule.eqPairs.length + 4 * rule.ineqChecks.length + arity' rule.dstRel +
              2 * C_u1 + 20 ∧
          (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
          (∀ r < 2 + maxRelAr, τ'.nReg r = σ_u.nReg r) ∧
          τ'.kReg 0 = σ_u.kReg 0 ∧
          Inv₁ (rule.applyTo db acc u) (τ'.shiftedView L_box.shiftR shiftB) := by
      intro rule acc τ hmem_τ hreg_τ hk0_τ hinv_τ
      let τ₁ := (URAMInstr.nConst rflag (L.rels.idxOf rule.srcRel)).step ops τ
      let τ₂ := (URAMInstr.nBin .eq rflag 1 rflag).step ops τ₁
      have hreg_τ₂ : ∀ r < 2 + maxRelAr, τ₂.nReg r = σ_u.nReg r := fun r hr => by
        simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show r ≠ rflag by omega), hreg_τ r hr]
      have hinv_τ₂ : Inv₁ acc (τ₂.shiftedView L_box.shiftR shiftB) := by
        have hsh2 : (τ₂.shiftedView L_box.shiftR shiftB).shiftedView pad 0 =
            (τ.shiftedView L_box.shiftR shiftB).shiftedView pad 0 := by
          ext q <;> simp [URAMState.shiftedView_eq, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show q + pad + L_box.shiftR ≠ rflag by omega)]
        change Inv₀ acc _; rw [hsh2]; exact hinv_τ
      have hsrc_mem : rule.srcRel ∈ L.rels := (L.rels_mem _).mpr rule.srcMem
      have handle_upd : ∀ (r : R) (hr : r ∈ Voc.rels) (t_vec : Fin (arity r) → ℕ+)
          (kindVal : ℕ) (kVal : K)
          (mkU' : (h : r = rule.srcRel) → Database.Update K Voc')
          (happly : rule.applyTo db acc u =
            if h : r = rule.srcRel then
              if rule.evalPred db (finCast (congrArg arity h.symm) t_vec) = true then
                acc.applyUpdate (mkU' h)
              else acc
            else acc)
          (hmkU' : ∀ h : r = rule.srcRel, match mkU' h with
            | .insert s _ t' k' => ∃ hs : s = rule.dstRel, kindVal = 1 ∧ kVal = k' ∧
                ∀ j : Fin (arity' s), (t' j).val = (finCast (congrArg arity h.symm) t_vec
                  ⟨j.val, by rw [rule.arityEq, ← hs]; exact j.isLt⟩).val
            | .delete s _ t' => ∃ hs : s = rule.dstRel, kindVal = 0 ∧ kVal = 0 ∧
                ∀ j : Fin (arity' s), (t' j).val = (finCast (congrArg arity h.symm) t_vec
                  ⟨j.val, by rw [rule.arityEq, ← hs]; exact j.isLt⟩).val),
          σ_u.nReg 0 = kindVal → σ_u.nReg 1 = L.rels.idxOf r → σ_u.kReg 0 = kVal →
          (∀ j : Fin (arity r), σ_u.nReg (2 + j.val) = (t_vec j).val) →
          ∃ τ' t,
            URAMExec ops (ruleStep rule) τ τ' t ∧
            t ≤ 2 * rule.eqPairs.length + 4 * rule.ineqChecks.length + arity' rule.dstRel +
                2 * C_u1 + 20 ∧
            (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
            (∀ q < 2 + maxRelAr, τ'.nReg q = σ_u.nReg q) ∧
            τ'.kReg 0 = σ_u.kReg 0 ∧
            Inv₁ (rule.applyTo db acc u) (τ'.shiftedView L_box.shiftR shiftB) := by
        intro r hr t_vec kindVal kVal mkU' happly hmkU' hk0 hrel1 hkv0 hta
        have hτ₂_flag : τ₂.nReg rflag =
            if L.rels.idxOf r = L.rels.idxOf rule.srcRel then 1 else 0 := by
          simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
            Function.update_of_ne (show 1 ≠ rflag by omega), hreg_τ 1 (by omega), hrel1]
        by_cases hreq : r = rule.srcRel
        · have hrf_nz : τ₂.nReg rflag ≠ 0 := by simp [hτ₂_flag, hreq]
          let t_src : Fin (arity rule.srcRel) → ℕ+ := finCast (congrArg arity hreq.symm) t_vec
          have hargs₂ : ∀ j : Fin (arity rule.srcRel), τ₂.nReg (2 + j.val) = (t_src j).val := by
            intro j
            have hj_lt : j.val < arity r := by rw [hreq]; exact j.isLt
            have h1 := hreg_τ₂ (2 + j.val) (by have := hmax r hr; omega)
            rw [h1, hta ⟨j.val, hj_lt⟩]; rfl
          have hconsts₂ : ∀ ci : Fin L.consts.length,
              τ₂.nMem 1 ci.val =
                (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val :=
            fun ci => by
              change τ.nMem 1 ci.val = _
              rw [(hmem_τ 1 (by omega)).1]; exact hconsts_σ ci
          rcases updFilterCheckProg_exec ops L rule hmax (s0 := s0) (s1 := s1) (s2 := s2)
              (res := res) (by omega) (by omega) (by omega) (by omega) db t_src τ₂
              hargs₂ hconsts₂ with ⟨τ₃, t_f, hex_f, ht_f, hnm₃, hkm₃, hkr₃, hfr₃, hres₃⟩
          have hreg_τ₃ : ∀ q < 2 + maxRelAr, τ₃.nReg q = σ_u.nReg q := fun q hq =>
            (hfr₃ q (by omega) (by omega) (by omega) (by omega)).trans (hreg_τ₂ q hq)
          have hinv_τ₃ : Inv₁ acc (τ₃.shiftedView L_box.shiftR shiftB) := by
            have hsh3 : (τ₃.shiftedView L_box.shiftR shiftB).shiftedView pad 0 =
                (τ₂.shiftedView L_box.shiftR shiftB).shiftedView pad 0 := by
              ext q
              · simp only [URAMState.shiftedView_eq]
                exact hfr₃ _ (by omega) (by omega) (by omega) (by omega)
              · simp [URAMState.shiftedView_eq, hkr₃]
              · simp [URAMState.shiftedView_eq, hnm₃]
              · simp [URAMState.shiftedView_eq, hkm₃]
            change Inv₀ acc _; rw [hsh3]; exact hinv_τ₂
          by_cases hpred : rule.evalPred db t_src = true
          · have hres_nz : τ₃.nReg res ≠ 0 := hres₃.mpr hpred
            have hu'_match : match mkU' hreq with
                | .insert s _ t' k' => s = rule.dstRel ∧ τ₃.nReg 0 = 1 ∧ τ₃.kReg 0 = k' ∧
                    ∀ j : Fin (arity' s), τ₃.nReg (2 + j.val) = (t' j).val
                | .delete s _ t' => s = rule.dstRel ∧ τ₃.nReg 0 = 0 ∧ τ₃.kReg 0 = 0 ∧
                    ∀ j : Fin (arity' s), τ₃.nReg (2 + j.val) = (t' j).val := by
              have hm := hmkU' hreq
              cases hmk : mkU' hreq with
              | insert s hs t' k' =>
                rw [hmk] at hm; rcases hm with ⟨rfl, hk1, hkk, htv⟩
                refine ⟨rfl, (hreg_τ₃ 0 (by omega)).trans (hk0.trans hk1),
                  by rw [hkr₃]; exact hk0_τ.trans (hkv0.trans hkk), fun j => ?_⟩
                rw [htv j, hreg_τ₃ (2 + j.val) (by
                  have := hmax rule.srcRel rule.srcMem
                  have := j.isLt; have := rule.arityEq; omega)]
                have hjr : j.val < arity r := by rw [hreq, rule.arityEq]; exact j.isLt
                rw [hta ⟨j.val, hjr⟩]; rfl
              | delete s hs t' =>
                rw [hmk] at hm; rcases hm with ⟨rfl, hk1, hkk, htv⟩
                refine ⟨rfl, (hreg_τ₃ 0 (by omega)).trans (hk0.trans hk1),
                  by rw [hkr₃]; exact hk0_τ.trans (hkv0.trans hkk), fun j => ?_⟩
                rw [htv j, hreg_τ₃ (2 + j.val) (by
                  have := hmax rule.srcRel rule.srcMem
                  have := j.isLt; have := rule.arityEq; omega)]
                have hjr : j.val < arity r := by rw [hreq, rule.arityEq]; exact j.isLt
                rw [hta ⟨j.val, hjr⟩]; rfl
            rcases loadUpdIntoProg_exec ops L' hmax' rule.dstRel rule.dstMem
                A₁.updKindReg A₁.updRelReg A₁.updArgRegs A₁.updKReg pad L_box.shiftR shiftB
                (by dsimp [A₁]; omega) (by dsimp [A₁]; omega)
                (fun _ => by dsimp [A₁]; omega) (by dsimp [A₁]; omega)
                (by have := hmax rule.srcRel rule.srcMem; rw [← rule.arityEq]; omega)
                (mkU' hreq) τ₃ hu'_match with
              ⟨τ₄, t_l, hex_l, ht_l, hnm₄, hkm₄, hlow₄, hload₄⟩
            have hload₀ : τ₄.shiftedView (pad + L_box.shiftR) shiftB =
                loadDbUpdate L' hmax' A₀.updKindReg A₀.updRelReg A₀.updArgRegs A₀.updKReg
                  (mkU' hreq) ((τ₃.shiftedView L_box.shiftR shiftB).shiftedView pad 0) := by
              rw [← Nat.zero_add shiftB, ← URAMState.shiftedView_shiftedView, hload₄]
              cases mkU' hreq with
              | insert s hs t' k' =>
                ext q
                · simp only [loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
                    URAMState.setKReg_eq, Function.update_apply, A₁]
                  by_cases h1 : q = A₀.updRelReg
                  · subst h1; simp
                  · have h1' : q + pad ≠ A₀.updRelReg + pad := by omega
                    simp only [h1, h1', ↓reduceIte]
                    by_cases h2 : q = A₀.updKindReg
                    · subst h2; simp
                    · have h2' : q + pad ≠ A₀.updKindReg + pad := by omega
                      simp only [h2, h2', ↓reduceIte]
                      have hpr : (fun j : Fin (arity' s) =>
                          A₀.updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hs)⟩ + pad =
                            q + pad) =
                        (fun j : Fin (arity' s) =>
                          A₀.updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hs)⟩ = q) :=
                        funext fun _ => propext Nat.add_right_cancel_iff
                      simp only [hpr]
                · simp only [loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
                    URAMState.setKReg_eq, Function.update_apply, A₁]
                  simp
                · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, URAMState.setNReg_eq,
                  URAMState.setKReg_eq]
                · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, URAMState.setNReg_eq,
                  URAMState.setKReg_eq]
              | delete s hs t' =>
                ext q
                · simp only [loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
                    URAMState.setKReg_eq, Function.update_apply, A₁]
                  by_cases h1 : q = A₀.updRelReg
                  · subst h1; simp
                  · have h1' : q + pad ≠ A₀.updRelReg + pad := by omega
                    simp only [h1, h1', ↓reduceIte]
                    by_cases h2 : q = A₀.updKindReg
                    · subst h2; simp
                    · have h2' : q + pad ≠ A₀.updKindReg + pad := by omega
                      simp only [h2, h2', ↓reduceIte]
                      have hpr : (fun j : Fin (arity' s) =>
                          A₀.updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hs)⟩ + pad =
                            q + pad) =
                        (fun j : Fin (arity' s) =>
                          A₀.updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hs)⟩ = q) :=
                        funext fun _ => propext Nat.add_right_cancel_iff
                      simp only [hpr]
                · simp only [loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
                    URAMState.setKReg_eq, Function.update_apply, A₁]
                  simp
                · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, URAMState.setNReg_eq,
                  URAMState.setKReg_eq]
                · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, URAMState.setNReg_eq,
                  URAMState.setKReg_eq]
            rcases hu₀ acc ((τ₃.shiftedView L_box.shiftR shiftB).shiftedView pad 0)
                (mkU' hreq) trivial trivial hinv_τ₃ with ⟨τ_out, t_u, hex_u, ht_u, hinv_out⟩
            have hex_u_sh : URAMExec ops (A₁.update.shift L_box.shiftR shiftB)
                τ₄ (τ₄.spliceShift (pad + L_box.shiftR) shiftB τ_out) t_u := by
              have h := hex_u.shift (pad + L_box.shiftR) shiftB τ₄
              rw [← hload₀, hsplice_self] at h
              simpa only [A₁, URAMStmt.shift_shift, Nat.zero_add] using h
            refine ⟨τ₄.spliceShift (pad + L_box.shiftR) shiftB τ_out,
              1 + (1 + ((t_f + ((t_l + t_u) + 1)) + 1)),
              .seq (.instr _ _) (.seq (.instr _ _)
                (.ifnz_true hrf_nz (.seq hex_f (.ifnz_true hres_nz (.seq hex_l hex_u_sh))))),
              by change t_u ≤ C_u1 * (1 + 1) at ht_u; omega,
              fun b hb => ⟨by simp only [URAMState.spliceShift_eq, hb, ↓reduceIte, hnm₄, hnm₃]
                              exact (hmem_τ b hb).1,
                           by simp only [URAMState.spliceShift_eq, hb, ↓reduceIte, hkm₄, hkm₃]
                              exact (hmem_τ b hb).2⟩,
              fun q hq => by
                simp only [URAMState.spliceShift_eq, show q < pad + L_box.shiftR by omega,
                  ↓reduceIte]
                exact (hlow₄ q (by omega)).1.trans (hreg_τ₃ q hq),
              by simp only [URAMState.spliceShift_eq, show 0 < pad + L_box.shiftR by omega,
                ↓reduceIte]
                 exact (hlow₄ 0 (by omega)).2.trans (by rw [hkr₃]; exact hk0_τ),
              ?_⟩
            dsimp only [t_src] at hpred
            rw [happly]; simp only [hreq, hpred, ↓reduceDIte, ↓reduceIte]
            dsimp only [Inv₁]
            rw [URAMState.shiftedView_shiftedView, Nat.zero_add, hsh_splice]; exact hinv_out
          · have hres_z : τ₃.nReg res = 0 := by
              by_contra hnz; exact hpred (hres₃.mp hnz)
            refine ⟨τ₃, 1 + (1 + ((t_f + (0 + 1)) + 1)),
              .seq (.instr _ _) (.seq (.instr _ _)
                (.ifnz_true hrf_nz (.seq hex_f (.ifnz_false hres_z (.skip _))))),
              by omega,
              fun b hb => ⟨by rw [hnm₃]; exact (hmem_τ b hb).1,
                           by rw [hkm₃]; exact (hmem_τ b hb).2⟩,
              hreg_τ₃, by rw [hkr₃]; exact hk0_τ, ?_⟩
            dsimp only [t_src] at hpred
            rw [happly]; simp only [hreq, hpred, ↓reduceDIte]; exact hinv_τ₃
        · have hidx_ne : L.rels.idxOf r ≠ L.rels.idxOf rule.srcRel := fun h => hreq (by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((L.rels_mem r).mpr hr))
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hsrc_mem)
            rw [← h1, ← h2]; congr 1)
          have hrf_z : τ₂.nReg rflag = 0 := by simp [hτ₂_flag, hidx_ne]
          refine ⟨τ₂, 1 + (1 + (0 + 1)),
            .seq (.instr _ _) (.seq (.instr _ _) (.ifnz_false hrf_z (.skip _))),
            by omega, hmem_τ, hreg_τ₂, hk0_τ, ?_⟩
          rw [happly]; simp only [hreq, ↓reduceDIte]; exact hinv_τ₂
      cases u with
      | insert r hr t_vec k =>
        exact handle_upd r hr t_vec 1 k
          (fun h => .insert rule.dstRel rule.dstMem
            (finCast rule.arityEq.symm (finCast (congrArg arity h.symm) t_vec)) k)
          (by rfl)
          (fun h => ⟨rfl, rfl, rfl, fun j => rfl⟩)
          hu_regs.1 hu_regs.2.1 hu_regs.2.2.1 hu_regs.2.2.2
      | delete r hr t_vec =>
        exact handle_upd r hr t_vec 0 0
          (fun h => .delete rule.dstRel rule.dstMem
            (finCast rule.arityEq.symm (finCast (congrArg arity h.symm) t_vec)))
          (by rfl)
          (fun h => ⟨rfl, rfl, rfl, fun j => rfl⟩)
          hu_regs.1 hu_regs.2.1 hu_regs.2.2.1 hu_regs.2.2.2
    have hfold_le : ∀ (rs : List (UpdFwdRule Voc Voc')) (m : ℕ),
        (∀ r ∈ rs, 2 * r.eqPairs.length + 4 * r.ineqChecks.length + arity' r.dstRel +
            2 * C_u1 + 20 ≤ m) →
        ∀ (acc : Database K Voc') (τ : URAMState K),
        (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        (∀ q < 2 + maxRelAr, τ.nReg q = σ_u.nReg q) →
        τ.kReg 0 = σ_u.kReg 0 →
        Inv₁ acc (τ.shiftedView L_box.shiftR shiftB) →
        ∃ τ' t,
          URAMExec ops (URAMStmt.seqList (rs.map ruleStep)) τ τ' t ∧
          t ≤ rs.length * m ∧
          (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
          Inv₁ (rs.foldl (fun d r => r.applyTo db d u) acc)
            (τ'.shiftedView L_box.shiftR shiftB) := by
      intro rs m; induction rs with
      | nil =>
        intro _ acc τ hm _ _ hi
        exact ⟨τ, 0, .skip τ, by simp, hm, hi⟩
      | cons r rest ih =>
        intro hle acc τ hm hr hk hi
        rcases hstep_rule r acc τ hm hr hk hi with ⟨τ₁, t₁, hex₁, ht₁, hm₁, hr₁, hk₁, hi₁⟩
        have hrm := hle r List.mem_cons_self
        cases rest with
        | nil =>
          exact ⟨τ₁, t₁, hex₁, by simpa using le_trans ht₁ hrm, hm₁, hi₁⟩
        | cons r₂ rs' =>
          rcases ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
              (r.applyTo db acc u) τ₁ hm₁ hr₁ hk₁ hi₁ with ⟨τ', t₂, hex₂, ht₂, hm₂, hi₂⟩
          refine ⟨τ', t₁ + t₂, .seq hex₁ hex₂, ?_, hm₂, hi₂⟩
          simp only [List.length_cons] at ht₂ ⊢; nlinarith
    have hmax_ge : ∀ (rs : List (UpdFwdRule Voc Voc')) (a : ℕ) (r : UpdFwdRule Voc Voc'),
        r ∈ rs → 2 * r.eqPairs.length + 4 * r.ineqChecks.length + arity' r.dstRel +
          2 * C_u1 + 20 ≤
        rs.foldl (fun acc x => max acc (2 * x.eqPairs.length + 4 * x.ineqChecks.length +
          arity' x.dstRel + 2 * C_u1 + 20)) a := by
      intro rs; induction rs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro a r hr
        have hmono : ∀ (l : List (UpdFwdRule Voc Voc')) (x₁ : ℕ),
            x₁ ≤ l.foldl (fun acc y => max acc (2 * y.eqPairs.length + 4 * y.ineqChecks.length +
              arity' y.dstRel + 2 * C_u1 + 20)) x₁ := by
          intro l; induction l with
          | nil => intro _; exact le_rfl
          | cons y ys ihy =>
            intro x₁; exact le_trans (le_max_left _ _) (ihy _)
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact le_trans (le_max_right _ _) (hmono xs _)
        · exact ih _ r hmem
    rcases hfold_le rules maxRuleCost (fun r hr => hmax_ge rules 0 r hr)
        (redDb db) σ_u (fun b _ => ⟨congrFun hmem_u.1 b, congrFun hmem_u.2 b⟩)
        (fun _ _ => rfl) rfl hinv₁_u with ⟨σ', t_u, hex_u, ht_u, hmem', hinv'⟩
    rw [hrules_eq db u] at hinv'
    have hconst_upd : ∀ c hc, (db.applyUpdate u).constVal c hc = db.constVal c hc := by
      cases u <;> intros <;> rfl
    have hconst_red : ∀ c hc', (redDb (db.applyUpdate u)).constVal c hc' =
        (redDb db).constVal c hc' := fun c hc' => by
      have hc : c ∈ Voc.consts := by
        have := (L'.consts_mem c).mpr hc'; rw [hconsts_eq] at this; exact (L.consts_mem c).mp this
      rw [hred_consts (db.applyUpdate u) c hc hc', hconst_upd c hc, ← hred_consts db c hc hc']
    have hmin_eq : ∀ x, Qineq.ineqVarMin (redDb (db.applyUpdate u)) x =
        Qineq.ineqVarMin (redDb db) x := fun x => by
      simp only [CQ.ineqVarMin_eq]; congr 1
      refine List.map_congr_left fun c _ => ?_; split_ifs with hc <;> [exact hconst_red c hc; rfl]
    have hwt_eq : Qineq.ineqWeight (redDb (db.applyUpdate u)) = Qineq.ineqWeight (redDb db) := by
      simp only [CQ.ineqWeight_eq]; congr 1; exact List.map_congr_left fun y _ => by rw [hmin_eq y]
    refine ⟨σ', t_u, hex_u, by dsimp only [C_u]; omega,
      fun ci => by rw [(hmem' 1 (by omega)).1, hconst_upd]; exact hconsts_σ ci,
      fun j => by rw [(hmem' B_box (by omega)).1, hmin_eq]; exact hB_σ j,
      by rw [(hmem' B_box (by omega)).2, hwt_eq]; exact hW_σ,
      hinv'⟩
  · -- 3. Enumeration
    intro db σ _ ⟨_, hB_σ, hW_σ, hinv₁_σ⟩
    rcases he₀ (redDb db) ((σ.shiftedView L_box.shiftR shiftB).shiftedView pad 0) trivial hinv₁_σ
      with ⟨τ_e, t_i1, outs₁, hex_i1, ht_i1, htr₁, hnd₁, hmem₁⟩
    have hex_i1_sh : URAMExec ops (A₁.enumInit.shift L_box.shiftR shiftB)
        σ (σ.spliceShift (pad + L_box.shiftR) shiftB τ_e) t_i1 := by
      have h := hex_i1.shift (pad + L_box.shiftR) shiftB σ
      rw [URAMState.shiftedView_shiftedView, Nat.zero_add, hsplice_self] at h
      simpa only [A₁, URAMStmt.shift_shift, Nat.zero_add] using h
    let σ₁ := σ.spliceShift (pad + L_box.shiftR) shiftB τ_e
    have htr₁_A1 : EnumTrace ops A₁.enumNext A₁.doneReg A₁.outRegs A₁.outKReg (C_d1 * (1 + 1))
        (σ₁.shiftedView L_box.shiftR shiftB) outs₁ := by
      have hlift : ∀ {τ l},
          EnumTrace ops A₀.enumNext A₀.doneReg A₀.outRegs A₀.outKReg (C_d1 * (1 + 1)) τ l →
          ∀ σ_base : URAMState K,
          EnumTrace ops A₁.enumNext A₁.doneReg A₁.outRegs A₁.outKReg (C_d1 * (1 + 1))
            (σ_base.spliceShift pad 0 τ) l := by
        intro τ l h
        induction h with
        | stop hx ht hdn =>
          intro σ_base
          exact .stop (hx.shift pad 0 σ_base) ht (by simpa [URAMState.spliceShift_eq, A₁] using hdn)
        | @emit τ₀ τ' t rest hx ht hdn hpos _ ih =>
          intro σ_base
          have hpos' : ∀ j, 0 < (σ_base.spliceShift pad 0 τ').nReg (A₁.outRegs j) := fun j => by
            simpa [URAMState.spliceShift_eq, A₁] using hpos j
          have heq_head :
              ((fun j : Fin (arity' Qrel.head) =>
                  (⟨(σ_base.spliceShift pad 0 τ').nReg (A₁.outRegs j), hpos' j⟩ : ℕ+)),
                (σ_base.spliceShift pad 0 τ').kReg A₁.outKReg) =
              ((fun j : Fin (arity' Qrel.head) =>
                  (⟨τ'.nReg (A₀.outRegs j), hpos j⟩ : ℕ+)), τ'.kReg A₀.outKReg) := by
            refine Prod.ext (funext fun j => PNat.eq ?_) ?_
            · simp [URAMState.spliceShift_eq, A₁]
            · simp [URAMState.spliceShift_eq, A₁]
          convert EnumTrace.emit (hx.shift pad 0 σ_base) ht
            (by simpa [URAMState.spliceShift_eq, A₁] using hdn) hpos' (ih σ_base) using 1
          exact congrArg (· :: rest) heq_head.symm
      have hσ₁_eq : σ₁.shiftedView L_box.shiftR shiftB =
          (σ.shiftedView L_box.shiftR shiftB).spliceShift pad 0 τ_e := by
        ext q
        · simp only [σ₁, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega
        · simp only [σ₁, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega
        · simp [σ₁, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
        · simp [σ₁, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
      rw [hσ₁_eq]; exact hlift htr₁ _
    have hB₁ : ∀ j : Fin uncovList.length,
        σ₁.nMem L_box.B_box j.val = (Qineq.ineqVarMin (redDb db) uncovList[j]).val := fun j => by
      simp only [σ₁, URAMState.spliceShift_eq,
        show L_box.B_box < shiftB by dsimp [L_box, B_box, shiftB]; omega, ↓reduceIte]
      exact hB_σ j
    have hW₁ : σ₁.kMem L_box.B_box 0 = Qineq.ineqWeight (redDb db) := by
      simp only [σ₁, URAMState.spliceShift_eq,
        show L_box.B_box < shiftB by dsimp [L_box, B_box, shiftB]; omega, ↓reduceIte]
      exact hW_σ
    have hσ₁_splice :
        σ₁.spliceShift L_box.shiftR shiftB (σ₁.shiftedView L_box.shiftR shiftB) = σ₁ :=
      hsplice_self L_box.shiftR shiftB σ₁
    rcases L_box.prodBox_spec ops
        (show L_box.B_box < shiftB by dsimp [L_box, B_box, shiftB]; omega)
        htr₁_A1 hB₁ hW₁ with ⟨σ_e, t_init, hex_init, ht_init, htr_prod⟩
    rw [hσ₁_splice] at hex_init
    rcases prodOuts_nodup_mem Q_s Qrel Qineq hrel hineq uncovList huncov_nd huncov_mem L_box
        hmerge_var (redDb db) (hred_cons db) outs₁ hnd₁ hmem₁ with ⟨hprod_nd, hprod_mem⟩
    exact ⟨σ_e, t_i1 + t_init, _, .seq hex_i1_sh hex_init,
      by dsimp only [C_d] at ht_i1 ht_init ⊢; omega,
      htr_prod.mono (by dsimp only [C_d]; omega), hprod_nd, hprod_mem⟩
  · -- 4. Enumeration preserves `Inv db`
    intro db σ σ' t _ ⟨hconsts_σ, hB_σ, hW_σ, hinv₁_σ⟩ hex
    have hpres_A1 : ∀ τ τ' t', Inv₁ (redDb db) τ → URAMExec ops A₁.enumNext τ τ' t' →
        Inv₁ (redDb db) τ' := fun τ τ' t' hi hx =>
      hpres₀ (redDb db) _ _ t' trivial hi (.inr hx.unshift.1)
    have hpb := prodBox_preserves (ops := ops) L_box (a1Next := A₁.enumNext)
      (a1DoneReg := A₁.doneReg) (a1OutRegs := A₁.outRegs) (a1OutKReg := A₁.outKReg)
      (shiftB := shiftB) (P_inner := Inv₁ (redDb db)) hpres_A1
    rcases hex with hex_i | hex_n
    · cases hex_i with
      | seq h1 h2 =>
        rcases h1.unshift with ⟨h1_u, _, h1_mem⟩
        have hinv_mid : Inv₁ (redDb db) (_ : URAMState K) :=
          hpres₀ (redDb db) _ _ _ trivial hinv₁_σ (.inl h1_u.unshift.1)
        rcases hpb.1 _ _ _ hinv_mid h2 with ⟨hinv_end, h2_mem⟩
        exact ⟨fun ci => by
            rw [(h2_mem 1 (by omega)).1, (h1_mem 1 (by omega)).1]; exact hconsts_σ ci,
          fun j => by rw [(h2_mem B_box (by omega)).1, (h1_mem B_box (by omega)).1]; exact hB_σ j,
          by rw [(h2_mem B_box (by omega)).2, (h1_mem B_box (by omega)).2]; exact hW_σ,
          hinv_end⟩
    · rcases hpb.2 _ _ _ hinv₁_σ hex_n with ⟨hinv_end, h_mem⟩
      exact ⟨fun ci => by rw [(h_mem 1 (by omega)).1]; exact hconsts_σ ci,
        fun j => by rw [(h_mem B_box (by omega)).1]; exact hB_σ j,
        by rw [(h_mem B_box (by omega)).2]; exact hW_σ,
        hinv_end⟩

/-- Applying a list of forwarding rules with distinct target relations modifies each target relation
according to its unique rule and preserves constants. -/
public theorem foldl_applyTo_spec (rs : List (UpdFwdRule Voc Voc'))
    (hnd : (rs.map UpdFwdRule.dstRel).Nodup)
    (db : Database K Voc) (acc : Database K Voc') (u : Database.Update K Voc) :
    (∀ c hc, (rs.foldl (fun a r => r.applyTo db a u) acc).constVal c hc = acc.constVal c hc) ∧
    (∀ s hs, s ∉ rs.map UpdFwdRule.dstRel →
      (rs.foldl (fun a r => r.applyTo db a u) acc).relVal s hs = acc.relVal s hs) ∧
    (∀ rule ∈ rs, ∀ hs,
      (rs.foldl (fun a r => r.applyTo db a u) acc).relVal rule.dstRel hs =
        (rule.applyTo db acc u).relVal rule.dstRel hs) := by
  have hone_const : ∀ (r : UpdFwdRule Voc Voc') (a : Database K Voc') c hc,
      (r.applyTo db a u).constVal c hc = a.constVal c hc := by
    intro r a c hc; cases u <;> (simp only [UpdFwdRule.applyTo_insert,
      UpdFwdRule.applyTo_delete]; split_ifs <;> rfl)
  have hone_ne : ∀ (r : UpdFwdRule Voc Voc') (a : Database K Voc') s hs,
      s ≠ r.dstRel → (r.applyTo db a u).relVal s hs = a.relVal s hs := by
    intro r a s hs hne
    cases u with
    | insert r₀ _ t₀ k =>
      simp only [UpdFwdRule.applyTo_insert]; split_ifs
      · simp [Database.applyUpdate_eq, hne]
      · rfl
      · rfl
    | delete r₀ _ t₀ =>
      simp only [UpdFwdRule.applyTo_delete]; split_ifs
      · simp [Database.applyUpdate_eq, hne]
      · rfl
      · rfl
  induction rs generalizing acc with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => nomatch h⟩
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases ih hnd.2 (r.applyTo db acc u) with ⟨hc_ih, hne_ih, hmem_ih⟩
    refine ⟨fun c hc => (hc_ih c hc).trans (hone_const r acc c hc),
      fun s hs hnot => ?_, fun rule hrule hs => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hnot
      exact (hne_ih s hs hnot.2).trans (hone_ne r acc s hs hnot.1)
    · rcases List.mem_cons.mp hrule with rfl | hrest
      · exact hne_ih rule.dstRel hs hnd.1
      · have hne : rule.dstRel ≠ r.dstRel := fun h =>
          hnd.1 (h ▸ List.mem_map.mpr ⟨rule, hrest, rfl⟩)
        dsimp only [List.foldl]
        rw [hmem_ih rule hrest hs]
        have hacc_eq := hone_ne r acc rule.dstRel hs hne
        generalize r.applyTo db acc u = acc' at hacc_eq ⊢
        cases u with
        | insert r₀ _ t₀ k =>
          simp only [UpdFwdRule.applyTo_insert]
          split_ifs
          · simp only [Database.applyUpdate_eq, ↓reduceDIte, hacc_eq]
          · exact hacc_eq
          · exact hacc_eq
        | delete r₀ _ t₀ =>
          simp only [UpdFwdRule.applyTo_delete]
          split_ifs
          · simp only [Database.applyUpdate_eq, ↓reduceDIte, hacc_eq]
          · exact hacc_eq
          · exact hacc_eq

end DynCombine

/-! ## 3. Unconditional q-Hierarchical CQ Upper Bound (`theo:q-hierarchical-upper-bound`) -/

section UnconditionalQH

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
  [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

private theorem theo_q_hierarchical_upper_bound_aux [NoZeroDivisors K]
    {ops : URAMOps K} (S : SumMaintainable ops) (L : VocLayout Voc)
    {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hqh : Q.IsCoveredQHierarchical)
    (honly_maint : Q.HasOnlyIneq → CQMaintainable ops L maxRelAr hmax Q)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false → ∀ (nRel nIneq : ℕ)
      (Q' : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C
        (Q.atomSplitVoc.liftSplitHead nRel nIneq))
      (db' : Database K (Q.atomSplitVoc.liftSplitHead nRel nIneq)),
      Q'.ineqWeight db' = 1) :
    CQMaintainable ops L maxRelAr hmax Q := by
  classical
  by_cases honly : Q.HasOnlyIneq
  · exact honly_maint honly
  · let Qs0 := Q.atomSplit
    have hnot_only0 : ¬ Qs0.HasOnlyIneq := by
      intro hall; apply honly; intro a ha
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      have hmem : Q.atomSplitAtom ⟨k, hk⟩ ∈ Qs0.atoms :=
        List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
      simpa [Q.atomSplitAtom_isRel ⟨k, hk⟩] using hall _ hmem
    let relFvs : List Var := varList (Qs0.freeVars.filter fun x => Qs0.IsCoveredVar x)
    let ineqFvs : List Var := varList (Qs0.freeVars.filter fun x => ¬ Qs0.IsCoveredVar x)
    let nRel := relFvs.length
    let nIneq := ineqFvs.length
    let Voc' := Q.atomSplitVoc.liftSplitHead nRel nIneq
    let Q_s := Qs0.liftSplitHead nRel nIneq
    have hrel_atoms_ne : (Q_s.atoms.filter fun a => a.isRel) ≠ [] := by
      intro hnil; apply hnot_only0; intro a ha
      have ha' : a.liftSplitHead nRel nIneq ∈ Q_s.atoms := List.mem_map.mpr ⟨a, ha, rfl⟩
      cases har : a.isRel
      · rfl
      · exfalso
        have hmem : a.liftSplitHead nRel nIneq ∈ Q_s.atoms.filter fun b => b.isRel := by
          refine List.mem_filter.mpr ⟨ha', ?_⟩; cases a <;> exact har
        rw [hnil] at hmem; cases hmem
    let relAtoms := Q_s.atoms.filter fun a => a.isRel
    let relBodyVars : Finset Var := relAtoms.foldr (fun a s => a.vars ∪ s) ∅
    have hrel_bvars : ∀ x, x ∈ relBodyVars ↔ Q_s.IsCoveredVar x := by
      intro x
      have hmf : ∀ (l : List (CQAtom (splitHeadArity Q.atomSplitArity nRel nIneq) C)),
          x ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, x ∈ a.vars := by
        intro l; induction l with | nil => simp | cons a r ih => simp [ih]
      rw [hmf]; constructor
      · rintro ⟨a, ha, hxa⟩; rcases List.mem_filter.mp ha with ⟨haQ, har⟩; exact ⟨a, haQ, har, hxa⟩
      · rintro ⟨a, haQ, har, hxa⟩; exact ⟨a, List.mem_filter.mpr ⟨haQ, har⟩, hxa⟩
    have hcov_eq : ∀ x, Q_s.IsCoveredVar x ↔ Qs0.IsCoveredVar x := fun x => by
      constructor
      · rintro ⟨a, ha, har, hxa⟩
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        cases b with
        | le _ _ => simp [CQAtom.liftSplitHead_le, CQAtom.isRel_eq] at har
        | rel r args => exact ⟨.rel r args, hb, rfl, hxa⟩
      · rintro ⟨b, hb, hbr, hxb⟩
        cases b with
        | le _ _ => simp [CQAtom.isRel_eq] at hbr
        | rel r args =>
          exact ⟨.rel (.orig r) args, List.mem_map.mpr ⟨.rel r args, hb, rfl⟩, rfl, hxb⟩
    have hQs_fv : Q_s.freeVars = Qs0.freeVars := rfl
    let Qrel : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C Voc' :=
      { head := .relHead
        head_not_mem := by simp [Voc', Vocab.liftSplitHead_rels]
        headVars := fun i => relFvs[i]
        boundVars := (relBodyVars \ (Qs0.freeVars.filter fun x => Qs0.IsCoveredVar x)).toList
        atoms := relAtoms
        atoms_nonempty := hrel_atoms_ne
        atoms_overVoc := fun a ha => Q_s.atoms_overVoc a (List.mem_filter.mp ha).1
        headVars_eq_free := by
          ext x
          change (x ∈ Finset.univ.image fun i : Fin nRel => relFvs[i]) ↔
            x ∈ relBodyVars \ (relBodyVars \ (Qs0.freeVars.filter fun y =>
              Qs0.IsCoveredVar y)).toList.toFinset
          simp only [Finset.mem_image, Finset.mem_sdiff,
            List.mem_toFinset, Finset.mem_toList, Finset.mem_filter, hrel_bvars, hcov_eq]
          constructor
          · rintro ⟨i, _, rfl⟩
            have hm := Finset.mem_filter.mp (mem_varList.mp (List.getElem_mem i.isLt))
            exact ⟨hm.2, fun h => h.2 hm⟩
          · rintro ⟨hcov, hnot⟩
            have hfv : x ∈ Qs0.freeVars := by by_contra hnf; exact hnot ⟨hcov, fun h => hnf h.1⟩
            have hmem : x ∈ relFvs := mem_varList.mpr (Finset.mem_filter.mpr ⟨hfv, hcov⟩)
            exact ⟨⟨relFvs.idxOf x, List.idxOf_lt_length_of_mem hmem⟩,
              Finset.mem_univ _, List.getElem_idxOf _⟩ }
    let ineqAtoms : List (CQAtom (splitHeadArity Q.atomSplitArity nRel nIneq) C) :=
      if Q_s.uncoveredIneqs = [] then [.le 0 .one] else Q_s.uncoveredIneqs
    let ineqBodyVars : Finset Var := ineqAtoms.foldr (fun a s => a.vars ∪ s) ∅
    have hineq_ne : ineqAtoms ≠ [] := by
      dsimp only [ineqAtoms]; split_ifs with h; · exact List.cons_ne_nil _ _
      · exact h
    have hineq_sub : ∀ x, x ∈ Qs0.freeVars → ¬ Qs0.IsCoveredVar x → x ∈ ineqBodyVars := by
      intro x hxfv hxnc
      have hxb : x ∈ Q_s.bodyVars := by
        have hx' : x ∈ Q_s.freeVars := hQs_fv ▸ hxfv
        rw [CQ.freeVars_eq, Q_s.headVars_eq_free] at hx'; exact (Finset.mem_sdiff.mp hx').1
      have hmf : ∀ (l : List (CQAtom (splitHeadArity Q.atomSplitArity nRel nIneq) C)),
          x ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, x ∈ a.vars := by
        intro l; induction l with | nil => simp | cons a r ih => simp [ih]
      rcases (hmf Q_s.atoms).mp hxb with ⟨a, ha, hxa⟩
      cases a with
      | rel r args => exact absurd ((hcov_eq x).mp ⟨.rel r args, ha, rfl, hxa⟩) hxnc
      | le y c =>
        have hxy : x = y := Finset.mem_singleton.mp hxa; subst hxy
        have hmem_u : CQAtom.le x c ∈ Q_s.uncoveredIneqs :=
          List.mem_filter.mpr ⟨ha, by simp [(hcov_eq x).not.mpr hxnc]⟩
        have hne_u : Q_s.uncoveredIneqs ≠ [] := fun h => by rw [h] at hmem_u; cases hmem_u
        simp only [ineqBodyVars, ineqAtoms, hne_u, ↓reduceIte]
        exact (hmf _).mpr ⟨.le x c, hmem_u, Finset.mem_singleton_self x⟩
    let Qineq : CQ (splitHeadArity Q.atomSplitArity nRel nIneq) C Voc' :=
      { head := .ineqHead
        head_not_mem := by simp [Voc', Vocab.liftSplitHead_rels]
        headVars := fun i => ineqFvs[i]
        boundVars := (ineqBodyVars \ (Qs0.freeVars.filter fun x => ¬ Qs0.IsCoveredVar x)).toList
        atoms := ineqAtoms
        atoms_nonempty := hineq_ne
        atoms_overVoc := fun a ha => by
          dsimp only [ineqAtoms] at ha; split_ifs at ha with h
          · simp only [List.mem_singleton] at ha; subst ha; exact Voc'.one_mem
          · exact Q_s.atoms_overVoc a (List.mem_filter.mp ha).1
        headVars_eq_free := by
          ext x
          change (x ∈ Finset.univ.image fun i : Fin nIneq => ineqFvs[i]) ↔
            x ∈ ineqBodyVars \ (ineqBodyVars \ (Qs0.freeVars.filter fun y =>
              ¬ Qs0.IsCoveredVar y)).toList.toFinset
          simp only [Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList]
          constructor
          · rintro ⟨i, _, rfl⟩
            have hm := Finset.mem_filter.mp (mem_varList.mp (List.getElem_mem i.isLt))
            exact ⟨hineq_sub _ hm.1 hm.2, fun h => h.2 (Finset.mem_filter.mpr hm)⟩
          · rintro ⟨hxb, hnot⟩
            have hmem : x ∈ Qs0.freeVars.filter fun x => ¬ Qs0.IsCoveredVar x := by
              by_contra hnf; exact hnot ⟨hxb, hnf⟩
            have hmem_l : x ∈ ineqFvs := mem_varList.mpr hmem
            exact ⟨⟨ineqFvs.idxOf x, List.idxOf_lt_length_of_mem hmem_l⟩,
              Finset.mem_univ _, List.getElem_idxOf _⟩ }
    have hrel_part : IsRelPart Q_s Qrel := ⟨List.Perm.refl _, fun x => by
      rw [CQ.freeVars_eq, Qrel.headVars_eq_free]
      change x ∈ relBodyVars \ (relBodyVars \ (Qs0.freeVars.filter fun y =>
        Qs0.IsCoveredVar y)).toList.toFinset ↔ _
      simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList, Finset.mem_filter,
        hrel_bvars, hcov_eq, hQs_fv]
      constructor
      · rintro ⟨hcov, hnot⟩
        refine ⟨?_, hcov⟩; by_contra hnf; exact hnot ⟨hcov, fun h => hnf h.1⟩
      · rintro ⟨hfv, hcov⟩; exact ⟨hcov, fun h => h.2 ⟨hfv, hcov⟩⟩⟩
    have hineq_part : IsIneqPart Q_s Qineq := by
      refine ⟨fun a ha => ?_, fun x => ?_, ?_⟩
      · dsimp only [Qineq, ineqAtoms] at ha; split_ifs at ha with h
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · have hf := (List.mem_filter.mp ha).2; cases a with | le _ _ => rfl | rel _ _ => simp at hf
      · rw [CQ.freeVars_eq, Qineq.headVars_eq_free]
        change x ∈ ineqBodyVars \ (ineqBodyVars \ (Qs0.freeVars.filter fun y =>
          ¬ Qs0.IsCoveredVar y)).toList.toFinset ↔ _
        simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList, Finset.mem_filter,
          hcov_eq, hQs_fv]
        constructor
        · rintro ⟨hxb, hnot⟩; by_contra hnf; exact hnot ⟨hxb, hnf⟩
        · rintro ⟨hfv, hnc⟩; exact ⟨hineq_sub x hfv hnc, fun h => h.2 ⟨hfv, hnc⟩⟩
      · by_cases hu : Q_s.uncoveredIneqs = []
        · right; refine ⟨hu, fun a ha => ?_⟩
          simp only [Qineq, ineqAtoms, hu, ↓reduceIte, List.mem_singleton] at ha; exact ⟨0, ha⟩
        · left; refine ⟨hu, ?_⟩
          simp only [Qineq, ineqAtoms, hu, ↓reduceIte]; exact List.Perm.refl _
    let relIdxs : List (Fin Q.atoms.length) :=
      (List.finRange Q.atoms.length).filter fun i => (Q.atoms[i]).isRel
    have hrelIdxs_nd : relIdxs.Nodup := (List.nodup_finRange _).filter _
    let L' : VocLayout Voc' :=
      { rels := relIdxs.map fun i => .orig (.atom i)
        rels_nodup := hrelIdxs_nd.map fun i₁ i₂ h => by cases h; rfl
        rels_mem := fun s => by
          simp only [List.mem_map, relIdxs, List.mem_filter, List.mem_finRange, true_and, Voc',
            Vocab.liftSplitHead_rels, CQ.atomSplitVoc_rels,
              Finset.mem_image,
              Finset.mem_filter,
            Finset.mem_univ]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨.atom i, ⟨i, hi, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
        consts := L.consts, consts_nodup := L.consts_nodup, consts_mem := L.consts_mem }
    have hmax' : ∀ s ∈ Voc'.rels, splitHeadArity Q.atomSplitArity nRel nIneq s ≤ maxRelAr := by
      intro s hs
      rcases List.mem_map.mp ((L'.rels_mem s).mpr hs) with ⟨i, hi, rfl⟩
      have hisrel := (List.mem_filter.mp hi).2
      cases heq : Q.atoms[i] with
      | le _ _ => simp [heq, CQAtom.isRel_eq] at hisrel
      | rel r args =>
        have hr : r ∈ Voc.rels := by
          have := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt); rwa [heq] at this
        simpa [splitHeadArity_orig, splitHeadArity_relHead, splitHeadArity_ineqHead,
          CQ.atomSplitArity_head, CQ.atomSplitArity_atom, heq] using hmax r hr
    have hQrel_noIneq : Qrel.HasNoIneq := fun a ha => (List.mem_filter.mp ha).2
    have hQrel_qh : Qrel.IsQHierarchical :=
      (cor_query_with_ineq_covered_q_hierarchical_iff Q_s Qrel hrel_part).mp
        (Qs0.liftSplitHead_isCoveredQHierarchical nRel nIneq
          (Q.atomSplit_isCoveredQHierarchical_iff.mpr hqh))
    have hrel_maint : CQMaintainable ops L' maxRelAr hmax' Qrel :=
      prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable
        S L' hmax' hQrel_noIneq hQrel_qh
    let redDb : Database K Voc → Database K Voc' :=
      fun db => (Q.atomSplitReduce db).liftSplitHead nRel nIneq
    have hred_size : ∀ db, (redDb db).size ≤ (Q.atoms.length + 1) * (db.size + 1) := by
      intro db
      have hsum_le : (Voc'.rels.attach.sum fun s =>
          (splitHeadArity Q.atomSplitArity nRel nIneq s.1 + 1) *
            ((redDb db).relVal s.1 s.2).support.card) ≤ Q.atoms.length * db.size := by
        have heach : ∀ s ∈ Voc'.rels.attach,
            (splitHeadArity Q.atomSplitArity nRel nIneq s.1 + 1) *
              ((redDb db).relVal s.1 s.2).support.card ≤ db.size := by
          intro ⟨s, hs⟩ _
          rcases List.mem_map.mp ((L'.rels_mem s).mpr hs) with ⟨i, hi, rfl⟩
          have hisrel : (Q.atoms[i]).isRel = true := (List.mem_filter.mp hi).2
          cases heq : Q.atoms[i] with
          | le _ _ => simp [heq, CQAtom.isRel_eq] at hisrel
          | rel r args =>
            have hr : r ∈ Voc.rels := by
              have := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt); rwa [heq] at this
            have har : splitHeadArity Q.atomSplitArity nRel nIneq (.orig (.atom i)) = arity r := by
              simp [splitHeadArity_orig,
                CQ.atomSplitArity_atom, heq]
            have hcard_le : ((redDb db).relVal (.orig (.atom i)) hs).support.card ≤
                (db.relVal r hr).support.card := by
              refine Finset.card_le_card_of_injOn (fun d => finCast har.symm d) ?_ ?_
              · intro d hd
                rw [Finset.mem_coe, Finsupp.mem_support_iff] at hd ⊢
                have hhs : AtomSplitRel.atom i ∈ Q.atomSplitVoc.rels := by
                  simp only [CQ.atomSplitVoc_rels, Finset.mem_image,
                    Finset.mem_filter, Finset.mem_univ,
                    true_and]; exact ⟨i, hisrel, rfl⟩
                let d₀ : Fin (Q.atomSplitArity (.atom i)) → ℕ+ := d
                have har₀ : Q.atomSplitArity (.atom i) = arity r := har
                have hval : (Q.atomSplitReduce db).relVal (.atom i) hhs d₀ =
                    if TupleMatchesVars (finCast har₀.symm d₀) args ∧
                        ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                          CQAtom.le (args j) c ∈ Q.atoms →
                            (finCast har₀.symm d₀) j ≤ db.constVal c hc
                    then db.relVal r hr (finCast har₀.symm d₀) else 0 := by
                  rw [Q.atomSplitReduce_relVal_rel db i heq hr hhs har₀ d₀]
                  dsimp only; split_ifs <;> rfl
                change (Q.atomSplitReduce db).relVal (.atom i) hhs d₀ ≠ 0 at hd
                rw [hval] at hd; split_ifs at hd; · exact hd
                · exact absurd rfl hd
              · intro d₁ _ d₂ _ hdeq; funext j
                simpa [finCast_apply] using congrFun hdeq ⟨j.val, har ▸ j.isLt⟩
            have hterm : (arity r + 1) * (db.relVal r hr).support.card ≤ db.size := by
              rw [Database.size_eq]
              exact le_trans (Finset.single_le_sum (f := fun t : {t // t ∈ Voc.rels} =>
                (arity t.1 + 1) * (db.relVal t.1 t.2).support.card)
                (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)) (Nat.le_add_right _ _)
            exact le_trans (Nat.mul_le_mul (by rw [har]) hcard_le) hterm
        calc (Voc'.rels.attach.sum _)
            ≤ Voc'.rels.attach.sum (fun _ => db.size) := Finset.sum_le_sum heach
          _ = Voc'.rels.card * db.size := by simp
          _ ≤ Q.atoms.length * db.size := Nat.mul_le_mul_right _ (by
              have h1 : Voc'.rels.card = L'.rels.length := by
                rw [← List.toFinset_card_of_nodup L'.rels_nodup]; congr 1; ext s; simp [L'.rels_mem]
              rw [h1]; change (relIdxs.map _).length ≤ Q.atoms.length
              rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp))
      have hcc : Voc.consts.card ≤ db.size := Nat.le_add_left _ _
      change (Voc'.rels.attach.sum _) + Voc.consts.card ≤ (Q.atoms.length + 1) * (db.size + 1)
      nlinarith
    let mkRule : ∀ i : Fin Q.atoms.length, (Q.atoms[i]).isRel = true → UpdFwdRule Voc Voc' :=
      fun i hisrel =>
        match heq : Q.atoms[i] with
        | .le _ _ => False.elim (by simp [heq, CQAtom.isRel_eq] at hisrel)
        | .rel r args =>
          { srcRel := r
            srcMem := by
              have := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt); rwa [heq] at this
            dstRel := .orig (.atom i)
            dstMem := (L'.rels_mem _).mp (List.mem_map.mpr
              ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hisrel⟩, rfl⟩)
            arityEq := by simp [splitHeadArity_orig,
              CQ.atomSplitArity_atom, heq]
            mode := true
            eqPairs := ((List.finRange (arity r)).flatMap fun j₁ =>
              (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter fun p =>
                decide (args p.1 = args p.2)
            ineqChecks := (List.finRange (arity r)).flatMap fun j =>
              Q.atoms.filterMap fun a =>
                match a with
                | .le x c => if x = args j then some (j, c) else none
                | .rel _ _ => none
            ineqConstsMem := by
              intro p hp
              rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
              rcases List.mem_filterMap.mp ha with ⟨a, haQ, hsome⟩
              cases a with
              | rel _ _ => simp at hsome
              | le x c =>
                by_cases hx : x = args j
                · simp only [hx, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
                  exact Q.atoms_overVoc _ haQ
                · simp [hx] at hsome }
    let rules : List (UpdFwdRule Voc Voc') :=
      relIdxs.attach.map fun ⟨i, hi⟩ => mkRule i (List.mem_filter.mp hi).2
    have hrule_dst : ∀ i (hisrel : (Q.atoms[i]).isRel = true),
        (mkRule i hisrel).dstRel = .orig (.atom i) := fun i hisrel => by
      dsimp only [mkRule]; split
      · rename_i _ _ heq; rw [heq] at hisrel; cases hisrel
      · rfl
    have hrules_nd : (rules.map UpdFwdRule.dstRel).Nodup := by
      have heq : rules.map UpdFwdRule.dstRel =
          relIdxs.map fun i => SplitHeadSym.orig (.atom i) := by
        dsimp only [rules]; rw [List.map_map]
        have h1 : (relIdxs.attach.map fun ⟨i, hi⟩ => (mkRule i (List.mem_filter.mp hi).2).dstRel) =
            relIdxs.attach.map fun ⟨i, _⟩ => SplitHeadSym.orig (.atom i) :=
          List.map_congr_left fun ⟨i, hi⟩ _ => hrule_dst i (List.mem_filter.mp hi).2
        change (relIdxs.attach.map fun ⟨i, hi⟩ => (mkRule i (List.mem_filter.mp hi).2).dstRel) = _
        rw [h1]
        have hattach : ∀ (l : List (Fin Q.atoms.length)),
            l.attach.map (fun x => SplitHeadSym.orig (AtomSplitRel.atom x.1)) =
              l.map (fun i => SplitHeadSym.orig (AtomSplitRel.atom i)) := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => simp [List.attach_cons]
        exact hattach relIdxs
      rw [heq]; exact hrelIdxs_nd.map fun i₁ i₂ h => by cases h; rfl
    have hrules_eq : ∀ db u,
        rules.foldl (fun acc rule => rule.applyTo db acc u) (redDb db) =
          redDb (db.applyUpdate u) := by
      intro db u
      rcases foldl_applyTo_spec rules hrules_nd db (redDb db) u with ⟨hc_f, _, hmem_f⟩
      apply Database.ext
      · funext c hc; rw [hc_f c hc]; cases u <;> rfl
      · funext s hs
        rcases List.mem_map.mp ((L'.rels_mem s).mpr hs) with ⟨i, hi, rfl⟩
        have hisrel : (Q.atoms[i]).isRel = true := (List.mem_filter.mp hi).2
        let rule := mkRule i hisrel
        have hrule_in : rule ∈ rules :=
          List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_attach _ _, rfl⟩
        have hdst_eq : rule.dstRel = .orig (.atom i) := hrule_dst i hisrel
        have hf_at : (rules.foldl (fun acc r => r.applyTo db acc u) (redDb db)).relVal
            (.orig (.atom i)) hs = (rule.applyTo db (redDb db) u).relVal (.orig (.atom i)) hs := by
          have hgen : ∀ (s' : SplitHeadSym (AtomSplitRel Q.atoms.length)) (hs' : s' ∈ Voc'.rels),
              rule.dstRel = s' →
              (rules.foldl (fun acc r => r.applyTo db acc u) (redDb db)).relVal s' hs' =
                (rule.applyTo db (redDb db) u).relVal s' hs' := by
            rintro _ hs' rfl; exact hmem_f rule hrule_in hs'
          exact hgen _ hs hdst_eq
        rw [hf_at]
        cases heq : Q.atoms[i] with
        | le _ _ => simp [heq, CQAtom.isRel_eq] at hisrel
        | rel r args =>
          have hr : r ∈ Voc.rels := by
            have := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt); rwa [heq] at this
          have har : splitHeadArity Q.atomSplitArity nRel nIneq (.orig (.atom i)) = arity r := by
            simp [splitHeadArity_orig,
              CQ.atomSplitArity_atom, heq]
          let rl0 : UpdFwdRule Voc Voc' :=
            { srcRel := r, srcMem := hr, dstRel := .orig (.atom i), dstMem := hs,
              arityEq := har.symm, mode := true,
              eqPairs := ((List.finRange (arity r)).flatMap fun j₁ =>
                (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter fun p =>
                  decide (args p.1 = args p.2),
              ineqChecks := (List.finRange (arity r)).flatMap fun j =>
                Q.atoms.filterMap fun a =>
                  match a with
                  | .le x c => if x = args j then some (j, c) else none
                  | .rel _ _ => none,
              ineqConstsMem := by
                intro p hp; rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
                rcases List.mem_filterMap.mp ha with ⟨a, haQ, hsome⟩
                cases a with
                | rel _ _ => simp at hsome
                | le x c =>
                  by_cases hx : x = args j
                  · simp only [hx, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
                    exact Q.atoms_overVoc _ haQ
                  · simp [hx] at hsome }
          have hrule_eq : rule = rl0 := by
            dsimp only [rule, mkRule, rl0]; split
            · rename_i _ _ h'; rw [heq] at h'; cases h'
            · rename_i r' args' h'; rw [heq] at h'; cases h'; rfl
          have hpred_iff : ∀ (db₀ : Database K Voc) (d : Fin (arity r) → ℕ+),
              rl0.evalPred db₀ d = true ↔
                TupleMatchesVars d args ∧
                  ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args j) c ∈ Q.atoms → d j ≤ db₀.constVal c hc := by
            intro db₀ d
            simp only [rl0, UpdFwdRule.evalPred_eq]
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨heq_p, hineq_p⟩
              refine ⟨fun j₁ j₂ hj => heq_p (j₁, j₂) (List.mem_filter.mpr
                ⟨List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
                  List.mem_map.mpr ⟨j₂, List.mem_finRange _, rfl⟩⟩, decide_eq_true hj⟩),
                fun j c hc hle => hineq_p (j, c) (List.mem_flatMap.mpr
                  ⟨j, List.mem_finRange _,
                    List.mem_filterMap.mpr ⟨.le (args j) c, hle, by simp⟩⟩) hc⟩
            · rintro ⟨htm, hle⟩
              refine ⟨fun ⟨a, b⟩ hp => htm a b (of_decide_eq_true (List.mem_filter.mp hp).2),
                fun ⟨a, c⟩ hp hc => ?_⟩
              rcases List.mem_flatMap.mp hp with ⟨j, _, ha⟩
              rcases List.mem_filterMap.mp ha with ⟨at', haQ, hsome⟩
              cases at' with
              | rel _ _ => simp at hsome
              | le x c' =>
                by_cases hx : x = args j
                · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                  rcases hsome with ⟨rfl, rfl⟩; exact hle j c' hc (hx ▸ haQ)
                · simp [hx] at hsome
          have hred_at : ∀ (db₀ : Database K Voc)
              (d : Fin (splitHeadArity Q.atomSplitArity nRel nIneq (.orig (.atom i))) → ℕ+),
              (redDb db₀).relVal (.orig (.atom i)) hs d =
                if TupleMatchesVars (finCast har.symm d) args ∧
                    ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                      CQAtom.le (args j) c ∈ Q.atoms →
                        (finCast har.symm d) j ≤ db₀.constVal c hc
                then db₀.relVal r hr (finCast har.symm d) else 0 := by
            intro db₀ d
            have hhs : AtomSplitRel.atom i ∈ Q.atomSplitVoc.rels := by
              simp only [CQ.atomSplitVoc_rels, Finset.mem_image,
                Finset.mem_filter, Finset.mem_univ,
                true_and]; exact ⟨i, hisrel, rfl⟩
            change (Q.atomSplitReduce db₀).relVal (.atom i) hhs d = _
            rw [Q.atomSplitReduce_relVal_rel db₀ i heq hr hhs har d]
            dsimp only; split_ifs <;> first | rfl | contradiction
          ext d
          rw [hrule_eq, hred_at (db.applyUpdate u) d]
          cases u with
          | insert r₀ hr₀ t₀ k =>
            simp only [UpdFwdRule.applyTo_insert]
            by_cases hrr : r₀ = r
            · subst hrr
              have hpr : rl0.evalPred db (finCast (congrArg arity (Eq.symm rfl)) t₀) = true ↔
                  TupleMatchesVars t₀ args ∧
                    ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                      CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc := hpred_iff db t₀
              rw [dite_eq_left rfl]
              by_cases hcond : TupleMatchesVars t₀ args ∧
                  ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc
              · rw [ite_eq_left (hpr.mpr hcond)]
                simp only [Database.applyUpdate_eq, rl0, ↓reduceDIte]
                simp only [Finsupp.add_apply, Finsupp.single_apply, hred_at db d]
                by_cases hdt : finCast har.symm d = t₀
                · have hdt' : finCast har (finCast (congrArg arity rfl) t₀) = d := by
                    funext j; have := congrFun hdt ⟨j.val, har ▸ j.isLt⟩
                    simpa [finCast_apply] using this.symm
                  rw [hdt, hdt']; simp only [↓reduceIte]; rw [ite_eq_left hcond, ite_eq_left hcond]
                · have hdt' : finCast har (finCast (congrArg arity rfl) t₀) ≠ d :=
                    fun h => hdt (by
                      funext j; have := congrFun h ⟨j.val, har.symm ▸ j.isLt⟩
                      simpa [finCast_apply] using this.symm)
                  simp only [hdt', ↓reduceIte, add_zero]
                  split_ifs with hc heq
                  · exact absurd heq.symm hdt
                  · exact (add_zero _).symm
                  · rfl
              · rw [ite_eq_right (fun h => absurd (hpr.mp h) hcond), hred_at db d]
                simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply,
                  Finsupp.single_apply]
                split_ifs with hcd hteq
                · exact absurd (hteq ▸ hcd) hcond
                · simp
                · rfl
            · rw [dite_eq_right hrr, hred_at db d]
              simp only [Database.applyUpdate_eq, Ne.symm hrr, ↓reduceDIte]
          | delete r₀ hr₀ t₀ =>
            simp only [UpdFwdRule.applyTo_delete]
            by_cases hrr : r₀ = r
            · subst hrr
              have hpr : rl0.evalPred db (finCast (congrArg arity (Eq.symm rfl)) t₀) = true ↔
                  TupleMatchesVars t₀ args ∧
                    ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                      CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc := hpred_iff db t₀
              rw [dite_eq_left rfl]
              by_cases hcond : TupleMatchesVars t₀ args ∧
                  ∀ (j : Fin (arity r₀)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                    CQAtom.le (args j) c ∈ Q.atoms → t₀ j ≤ db.constVal c hc
              · rw [ite_eq_left (hpr.mpr hcond)]
                simp only [Database.applyUpdate_eq, rl0, ↓reduceDIte]
                simp only [Finsupp.erase_apply, hred_at db d]
                by_cases hdt : finCast har.symm d = t₀
                · have hdt' : d = finCast har (finCast (congrArg arity rfl) t₀) := by
                    funext j; have := congrFun hdt ⟨j.val, har ▸ j.isLt⟩
                    simpa [finCast_apply] using this
                  rw [hdt, hdt']; simp only [↓reduceIte, ite_self]
                · have hdt' : d ≠ finCast har (finCast (congrArg arity rfl) t₀) :=
                    fun h => hdt (by
                      funext j; have := congrFun h ⟨j.val, har.symm ▸ j.isLt⟩
                      simpa [finCast_apply] using this)
                  simp only [hdt', hdt, ↓reduceIte]
              · rw [ite_eq_right (fun h => absurd (hpr.mp h) hcond), hred_at db d]
                simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.erase_apply]
                split_ifs with hcd hteq
                · exact absurd (hteq ▸ hcd) hcond
                · rfl
                · rfl
            · rw [dite_eq_right hrr, hred_at db d]
              simp only [Database.applyUpdate_eq, Ne.symm hrr, ↓reduceDIte]
    let maxAr : ℕ := L.rels.foldl (fun acc r => max acc (arity r)) 0
    let C_step := 12 * (maxAr * maxAr) + 9 * (maxAr * Q.atoms.length) + 10 * maxAr + 20
    let C_red := 3 * L.consts.length + relIdxs.length * (C_step + 12) + 5
    have hred_valid : (atomSplitReduceProg L Q relIdxs).Valid ops :=
      ⟨copyConstsProg_valid ops _ _, URAMStmt.seqList_valid ops fun s hs => by
        rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩
        exact atomSplitStepOf_valid ops L Q relIdxs ri⟩
    have hcomb := prodBox_dyn_combine_spec ops L L' rfl hmax hmax' Q_s Qrel Qineq
      hrel_part hineq_part hrel_maint redDb (fun _ _ _ _ => rfl)
      (fun db => Qs0.liftSplitHead_isAtomConsistent nRel nIneq
        (Q.atomSplitReduce_isAtomConsistent db))
      (M_sz := Q.atoms.length + 1) (C_red := C_red) hred_size
      (atomSplitReduceProg L Q relIdxs) hred_valid
      (fun db σ hconsts hrels hhi hrg hkrg =>
        atomSplitReduceProg_exec ops L Q nRel nIneq L' rfl rfl db σ hconsts hrels hhi hrg hkrg)
      rules hrules_eq useNatCast hnc (fun h db => hbool h nRel nIneq Qineq (redDb db))
    rcases hcomb with ⟨A, C_p, C_u, C_d, Inv, hp, hu, he, hpres⟩
    refine ⟨A, C_p, C_u, C_d, Inv, hp, hu, fun db σ hvd hinv => ?_, hpres⟩
    rcases he db σ hvd hinv with ⟨σ_e, t_i, outs, hex, ht, htr, hnd, hmem⟩
    refine ⟨σ_e, t_i, outs, hex, ht, htr, hnd, fun p => (hmem p).trans ?_⟩
    have heq_set : (Qs0.liftSplitHead nRel nIneq).ansEnum
        ((Q.atomSplitReduce db).liftSplitHead nRel nIneq) = Q.ansEnum db := by
      rw [Qs0.liftSplitHead_ansEnum_eq, ← Q.atomSplit_ansEnum_eq]
    change p ∈ (Qs0.liftSplitHead nRel nIneq).ansEnum
      ((Q.atomSplitReduce db).liftSplitHead nRel nIneq) ↔ p ∈ Q.ansEnum db
    rw [heq_set]
    rfl

/-- **Theorem (`theo:q-hierarchical-upper-bound`, sharp covered form)**: Every covered
q-hierarchical CQ (with arbitrary inequalities and self-joins) is `CQMaintainable` over any
sum-maintainable zero-divisor-free commutative semiring with `ops.allowNatCast = true`. -/
public theorem theo_q_hierarchical_upper_bound_covered [NoZeroDivisors K]
    {ops : URAMOps K} (hnc : ops.allowNatCast = true) (S : SumMaintainable ops)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hqh : Q.IsCoveredQHierarchical) :
    CQMaintainable ops L maxRelAr hmax Q :=
  theo_q_hierarchical_upper_bound_aux S L hmax Q hqh
    (fun honly => lem_ineq_part_maintainable ops hnc L hmax Q honly)
    true (fun _ => hnc) (fun h => nomatch h)

/-- **Theorem (`theo:q-hierarchical-upper-bound`, strict form)**: Every strict q-hierarchical CQ is
`CQMaintainable` over any sum-maintainable zero-divisor-free commutative semiring with
`ops.allowNatCast = true`. -/
public theorem theo_q_hierarchical_upper_bound [NoZeroDivisors K]
    {ops : URAMOps K} (hnc : ops.allowNatCast = true) (S : SumMaintainable ops)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hqh : Q.IsQHierarchical) :
    CQMaintainable ops L maxRelAr hmax Q :=
  theo_q_hierarchical_upper_bound_covered hnc S L hmax Q hqh.toCoveredQHierarchical

/-- **Theorem (`theo:q-hierarchical-upper-bound`, `BoolSemiring` covered variant)**: Every covered
q-hierarchical CQ is `CQMaintainable` over `BoolSemiring` under `URAMOps.standard BoolSemiring`. -/
public theorem theo_q_hierarchical_upper_bound_covered_bool
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hqh : Q.IsCoveredQHierarchical) :
    CQMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q :=
  theo_q_hierarchical_upper_bound_aux sumMaintainable_boolSemiring L hmax Q hqh
    (fun honly => lem_ineq_part_maintainable_bool (URAMOps.standard BoolSemiring) L hmax Q honly)
    false (fun h => nomatch h) (fun _ _ _ Q' db' => Q'.ineqWeight_bool db')

/-- **Theorem (`theo:q-hierarchical-upper-bound`, `BoolSemiring` strict variant)**: Every strict
q-hierarchical CQ is `CQMaintainable` over `BoolSemiring` under `URAMOps.standard BoolSemiring`. -/
public theorem theo_q_hierarchical_upper_bound_bool
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hqh : Q.IsQHierarchical) :
    CQMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q :=
  theo_q_hierarchical_upper_bound_covered_bool L hmax Q hqh.toCoveredQHierarchical

end UnconditionalQH

end

end Papers.arxiv_2310_04118
