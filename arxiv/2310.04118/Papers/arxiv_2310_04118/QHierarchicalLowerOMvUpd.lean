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

public import Papers.arxiv_2310_04118.QHierarchicalLowerOMvProg

/-!
# OMv `URAM` Single-Tuple and Vector-Update Gadgets

Implements and verifies the dynamic update subprograms used during each OMv online query round:
- `omvUpdOneProg` and `omvUpdOneProg_exec`: apply one shifted insert/delete update to `A`;
- `omvUpdVecProg` and `omvUpdVecProg_exec`: apply all vector updates for `v` stored in `nMem 2`.
-/

namespace Papers.arxiv_2310_04118

public section

section OMvUpd

variable {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Single-tuple shifted update gadget: given `val` in `nReg 1`, fills `nReg (2 + k)` (`val` if
`args k = vTarget` else `1`), sets `nReg 0 := kind`, `kReg 0 := (if kind = 1 then 1 else 0)`,
loads shifted update inputs via `loadUpdIntoProg`, and invokes `A.update.shift sh shiftB`. -/
@[expose] public noncomputable def omvUpdOneProg (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_upd : R) (hr_upd : r_upd ∈ Voc.rels) (args : Fin (arity r_upd) → Var) (vTarget : Var)
    (isIns : Bool) (sh shiftB : ℕ) : URAMStmt :=
  URAMStmt.seqList (
    ((List.finRange (arity r_upd)).map fun k =>
      if args k = vTarget then .instr (.nCopy (2 + k.val) 1)
      else .instr (.nConst (2 + k.val) 1)) ++
    [.instr (.nConst 0 (if isIns then 1 else 0)),
     if isIns then .instr (.kOne 0) else .instr (.kZero 0),
     loadUpdIntoProg L hmax r_upd hr_upd A.updKindReg A.updRelReg A.updArgRegs A.updKReg sh,
     A.update.shift sh shiftB]
  )

public theorem omvUpdOneProg_valid (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_upd : R) (hr_upd : r_upd ∈ Voc.rels) (args : Fin (arity r_upd) → Var) (vTarget : Var)
    (isIns : Bool) (sh shiftB : ℕ) :
    (omvUpdOneProg L hmax A r_upd hr_upd args vTarget isIns sh shiftB).Valid
      (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨k, _, rfl⟩ | rfl | rfl | rfl | rfl
  · split_ifs <;> trivial
  · trivial
  · split_ifs <;> trivial
  · exact loadUpdIntoProg_valid _ _ _ _ _ _ _ _ _ _
  · exact URAMStmt.shift_valid sh shiftB A.update_valid

/-- Vector-update gadget: loads `n` from `nMem 0 0` into `nReg (sh - 2)`, iterates `j` in
`nReg (sh - 3)` from `0` to `n - 1`, and whenever `nMem 2 j ≠ 0` runs `omvUpdOneProg` with
`nReg 1 := j + 1`. Uses scratch registers `sh - 4 .. sh - 1` (strictly above `2 + maxRelAr` and
strictly below `sh`). -/
@[expose] public noncomputable def omvUpdVecProg (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_y : R) (hr_y : r_y ∈ Voc.rels) (args_y : Fin (arity r_y) → Var) (y : Var)
    (isIns : Bool) (sh shiftB : ℕ) : URAMStmt :=
  let regN := sh - 2
  let regJ := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  let body := URAMStmt.seqList [
    .instr (.nLoad regF 2 regJ),
    .ifnz regF
      (URAMStmt.seqList [
        .instr (.nConst 1 1), .instr (.nBin .add 1 regJ 1),
        omvUpdOneProg L hmax A r_y hr_y args_y y isIns sh shiftB])
      .skip,
    .instr (.nConst regF 1), .instr (.nBin .add regJ regJ regF),
    .instr (.nBin .lt regC regJ regN)]
  URAMStmt.seqList [
    .instr (.nConst regF 0), .instr (.nLoad regN 0 regF),
    .instr (.nConst regJ 0), .instr (.nBin .lt regC regJ regN),
    .whileNz regC body]

public theorem omvUpdVecProg_valid (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (r_y : R) (hr_y : r_y ∈ Voc.rels) (args_y : Fin (arity r_y) → Var) (y : Var)
    (isIns : Bool) (sh shiftB : ℕ) :
    (omvUpdVecProg L hmax A r_y hr_y args_y y isIns sh shiftB).Valid
      (URAMOps.standard BoolSemiring) := by
  refine URAMStmt.seqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · refine URAMStmt.seqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl
    · trivial
    · refine ⟨?_, trivial⟩
      refine URAMStmt.seqList_valid _ fun s'' hs'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs''
      rcases hs'' with rfl | rfl | rfl
      · trivial
      · trivial
      · exact omvUpdOneProg_valid L hmax A r_y hr_y args_y y isIns sh shiftB
    · trivial
    · trivial
    · trivial

/-- Execution specification of `omvUpdOneProg`: preserves banks `< shiftB` and registers
`2 + arity r_upd .. sh - 1`, and advances `Inv M_dom db` to `Inv M_dom (db.applyUpdate u)`. -/
public theorem omvUpdOneProg_exec (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (C_u : ℕ) (Inv : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop)
    (M_dom : ℕ+)
    (hu : ∀ db σ u, Database.ActiveDomainBounded M_dom db → u.Bounded M_dom → Inv M_dom db σ →
      ∃ σ' t_u,
        URAMExec (URAMOps.standard BoolSemiring) A.update
          (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u ∧ Inv M_dom (db.applyUpdate u) σ')
    (r_upd : R) (hr_upd : r_upd ∈ Voc.rels) (args : Fin (arity r_upd) → Var) (vTarget : Var)
    (isIns : Bool) (sh shiftB : ℕ) (hsh : 2 + maxRelAr + 16 ≤ sh)
    (db : Database BoolSemiring Voc) (hB : Database.ActiveDomainBounded M_dom db)
    (val : ℕ+) (hvalM : val ≤ M_dom) (σ : URAMState BoolSemiring)
    (hreg1 : σ.nReg 1 = val.val) (hinv : Inv M_dom db (σ.shiftedView sh shiftB)) :
    let tup : Fin (arity r_upd) → ℕ+ := fun k => if args k = vTarget then val else 1
    let u : Database.Update BoolSemiring Voc :=
      if isIns then .insert r_upd hr_upd tup 1 else .delete r_upd hr_upd tup
    ∃ σ' t,
      URAMExec (URAMOps.standard BoolSemiring)
        (omvUpdOneProg L hmax A r_upd hr_upd args vTarget isIns sh shiftB) σ σ' t ∧
      t ≤ 2 * arity r_upd + C_u + 8 ∧
      (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      (∀ r, 2 + arity r_upd ≤ r → r < sh → σ'.nReg r = σ.nReg r) ∧
      Inv M_dom (db.applyUpdate u) (σ'.shiftedView sh shiftB) := by
  intro tup u
  let ops := URAMOps.standard BoolSemiring
  have har : arity r_upd ≤ maxRelAr := hmax r_upd hr_upd
  let mkArg : Fin (arity r_upd) → URAMStmt := fun k =>
    if args k = vTarget then .instr (.nCopy (2 + k.val) 1) else .instr (.nConst (2 + k.val) 1)
  have hargs_loop : ∀ (k : ℕ) (hk : k ≤ arity r_upd) (s : URAMState BoolSemiring),
      s.nReg 1 = val.val →
      ∃ s' t, URAMExec ops (URAMStmt.seqList (((List.finRange (arity r_upd)).drop k).map mkArg))
          s s' t ∧
        t ≤ arity r_upd - k ∧
        s'.nMem = s.nMem ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ r, r < 2 + k ∨ 2 + arity r_upd ≤ r → s'.nReg r = s.nReg r) ∧
        (∀ j : Fin (arity r_upd), k ≤ j.val → s'.nReg (2 + j.val) = (tup j).val) := by
    intro k hk
    induction hrem : arity r_upd - k generalizing k with
    | zero =>
      intro s _
      have hd : (List.finRange (arity r_upd)).drop k = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hd, List.map_nil]
      exact ⟨s, 0, .skip s, by omega, rfl, rfl, rfl, fun _ _ => rfl, fun j hj => by omega⟩
    | succ rem ih =>
      intro s hs1
      have hklt : k < arity r_upd := by omega
      let jk : Fin (arity r_upd) := ⟨k, hklt⟩
      have hd : (List.finRange (arity r_upd)).drop k =
          jk :: (List.finRange (arity r_upd)).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hklt])]; simp [jk]
      have hst : ∃ s₁, URAMExec ops (mkArg jk) s s₁ 1 ∧
          s₁.nMem = s.nMem ∧ s₁.kMem = s.kMem ∧ s₁.kReg = s.kReg ∧
          (∀ r, r ≠ 2 + k → s₁.nReg r = s.nReg r) ∧ s₁.nReg (2 + k) = (tup jk).val := by
        dsimp only [mkArg]
        by_cases h : args jk = vTarget
        · simp only [h, ↓reduceIte]
          let s₁ := (URAMInstr.nCopy (2 + k) 1).step ops s
          exact ⟨s₁, .instr _ _, rfl, rfl, rfl,
            fun r hr => by simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            by simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq, hs1, tup, h]⟩
        · simp only [h, ↓reduceIte]
          let s₁ := (URAMInstr.nConst (2 + k) 1).step ops s
          exact ⟨s₁, .instr _ _, rfl, rfl, rfl,
            fun r hr => by simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            by simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq, tup, h]⟩
      rcases hst with ⟨s₁, hex₁, hnm₁, hkm₁, hkr₁, hr₁, hat₁⟩
      rcases ih (k + 1) (by omega) (by omega) s₁ ((hr₁ 1 (by omega)).trans hs1) with
        ⟨s₂, t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hr₂, hdone₂⟩
      rw [hd, List.map_cons]
      have hseq : URAMExec ops
          (URAMStmt.seqList (mkArg jk :: ((List.finRange (arity r_upd)).drop (k + 1)).map mkArg))
          s s₂ (1 + t₂) := by
        cases htail : ((List.finRange (arity r_upd)).drop (k + 1)).map mkArg with
        | nil => rw [htail] at hex₂; cases hex₂; simpa  using hex₁
        | cons b bs => rw [htail] at hex₂; simpa  using URAMExec.seq hex₁ hex₂
      refine ⟨s₂, 1 + t₂, hseq, by omega, hnm₂.trans hnm₁, hkm₂.trans hkm₁, hkr₂.trans hkr₁,
        fun r hr => (hr₂ r (by omega)).trans (hr₁ r (by omega)), fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · have : j = jk := Fin.ext hjk; subst this
        exact (hr₂ (2 + k) (by omega)).trans hat₁
      · exact hdone₂ j (by omega)
  rcases hargs_loop 0 (Nat.zero_le _) σ hreg1 with
    ⟨s1, t1, hex1, ht1, hnm1, hkm1, hkr1, hr1, hat1⟩
  let s2 := (URAMInstr.nConst 0 (if isIns then 1 else 0)).step ops s1
  let s3 := (if isIns then URAMInstr.kOne 0 else URAMInstr.kZero 0).step ops s2
  have hex23 : URAMExec ops
      (URAMStmt.seqList [.instr (.nConst 0 (if isIns then 1 else 0)),
        if isIns then .instr (.kOne 0) else .instr (.kZero 0)]) s1 s3 2 := by
    cases isIns <;> exact .seq (.instr _ _) (.instr _ _)
  have hs3_view : s3.shiftedView sh shiftB = σ.shiftedView sh shiftB := by
    ext r
    · simp only [URAMState.shiftedView_eq, s3, s2]
      have hr_ge : 2 + arity r_upd ≤ r + sh := by omega
      have hne0 : r + sh ≠ 0 := by omega
      cases isIns <;>
        simp [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne hne0, hr1 (r + sh) (Or.inr hr_ge)]
    · simp only [URAMState.shiftedView_eq, s3, s2]
      have hne0 : r + sh ≠ 0 := by omega
      cases isIns <;>
        simp [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
          Function.update_of_ne hne0, hkr1]
    · simp only [URAMState.shiftedView_eq, s3, s2]
      cases isIns <;> simp [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, hnm1]
    · simp only [URAMState.shiftedView_eq, s3, s2]
      cases isIns <;> simp [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, hkm1]
  rcases loadUpdIntoProg_exec_uncond ops L hmax r_upd hr_upd
      A.updKindReg A.updRelReg A.updArgRegs A.updKReg sh shiftB (by omega) (by omega) u s3 (by
        cases isIns <;>
          exact ⟨rfl, by simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq],
            by simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq],
            fun j => by
              simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
                hat1 j (Nat.zero_le _)]⟩)
    with ⟨s4, t4, hex4, ht4, hnm4, hkm4, hlo4, hview4⟩
  have hBu : u.Bounded M_dom := by
    cases isIns <;> intro k
    · dsimp only [tup]; split_ifs
      · exact hvalM
      · exact M_dom.pos
    · dsimp only [tup]; split_ifs
      · exact hvalM
      · exact M_dom.pos
  rcases hu db (σ.shiftedView sh shiftB) u hB hBu hinv with ⟨τ', tu, hexu, htu, hinv'⟩
  have hsh_u : URAMExec ops (A.update.shift sh shiftB) s4
      (s4.spliceShift sh shiftB τ') tu := by
    rw [hs3_view] at hview4
    rw [← hview4] at hexu
    exact hexu.shift_from sh shiftB
  let σ' := s4.spliceShift sh shiftB τ'
  have hex_tail : URAMExec ops
      (URAMStmt.seqList [.instr (.nConst 0 (if isIns then 1 else 0)),
        if isIns then .instr (.kOne 0) else .instr (.kZero 0),
        loadUpdIntoProg L hmax r_upd hr_upd A.updKindReg A.updRelReg A.updArgRegs A.updKReg sh,
        A.update.shift sh shiftB]) s1 σ' (2 + (t4 + tu)) := by
    have h2 : URAMExec ops (URAMStmt.seqList [
        loadUpdIntoProg L hmax r_upd hr_upd A.updKindReg A.updRelReg A.updArgRegs A.updKReg sh,
        A.update.shift sh shiftB]) s3 σ' (t4 + tu) := .seq hex4 hsh_u
    exact seqList_append_exec hex23 h2
  have hfull : URAMExec ops (omvUpdOneProg L hmax A r_upd hr_upd args vTarget isIns sh shiftB)
      σ σ' (t1 + (2 + (t4 + tu))) :=
    seqList_append_exec (by simpa using hex1) hex_tail
  have hview' : σ'.shiftedView sh shiftB = τ' := by
    ext r <;> simp [σ', URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  refine ⟨σ', _, hfull, by omega, fun b hb => ⟨?_, ?_⟩, fun r hge hlt => ?_, hview' ▸ hinv'⟩
  · simp only [σ', URAMState.spliceShift_eq, hb, ↓reduceIte, hnm4]
    cases isIns <;> simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
      hnm1]
  · simp only [σ', URAMState.spliceShift_eq, hb, ↓reduceIte, hkm4]
    cases isIns <;> simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
      hkm1]
  · simp only [σ', URAMState.spliceShift_eq, hlt, ↓reduceIte, (hlo4 r hlt).1]
    have hne0 : r ≠ 0 := by omega
    cases isIns <;>
      simp [s3, s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne hne0, hr1 r (Or.inr hge)]

/-- Execution specification of `omvUpdVecProg`: applies `vecUpdates r_y hr_y y args_y v isIns`
to `db` in `≤ (2 * arity r_y + C_u + 16) * n + 6` steps, preserving banks `0 .. shiftB - 1`. -/
public theorem omvUpdVecProg_exec (L : VocLayout Voc) {maxRelAr : ℕ}
    (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr) {outAr : ℕ}
    (A : URAMDynAlg (URAMOps.standard BoolSemiring) outAr maxRelAr)
    (C_u : ℕ) (Inv : ℕ+ → Database BoolSemiring Voc → URAMState BoolSemiring → Prop)
    {n : ℕ} (hn : 0 < n) (v : Fin n → Bool)
    (hu : ∀ db σ u, Database.ActiveDomainBounded ⟨n, hn⟩ db → u.Bounded ⟨n, hn⟩ →
      Inv ⟨n, hn⟩ db σ →
      ∃ σ' t_u,
        URAMExec (URAMOps.standard BoolSemiring) A.update
          (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u ∧ Inv ⟨n, hn⟩ (db.applyUpdate u) σ')
    (r_y : R) (hr_y : r_y ∈ Voc.rels) (args_y : Fin (arity r_y) → Var) (y : Var)
    (isIns : Bool) (sh shiftB : ℕ) (hsh : 2 + maxRelAr + 16 ≤ sh) (hsB : 10 ≤ shiftB)
    (db : Database BoolSemiring Voc) (hB : Database.ActiveDomainBounded ⟨n, hn⟩ db)
    (σ : URAMState BoolSemiring) (hn0 : σ.nMem 0 0 = n)
    (hv : ∀ j : Fin n, σ.nMem 2 j.val = if v j then 1 else 0)
    (hinv : Inv ⟨n, hn⟩ db (σ.shiftedView sh shiftB)) :
    ∃ σ' t,
      URAMExec (URAMOps.standard BoolSemiring)
        (omvUpdVecProg L hmax A r_y hr_y args_y y isIns sh shiftB) σ σ' t ∧
      t ≤ (2 * arity r_y + C_u + 16) * n + 6 ∧
      (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      Inv ⟨n, hn⟩ (applyUpdates db (vecUpdates r_y hr_y y args_y v isIns))
        (σ'.shiftedView sh shiftB) := by
  let ops := URAMOps.standard BoolSemiring
  let regN := sh - 2
  let regJ := sh - 3
  let regF := sh - 4
  let regC := sh - 1
  have har : arity r_y ≤ maxRelAr := hmax r_y hr_y
  let body := URAMStmt.seqList [
    .instr (.nLoad regF 2 regJ),
    .ifnz regF
      (URAMStmt.seqList [
        .instr (.nConst 1 1), .instr (.nBin .add 1 regJ 1),
        omvUpdOneProg L hmax A r_y hr_y args_y y isIns sh shiftB])
      .skip,
    .instr (.nConst regF 1), .instr (.nBin .add regJ regJ regF),
    .instr (.nBin .lt regC regJ regN)]
  let mkUpd : Fin n → Database.Update BoolSemiring Voc := fun j =>
    let tup : Fin (arity r_y) → ℕ+ := fun k =>
      if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1
    if isIns then .insert r_y hr_y tup 1 else .delete r_y hr_y tup
  have hloop : ∀ (rem : ℕ) (j : ℕ) (u : URAMState BoolSemiring)
      (db_c : Database BoolSemiring Voc),
      j + rem = n → Database.ActiveDomainBounded ⟨n, hn⟩ db_c →
      u.nReg regN = n → u.nReg regJ = j →
      u.nReg regC = (if j < n then 1 else 0) →
      (∀ b < shiftB, u.nMem b = σ.nMem b ∧ u.kMem b = σ.kMem b) →
      Inv ⟨n, hn⟩ db_c (u.shiftedView sh shiftB) →
      ∃ u' t, URAMExec ops (.whileNz regC body) u u' t ∧
        t ≤ (2 * arity r_y + C_u + 16) * rem + 1 ∧
        (∀ b < shiftB, u'.nMem b = σ.nMem b ∧ u'.kMem b = σ.kMem b) ∧
        Inv ⟨n, hn⟩
          (applyUpdates db_c ((((List.finRange n).drop j).filter fun k => v k).map mkUpd))
          (u'.shiftedView sh shiftB) := by
    intro rem
    induction rem with
    | zero =>
      intro j u db_c hjn _ _ _ hC hmem hinv_c
      have hC0 : u.nReg regC = 0 := by rw [hC]; simp [show ¬ j < n by omega]
      have hd : (List.finRange n).drop j = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hd]
      exact ⟨u, 1, .while_false hC0, by omega, hmem, hinv_c⟩
    | succ rem ih =>
      intro j u db_c hjn hBc hN hJ hC hmem hinv_c
      have hjlt : j < n := by omega
      have hC1 : u.nReg regC ≠ 0 := by rw [hC, ite_eq_left hjlt]; exact one_ne_zero
      let jf : Fin n := ⟨j, hjlt⟩
      have hdrop : (List.finRange n).drop j = jf :: (List.finRange n).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjlt])]; simp [jf]
      let u1 := (URAMInstr.nLoad regF 2 regJ).step ops u
      have hu1_F : u1.nReg regF = if v jf then 1 else 0 := by
        simp only [u1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hJ,
          (hmem 2 (by omega)).1]
        exact hv jf
      have hu1_N : u1.nReg regN = n := by
        simp [u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regN ≠ regF), hN]
      have hu1_J : u1.nReg regJ = j := by
        simp [u1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regJ ≠ regF), hJ]
      have hu1_view : u1.shiftedView sh shiftB = u.shiftedView sh shiftB := by
        ext r <;> simp [u1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
          Function.update_of_ne (by omega : r + sh ≠ regF)]
      have hstep : ∃ u2 t2 db_next,
          URAMExec ops (.ifnz regF (URAMStmt.seqList [
            .instr (.nConst 1 1), .instr (.nBin .add 1 regJ 1),
            omvUpdOneProg L hmax A r_y hr_y args_y y isIns sh shiftB]) .skip) u1 u2 t2 ∧
          t2 ≤ 2 * arity r_y + C_u + 11 ∧
          u2.nReg regN = n ∧ u2.nReg regJ = j ∧
          (∀ b < shiftB, u2.nMem b = σ.nMem b ∧ u2.kMem b = σ.kMem b) ∧
          Database.ActiveDomainBounded ⟨n, hn⟩ db_next ∧
          Inv ⟨n, hn⟩ db_next (u2.shiftedView sh shiftB) ∧
          db_next = (if v jf then db_c.applyUpdate (mkUpd jf) else db_c) := by
        cases hvj : v jf
        · have hF0 : u1.nReg regF = 0 := by simp [hu1_F, hvj]
          exact ⟨u1, 1, db_c, .ifnz_false hF0 (.skip _), by omega, hu1_N, hu1_J, hmem, hBc,
            hu1_view ▸ hinv_c, rfl⟩
        · have hF1 : u1.nReg regF ≠ 0 := by simp [hu1_F, hvj]
          let u1a := (URAMInstr.nConst 1 1).step ops u1
          let u1b := (URAMInstr.nBin .add 1 regJ 1).step ops u1a
          have hu1b_1 : u1b.nReg 1 = j + 1 := by
            simp [u1b, u1a, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
              Function.update_of_ne (by omega : regJ ≠ 1), hu1_J]
          have hu1b_view : u1b.shiftedView sh shiftB = u.shiftedView sh shiftB := by
            rw [← hu1_view]
            ext r <;> simp [u1b, u1a, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.shiftedView_eq,
              Function.update_of_ne (by omega : r + sh ≠ 1)]
          rcases omvUpdOneProg_exec L hmax A C_u Inv ⟨n, hn⟩ hu r_y hr_y args_y y isIns sh shiftB
              hsh db_c hBc ⟨j + 1, Nat.succ_pos _⟩ hjlt u1b hu1b_1 (hu1b_view ▸ hinv_c) with
            ⟨u2, tu2, hexu2, htu2, hmem2, hreg2, hinv2⟩
          have hex_if : URAMExec ops (.ifnz regF (URAMStmt.seqList [
              .instr (.nConst 1 1), .instr (.nBin .add 1 regJ 1),
              omvUpdOneProg L hmax A r_y hr_y args_y y isIns sh shiftB]) .skip)
              u1 u2 ((1 + (1 + tu2)) + 1) :=
            .ifnz_true hF1 (.seq (.instr _ _) (.seq (.instr _ _) hexu2))
          have hBu : (mkUpd jf).Bounded ⟨n, hn⟩ := by
            cases isIns
            · intro k
              change (if args_y k = y then (⟨j + 1, Nat.succ_pos _⟩ : ℕ+) else 1) ≤ ⟨n, hn⟩
              split_ifs
              · exact hjlt
              · exact hn
            · intro k
              change (if args_y k = y then (⟨j + 1, Nat.succ_pos _⟩ : ℕ+) else 1) ≤ ⟨n, hn⟩
              split_ifs
              · exact hjlt
              · exact hn
          refine ⟨u2, _, db_c.applyUpdate (mkUpd jf), hex_if, by omega,
            (hreg2 regN (by omega) (by omega)).trans (by
              simp [u1b, u1a, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (by omega : regN ≠ 1), hu1_N]),
            (hreg2 regJ (by omega) (by omega)).trans (by
              simp [u1b, u1a, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (by omega : regJ ≠ 1), hu1_J]),
            fun b hb => ⟨(hmem2 b hb).1.trans (hmem b hb).1, (hmem2 b hb).2.trans (hmem b hb).2⟩,
            activeDomainBounded_applyUpdate ⟨n, hn⟩ hBc hBu, hinv2, rfl⟩
      rcases hstep with ⟨u2, t2, db_next, hex2, ht2, hu2_N, hu2_J, hmem2, hBn, hinvn, hdbn⟩
      let u3 := (URAMInstr.nConst regF 1).step ops u2
      let u4 := (URAMInstr.nBin .add regJ regJ regF).step ops u3
      let u5 := (URAMInstr.nBin .lt regC regJ regN).step ops u4
      have hbody : URAMExec ops body u u5 (1 + (t2 + (1 + (1 + 1)))) :=
        .seq (.instr _ _) (.seq hex2 (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))
      have hu5_N : u5.nReg regN = n := by
        simp [u5, u4, u3, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : regN ≠ regC),
          Function.update_of_ne (by omega : regN ≠ regJ),
          Function.update_of_ne (by omega : regN ≠ regF), hu2_N]
      have hu5_J : u5.nReg regJ = j + 1 := by
        simp [u5, u4, u3, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : regJ ≠ regC),
          Function.update_of_ne (by omega : regJ ≠ regF), hu2_J]
      have hu5_C : u5.nReg regC = if j + 1 < n then 1 else 0 := by
        simp [u5, u4, u3, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          Function.update_of_ne (by omega : regN ≠ regJ),
          Function.update_of_ne (by omega : regN ≠ regF),
          Function.update_of_ne (by omega : regJ ≠ regF), hu2_N, hu2_J]
      have hu5_view : u5.shiftedView sh shiftB = u2.shiftedView sh shiftB := by
        ext r <;> simp [u5, u4, u3, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq,
          Function.update_of_ne (by omega : r + sh ≠ regC),
          Function.update_of_ne (by omega : r + sh ≠ regJ),
          Function.update_of_ne (by omega : r + sh ≠ regF)]
      rcases ih (j + 1) u5 db_next (by omega) hBn hu5_N hu5_J hu5_C hmem2
          (hu5_view ▸ hinvn) with ⟨u', t', hex', ht', hmem', hinv'⟩
      have hmul : (2 * arity r_y + C_u + 16) * (rem + 1) =
          (2 * arity r_y + C_u + 16) * rem + (2 * arity r_y + C_u + 16) := Nat.mul_succ _ _
      refine ⟨u', (1 + (t2 + (1 + (1 + 1)))) + t' + 1, .while_true hC1 hbody hex',
        by rw [hmul]; omega, hmem', ?_⟩
      rw [hdrop]
      cases hvj : v jf
      · simp only [List.filter_cons, hvj, Bool.false_eq_true, ↓reduceIte] at hdbn ⊢
        rw [← hdbn]; exact hinv'
      · simp only [List.filter_cons, hvj, ↓reduceIte, List.map_cons, applyUpdates_eq,
          List.foldl_cons] at hdbn ⊢
        rw [← hdbn]; exact hinv'
  let s1 := (URAMInstr.nConst regF 0).step ops σ
  let s2 := (URAMInstr.nLoad regN 0 regF).step ops s1
  let s3 := (URAMInstr.nConst regJ 0).step ops s2
  let s4 := (URAMInstr.nBin .lt regC regJ regN).step ops s3
  have hs4_N : s4.nReg regN = n := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regN ≠ regC),
      Function.update_of_ne (by omega : regN ≠ regJ), hn0]
  have hs4_J : s4.nReg regJ = 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (by omega : regJ ≠ regC)]
  have hs4_C : s4.nReg regC = if 0 < n then 1 else 0 := by
    simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
      Function.update_of_ne (by omega : regN ≠ regJ), hn0]
  have hs4_view : s4.shiftedView sh shiftB = σ.shiftedView sh shiftB := by
    ext r <;> simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
      URAMState.shiftedView_eq,
      Function.update_of_ne (by omega : r + sh ≠ regC),
      Function.update_of_ne (by omega : r + sh ≠ regJ),
      Function.update_of_ne (by omega : r + sh ≠ regN),
      Function.update_of_ne (by omega : r + sh ≠ regF)]
  rcases hloop n 0 s4 db (Nat.zero_add n) hB hs4_N hs4_J hs4_C
      (fun _ _ => ⟨rfl, rfl⟩) (hs4_view ▸ hinv) with ⟨σ', t_l, hex_l, htl, hmem', hinv'⟩
  have hfull : URAMExec ops (omvUpdVecProg L hmax A r_y hr_y args_y y isIns sh shiftB)
      σ σ' (1 + (1 + (1 + (1 + t_l)))) :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_l)))
  exact ⟨σ', _, hfull, by omega, hmem', by simpa [vecUpdates_eq, mkUpd] using hinv'⟩

end OMvUpd

end

end Papers.arxiv_2310_04118
