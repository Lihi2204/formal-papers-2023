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

public import Papers.arxiv_2310_04118.URAMTrieAndSim

import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# Non-Uniform Fixed-`M` Maintainability Counterexample (Appendix C)

Proves `bounded_nonuniform_maintainable_counterexample`: if the dynamic algorithm and constant
bounds are allowed to depend on a fixed active-domain bound `M : ℕ+`, then even the canonical
non-q-hierarchical, self-join-free CQ `Q(x) :- R(x, y), S(y)` is `CQBoundedMaintainable`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 2. Non-Uniform Fixed-`M` Maintainability Counterexample -/

section BoundedNonUniformWitness

private abbrev nuArity : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def nuVoc : Vocab nuArity Empty :=
  { rels := {⟨0, by omega⟩, ⟨1, by omega⟩}
    consts := {.one}
    one_mem := Finset.mem_singleton_self _ }

private def nuLayout : VocLayout nuVoc :=
  { rels := [⟨0, by omega⟩, ⟨1, by omega⟩]
    rels_nodup := by decide
    rels_mem := fun r => by fin_cases r <;> simp [nuVoc]
    consts := [.one]
    consts_nodup := by decide
    consts_mem := fun c => by simp [nuVoc] }

private def nuCQ : CQ nuArity Empty nuVoc :=
  { head := ⟨2, by omega⟩
    head_not_mem := by simp [nuVoc]
    headVars := fun _ => 0
    boundVars := [1]
    atoms := [.rel ⟨0, by omega⟩ ![0, 1], .rel ⟨1, by omega⟩ ![1]]
    atoms_nonempty := by simp
    atoms_overVoc := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [nuVoc, CQAtom.OverVoc_eq]
    headVars_eq_free := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
        CQAtom.vars_eq]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨Or.inl ⟨0, rfl⟩, by decide⟩
      · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hne⟩
        · fin_cases i
          · exact ⟨0, rfl⟩
          · exact absurd rfl hne
        · fin_cases i; exact absurd rfl hne }

private def nuScanRProg (M : ℕ+) : URAMStmt :=
  let stride := M.val + 1
  let body := URAMStmt.seqList [
    .instr (.nConst 4 2),
    .instr (.nBin .mul 5 2 4),
    .instr (.nLoad 6 10 5),
    .instr (.nConst 4 1),
    .instr (.nBin .add 5 5 4),
    .instr (.nLoad 7 10 5),
    .instr (.kLoad 0 10 2),
    .instr (.kIsZero 8 0),
    .ifnz 8 .skip (URAMStmt.seqList [
      .instr (.nConst 4 stride),
      .instr (.nBin .mul 5 6 4),
      .instr (.nBin .add 5 5 7),
      .instr (.nConst 4 1),
      .instr (.nStore 20 5 4)
    ]),
    .instr (.nConst 4 1),
    .instr (.nBin .add 2 2 4),
    .instr (.nBin .lt 3 2 1)
  ]
  URAMStmt.seqList [
    .instr (.nConst 0 0),
    .instr (.nLoad 1 2 0),
    .instr (.nConst 2 0),
    .instr (.nBin .lt 3 2 1),
    .whileNz 3 body
  ]

private def nuScanSProg : URAMStmt :=
  let body := URAMStmt.seqList [
    .instr (.nLoad 6 11 2),
    .instr (.kLoad 0 11 2),
    .instr (.kIsZero 8 0),
    .ifnz 8 .skip (URAMStmt.seqList [
      .instr (.nConst 4 1),
      .instr (.nStore 21 6 4)
    ]),
    .instr (.nConst 4 1),
    .instr (.nBin .add 2 2 4),
    .instr (.nBin .lt 3 2 1)
  ]
  URAMStmt.seqList [
    .instr (.nConst 0 1),
    .instr (.nLoad 1 2 0),
    .instr (.nConst 2 0),
    .instr (.nBin .lt 3 2 1),
    .whileNz 3 body
  ]

private def nuUpdateProg (M : ℕ+) : URAMStmt :=
  let stride := M.val + 1
  -- Inputs: nReg 0 = kind (1=insert, 0=delete), nReg 1 = rel (0=R, 1=S),
  -- nReg 2 = arg0, nReg 3 = arg1, kReg 0 = k.
  .ifnz 1
    -- rel = 1 (S)
    (.ifnz 0
      (.seq (.instr (.kIsZero 5 0))
        (.ifnz 5 .skip (.seq (.instr (.nConst 6 1)) (.instr (.nStore 21 2 6)))))
      (.seq (.instr (.nConst 6 0)) (.instr (.nStore 21 2 6))))
    -- rel = 0 (R)
    (.seq (.instr (.nConst 4 stride))
      (.seq (.instr (.nBin .mul 4 2 4))
        (.seq (.instr (.nBin .add 4 4 3))
          (.ifnz 0
            (.seq (.instr (.kIsZero 5 0))
              (.ifnz 5 .skip (.seq (.instr (.nConst 6 1)) (.instr (.nStore 20 4 6)))))
            (.seq (.instr (.nConst 6 0)) (.instr (.nStore 20 4 6)))))))

private def nuEnumInitProg : URAMStmt :=
  URAMStmt.seqList [.instr (.nConst 0 0), .instr (.nConst 1 1), .instr (.nStore 22 0 1)]

private def nuEnumNextProg (M : ℕ+) : URAMStmt :=
  let stride := M.val + 1
  let innerBody := URAMStmt.seqList [
    .instr (.nConst 6 stride), .instr (.nBin .mul 6 1 6), .instr (.nBin .add 6 6 3),
    .instr (.nLoad 7 20 6), .instr (.nLoad 8 21 3), .instr (.nBin .mul 7 7 8),
    .ifnz 7 (.instr (.nConst 4 1)) .skip,
    .instr (.nConst 6 1), .instr (.nBin .add 3 3 6), .instr (.nBin .lt 5 3 2)]
  let outerBody := URAMStmt.seqList [
    .instr (.nConst 3 1), .instr (.nBin .lt 5 3 2), .whileNz 5 innerBody,
    .ifnz 4
      (URAMStmt.seqList [
        .instr (.nConst 0 0), .instr (.nCopy 10 1), .instr (.nConst 6 1),
        .instr (.nBin .add 6 1 6), .instr (.nStore 22 0 6), .instr (.nConst 9 0)])
      (URAMStmt.seqList [
        .instr (.nConst 6 1), .instr (.nBin .add 1 1 6), .instr (.nBin .lt 9 1 2)])]
  URAMStmt.seqList [
    .instr (.nConst 0 0), .instr (.nLoad 1 22 0), .instr (.nConst 2 stride),
    .instr (.nConst 4 0), .instr (.nBin .lt 9 1 2), .whileNz 9 outerBody,
    .ifnz 4 (URAMStmt.seqList [.instr (.nConst 11 0), .instr (.kOne 0)])
      (URAMStmt.seqList [.instr (.nConst 0 0), .instr (.nStore 22 0 2), .instr (.nConst 11 1)])]

private theorem nuScanRProg_valid (M : ℕ+) :
    (nuScanRProg M).Valid (URAMOps.standard BoolSemiring) := by repeat constructor

private theorem nuScanSProg_valid :
    nuScanSProg.Valid (URAMOps.standard BoolSemiring) := by repeat constructor

private theorem nuUpdateProg_valid (M : ℕ+) :
    (nuUpdateProg M).Valid (URAMOps.standard BoolSemiring) := by repeat constructor

private theorem nuEnumInitProg_valid :
    nuEnumInitProg.Valid (URAMOps.standard BoolSemiring) := by repeat constructor

private theorem nuEnumNextProg_valid (M : ℕ+) :
    (nuEnumNextProg M).Valid (URAMOps.standard BoolSemiring) := by repeat constructor

private theorem nuCQ_evalHead_eq_one_iff (db : Database BoolSemiring nuVoc) (d : Fin 1 → ℕ+) :
    nuCQ.toFOQuery.evalHead db d = 1 ↔
      ∃ y : ℕ+,
        db.relVal ⟨0, by omega⟩ (by simp [nuVoc]) ![d 0, y] = 1 ∧
        db.relVal ⟨1, by omega⟩ (by simp [nuVoc]) ![y] = 1 := by
  have hmatch : TupleMatchesVars d nuCQ.headVars := fun i j _ => by
    fin_cases i; fin_cases j; rfl
  have h : nuCQ.toFOQuery.evalHead db d =
      nuCQ.bodyFormula.eval db (valuationOfTuple nuCQ.headVars d) :=
    (FOQuery.evalHead_apply nuCQ.toFOQuery db d).trans (ite_eq_left hmatch)
  rw [h]
  simp only [nuCQ, CQ.bodyFormula_eq, FOFormula.exList_nil, FOFormula.exList_cons,
    CQ.atomsFormula_singleton, CQ.atomsFormula_cons_cons, CQAtom.toFormula_eq]
  have hmem1 : (1 : Var) ∈
      (FOFormula.and (FOFormula.rel (arity := nuArity) (C := Empty) ⟨0, by omega⟩ ![0, 1])
        (FOFormula.rel ⟨1, by omega⟩ ![1])).freeVars := by
    simp
  simp only [FOFormula.eval_rel, FOFormula.eval_and,
    FOFormula.eval_ex, hmem1, ↓reduceIte]
  have hr0 : (⟨0, by omega⟩ : Fin 3) ∈ nuVoc.rels := by simp [nuVoc]
  have hr1 : (⟨1, by omega⟩ : Fin 3) ∈ nuVoc.rels := by simp [nuVoc]
  let f : ℕ+ → BoolSemiring := fun y =>
    db.relVal ⟨0, by omega⟩ hr0 ![d 0, y] * db.relVal ⟨1, by omega⟩ hr1 ![y]
  have hterm : (fun y : ℕ+ =>
      (if hr : (⟨0, by omega⟩ : Fin 3) ∈ nuVoc.rels then
          db.relVal ⟨0, by omega⟩ hr
            (Function.update (valuationOfTuple (fun _ : Fin 1 => (0 : Var)) d) 1 y ∘ ![0, 1])
        else 0) *
      (if hr : (⟨1, by omega⟩ : Fin 3) ∈ nuVoc.rels then
          db.relVal ⟨1, by omega⟩ hr
            (Function.update (valuationOfTuple (fun _ : Fin 1 => (0 : Var)) d) 1 y ∘ ![1])
        else 0)) = f := funext fun y => by
    simp only [hr0, hr1, ↓reduceDIte, f]
    congr 1
    · congr 1; funext j; fin_cases j
      · change Function.update (valuationOfTuple (fun _ : Fin 1 => (0 : Var)) d) 1 y 0 = d 0
        rw [Function.update_of_ne (by decide)]
        exact valuationOfTuple_apply hmatch ⟨0, by omega⟩
      · change Function.update (valuationOfTuple (fun _ : Fin 1 => (0 : Var)) d) 1 y 1 = y
        simp
    · congr 1; funext j; fin_cases j
      change Function.update (valuationOfTuple (fun _ : Fin 1 => (0 : Var)) d) 1 y 1 = y
      simp
  rw [hterm]
  have hfin : (Function.support f).Finite := by
    refine ((db.relVal ⟨1, by omega⟩ hr1).support.image (fun t => t 0)).finite_toSet.subset ?_
    intro y hy
    simp only [Function.mem_support, f, ne_eq, mul_eq_zero, not_or] at hy
    simp only [Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
    exact ⟨![y], hy.2, rfl⟩
  rw [finsum_eq_sum _ hfin]
  have hsum_one : ∀ (g : ℕ+ → BoolSemiring) (s : Finset ℕ+),
      s.sum g = 1 ↔ ∃ y ∈ s, g y = 1 := by
    intro g s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases BoolSemiring.eq_zero_or_eq_one (g a) with hga | hga
      · rw [hga, zero_add, ih]
        constructor
        · rintro ⟨y, hy, hgy⟩; exact ⟨y, Finset.mem_insert_of_mem hy, hgy⟩
        · rintro ⟨y, hy, hgy⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · rw [hga] at hgy; exact absurd hgy zero_ne_one
          · exact ⟨y, hys, hgy⟩
      · rw [hga]
        have h1 : (1 : BoolSemiring) + s.sum g = 1 := by
          rcases BoolSemiring.eq_zero_or_eq_one (s.sum g) with h | h <;> simp [h]; rfl
        rw [h1]
        exact ⟨fun _ => ⟨a, Finset.mem_insert_self a s, hga⟩, fun _ => rfl⟩
  rw [hsum_one f]
  constructor
  · rintro ⟨y, _, hfy⟩
    dsimp only [f] at hfy
    rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨0, by omega⟩ hr0 ![d 0, y]) with h0 | h0
    · rw [h0, zero_mul] at hfy; exact absurd hfy zero_ne_one
    · rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨1, by omega⟩ hr1 ![y]) with h1 | h1
      · rw [h1, mul_zero] at hfy; exact absurd hfy zero_ne_one
      · exact ⟨y, h0, h1⟩
  · rintro ⟨y, h0, h1⟩
    have hfy : f y = 1 := by dsimp only [f]; rw [h0, h1, mul_one]
    exact ⟨y, hfin.mem_toFinset.mpr (by rw [Function.mem_support, hfy]; exact one_ne_zero), hfy⟩

private theorem nuHr0 : (⟨0, by omega⟩ : Fin 3) ∈ nuVoc.rels := by simp [nuVoc]
private theorem nuHr1 : (⟨1, by omega⟩ : Fin 3) ∈ nuVoc.rels := by simp [nuVoc]

private def nuInv (M : ℕ+) (db : Database BoolSemiring nuVoc)
    (σ : URAMState BoolSemiring) : Prop :=
  (∀ x y : ℕ+, x ≤ M → y ≤ M →
    σ.nMem 20 (x.val * (M.val + 1) + y.val) =
      if db.relVal ⟨0, by omega⟩ nuHr0 ![x, y] = 1 then 1 else 0) ∧
  (∀ y : ℕ+, y ≤ M →
    σ.nMem 21 y.val = if db.relVal ⟨1, by omega⟩ nuHr1 ![y] = 1 then 1 else 0)

private def nuIsAns (M : ℕ+) (db : Database BoolSemiring nuVoc) (x : ℕ) : Prop :=
  ∃ hx : 0 < x, x ≤ M.val ∧
  ∃ y : ℕ+, y ≤ M ∧
    db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, hx⟩, y] = 1 ∧
    db.relVal ⟨1, by omega⟩ nuHr1 ![y] = 1

private theorem nuScanR_spec (M : ℕ+) (db : Database BoolSemiring nuVoc)
    (σ_in : URAMState BoolSemiring) (hB : Database.ActiveDomainBounded M db)
    (h20_zero : ∀ a, σ_in.nMem 20 a = 0)
    (tsR : List (Fin (nuArity ⟨0, by omega⟩) → ℕ+))
    (hmemR : ∀ t, t ∈ tsR ↔ db.relVal ⟨0, by omega⟩ nuHr0 t ≠ 0)
    (hlenR : σ_in.nMem 2 0 = tsR.length)
    (hcellR : ∀ k : Fin tsR.length,
      σ_in.kMem 10 k.val = db.relVal ⟨0, by omega⟩ nuHr0 tsR[k] ∧
      ∀ j : Fin (nuArity ⟨0, by omega⟩),
        σ_in.nMem 10 (k.val * nuArity ⟨0, by omega⟩ + j.val) = (tsR[k] j).val) :
    ∃ σ1 t1, URAMExec (URAMOps.standard BoolSemiring) (nuScanRProg M) σ_in σ1 t1 ∧
      t1 ≤ 20 * tsR.length + 10 ∧
      σ1.nMem 2 = σ_in.nMem 2 ∧ σ1.nMem 11 = σ_in.nMem 11 ∧
      σ1.kMem 11 = σ_in.kMem 11 ∧ σ1.nMem 21 = σ_in.nMem 21 ∧
      ∀ x y : ℕ+, x ≤ M → y ≤ M →
        σ1.nMem 20 (x.val * (M.val + 1) + y.val) =
          if db.relVal ⟨0, by omega⟩ nuHr0 ![x, y] = 1 then 1 else 0 := by
  let ops := URAMOps.standard BoolSemiring
  let stride := M.val + 1
  let s0 := (URAMInstr.nConst 0 0).step ops σ_in
  let s1 := (URAMInstr.nLoad 1 2 0).step ops s0
  let s2 := (URAMInstr.nConst 2 0).step ops s1
  let s3 := (URAMInstr.nBin .lt 3 2 1).step ops s2
  have hs3_1 : s3.nReg 1 = tsR.length := by
    simpa [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq] using hlenR
  have hs3_3 : s3.nReg 3 = if 0 < tsR.length then 1 else 0 := by
    simp [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hlenR]
  let bodyR := URAMStmt.seqList [
    .instr (.nConst 4 2), .instr (.nBin .mul 5 2 4), .instr (.nLoad 6 10 5),
    .instr (.nConst 4 1), .instr (.nBin .add 5 5 4), .instr (.nLoad 7 10 5),
    .instr (.kLoad 0 10 2), .instr (.kIsZero 8 0),
    .ifnz 8 .skip (URAMStmt.seqList [
      .instr (.nConst 4 stride), .instr (.nBin .mul 5 6 4), .instr (.nBin .add 5 5 7),
      .instr (.nConst 4 1), .instr (.nStore 20 5 4)
    ]),
    .instr (.nConst 4 1), .instr (.nBin .add 2 2 4), .instr (.nBin .lt 3 2 1)
  ]
  have hloopR : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 1 = tsR.length → s.nReg 2 + rem = tsR.length →
      s.nReg 3 = (if s.nReg 2 < tsR.length then 1 else 0) →
      (∀ b ≠ 20, s.nMem b = σ_in.nMem b) → s.kMem = σ_in.kMem →
      (∀ x y : ℕ+, x ≤ M → y ≤ M →
        s.nMem 20 (x.val * stride + y.val) =
          if ∃ t : Fin tsR.length, t.val < s.nReg 2 ∧ tsR[t] 0 = x ∧ tsR[t] 1 = y
          then 1 else 0) →
      ∃ s' t, URAMExec ops (.whileNz 3 bodyR) s s' t ∧
        t ≤ 20 * rem + 1 ∧
        (∀ b ≠ 20, s'.nMem b = σ_in.nMem b) ∧ s'.kMem = σ_in.kMem ∧
        ∀ x y : ℕ+, x ≤ M → y ≤ M →
          s'.nMem 20 (x.val * stride + y.val) =
            if ∃ t : Fin tsR.length, tsR[t] 0 = x ∧ tsR[t] 1 = y then 1 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro s h1 h2 h3 hnb hkm hinv
      have h30 : s.nReg 3 = 0 := by rw [h3]; simp [show ¬ s.nReg 2 < tsR.length by omega]
      refine ⟨s, 1, .while_false h30, by omega, hnb, hkm, fun x y hx hy => ?_⟩
      rw [hinv x y hx hy]
      rw [show s.nReg 2 = tsR.length by omega]; simp only [Fin.isLt, true_and]
    | succ rem ih =>
      intro s h1 h2 h3 hnb hkm hinv
      let idx := s.nReg 2
      have hlt : idx < tsR.length := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [idx, hlt]
      let s1 := (URAMInstr.nConst 4 2).step ops s
      let s2 := (URAMInstr.nBin .mul 5 2 4).step ops s1
      let s3 := (URAMInstr.nLoad 6 10 5).step ops s2
      let s4 := (URAMInstr.nConst 4 1).step ops s3
      let s5 := (URAMInstr.nBin .add 5 5 4).step ops s4
      let s6 := (URAMInstr.nLoad 7 10 5).step ops s5
      let s7 := (URAMInstr.kLoad 0 10 2).step ops s6
      let s8 := (URAMInstr.kIsZero 8 0).step ops s7
      have hcell := hcellR ⟨idx, hlt⟩
      have hmem_t : db.relVal ⟨0, by omega⟩ nuHr0 tsR[idx] ≠ 0 :=
        (hmemR tsR[idx]).mp (List.getElem_mem hlt)
      have hk_one : s7.kReg 0 = 1 := by
        have hval : s7.kReg 0 = σ_in.kMem 10 idx := by
          simp [s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setKReg_eq,
            URAMState.setNReg_eq, hkm, idx]
        rw [hval]
        rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨0, by omega⟩ nuHr0 tsR[idx]) with
          hb | hb
        · exact absurd hb hmem_t
        · exact hcell.1.trans hb
      have h8_zero : s8.nReg 8 = 0 := by
        simp [s8, URAMInstr.step_eq, URAMState.setNReg_eq, hk_one]
      have h6_val : s8.nReg 6 = (tsR[idx] 0).val := by
        have h := hcell.2 0
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, NBinOp.eval_eq, hnb 10 (by omega), idx]
        simpa [nuArity] using h
      have h7_val : s8.nReg 7 = (tsR[idx] 1).val := by
        have h := hcell.2 1
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, NBinOp.eval_eq, hnb 10 (by omega), idx]
        simpa [nuArity] using h
      let s9 := (URAMInstr.nConst 4 stride).step ops s8
      let s10 := (URAMInstr.nBin .mul 5 6 4).step ops s9
      let s11 := (URAMInstr.nBin .add 5 5 7).step ops s10
      let s12 := (URAMInstr.nConst 4 1).step ops s11
      let s13 := (URAMInstr.nStore 20 5 4).step ops s12
      let s14 := (URAMInstr.nConst 4 1).step ops s13
      let s15 := (URAMInstr.nBin .add 2 2 4).step ops s14
      let s16 := (URAMInstr.nBin .lt 3 2 1).step ops s15
      have hex_if : URAMExec ops (.ifnz 8 .skip (URAMStmt.seqList [
          .instr (.nConst 4 stride), .instr (.nBin .mul 5 6 4), .instr (.nBin .add 5 5 7),
          .instr (.nConst 4 1), .instr (.nStore 20 5 4)])) s8 s13 6 :=
        .ifnz_false h8_zero (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.instr _ _)))))
      have hbody : URAMExec ops bodyR s s16 17 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq hex_if (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))))))
      have haddr : s12.nReg 5 = (tsR[idx] 0).val * stride + (tsR[idx] 1).val := by
        simp [s12, s11, s10, s9, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          h6_val, h7_val]
      have h16_1 : s16.nReg 1 = tsR.length := by
        simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, URAMState.setNMem_eq, h1]
      have h16_2 : s16.nReg 2 = idx + 1 := by
        simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq, idx]
      have h16_3 : s16.nReg 3 = if s16.nReg 2 < tsR.length then 1 else 0 := by
        simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, URAMState.setNMem_eq,
          NBinOp.eval_eq, h1]
      have h16_nb : ∀ b ≠ 20, s16.nMem b = σ_in.nMem b := fun b hb => by
        simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, URAMState.setNMem_eq,
          hb, hnb b hb]
      have h16_inv : ∀ x y : ℕ+, x ≤ M → y ≤ M →
          s16.nMem 20 (x.val * stride + y.val) =
            if ∃ t : Fin tsR.length, t.val < s16.nReg 2 ∧ tsR[t] 0 = x ∧ tsR[t] 1 = y
            then 1 else 0 := by
        intro x y hx hy
        have hs12_4 : s12.nReg 4 = 1 := by simp [s12, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs12_20 : s12.nMem 20 = s.nMem 20 := rfl
        have hval16 : s16.nMem 20 (x.val * stride + y.val) =
            if x.val * stride + y.val = (tsR[idx] 0).val * stride + (tsR[idx] 1).val
            then 1 else s.nMem 20 (x.val * stride + y.val) := by
          simp [s16, s15, s14, s13, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_apply, haddr, hs12_4, hs12_20]
        rw [hval16, h16_2]
        have hbt1 : (tsR[idx] 1).val ≤ M.val := hB ⟨0, by omega⟩ nuHr0 tsR[idx] hmem_t 1
        have hxy_iff :
            x.val * stride + y.val = (tsR[idx] 0).val * stride + (tsR[idx] 1).val ↔
              tsR[idx] 0 = x ∧ tsR[idx] 1 = y := by
          constructor
          · intro h
            have hy_lt : y.val < stride := Nat.lt_succ_of_le hy
            have ht1_lt : (tsR[idx] 1).val < stride := Nat.lt_succ_of_le hbt1
            have hq : x.val = (tsR[idx] 0).val := by
              have := congrArg (· / stride) h
              have hspos : 0 < stride := Nat.succ_pos _
              rw [Nat.mul_comm x.val stride, Nat.mul_comm (tsR[idx] 0).val stride,
                Nat.mul_add_div hspos, Nat.mul_add_div hspos,
                Nat.div_eq_of_lt hy_lt, Nat.div_eq_of_lt ht1_lt, add_zero, add_zero] at this
              exact this
            have hr : y.val = (tsR[idx] 1).val := by rw [hq] at h; omega
            exact ⟨PNat.eq hq.symm, PNat.eq hr.symm⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases heq : tsR[idx] 0 = x ∧ tsR[idx] 1 = y
        · rw [ite_eq_left (hxy_iff.mpr heq)]
          rw [ite_eq_left ⟨⟨idx, hlt⟩, Nat.lt_succ_self idx, heq⟩]
        · rw [ite_eq_right (fun h => heq (hxy_iff.mp h)), hinv x y hx hy]
          congr 1; apply propext
          constructor
          · rintro ⟨t, ht, h⟩; exact ⟨t, by omega, h⟩
          · rintro ⟨t, ht, h⟩
            by_cases hti : t.val = idx
            · have ht_eq : t = ⟨idx, hlt⟩ := Fin.ext hti
              subst ht_eq; exact absurd h heq
            · exact ⟨t, by omega, h⟩
      rcases ih s16 h16_1 (by omega) h16_3 h16_nb hkm h16_inv with
        ⟨s', t_rest, hex_rest, ht_rest, hnb', hkm', hinv'⟩
      exact ⟨s', 17 + t_rest + 1, .while_true h31 hbody hex_rest, by omega, hnb', hkm', hinv'⟩
  rcases hloopR tsR.length s3 hs3_1 (by simp [s3, s2, s1, s0, URAMInstr.step_eq,
    URAMState.setNReg_eq])
      hs3_3 (fun _ _ => rfl) rfl
      (fun x y _ _ => by simp [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq,
        h20_zero]) with
    ⟨σ1, t_w, hex_w, ht_w, hnb1, hkm1, hinv1⟩
  have hfull : URAMExec ops (nuScanRProg M) σ_in σ1 (4 + t_w) := by
    have h1 : URAMExec ops (nuScanRProg M) σ_in σ1 (1 + (1 + (1 + (1 + t_w)))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_w)))
    exact (show 1 + (1 + (1 + (1 + t_w))) = 4 + t_w by omega) ▸ h1
  refine ⟨σ1, 4 + t_w, hfull, by omega, hnb1 2 (by omega), hnb1 11 (by omega),
    congrFun hkm1 11, hnb1 21 (by omega), fun x y hx hy => ?_⟩
  rw [hinv1 x y hx hy]
  congr 1; apply propext
  constructor
  · rintro ⟨t, ht0, ht1⟩
    have htu : tsR[t] = ![x, y] := by funext j; fin_cases j <;> assumption
    have hne : db.relVal ⟨0, by omega⟩ nuHr0 ![x, y] ≠ 0 := by
      rw [← htu]; exact (hmemR _).mp (List.getElem_mem t.isLt)
    rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨0, by omega⟩ nuHr0 ![x, y]) with h | h
    · exact absurd h hne
    · exact h
  · intro h1
    have hmem : ![x, y] ∈ tsR := (hmemR ![x, y]).mpr (by rw [h1]; exact one_ne_zero)
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    exact ⟨⟨k, hk⟩, by simp [hget], by simp [hget]⟩

private theorem nuScanS_spec (M : ℕ+) (db : Database BoolSemiring nuVoc)
    (σ_in σ1 : URAMState BoolSemiring)
    (h1_2 : σ1.nMem 2 = σ_in.nMem 2) (h1_11 : σ1.nMem 11 = σ_in.nMem 11)
    (hk1_11 : σ1.kMem 11 = σ_in.kMem 11) (h1_21 : σ1.nMem 21 = σ_in.nMem 21)
    (h21_zero : ∀ a, σ_in.nMem 21 a = 0)
    (tsS : List (Fin (nuArity ⟨1, by omega⟩) → ℕ+))
    (hmemS : ∀ t, t ∈ tsS ↔ db.relVal ⟨1, by omega⟩ nuHr1 t ≠ 0)
    (hlenS : σ_in.nMem 2 1 = tsS.length)
    (hcellS : ∀ k : Fin tsS.length,
      σ_in.kMem 11 k.val = db.relVal ⟨1, by omega⟩ nuHr1 tsS[k] ∧
      ∀ j : Fin (nuArity ⟨1, by omega⟩),
        σ_in.nMem 11 (k.val * nuArity ⟨1, by omega⟩ + j.val) = (tsS[k] j).val) :
    ∃ σ2 t2, URAMExec (URAMOps.standard BoolSemiring) nuScanSProg σ1 σ2 t2 ∧
      t2 ≤ 12 * tsS.length + 10 ∧
      σ2.nMem 20 = σ1.nMem 20 ∧
      ∀ y : ℕ+, y ≤ M →
        σ2.nMem 21 y.val = if db.relVal ⟨1, by omega⟩ nuHr1 ![y] = 1 then 1 else 0 := by
  let ops := URAMOps.standard BoolSemiring
  let s0 := (URAMInstr.nConst 0 1).step ops σ1
  let s1 := (URAMInstr.nLoad 1 2 0).step ops s0
  let s2 := (URAMInstr.nConst 2 0).step ops s1
  let s3 := (URAMInstr.nBin .lt 3 2 1).step ops s2
  have hs3_1 : s3.nReg 1 = tsS.length := by
    simp [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq, h1_2, hlenS]
  have hs3_3 : s3.nReg 3 = if 0 < tsS.length then 1 else 0 := by
    simp [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1_2, hlenS]
  let bodyS := URAMStmt.seqList [
    .instr (.nLoad 6 11 2), .instr (.kLoad 0 11 2), .instr (.kIsZero 8 0),
    .ifnz 8 .skip (URAMStmt.seqList [.instr (.nConst 4 1), .instr (.nStore 21 6 4)]),
    .instr (.nConst 4 1), .instr (.nBin .add 2 2 4), .instr (.nBin .lt 3 2 1)
  ]
  have hloopS : ∀ (rem : ℕ) (s : URAMState BoolSemiring),
      s.nReg 1 = tsS.length → s.nReg 2 + rem = tsS.length →
      s.nReg 3 = (if s.nReg 2 < tsS.length then 1 else 0) →
      (∀ b ≠ 21, s.nMem b = σ1.nMem b) → s.kMem = σ1.kMem →
      (∀ y : ℕ+, y ≤ M →
        s.nMem 21 y.val =
          if ∃ t : Fin tsS.length, t.val < s.nReg 2 ∧ tsS[t] 0 = y then 1 else 0) →
      ∃ s' t, URAMExec ops (.whileNz 3 bodyS) s s' t ∧
        t ≤ 12 * rem + 1 ∧
        (∀ b ≠ 21, s'.nMem b = σ1.nMem b) ∧
        ∀ y : ℕ+, y ≤ M →
          s'.nMem 21 y.val = if ∃ t : Fin tsS.length, tsS[t] 0 = y then 1 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro s h1 h2 h3 hnb hkm hinv
      have h30 : s.nReg 3 = 0 := by rw [h3]; simp [show ¬ s.nReg 2 < tsS.length by omega]
      refine ⟨s, 1, .while_false h30, by omega, hnb, fun y hy => ?_⟩
      rw [hinv y hy]
      rw [show s.nReg 2 = tsS.length by omega]; simp only [Fin.isLt, true_and]
    | succ rem ih =>
      intro s h1 h2 h3 hnb hkm hinv
      let idx := s.nReg 2
      have hlt : idx < tsS.length := by omega
      have h31 : s.nReg 3 ≠ 0 := by rw [h3]; simp [idx, hlt]
      let s1 := (URAMInstr.nLoad 6 11 2).step ops s
      let s2 := (URAMInstr.kLoad 0 11 2).step ops s1
      let s3 := (URAMInstr.kIsZero 8 0).step ops s2
      have hcell := hcellS ⟨idx, hlt⟩
      have hmem_t : db.relVal ⟨1, by omega⟩ nuHr1 tsS[idx] ≠ 0 :=
        (hmemS tsS[idx]).mp (List.getElem_mem hlt)
      have hk_one : s2.kReg 0 = 1 := by
        have hval : s2.kReg 0 = σ_in.kMem 11 idx := by
          simp [s2, s1, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq, hkm, hk1_11,
            idx]
        rw [hval]
        rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨1, by omega⟩ nuHr1 tsS[idx]) with
          hb | hb
        · exact absurd hb hmem_t
        · exact hcell.1.trans hb
      have h8_zero : s3.nReg 8 = 0 := by
        simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq, hk_one]
      have h6_val : s3.nReg 6 = (tsS[idx] 0).val := by
        have h := hcell.2 0
        simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
          hnb 11 (by omega), h1_11, idx]
        simpa [nuArity] using h
      let s4 := (URAMInstr.nConst 4 1).step ops s3
      let s5 := (URAMInstr.nStore 21 6 4).step ops s4
      let s6 := (URAMInstr.nConst 4 1).step ops s5
      let s7 := (URAMInstr.nBin .add 2 2 4).step ops s6
      let s8 := (URAMInstr.nBin .lt 3 2 1).step ops s7
      have hex_if : URAMExec ops (.ifnz 8 .skip
          (URAMStmt.seqList [.instr (.nConst 4 1), .instr (.nStore 21 6 4)])) s3 s5 3 :=
        .ifnz_false h8_zero (.seq (.instr _ _) (.instr _ _))
      have hbody : URAMExec ops bodyS s s8 9 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq hex_if (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
      have h8_1 : s8.nReg 1 = tsS.length := by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, h1]
      have h8_2 : s8.nReg 2 = idx + 1 := by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, NBinOp.eval_eq, idx]
      have h8_3 : s8.nReg 3 = if s8.nReg 2 < tsS.length then 1 else 0 := by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, NBinOp.eval_eq, h1]
      have h8_nb : ∀ b ≠ 21, s8.nMem b = σ1.nMem b := fun b hb => by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, hb, hnb b hb]
      have h8_inv : ∀ y : ℕ+, y ≤ M →
          s8.nMem 21 y.val =
            if ∃ t : Fin tsS.length, t.val < s8.nReg 2 ∧ tsS[t] 0 = y then 1 else 0 := by
        intro y hy
        have hs4_4 : s4.nReg 4 = 1 := by simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs4_6 : s4.nReg 6 = (tsS[idx] 0).val := by
          simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq, h6_val]
        have hs4_21 : s4.nMem 21 = s.nMem 21 := rfl
        have hval8 : s8.nMem 21 y.val =
            if y.val = (tsS[idx] 0).val then 1 else s.nMem 21 y.val := by
          simp [s8, s7, s6, s5, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_apply, hs4_4, hs4_6, hs4_21]
        rw [hval8, h8_2]
        by_cases heq : tsS[idx] 0 = y
        · rw [ite_eq_left (congrArg PNat.val heq.symm),
            ite_eq_left ⟨⟨idx, hlt⟩, Nat.lt_succ_self idx, heq⟩]
        · rw [ite_eq_right (fun h => heq (PNat.eq h.symm)), hinv y hy]
          congr 1; apply propext
          constructor
          · rintro ⟨t, ht, h⟩; exact ⟨t, by omega, h⟩
          · rintro ⟨t, ht, h⟩
            by_cases hti : t.val = idx
            · have ht_eq : t = ⟨idx, hlt⟩ := Fin.ext hti
              subst ht_eq; exact absurd h heq
            · exact ⟨t, by omega, h⟩
      rcases ih s8 h8_1 (by omega) h8_3 h8_nb hkm h8_inv with
        ⟨s', t_rest, hex_rest, ht_rest, hnb', hinv'⟩
      exact ⟨s', 9 + t_rest + 1, .while_true h31 hbody hex_rest, by omega, hnb', hinv'⟩
  rcases hloopS tsS.length s3 hs3_1 (by simp [s3, s2, s1, s0, URAMInstr.step_eq,
    URAMState.setNReg_eq])
      hs3_3 (fun _ _ => rfl) rfl
      (fun y _ => by simp [s3, s2, s1, s0, URAMInstr.step_eq, URAMState.setNReg_eq, h1_21,
        h21_zero]) with
    ⟨σ2, t_w, hex_w, ht_w, hnb2, hinv2⟩
  have hfull : URAMExec ops nuScanSProg σ1 σ2 (4 + t_w) := by
    have h1 : URAMExec ops nuScanSProg σ1 σ2 (1 + (1 + (1 + (1 + t_w)))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hex_w)))
    exact (show 1 + (1 + (1 + (1 + t_w))) = 4 + t_w by omega) ▸ h1
  refine ⟨σ2, 4 + t_w, hfull, by omega, hnb2 20 (by omega), fun y hy => ?_⟩
  rw [hinv2 y hy]; congr 1; apply propext
  constructor
  · rintro ⟨t, ht0⟩
    have htu : tsS[t] = ![y] := by funext j; fin_cases j; exact ht0
    have hne : db.relVal ⟨1, by omega⟩ nuHr1 ![y] ≠ 0 := by
      rw [← htu]; exact (hmemS _).mp (List.getElem_mem t.isLt)
    rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨1, by omega⟩ nuHr1 ![y]) with h | h
    · exact absurd h hne
    · exact h
  · intro h1
    have hmem : ![y] ∈ tsS := (hmemS ![y]).mpr (by rw [h1]; exact one_ne_zero)
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    exact ⟨⟨k, hk⟩, by simp [hget]⟩

private theorem nuUpdate_spec (M : ℕ+) (db : Database BoolSemiring nuVoc)
    (σ : URAMState BoolSemiring) (u : Database.Update BoolSemiring nuVoc)
    (hBu : u.Bounded M) (hinv : nuInv M db σ) :
    let σin := loadDbUpdate (maxRelAr := 2) nuLayout
      (fun r hr => by fin_cases r <;> simp [nuVoc, nuArity] at hr ⊢)
      0 1 (fun i => 2 + i.val) 0 u σ
    ∃ σ' t_u, URAMExec (URAMOps.standard BoolSemiring) (nuUpdateProg M) σin σ' t_u ∧
      t_u ≤ 20 ∧ nuInv M (db.applyUpdate u) σ' := by
  let ops := URAMOps.standard BoolSemiring
  let stride := M.val + 1
  rcases hinv with ⟨hinvR, hinvS⟩
  intro σin
  have harg_eq : ∀ {r : Fin 3} (hr : r ∈ nuVoc.rels) (t : Fin (nuArity r) → ℕ+)
      (j : Fin (nuArity r)),
      (let writeArgs := fun (s : URAMState BoolSemiring) =>
          { s with nReg := fun reg =>
            if h : ∃ i : Fin (nuArity r), 2 + i.val = reg then
              (t (Classical.choose h)).val
            else s.nReg reg };
        (writeArgs σ).nReg (2 + j.val)) = (t j).val := by
    intro r hr t j
    dsimp only
    have hex : ∃ i : Fin (nuArity r), 2 + i.val = 2 + j.val := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = j := Fin.ext (by have := Classical.choose_spec hex; omega)
    rw [hch]
  cases u with
  | insert r hr t k =>
    have hr_cases : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
      fin_cases r <;> simp [nuVoc] at hr ⊢
    rcases hr_cases with rfl | rfl
    · have hrel_reg : σin.nReg 1 = 0 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have hkind_reg : σin.nReg 0 = 1 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha0 : σin.nReg 2 = (t 0).val := by
        simp [σin, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha1 : σin.nReg 3 = (t 1).val := by
        simpa [σin, loadDbUpdate_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq] using harg_eq hr t 1
      have hk_reg : σin.kReg 0 = k := by
        simp [σin, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
      let s1 := (URAMInstr.nConst 4 stride).step ops σin
      let s2 := (URAMInstr.nBin .mul 4 2 4).step ops s1
      let s3 := (URAMInstr.nBin .add 4 4 3).step ops s2
      let s4 := (URAMInstr.kIsZero 5 0).step ops s3
      have hs3_0 : s3.nReg 0 = 1 := by
        simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hkind_reg]
      have hs4_4 : s4.nReg 4 = (t 0).val * stride + (t 1).val := by
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, ha0, ha1]
      rcases BoolSemiring.eq_zero_or_eq_one k with rfl | rfl
      · have h5 : s4.nReg 5 = 1 := by
          simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hk_reg]
        have hex : URAMExec ops (nuUpdateProg M) σin s4 7 :=
          .ifnz_false hrel_reg (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.ifnz_true (by rw [hs3_0]; exact one_ne_zero)
              (.seq (.instr _ _) (.ifnz_true (by rw [h5]; exact one_ne_zero) (.skip _)))))))
        refine ⟨s4, 7, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
        · simpa [s4, s3, s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Database.applyUpdate_eq] using hinvR x y hx hy
        · simpa [s4, s3, s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Database.applyUpdate_eq] using hinvS y hy
      · have h5 : s4.nReg 5 = 0 := by
          simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hk_reg]
        let s5 := (URAMInstr.nConst 6 1).step ops s4
        let s6 := (URAMInstr.nStore 20 4 6).step ops s5
        have hex : URAMExec ops (nuUpdateProg M) σin s6 9 :=
          .ifnz_false hrel_reg (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.ifnz_true (by rw [hs3_0]; exact one_ne_zero)
              (.seq (.instr _ _) (.ifnz_false h5 (.seq (.instr _ _) (.instr _ _))))))))
        refine ⟨s6, 9, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
        · have hs5_4 : s5.nReg 4 = (t 0).val * stride + (t 1).val := by
            simp [s5, URAMInstr.step_eq, URAMState.setNReg_eq, hs4_4]
          have hs5_6 : s5.nReg 6 = 1 := by simp [s5, URAMInstr.step_eq, URAMState.setNReg_eq]
          have hs5_20 : s5.nMem 20 = σ.nMem 20 := rfl
          have hs6 : s6.nMem 20 (x.val * stride + y.val) =
              if x.val * stride + y.val = (t 0).val * stride + (t 1).val then 1
              else σ.nMem 20 (x.val * stride + y.val) := by
            simp [s6, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_apply,
              hs5_4, hs5_6, hs5_20]
          rw [hs6]
          have hxy_iff : x.val * stride + y.val = (t 0).val * stride + (t 1).val ↔
              ![x, y] = t := by
            constructor
            · intro h
              have hy_lt : y.val < stride := Nat.lt_succ_of_le hy
              have ht1_lt : (t 1).val < stride := Nat.lt_succ_of_le (hBu 1)
              have hspos : 0 < stride := Nat.succ_pos _
              have hq : x.val = (t 0).val := by
                have := congrArg (· / stride) h
                rw [Nat.mul_comm x.val stride, Nat.mul_comm (t 0).val stride,
                  Nat.mul_add_div hspos, Nat.mul_add_div hspos,
                  Nat.div_eq_of_lt hy_lt, Nat.div_eq_of_lt ht1_lt, add_zero, add_zero] at this
                exact this
              funext j; fin_cases j
              · exact PNat.eq hq
              · exact PNat.eq (by change y.val = (t 1).val; rw [hq] at h; omega)
            · intro h; rw [← h]; rfl
          simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
          by_cases heq : ![x, y] = t
          · rw [ite_eq_left (hxy_iff.mpr heq), ite_eq_left heq.symm]
            have h1 : db.relVal ⟨0, by omega⟩ hr ![x, y] + 1 = 1 := by
              rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨0, by omega⟩ hr ![x, y]) with
                h | h
              · rw [h]; exact zero_add 1
              · rw [h]; rfl
            rw [h1, ite_eq_left rfl]
          · rw [ite_eq_right (fun h => heq (hxy_iff.mp h)),
              ite_eq_right (Ne.symm heq), add_zero]
            exact hinvR x y hx hy
        · simpa [s6, s5, s4, s3, s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq,
          URAMState.setNReg_eq,
            URAMState.setKReg_eq, URAMState.setNMem_eq, Database.applyUpdate_eq] using hinvS y hy
    · have hrel_reg : σin.nReg 1 = 1 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have hkind_reg : σin.nReg 0 = 1 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha0 : σin.nReg 2 = (t 0).val := by
        simpa [σin, loadDbUpdate_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq] using harg_eq hr t 0
      have hk_reg : σin.kReg 0 = k := by
        simp [σin, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
      let s1 := (URAMInstr.kIsZero 5 0).step ops σin
      rcases BoolSemiring.eq_zero_or_eq_one k with rfl | rfl
      · have h5 : s1.nReg 5 = 1 := by
          simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq, hk_reg]
        have hex : URAMExec ops (nuUpdateProg M) σin s1 4 :=
          .ifnz_true (by rw [hrel_reg]; exact one_ne_zero)
            (.ifnz_true (by rw [hkind_reg]; exact one_ne_zero)
              (.seq (.instr _ _) (.ifnz_true (by rw [h5]; exact one_ne_zero) (.skip _))))
        refine ⟨s1, 4, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
        · simpa [s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq,
            Database.applyUpdate_eq] using hinvR x y hx hy
        · simpa [s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq,
            Database.applyUpdate_eq] using hinvS y hy
      · have h5 : s1.nReg 5 = 0 := by
          simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq, hk_reg]
        let s2 := (URAMInstr.nConst 6 1).step ops s1
        let s3 := (URAMInstr.nStore 21 2 6).step ops s2
        have hex : URAMExec ops (nuUpdateProg M) σin s3 6 :=
          .ifnz_true (by rw [hrel_reg]; exact one_ne_zero)
            (.ifnz_true (by rw [hkind_reg]; exact one_ne_zero)
              (.seq (.instr _ _) (.ifnz_false h5 (.seq (.instr _ _) (.instr _ _)))))
        refine ⟨s3, 6, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
        · simpa [s3, s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, URAMState.setNMem_eq,
              Database.applyUpdate_eq] using hinvR x y hx hy
        · have hs2_2 : s2.nReg 2 = (t 0).val := by
            simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, ha0]
          have hs2_6 : s2.nReg 6 = 1 := by simp [s2, URAMInstr.step_eq, URAMState.setNReg_eq]
          have hs2_21 : s2.nMem 21 = σ.nMem 21 := rfl
          have hs3 : s3.nMem 21 y.val =
              if y.val = (t 0).val then 1 else σ.nMem 21 y.val := by
            simp [s3, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_apply,
              hs2_2, hs2_6, hs2_21]
          rw [hs3]
          simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
          by_cases heq : ![y] = t
          · rw [ite_eq_left (by rw [← heq]; rfl), ite_eq_left heq.symm]
            have h1 : db.relVal ⟨1, by omega⟩ hr ![y] + 1 = 1 := by
              rcases BoolSemiring.eq_zero_or_eq_one (db.relVal ⟨1, by omega⟩ hr ![y]) with h | h
              · rw [h]; exact zero_add 1
              · rw [h]; rfl
            rw [h1, ite_eq_left rfl]
          · have hne : y.val ≠ (t 0).val := fun h => heq (by
              funext j; fin_cases j; exact PNat.eq h)
            rw [ite_eq_right hne, ite_eq_right (Ne.symm heq), add_zero]
            exact hinvS y hy
  | delete r hr t =>
    have hr_cases : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
      fin_cases r <;> simp [nuVoc] at hr ⊢
    rcases hr_cases with rfl | rfl
    · have hrel_reg : σin.nReg 1 = 0 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have hkind_reg : σin.nReg 0 = 0 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha0 : σin.nReg 2 = (t 0).val := by
        simp [σin, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha1 : σin.nReg 3 = (t 1).val := by
        simpa [σin, loadDbUpdate_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq] using harg_eq hr t 1
      let s1 := (URAMInstr.nConst 4 stride).step ops σin
      let s2 := (URAMInstr.nBin .mul 4 2 4).step ops s1
      let s3 := (URAMInstr.nBin .add 4 4 3).step ops s2
      let s4 := (URAMInstr.nConst 6 0).step ops s3
      let s5 := (URAMInstr.nStore 20 4 6).step ops s4
      have hs3_0 : s3.nReg 0 = 0 := by
        simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hkind_reg]
      have hs4_4 : s4.nReg 4 = (t 0).val * stride + (t 1).val := by
        simp [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, ha0, ha1]
      have hex : URAMExec ops (nuUpdateProg M) σin s5 7 :=
        .ifnz_false hrel_reg (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_false hs3_0 (.seq (.instr _ _) (.instr _ _))))))
      refine ⟨s5, 7, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
      · have hs4_6 : s4.nReg 6 = 0 := by simp [s4, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs4_20 : s4.nMem 20 = σ.nMem 20 := rfl
        have hs5 : s5.nMem 20 (x.val * stride + y.val) =
            if x.val * stride + y.val = (t 0).val * stride + (t 1).val then 0
            else σ.nMem 20 (x.val * stride + y.val) := by
          simp [s5, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_apply,
            hs4_4, hs4_6, hs4_20]
        rw [hs5]
        have hxy_iff : x.val * stride + y.val = (t 0).val * stride + (t 1).val ↔
            ![x, y] = t := by
          constructor
          · intro h
            have hy_lt : y.val < stride := Nat.lt_succ_of_le hy
            have ht1_lt : (t 1).val < stride := Nat.lt_succ_of_le (hBu 1)
            have hspos : 0 < stride := Nat.succ_pos _
            have hq : x.val = (t 0).val := by
              have := congrArg (· / stride) h
              rw [Nat.mul_comm x.val stride, Nat.mul_comm (t 0).val stride,
                Nat.mul_add_div hspos, Nat.mul_add_div hspos,
                Nat.div_eq_of_lt hy_lt, Nat.div_eq_of_lt ht1_lt, add_zero, add_zero] at this
              exact this
            funext j; fin_cases j
            · exact PNat.eq hq
            · exact PNat.eq (by change y.val = (t 1).val; rw [hq] at h; omega)
          · intro h; rw [← h]; rfl
        simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.erase_apply]
        by_cases heq : ![x, y] = t
        · rw [ite_eq_left (hxy_iff.mpr heq), ite_eq_left heq]; simp
        · rw [ite_eq_right (fun h => heq (hxy_iff.mp h)), ite_eq_right heq]
          exact hinvR x y hx hy
      · simpa [s5, s4, s3, s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, Database.applyUpdate_eq] using hinvS y hy
    · have hrel_reg : σin.nReg 1 = 1 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have hkind_reg : σin.nReg 0 = 0 := by
        simp [σin, loadDbUpdate_eq, nuLayout, URAMState.setNReg_eq, URAMState.setKReg_eq]
      have ha0 : σin.nReg 2 = (t 0).val := by
        simpa [σin, loadDbUpdate_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq] using harg_eq hr t 0
      let s1 := (URAMInstr.nConst 6 0).step ops σin
      let s2 := (URAMInstr.nStore 21 2 6).step ops s1
      have hex : URAMExec ops (nuUpdateProg M) σin s2 4 :=
        .ifnz_true (by rw [hrel_reg]; exact one_ne_zero)
          (.ifnz_false hkind_reg (.seq (.instr _ _) (.instr _ _)))
      refine ⟨s2, 4, hex, by omega, fun x y hx hy => ?_, fun y hy => ?_⟩
      · simpa [s2, s1, σin, loadDbUpdate_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, URAMState.setNMem_eq, Database.applyUpdate_eq] using hinvR x y hx hy
      · have hs1_2 : s1.nReg 2 = (t 0).val := by
          simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq, ha0]
        have hs1_6 : s1.nReg 6 = 0 := by simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hs1_21 : s1.nMem 21 = σ.nMem 21 := rfl
        have hs2 : s2.nMem 21 y.val =
            if y.val = (t 0).val then 0 else σ.nMem 21 y.val := by
          simp [s2, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_apply,
            hs1_2, hs1_6, hs1_21]
        rw [hs2]
        simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.erase_apply]
        by_cases heq : ![y] = t
        · rw [ite_eq_left (by rw [← heq]; rfl), ite_eq_left heq]; simp
        · have hne : y.val ≠ (t 0).val := fun h => heq (by
            funext j; fin_cases j; exact PNat.eq h)
          rw [ite_eq_right hne, ite_eq_right heq]; exact hinvS y hy

private theorem nuEnumNext_spec (M : ℕ+) (db : Database BoolSemiring nuVoc)
    (s : URAMState BoolSemiring) (c : ℕ)
    (hs_inv : nuInv M db s) (hc : 1 ≤ c) (hcur : s.nMem 22 0 = c) :
    ∃ s' t, URAMExec (URAMOps.standard BoolSemiring) (nuEnumNextProg M) s s' t ∧
      t ≤ 40 * (M.val + 1) * (M.val + 1) + 40 ∧ nuInv M db s' ∧
      ((∃ x, c ≤ x ∧ nuIsAns M db x) →
        ∃ x, c ≤ x ∧ nuIsAns M db x ∧ (∀ z, c ≤ z → z < x → ¬ nuIsAns M db z) ∧
          s'.nReg 11 = 0 ∧ s'.nReg 10 = x ∧ s'.kReg 0 = 1 ∧ s'.nMem 22 0 = x + 1) ∧
      ((¬ ∃ x, c ≤ x ∧ nuIsAns M db x) → s'.nReg 11 = 1 ∧ s'.nMem 22 0 = M.val + 1) := by
  let ops := URAMOps.standard BoolSemiring
  let stride := M.val + 1
  let innerBody := URAMStmt.seqList [
    .instr (.nConst 6 stride), .instr (.nBin .mul 6 1 6), .instr (.nBin .add 6 6 3),
    .instr (.nLoad 7 20 6), .instr (.nLoad 8 21 3), .instr (.nBin .mul 7 7 8),
    .ifnz 7 (.instr (.nConst 4 1)) .skip,
    .instr (.nConst 6 1), .instr (.nBin .add 3 3 6), .instr (.nBin .lt 5 3 2)
  ]
  have hinner : ∀ (rem : ℕ) (u : URAMState BoolSemiring) (x : ℕ) (_ : 1 ≤ x),
      x ≤ M.val → nuInv M db u →
      u.nReg 1 = x → u.nReg 2 = stride →
      1 ≤ u.nReg 3 → u.nReg 3 + rem = stride →
      u.nReg 5 = (if u.nReg 3 < stride then 1 else 0) →
      (u.nReg 4 = 0 ∨ u.nReg 4 = 1) →
      ∃ u' t, URAMExec ops (.whileNz 5 innerBody) u u' t ∧
        t ≤ 15 * rem + 1 ∧ u'.nMem = u.nMem ∧ u'.kMem = u.kMem ∧ u'.kReg = u.kReg ∧
        u'.nReg 1 = x ∧ u'.nReg 2 = stride ∧
        (u'.nReg 4 ≠ 0 ↔ u.nReg 4 ≠ 0 ∨
          ∃ y : ℕ+, u.nReg 3 ≤ y.val ∧ y ≤ M ∧
            db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, by omega⟩, y] = 1 ∧
            db.relVal ⟨1, by omega⟩ nuHr1 ![y] = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro u x _ _ _ h1 h2 _ h3 h5 _
      have h50 : u.nReg 5 = 0 := by rw [h5]; simp [show ¬ u.nReg 3 < stride by omega]
      refine ⟨u, 1, .while_false h50, by omega, rfl, rfl, rfl, h1, h2, ?_⟩
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨y, hy1, hy2, _⟩)
        · exact h
        · have : y.val ≤ M.val := hy2; omega
    | succ rem ih =>
      intro u x hx1 hxM hu_inv h1 h2 h3ge h3sum h5 h4b
      have hlt : u.nReg 3 < stride := by omega
      have h51 : u.nReg 5 ≠ 0 := by rw [h5]; simp [hlt]
      let y0 : ℕ+ := ⟨u.nReg 3, by omega⟩
      have hy0M : y0 ≤ M := by change u.nReg 3 ≤ M.val; omega
      let u1 := (URAMInstr.nConst 6 stride).step ops u
      let u2 := (URAMInstr.nBin .mul 6 1 6).step ops u1
      let u3 := (URAMInstr.nBin .add 6 6 3).step ops u2
      let u4 := (URAMInstr.nLoad 7 20 6).step ops u3
      let u5 := (URAMInstr.nLoad 8 21 3).step ops u4
      let u6 := (URAMInstr.nBin .mul 7 7 8).step ops u5
      have h7_val : u6.nReg 7 =
          if db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, by omega⟩, y0] = 1 ∧
             db.relVal ⟨1, by omega⟩ nuHr1 ![y0] = 1 then 1 else 0 := by
        have hR : u.nMem 20 (x * stride + u.nReg 3) =
            if db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, by omega⟩, y0] = 1 then 1 else 0 :=
          hu_inv.1 ⟨x, by omega⟩ y0 hxM hy0M
        have hS : u.nMem 21 (u.nReg 3) =
            if db.relVal ⟨1, by omega⟩ nuHr1 ![y0] = 1 then 1 else 0 :=
          hu_inv.2 y0 hy0M
        have hu6 : u6.nReg 7 = u.nMem 20 (x * stride + u.nReg 3) * u.nMem 21 (u.nReg 3) := by
          simp [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1]
        rw [hu6, hR, hS]
        split_ifs <;> simp_all
      have hif : ∃ u7 t_if, URAMExec ops (.ifnz 7 (.instr (.nConst 4 1)) .skip) u6 u7 t_if ∧
          t_if ≤ 2 ∧ u7.nMem = u.nMem ∧ u7.kMem = u.kMem ∧ u7.kReg = u.kReg ∧
          u7.nReg 1 = x ∧ u7.nReg 2 = stride ∧ u7.nReg 3 = u.nReg 3 ∧
          (u7.nReg 4 = 0 ∨ u7.nReg 4 = 1) ∧
          (u7.nReg 4 ≠ 0 ↔ u.nReg 4 ≠ 0 ∨
            (db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, by omega⟩, y0] = 1 ∧
             db.relVal ⟨1, by omega⟩ nuHr1 ![y0] = 1)) := by
        by_cases hhit : db.relVal ⟨0, by omega⟩ nuHr0 ![⟨x, by omega⟩, y0] = 1 ∧
            db.relVal ⟨1, by omega⟩ nuHr1 ![y0] = 1
        · let u7 := (URAMInstr.nConst 4 1).step ops u6
          refine ⟨u7, 2, .ifnz_true (by rw [h7_val, ite_eq_left hhit]; exact one_ne_zero)
            (.instr _ _), by omega, rfl, rfl, rfl, ?_, ?_, ?_, Or.inr ?_, ?_⟩
          · simp [u7, u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h1]
          · simp [u7, u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
          · simp [u7, u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq]
          · simp [u7, URAMInstr.step_eq, URAMState.setNReg_eq]
          · simp only [u7, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, ne_eq,
              one_ne_zero, not_false_eq_true, true_iff]
            exact Or.inr hhit
        · refine ⟨u6, 1, .ifnz_false (by rw [h7_val, ite_eq_right hhit]) (.skip _), by omega,
            rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · simp [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h1]
          · simp [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
          · simp [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq]
          · simpa [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq] using h4b
          · have hu64 : u6.nReg 4 = u.nReg 4 := by
              simp [u6, u5, u4, u3, u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq]
            rw [hu64]
            exact ⟨Or.inl, fun h => h.resolve_right hhit⟩
      rcases hif with ⟨u7, t_if, hex_if, htif, hnm7, hkm7, hkr7, h17, h27, h37, h47b, h47iff⟩
      let u8 := (URAMInstr.nConst 6 1).step ops u7
      let u9 := (URAMInstr.nBin .add 3 3 6).step ops u8
      let u10 := (URAMInstr.nBin .lt 5 3 2).step ops u9
      have hbody : URAMExec ops innerBody u u10 (6 + t_if + 3) := by
        have h1' : URAMExec ops innerBody u u10
            (1 + (1 + (1 + (1 + (1 + (1 + (t_if + (1 + (1 + 1))))))))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq (.instr _ _) (.seq (.instr _ _) (.seq hex_if
              (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))))))
        exact (show 1 + (1 + (1 + (1 + (1 + (1 + (t_if + (1 + (1 + 1)))))))) = 6 + t_if + 3
          by omega) ▸ h1'
      have hu10_inv : nuInv M db u10 := ⟨fun a b ha hb => by
          change u7.nMem 20 _ = _; rw [hnm7]; exact hu_inv.1 a b ha hb,
        fun b hb => by change u7.nMem 21 _ = _; rw [hnm7]; exact hu_inv.2 b hb⟩
      have hu10_1 : u10.nReg 1 = x := by
        simp [u10, u9, u8, URAMInstr.step_eq, URAMState.setNReg_eq, h17]
      have hu10_2 : u10.nReg 2 = stride := by
        simp [u10, u9, u8, URAMInstr.step_eq, URAMState.setNReg_eq, h27]
      have hu10_3 : u10.nReg 3 = u.nReg 3 + 1 := by
        simp [u10, u9, u8, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h37]
      have hu10_5 : u10.nReg 5 = if u10.nReg 3 < stride then 1 else 0 := by
        simp [u10, u9, u8, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h27, h37]
      have hu10_4 : u10.nReg 4 = u7.nReg 4 := by
        simp [u10, u9, u8, URAMInstr.step_eq, URAMState.setNReg_eq]
      rcases ih u10 x hx1 hxM hu10_inv hu10_1 hu10_2 (by omega) (by omega) hu10_5
          (hu10_4 ▸ h47b) with
        ⟨u', t_r, hex_r, ht_r, hnm', hkm', hkr', h1', h2', h4'⟩
      refine ⟨u', (6 + t_if + 3) + t_r + 1, .while_true h51 hbody hex_r, by omega,
        hnm'.trans hnm7, hkm'.trans hkm7, hkr'.trans hkr7, h1', h2', ?_⟩
      rw [h4', hu10_4, h47iff, hu10_3]
      constructor
      · rintro ((h | hhit) | ⟨y, hy1, hyM, h0, h1⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y0, le_rfl, hy0M, hhit.1, hhit.2⟩
        · exact Or.inr ⟨y, by omega, hyM, h0, h1⟩
      · rintro (h | ⟨y, hy1, hyM, h0, h1⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hyy : y.val = u.nReg 3
          · have hy_eq : y = y0 := PNat.eq hyy
            subst hy_eq; exact Or.inl (Or.inr ⟨h0, h1⟩)
          · exact Or.inr ⟨y, by omega, hyM, h0, h1⟩
  let outerBody := URAMStmt.seqList [
    .instr (.nConst 3 1), .instr (.nBin .lt 5 3 2), .whileNz 5 innerBody,
    .ifnz 4
      (URAMStmt.seqList [
        .instr (.nConst 0 0), .instr (.nCopy 10 1), .instr (.nConst 6 1),
        .instr (.nBin .add 6 1 6), .instr (.nStore 22 0 6), .instr (.nConst 9 0)
      ])
      (URAMStmt.seqList [
        .instr (.nConst 6 1), .instr (.nBin .add 1 1 6), .instr (.nBin .lt 9 1 2)
      ])
  ]
  have houter : ∀ (rem : ℕ) (u : URAMState BoolSemiring),
      nuInv M db u → 1 ≤ u.nReg 1 → u.nReg 2 = stride → u.nReg 4 = 0 →
      (u.nReg 1 ≤ stride → u.nReg 1 + rem = stride) →
      (stride < u.nReg 1 → rem = 0) →
      u.nReg 9 = (if u.nReg 1 < stride then 1 else 0) →
      ∃ u' t, URAMExec ops (.whileNz 9 outerBody) u u' t ∧
        t ≤ (15 * stride + 20) * rem + 1 ∧ nuInv M db u' ∧ u'.nReg 2 = stride ∧
        ((∃ x, u.nReg 1 ≤ x ∧ nuIsAns M db x) →
          ∃ x, u.nReg 1 ≤ x ∧ nuIsAns M db x ∧
            (∀ z, u.nReg 1 ≤ z → z < x → ¬ nuIsAns M db z) ∧
            u'.nReg 4 ≠ 0 ∧ u'.nReg 10 = x ∧ u'.nMem 22 0 = x + 1) ∧
        ((¬ ∃ x, u.nReg 1 ≤ x ∧ nuIsAns M db x) → u'.nReg 4 = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro u hu_inv _ h2 h4 hle _ h9
      have hge : ¬ u.nReg 1 < stride := by omega
      have h90 : u.nReg 9 = 0 := by rw [h9, ite_eq_right hge]
      refine ⟨u, 1, .while_false h90, by omega, hu_inv, h2, fun hex => ?_, fun _ => h4⟩
      rcases hex with ⟨x, hx1, _, hxM, _⟩
      omega
    | succ rem ih =>
      intro u hu_inv h1ge h2 h4 hle hgt h9
      have hlt : u.nReg 1 < stride := by
        by_contra h
        have : stride < u.nReg 1 ∨ u.nReg 1 = stride := by omega
        rcases this with h1 | h1
        · have := hgt h1; omega
        · have := hle (by omega); omega
      have h91 : u.nReg 9 ≠ 0 := by rw [h9, ite_eq_left hlt]; exact one_ne_zero
      let x0 := u.nReg 1
      have hx0_1 : 1 ≤ x0 := h1ge
      have hx0_M : x0 ≤ M.val := by omega
      let u1 := (URAMInstr.nConst 3 1).step ops u
      let u2 := (URAMInstr.nBin .lt 5 3 2).step ops u1
      have hu2_inv : nuInv M db u2 := hu_inv
      have hu2_1 : u2.nReg 1 = x0 := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, x0]
      have hu2_2 : u2.nReg 2 = stride := by
        simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h2]
      have hu2_3 : u2.nReg 3 = 1 := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq]
      have hu2_4 : u2.nReg 4 = 0 := by simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, h4]
      have hu2_5 : u2.nReg 5 = if 1 < stride then 1 else 0 := by
        simp [u2, u1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h2]
      rcases hinner M.val u2 x0 hx0_1 hx0_M hu2_inv hu2_1 hu2_2 (by omega)
          (by rw [hu2_3]; change 1 + M.val = M.val + 1; omega)
          (by rw [hu2_3]; exact hu2_5) (Or.inl hu2_4) with
        ⟨u3, t_in, hex_in, htin, hnm3, _, _, h13, h23, h43iff⟩
      have hu3_inv : nuInv M db u3 := ⟨fun a b ha hb => by rw [hnm3]; exact hu_inv.1 a b ha hb,
        fun b hb => by rw [hnm3]; exact hu_inv.2 b hb⟩
      have h43_ans : u3.nReg 4 ≠ 0 ↔ nuIsAns M db x0 := by
        rw [h43iff, hu2_4, hu2_3]
        simp only [ne_eq, not_true_eq_false, false_or, nuIsAns]
        exact ⟨fun ⟨y, _, hyM, h0, h1⟩ => ⟨by omega, hx0_M, y, hyM, h0, h1⟩,
          fun ⟨_, _, y, hyM, h0, h1⟩ => ⟨y, y.pos, hyM, h0, h1⟩⟩
      have htin_s : t_in ≤ 15 * stride := by dsimp only [stride]; omega
      have hmul_s : (15 * stride + 20) * (rem + 1) =
          (15 * stride + 20) * rem + (15 * stride + 20) := Nat.mul_succ _ _
      by_cases hans : nuIsAns M db x0
      · have h43_nz : u3.nReg 4 ≠ 0 := h43_ans.mpr hans
        let u4 := (URAMInstr.nConst 0 0).step ops u3
        let u5 := (URAMInstr.nCopy 10 1).step ops u4
        let u6 := (URAMInstr.nConst 6 1).step ops u5
        let u7 := (URAMInstr.nBin .add 6 1 6).step ops u6
        let u8 := (URAMInstr.nStore 22 0 6).step ops u7
        let u9 := (URAMInstr.nConst 9 0).step ops u8
        have hex_if : URAMExec ops (.ifnz 4 (URAMStmt.seqList [
            .instr (.nConst 0 0), .instr (.nCopy 10 1), .instr (.nConst 6 1),
            .instr (.nBin .add 6 1 6), .instr (.nStore 22 0 6), .instr (.nConst 9 0)])
            (URAMStmt.seqList [
            .instr (.nConst 6 1), .instr (.nBin .add 1 1 6), .instr (.nBin .lt 9 1 2)]))
            u3 u9 7 :=
          .ifnz_true h43_nz (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
        have hbody : URAMExec ops outerBody u u9 (1 + (1 + (t_in + 7))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq hex_in hex_if))
        have hu9_9 : u9.nReg 9 = 0 := by simp [u9, URAMInstr.step_eq, URAMState.setNReg_eq]
        have hu9_inv : nuInv M db u9 := ⟨fun a b ha hb => by
            simpa [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.setNMem_eq] using hu3_inv.1 a b ha hb,
          fun b hb => by
            simpa [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.setNMem_eq] using hu3_inv.2 b hb⟩
        refine ⟨u9, (1 + (1 + (t_in + 7))) + 1 + 1,
          .while_true h91 hbody (.while_false hu9_9), by rw [hmul_s]; omega, hu9_inv,
          by simp [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.setNMem_eq, h23],
          fun _ => ⟨x0, le_rfl, hans, fun z hz1 hz2 => by omega,
            by simpa [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.setNMem_eq] using h43_nz,
            by simp [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.setNMem_eq, h13],
            by simp [u9, u8, u7, u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq,
              URAMState.setNMem_eq, NBinOp.eval_eq, h13]⟩,
          fun hno => absurd ⟨x0, le_rfl, hans⟩ hno⟩
      · have h43_z : u3.nReg 4 = 0 := by
          by_contra h; exact hans (h43_ans.mp h)
        let u4 := (URAMInstr.nConst 6 1).step ops u3
        let u5 := (URAMInstr.nBin .add 1 1 6).step ops u4
        let u6 := (URAMInstr.nBin .lt 9 1 2).step ops u5
        have hex_if : URAMExec ops (.ifnz 4 (URAMStmt.seqList [
            .instr (.nConst 0 0), .instr (.nCopy 10 1), .instr (.nConst 6 1),
            .instr (.nBin .add 6 1 6), .instr (.nStore 22 0 6), .instr (.nConst 9 0)])
            (URAMStmt.seqList [
            .instr (.nConst 6 1), .instr (.nBin .add 1 1 6), .instr (.nBin .lt 9 1 2)]))
            u3 u6 4 :=
          .ifnz_false h43_z (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
        have hbody : URAMExec ops outerBody u u6 (1 + (1 + (t_in + 4))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq hex_in hex_if))
        have hu6_1 : u6.nReg 1 = x0 + 1 := by
          simp [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h13]
        have hu6_2 : u6.nReg 2 = stride := by
          simp [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq, h23]
        have hu6_4 : u6.nReg 4 = 0 := by
          simp [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq, h43_z]
        have hu6_9 : u6.nReg 9 = if u6.nReg 1 < stride then 1 else 0 := by
          simp [u6, u5, u4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h13, h23]
        have hle_next : u6.nReg 1 ≤ stride → u6.nReg 1 + rem = stride := by
          intro _; have := hle (by omega); omega
        rcases ih u6 hu3_inv (by omega) hu6_2 hu6_4 hle_next (by omega) hu6_9 with
          ⟨u', t_r, hex_r, ht_r, hinv', h2', hfound', hnone'⟩
        refine ⟨u', (1 + (1 + (t_in + 4))) + t_r + 1, .while_true h91 hbody hex_r,
          by rw [hmul_s]; omega, hinv', h2', fun hex => ?_, fun hno => hnone' (fun ⟨x, hx, ha⟩ =>
            hno ⟨x, by omega, ha⟩)⟩
        have hex' : ∃ x, u6.nReg 1 ≤ x ∧ nuIsAns M db x := by
          rcases hex with ⟨x, hx, ha⟩
          by_cases hxeq : x = x0
          · subst hxeq; exact absurd ha hans
          · exact ⟨x, by omega, ha⟩
        rcases hfound' hex' with ⟨x, hx, ha, hmin, h4', h10', h22'⟩
        refine ⟨x, by omega, ha, fun z hz1 hz2 => ?_, h4', h10', h22'⟩
        by_cases hzx : z = x0
        · subst hzx; exact hans
        · exact hmin z (by omega) hz2
  let p0 := (URAMInstr.nConst 0 0).step ops s
  let p1 := (URAMInstr.nLoad 1 22 0).step ops p0
  let p2 := (URAMInstr.nConst 2 stride).step ops p1
  let p3 := (URAMInstr.nConst 4 0).step ops p2
  let p4 := (URAMInstr.nBin .lt 9 1 2).step ops p3
  have hp4_1 : p4.nReg 1 = c := by
    simp [p4, p3, p2, p1, p0, URAMInstr.step_eq, URAMState.setNReg_eq, hcur]
  have hp4_2 : p4.nReg 2 = stride := by
    simp [p4, p3, p2, p1, p0, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hp4_4 : p4.nReg 4 = 0 := by
    simp [p4, p3, p2, p1, p0, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hp4_9 : p4.nReg 9 = if p4.nReg 1 < stride then 1 else 0 := by
    simp [p4, p3, p2, p1, p0, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hcur]
  let rem0 := stride - c
  rcases houter rem0 p4 hs_inv (by omega) hp4_2 hp4_4 (by omega) (by omega) hp4_9 with
    ⟨p5, t_o, hex_o, hto, hinv5, h25, hfound5, hnone5⟩
  rw [hp4_1] at hfound5 hnone5
  have hrem_le : rem0 ≤ stride := Nat.sub_le _ _
  have hto_s : t_o ≤ (15 * stride + 20) * stride + 1 :=
    le_trans hto (Nat.add_le_add_right (Nat.mul_le_mul_left _ hrem_le) 1)
  have hstr_sq : (15 * stride + 20) * stride + 1 + 10 ≤ 40 * (M.val + 1) * (M.val + 1) + 40 := by
    have h1 : 1 ≤ stride := by dsimp only [stride]; omega
    have h2 : 20 * stride ≤ 20 * (stride * stride) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (20 * stride) h1
    have h3 : (15 * stride + 20) * stride = 15 * (stride * stride) + 20 * stride := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h4 : 40 * (M.val + 1) * (M.val + 1) = 40 * (stride * stride) := by
      dsimp only [stride]; rw [Nat.mul_assoc]
    omega
  by_cases hex : ∃ x, c ≤ x ∧ nuIsAns M db x
  · rcases hfound5 hex with ⟨x, hx, ha, hmin, h4nz, h10, h22⟩
    let p6 := (URAMInstr.nConst 11 0).step ops p5
    let p7 := (URAMInstr.kOne 0).step ops p6
    have hex_post : URAMExec ops (.ifnz 4
        (URAMStmt.seqList [.instr (.nConst 11 0), .instr (.kOne 0)])
        (URAMStmt.seqList [.instr (.nConst 0 0), .instr (.nStore 22 0 2),
          .instr (.nConst 11 1)])) p5 p7 3 :=
      .ifnz_true h4nz (.seq (.instr _ _) (.instr _ _))
    have hfull : URAMExec ops (nuEnumNextProg M) s p7
        (1 + (1 + (1 + (1 + (1 + (t_o + 3)))))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq hex_o hex_post)))))
    refine ⟨p7, _, hfull, by omega, hinv5, fun _ => ⟨x, hx, ha, hmin,
      by simp [p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq],
      by simp [p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, h10],
      by simp [p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq],
      by simp [p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, h22]⟩,
      fun hno => absurd hex hno⟩
  · have h4z : p5.nReg 4 = 0 := hnone5 hex
    let p6 := (URAMInstr.nConst 0 0).step ops p5
    let p7 := (URAMInstr.nStore 22 0 2).step ops p6
    let p8 := (URAMInstr.nConst 11 1).step ops p7
    have hex_post : URAMExec ops (.ifnz 4
        (URAMStmt.seqList [.instr (.nConst 11 0), .instr (.kOne 0)])
        (URAMStmt.seqList [.instr (.nConst 0 0), .instr (.nStore 22 0 2),
          .instr (.nConst 11 1)])) p5 p8 4 :=
      .ifnz_false h4z (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
    have hfull : URAMExec ops (nuEnumNextProg M) s p8
        (1 + (1 + (1 + (1 + (1 + (t_o + 4)))))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq hex_o hex_post)))))
    have hinv8 : nuInv M db p8 := ⟨fun a b ha hb => by
        simpa [p8, p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq] using
          hinv5.1 a b ha hb,
      fun b hb => by
        simpa [p8, p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq] using
          hinv5.2 b hb⟩
    refine ⟨p8, _, hfull, by omega, hinv8, fun h => absurd h hex, fun _ =>
      ⟨by simp [p8, p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq],
       by simp [p8, p7, p6, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq,
            Function.update_self, h25, stride]⟩⟩

private def nuNoTouch2021 : URAMStmt → Prop
  | .skip => True
  | .instr (.nStore b _ _) => b ≠ 20 ∧ b ≠ 21
  | .instr _ => True
  | .seq s₁ s₂ => nuNoTouch2021 s₁ ∧ nuNoTouch2021 s₂
  | .ifnz _ s₁ s₂ => nuNoTouch2021 s₁ ∧ nuNoTouch2021 s₂
  | .whileNz _ b => nuNoTouch2021 b

private theorem nuNoTouch2021_exec {ops : URAMOps BoolSemiring} {s : URAMStmt}
    (hnt : nuNoTouch2021 s) {u u' : URAMState BoolSemiring} {t'}
    (hex : URAMExec ops s u u' t') :
    u'.nMem 20 = u.nMem 20 ∧ u'.nMem 21 = u.nMem 21 := by
  induction hex with
  | skip => exact ⟨rfl, rfl⟩
  | instr i _ =>
    cases i with
    | nStore b _ _ => simp [URAMInstr.step_eq, URAMState.setNMem_eq, Ne.symm hnt.1, Ne.symm hnt.2]
    | kExtra _ _ _ _ =>
      simp only [URAMInstr.step_eq, URAMState.setKReg_eq]; split_ifs <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 => exact ⟨(ih2 hnt.2).1.trans (ih1 hnt.1).1, (ih2 hnt.2).2.trans (ih1 hnt.1).2⟩
  | ifnz_true _ _ ih => exact ih hnt.1
  | ifnz_false _ _ ih => exact ih hnt.2
  | while_false _ => exact ⟨rfl, rfl⟩
  | while_true _ _ _ ih1 ih2 =>
    exact ⟨(ih2 hnt).1.trans (ih1 hnt).1, (ih2 hnt).2.trans (ih1 hnt).2⟩

/-- **Discrepancy witness (Appendix C fixed-`M` bounded maintainability)**:
If the dynamic algorithm and constant bounds are allowed to depend on a fixed active-domain bound
`M : ℕ+` (`CQBoundedMaintainable`), then even the canonical non-q-hierarchical, self-join-free,
inequality-free CQ `Q(x) :- R(x, y), S(y)` is `M`-bounded maintainable for EVERY fixed `M : ℕ+`.
This demonstrates why Appendix C's `M`-bounded maintainability reductions require uniformity in `M`
(`CQParamBoundedMaintainable`). -/
public theorem bounded_nonuniform_maintainable_counterexample :
    ∃ (R : Type) (arity : R → ℕ) (_ : DecidableEq R) (Voc : Vocab arity Empty)
      (L : VocLayout Voc) (hmax : ∀ r ∈ Voc.rels, arity r ≤ 2) (Q : CQ arity Empty Voc),
      Q.HasNoIneq ∧ Q.IsSelfJoinFree ∧ ¬ Q.IsQHierarchical ∧
      ∀ M : ℕ+, CQBoundedMaintainable (URAMOps.standard BoolSemiring) L 2 hmax Q M := by
  refine ⟨Fin 3, nuArity, inferInstance, nuVoc, nuLayout,
    fun r hr => by fin_cases r <;> simp [nuVoc, nuArity] at hr ⊢, nuCQ, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [nuCQ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  · simp [CQ.IsSelfJoinFree_eq, CQ.relSymbols_eq, nuCQ]
  · intro hqh
    have h0_fv : (0 : Var) ∈ nuCQ.freeVars :=
      Finset.mem_image.mpr ⟨⟨0, by simp [nuCQ, nuArity]⟩, Finset.mem_univ _, rfl⟩
    have h1_nfv : (1 : Var) ∉ nuCQ.freeVars := by
      simp [CQ.freeVars_eq, nuCQ]
    have hlen2 : nuCQ.atoms.length = 2 := rfl
    have hsub : nuCQ.relAtomIndices 0 ⊂ nuCQ.relAtomIndices 1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro i hi
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases i with ⟨iv, hiv⟩
        have hiv2 : iv < 2 := hlen2 ▸ hiv
        rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl
        · refine ⟨rfl, ?_⟩
          exact Finset.mem_image.mpr ⟨⟨1, by simp [nuArity]⟩, Finset.mem_univ _, rfl⟩
        · exfalso
          rcases Finset.mem_image.mp hi.2 with ⟨j, _, hj⟩
          fin_cases j; simp at hj
      · intro heq
        have hmem1 : (⟨1, by omega⟩ : Fin nuCQ.atoms.length) ∈ nuCQ.relAtomIndices 1 := by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨rfl, Finset.mem_image.mpr ⟨⟨0, by simp [nuArity]⟩, Finset.mem_univ _, rfl⟩⟩
        rw [← heq] at hmem1
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
        rcases Finset.mem_image.mp hmem1.2 with ⟨j, _, hj⟩
        fin_cases j; simp at hj
    exact h1_nfv (hqh.2 0 1 h0_fv hsub)
  · intro M
    let ops := URAMOps.standard BoolSemiring
    let stride := M.val + 1
    let i0 : Fin (nuArity nuCQ.head) := ⟨0, by simp [nuCQ, nuArity]⟩
    let A : URAMDynAlg ops (nuArity nuCQ.head) 2 :=
      { preproc := .seq (nuScanRProg M) nuScanSProg, update := nuUpdateProg M
        enumInit := nuEnumInitProg, enumNext := nuEnumNextProg M
        preproc_valid := ⟨nuScanRProg_valid M, nuScanSProg_valid⟩
        update_valid := nuUpdateProg_valid M, enumInit_valid := nuEnumInitProg_valid
        enumNext_valid := nuEnumNextProg_valid M, updKindReg := 0, updRelReg := 1
        updArgRegs := fun i => 2 + i.val, updKReg := 0, doneReg := 11
        outRegs := fun _ => 10, outKReg := 0 }
    refine ⟨A, 40, 20, 40 * stride * stride + 40, nuInv M, ?_, ?_, ?_, ?_⟩
    · intro db σ_in hB hEnc
      rcases hEnc with ⟨_, _, hhi, _, hrels⟩
      have h20_zero : ∀ a, σ_in.nMem 20 a = 0 := fun a => (hhi 20 (by simp [nuLayout]) a).1
      have h21_zero : ∀ a, σ_in.nMem 21 a = 0 := fun a => (hhi 21 (by simp [nuLayout]) a).1
      rcases hrels ⟨0, by simp [nuLayout]⟩ with ⟨tsR, hndR, hmemR, hlenR, hcellR⟩
      rcases nuScanR_spec M db σ_in hB h20_zero tsR hmemR hlenR hcellR with
        ⟨σ1, t1, hex1, ht1, h1_2, h1_11, hk1_11, h1_21, hinvR⟩
      rcases hrels ⟨1, by simp [nuLayout]⟩ with ⟨tsS, hndS, hmemS, hlenS, hcellS⟩
      rcases nuScanS_spec M db σ_in σ1 h1_2 h1_11 hk1_11 h1_21 h21_zero tsS hmemS hlenS hcellS
        with ⟨σ2, t2, hex2, ht2, h2_20, hinvS⟩
      have hlen_le : ∀ (r : Fin 3) (hr : r ∈ nuVoc.rels) (ts : List (Fin (nuArity r) → ℕ+)),
          ts.Nodup → (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) → ts.length ≤ db.size := by
        intro r hr ts hnd hmem
        have hcard : ts.length = (db.relVal r hr).support.card := by
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext d
          simp only [List.mem_toFinset, Finsupp.mem_support_iff, hmem]
        rw [hcard]
        have hle := Finset.single_le_sum
          (f := fun q : { q // q ∈ nuVoc.rels } =>
            (nuArity q.1 + 1) * (db.relVal q.1 q.2).support.card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)
        exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          (le_trans hle (Nat.le_add_right _ _))
      have htsR_le := hlen_le ⟨0, by omega⟩ nuHr0 tsR hndR hmemR
      have htsS_le := hlen_le ⟨1, by omega⟩ nuHr1 tsS hndS hmemS
      exact ⟨σ2, t1 + t2, .seq hex1 hex2, by dsimp only; omega,
        fun x y hx hy => by rw [h2_20]; exact hinvR x y hx hy, hinvS⟩
    · intro db σ u _ hBu hinv
      rcases nuUpdate_spec M db σ u hBu hinv with ⟨σ', t_u, hex, ht, hinv'⟩
      exact ⟨σ', t_u, hex, by dsimp only; omega, hinv'⟩
    · intro db σ hB hinv
      let s1 := (URAMInstr.nConst 0 0).step ops σ
      let s2 := (URAMInstr.nConst 1 1).step ops s1
      let σ_e := (URAMInstr.nStore 22 0 1).step ops s2
      have hinit : URAMExec ops nuEnumInitProg σ σ_e 3 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hσe_inv : nuInv M db σ_e := ⟨fun x y hx hy => by
          simpa [σ_e, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq] using
            hinv.1 x y hx hy,
        fun y hy => by
          simpa [σ_e, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq] using
            hinv.2 y hy⟩
      have hσe_cur : σ_e.nMem 22 0 = 1 := by
        simp [σ_e, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setNMem_eq]
      have hbound_mul : 40 * (M.val + 1) * (M.val + 1) + 40 ≤
          (40 * stride * stride + 40) * (1 + 1) := by dsimp only [stride]; omega
      have htrace : ∀ (rem : ℕ) (s : URAMState BoolSemiring) (c : ℕ),
          nuInv M db s → 1 ≤ c → stride - c ≤ rem → s.nMem 22 0 = c →
          ∃ outs,
            EnumTrace ops (nuEnumNextProg M) A.doneReg A.outRegs A.outKReg
              ((40 * stride * stride + 40) * (1 + 1)) s outs ∧
            outs.Nodup ∧
            (∀ p, p ∈ outs → c ≤ (p.1 i0).val) ∧
            ∀ p, p ∈ outs ↔ c ≤ (p.1 i0).val ∧ nuIsAns M db (p.1 i0).val ∧ p.2 = 1 := by
        intro rem
        induction rem with
        | zero =>
          intro s c hs_inv hc hrem hcur
          have hno : ¬ ∃ x, c ≤ x ∧ nuIsAns M db x := fun ⟨x, hx, _, hxM, _⟩ => by omega
          rcases nuEnumNext_spec M db s c hs_inv hc hcur with ⟨s', t, hex, ht, _, _, hstop⟩
          rcases hstop hno with ⟨hd1, _⟩
          refine ⟨[], .stop hex (le_trans ht hbound_mul) (by rw [hd1]; exact one_ne_zero),
            List.nodup_nil, (fun _ h => nomatch h), fun p => ?_⟩
          simp only [List.not_mem_nil, false_iff, not_and]
          intro h1 h2; exact absurd ⟨(p.1 i0).val, h1, h2⟩ hno
        | succ rem ih =>
          intro s c hs_inv hc hrem hcur
          rcases nuEnumNext_spec M db s c hs_inv hc hcur with
            ⟨s', t, hex, ht, hs'_inv, hfound, hstop⟩
          by_cases hexA : ∃ x, c ≤ x ∧ nuIsAns M db x
          · rcases hfound hexA with ⟨x, hx, ha, hmin, hd0, h10, hk1, hcur'⟩
            have hxpos : 0 < x := ha.1
            rcases ih s' (x + 1) hs'_inv (by omega) (by omega) hcur' with
              ⟨rest, htr_r, hnd_r, hge_r, hiff_r⟩
            have hpos : ∀ j : Fin (nuArity nuCQ.head), 0 < s'.nReg (A.outRegs j) := fun _ => by
              change 0 < s'.nReg 10; rw [h10]; exact hxpos
            let hd : (Fin (nuArity nuCQ.head) → ℕ+) × BoolSemiring :=
              (fun j => ⟨s'.nReg (A.outRegs j), hpos j⟩, s'.kReg 0)
            have hhd_0 : (hd.1 i0).val = x := by simp [hd, A, h10]
            refine ⟨hd :: rest, .emit hex (le_trans ht hbound_mul) hd0 hpos htr_r,
              List.nodup_cons.mpr ⟨fun hmem => by have := hge_r hd hmem; omega, hnd_r⟩,
              fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hrest
                · rw [hhd_0]; exact hx
                · have := hge_r p hrest; omega,
              fun p => ?_⟩
            rw [List.mem_cons, hiff_r]
            constructor
            · rintro (rfl | ⟨hge, ha', h2'⟩)
              · exact ⟨by rw [hhd_0]; exact hx, by rw [hhd_0]; exact ha, hk1⟩
              · exact ⟨by omega, ha', h2'⟩
            · rintro ⟨hge, ha', h2'⟩
              by_cases hpx : (p.1 i0).val = x
              · left
                refine Prod.ext (funext fun j => ?_) (h2'.trans hk1.symm)
                have hj : j = i0 := Fin.ext (by
                  have hlt := j.isLt; simp [nuCQ, nuArity] at hlt; omega)
                rw [hj]; exact PNat.eq (by rw [hhd_0, hpx])
              · right
                have hgt : x < (p.1 i0).val := by
                  by_contra hle; exact hmin (p.1 i0).val hge (by omega) ha'
                exact ⟨by omega, ha', h2'⟩
          · rcases hstop hexA with ⟨hd1, _⟩
            refine ⟨[], .stop hex (le_trans ht hbound_mul) (by rw [hd1]; exact one_ne_zero),
              List.nodup_nil, (fun _ h => nomatch h), fun p => ?_⟩
            simp only [List.not_mem_nil, false_iff, not_and]
            intro h1 h2; exact absurd ⟨(p.1 i0).val, h1, h2⟩ hexA
      rcases htrace stride σ_e 1 hσe_inv le_rfl (by omega) hσe_cur with
        ⟨outs, htr, hnd, _, hiff⟩
      have h3le : 3 ≤ (40 * stride * stride + 40) * (1 + 1) := by dsimp only [stride]; omega
      refine ⟨σ_e, 3, outs, hinit, h3le, htr, hnd, fun p => ?_⟩
      rw [hiff]
      simp only [CQ.ansEnum_eq]
      constructor
      · rintro ⟨_, ⟨_, _, y, _, h0, h1⟩, hp2⟩
        refine ⟨?_, by rw [hp2]; exact one_ne_zero⟩
        rw [hp2]; exact (nuCQ_evalHead_eq_one_iff db p.1).mpr ⟨y, h0, h1⟩
      · rintro ⟨heval, hne⟩
        rcases BoolSemiring.eq_zero_or_eq_one p.2 with h0 | h1
        · exact absurd h0 hne
        · rw [h1] at heval
          rcases (nuCQ_evalHead_eq_one_iff db p.1).mp heval with ⟨y, hR, hS⟩
          have hR' : db.relVal ⟨0, by omega⟩ nuHr0 ![p.1 i0, y] = 1 := hR
          have hxM : p.1 i0 ≤ M := by
            simpa using hB ⟨0, by omega⟩ nuHr0 ![p.1 i0, y] (by rw [hR']; exact one_ne_zero) 0
          have hyM : y ≤ M := by
            simpa using hB ⟨1, by omega⟩ nuHr1 ![y] (by rw [hS]; exact one_ne_zero) 0
          exact ⟨(p.1 i0).pos, ⟨(p.1 i0).pos, hxM, y, hyM, hR, hS⟩, h1⟩
    · intro db σ σ' t _ hinv hex
      have hntI : nuNoTouch2021 nuEnumInitProg := by
        dsimp [nuEnumInitProg, nuNoTouch2021]
        repeat (first | constructor | omega)
      have hntN : nuNoTouch2021 (nuEnumNextProg M) := by
        dsimp [nuEnumNextProg, nuNoTouch2021]
        repeat (first | constructor | omega)
      rcases hex with hexI | hexN
      · rcases nuNoTouch2021_exec hntI hexI with ⟨h20, h21⟩
        exact ⟨fun x y hx hy => by rw [h20]; exact hinv.1 x y hx hy,
          fun y hy => by rw [h21]; exact hinv.2 y hy⟩
      · rcases nuNoTouch2021_exec hntN hexN with ⟨h20, h21⟩
        exact ⟨fun x y hx hy => by rw [h20]; exact hinv.1 x y hx hy,
          fun y hy => by rw [h21]; exact hinv.2 y hy⟩

end BoundedNonUniformWitness

end

end Papers.arxiv_2310_04118
