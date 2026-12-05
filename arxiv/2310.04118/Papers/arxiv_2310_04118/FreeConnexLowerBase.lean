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


public import Papers.arxiv_2310_04118.FreeConnexHypergraph
public import Papers.arxiv_2310_04118.URAMTrieAndSim
public import Papers.arxiv_2310_04118.URAMTrieDedup
public import Papers.arxiv_2310_04118.FreeConnexLowerGadgets
public import Papers.arxiv_2310_04118.GuardedQP

import Mathlib.Tactic.Linarith


/-!
# Shared Base Machinery for Free-Connex CQ Conditional Lower Bounds

Provides register-frame bounds (`maxDstNReg`/`maxDstKReg`), Boolean CQ semantics
(`cq_ansEnum_iff_exists_val`, `mkBoolDb`, `relAtomOf`), the generic per-relation database builder
(`runRelBuilders`), and single-word / pair / singleton projection helpers.
-/

namespace Papers.arxiv_2310_04118

public section

local notation "opsB" => URAMOps.standard BoolSemiring

/-! ## 1. Register Framing, Boolean CQ Semantics, and Generic Database Builder -/

/-- Strict upper bound on `ℕ` destination register indices written by a single instruction. -/
def URAMInstr.maxDstNReg : URAMInstr → ℕ
  | .nConst d _ | .nCopy d _ | .nBin _ d _ _ | .nLoad d _ _ | .kIsZero d _ => d + 1
  | _ => 0

/-- Strict upper bound on `ℕ` destination register indices written by a statement. -/
def URAMStmt.maxDstNReg : URAMStmt → ℕ
  | .skip => 0
  | .instr i => i.maxDstNReg
  | .seq s₁ s₂ | .ifnz _ s₁ s₂ => max s₁.maxDstNReg s₂.maxDstNReg
  | .whileNz _ b => b.maxDstNReg

/-- Strict upper bound on `K` destination register indices written by a single instruction. -/
def URAMInstr.maxDstKReg : URAMInstr → ℕ
  | .kZero d | .kOne d | .kCopy d _ | .kAdd d _ _ | .kMul d _ _
  | .kExtra _ d _ _ | .kLoad d _ _ | .kNatCast d _ => d + 1
  | _ => 0

/-- Strict upper bound on `K` destination register indices written by a statement. -/
def URAMStmt.maxDstKReg : URAMStmt → ℕ
  | .skip => 0
  | .instr i => i.maxDstKReg
  | .seq s₁ s₂ | .ifnz _ s₁ s₂ => max s₁.maxDstKReg s₂.maxDstKReg
  | .whileNz _ b => b.maxDstKReg

theorem URAMStmt.maxDstNReg_skip : URAMStmt.skip.maxDstNReg = 0 := by rfl
theorem URAMStmt.maxDstKReg_skip : URAMStmt.skip.maxDstKReg = 0 := by rfl

theorem URAMExec.nReg_ge_eq {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s : URAMStmt} {σ σ' : URAMState K} {t : ℕ} (h : URAMExec ops s σ σ' t) :
    ∀ r ≥ s.maxDstNReg, σ'.nReg r = σ.nReg r := by
  induction h with
  | skip => intro _ _; rfl
  | instr i σ =>
    intro r hr
    cases i <;> simp only [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg] at hr
    all_goals
      simp only [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        URAMState.setNMem_eq, URAMState.setKMem_eq]
    all_goals first | (exact Function.update_of_ne (by omega) _ _) | (split_ifs <;> rfl)
  | seq _ _ ih1 ih2 =>
    intro r hr; simp only [URAMStmt.maxDstNReg, max_le_iff] at hr
    exact (ih2 r hr.2).trans (ih1 r hr.1)
  | ifnz_true _ _ ih =>
    intro r hr; simp only [URAMStmt.maxDstNReg, max_le_iff] at hr; exact ih r hr.1
  | ifnz_false _ _ ih =>
    intro r hr; simp only [URAMStmt.maxDstNReg, max_le_iff] at hr; exact ih r hr.2
  | while_false => intro _ _; rfl
  | while_true _ _ _ ihb ihw =>
    intro r hr; exact (ihw r hr).trans (ihb r hr)

theorem URAMExec.kReg_ge_eq {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s : URAMStmt} {σ σ' : URAMState K} {t : ℕ} (h : URAMExec ops s σ σ' t) :
    ∀ r ≥ s.maxDstKReg, σ'.kReg r = σ.kReg r := by
  induction h with
  | skip => intro _ _; rfl
  | instr i σ =>
    intro r hr
    cases i <;> simp only [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg] at hr
    all_goals
      simp only [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        URAMState.setNMem_eq, URAMState.setKMem_eq]
    all_goals
      first
      | (exact Function.update_of_ne (by omega) _ _)
      | (split_ifs <;> first | exact Function.update_of_ne (by omega) _ _ | rfl)
  | seq _ _ ih1 ih2 =>
    intro r hr; simp only [URAMStmt.maxDstKReg, max_le_iff] at hr
    exact (ih2 r hr.2).trans (ih1 r hr.1)
  | ifnz_true _ _ ih =>
    intro r hr; simp only [URAMStmt.maxDstKReg, max_le_iff] at hr; exact ih r hr.1
  | ifnz_false _ _ ih =>
    intro r hr; simp only [URAMStmt.maxDstKReg, max_le_iff] at hr; exact ih r hr.2
  | while_false => intro _ _; rfl
  | while_true _ _ _ ihb ihw =>
    intro r hr; exact (ihw r hr).trans (ihb r hr)

theorem seqList_maxDstNReg_le (l : List URAMStmt) (B : ℕ)
    (h : ∀ s ∈ l, s.maxDstNReg ≤ B) : (URAMStmt.seqList l).maxDstNReg ≤ B := by
  induction l with
  | nil => simp [URAMStmt.maxDstNReg]
  | cons s rest ih =>
    cases rest with
    | nil => exact h s List.mem_cons_self
    | cons s2 rs =>
      change max s.maxDstNReg (URAMStmt.seqList (s2 :: rs)).maxDstNReg ≤ B
      exact max_le (h s List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem seqList_maxDstKReg_le (l : List URAMStmt) (B : ℕ)
    (h : ∀ s ∈ l, s.maxDstKReg ≤ B) : (URAMStmt.seqList l).maxDstKReg ≤ B := by
  induction l with
  | nil => simp [URAMStmt.maxDstKReg]
  | cons s rest ih =>
    cases rest with
    | nil => exact h s List.mem_cons_self
    | cons s2 rs =>
      change max s.maxDstKReg (URAMStmt.seqList (s2 :: rs)).maxDstKReg ≤ B
      exact max_le (h s List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem projectBankProg_maxDstNReg (sb sc sa ss db da tb ar : ℕ) (wk : Bool)
    (sl : Fin ar → Option ℕ) :
    (projectBankProg sb sc sa ss db da tb ar wk sl).maxDstNReg ≤ 10 := by
  apply seqList_maxDstNReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]; done)
  change (URAMStmt.seqList _).maxDstNReg ≤ 10
  apply seqList_maxDstNReg_le; intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]
  · apply seqList_maxDstNReg_le; intro u hu
    rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
    cases sl j <;> simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]
  · cases wk <;> simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]

theorem projectBankProg_maxDstKReg (sb sc sa ss db da tb ar : ℕ) (wk : Bool)
    (sl : Fin ar → Option ℕ) :
    (projectBankProg sb sc sa ss db da tb ar wk sl).maxDstKReg ≤ 1 := by
  apply seqList_maxDstKReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]; done)
  change (URAMStmt.seqList _).maxDstKReg ≤ 1
  apply seqList_maxDstKReg_le; intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]
  · apply seqList_maxDstKReg_le; intro u hu
    rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
    cases sl j <;> simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]
  · cases wk <;> simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]

theorem fillSingletonOnesProg_maxDstNReg (cb ca db ar : ℕ) :
    (fillSingletonOnesProg cb ca db ar).maxDstNReg ≤ 4 := by
  apply seqList_maxDstNReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg, fillConstOnesProg_eq]

theorem fillSingletonOnesProg_maxDstKReg (cb ca db ar : ℕ) :
    (fillSingletonOnesProg cb ca db ar).maxDstKReg ≤ 1 := by
  apply seqList_maxDstKReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg, fillConstOnesProg_eq]

theorem fillKOnesProg_maxDstNReg (cb ca db : ℕ) :
    (fillKOnesProg cb ca db).maxDstNReg ≤ 4 := by
  apply seqList_maxDstNReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]

theorem fillKOnesProg_maxDstKReg (cb ca db : ℕ) :
    (fillKOnesProg cb ca db).maxDstKReg ≤ 1 := by
  apply seqList_maxDstKReg_le; intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]

theorem dedupTuplesProg_maxDstNReg (d cntBank cntAddr inBank outCntBank outCntAddr
    outBank baseB : ℕ) :
    (dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB).maxDstNReg
      ≤ 12 := by
  rw [dedupTuplesProg_eq]
  apply seqList_maxDstNReg_le
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]; done)
  change (URAMStmt.seqList _).maxDstNReg ≤ 12
  apply seqList_maxDstNReg_le
  intro t ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
  rcases ht with (((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl | rfl | rfl))
  all_goals try (simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg,
    trieStepStmt_eq]; done)
  apply seqList_maxDstNReg_le
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]; done)
  change max 0 (URAMStmt.seqList _).maxDstNReg ≤ 12
  refine max_le (Nat.zero_le _) ?_
  apply seqList_maxDstNReg_le
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]
  rw [copyTupleStmt_eq]
  apply seqList_maxDstNReg_le; intro w hw
  rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
  simp [URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]

theorem dedupTuplesProg_maxDstKReg (d cntBank cntAddr inBank outCntBank outCntAddr
    outBank baseB : ℕ) :
    (dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB).maxDstKReg
      ≤ 0 := by
  rw [dedupTuplesProg_eq]
  apply seqList_maxDstKReg_le
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]; done)
  change (URAMStmt.seqList _).maxDstKReg ≤ 0
  apply seqList_maxDstKReg_le
  intro t ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
  rcases ht with (((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl | rfl | rfl))
  all_goals try (simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg,
    trieStepStmt_eq]; done)
  apply seqList_maxDstKReg_le
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]; done)
  change max 0 (URAMStmt.seqList _).maxDstKReg ≤ 0
  refine max_le (Nat.zero_le _) ?_
  apply seqList_maxDstKReg_le
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]; done)
  rw [copyTupleStmt_eq]
  apply seqList_maxDstKReg_le; intro w hw
  rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
  simp [URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]

theorem bool_sum_ne_zero_iff {ι : Type*} [Fintype ι] (f : ι → BoolSemiring) :
    (∑ i : ι, f i) ≠ 0 ↔ ∃ i : ι, f i ≠ 0 := by
  classical
  constructor
  · intro hne
    by_contra hno; push Not at hno
    exact hne (Finset.sum_eq_zero fun i _ => hno i)
  · rintro ⟨i, hi⟩ h0
    have h1 : f i = 1 := (BoolSemiring.eq_zero_or_eq_one (f i)).resolve_left hi
    have hadd : f i + ∑ j ∈ Finset.univ.erase i, f j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact h0
    rw [h1] at hadd
    rcases BoolSemiring.eq_zero_or_eq_one (∑ j ∈ Finset.univ.erase i, f j) with hz | ho
    · rw [hz, add_zero] at hadd; exact one_ne_zero hadd
    · rw [ho] at hadd
      have h11 : (1 : BoolSemiring) + 1 = 1 := rfl
      rw [h11] at hadd; exact one_ne_zero hadd

theorem bool_atomsFormula_ne_zero_iff {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) :
    ∀ (as : List (CQAtom arity C)) (_hne : as ≠ []) (_hrel : ∀ a ∈ as, a.isRel = true)
      (_hov : ∀ a ∈ as, a.OverVoc Voc) (ν : Var → ℕ+),
      (CQ.atomsFormula as).eval db ν ≠ 0 ↔
        ∀ r (args : Fin (arity r) → Var) (hr : r ∈ Voc.rels),
          CQAtom.rel r args ∈ as → db.relVal r hr (fun j => ν (args j)) = 1
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, hrel, hov, ν => by
    cases a with
    | le _ _ => simp [CQAtom.isRel] at hrel
    | rel r₀ args₀ =>
      have hr₀ : r₀ ∈ Voc.rels := hov _ List.mem_cons_self
      simp only [CQ.atomsFormula_singleton,
        CQAtom.toFormula_eq, FOFormula.eval_rel,
        hr₀, ↓reduceDIte]
      constructor
      · intro hne r args hr hm
        simp only [List.mem_singleton, CQAtom.rel.injEq] at hm
        rcases hm with ⟨rfl, heq⟩; cases heq
        exact (BoolSemiring.eq_zero_or_eq_one _).resolve_left hne
      · intro hall
        change db.relVal r₀ hr₀ (fun j => ν (args₀ j)) ≠ 0
        rw [hall r₀ args₀ hr₀ List.mem_cons_self]; exact one_ne_zero
  | a :: b :: rest, _, hrel, hov, ν => by
    have ih := bool_atomsFormula_ne_zero_iff db (b :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hrel x (List.mem_cons_of_mem _ hx))
      (fun x hx => hov x (List.mem_cons_of_mem _ hx)) ν
    cases a with
    | le _ _ => exact absurd (hrel _ List.mem_cons_self) (by simp [CQAtom.isRel_eq])
    | rel r₀ args₀ =>
      have hr₀ : r₀ ∈ Voc.rels := hov _ List.mem_cons_self
      simp only [CQ.atomsFormula_cons_cons,
        FOFormula.eval_rel, FOFormula.eval_and,
        CQAtom.toFormula_eq, hr₀, ↓reduceDIte]
      change db.relVal r₀ hr₀ (fun j => ν (args₀ j)) *
        (CQ.atomsFormula (b :: rest)).eval db ν ≠ 0 ↔ _
      constructor
      · intro hne r args hr hm
        have h1 : db.relVal r₀ hr₀ (fun j => ν (args₀ j)) ≠ 0 :=
          fun h0 => hne (by rw [h0, zero_mul])
        have h2 : (CQ.atomsFormula (b :: rest)).eval db ν ≠ 0 :=
          fun h0 => hne (by rw [h0, mul_zero])
        rcases List.mem_cons.mp hm with heq | hrest
        · cases heq; exact (BoolSemiring.eq_zero_or_eq_one _).resolve_left h1
        · exact ih.mp h2 r args hr hrest
      · intro hall
        have h1 : db.relVal r₀ hr₀ (fun j => ν (args₀ j)) = 1 :=
          hall r₀ args₀ hr₀ List.mem_cons_self
        have h2 : (CQ.atomsFormula (b :: rest)).eval db ν ≠ 0 :=
          ih.mpr fun r args hr hm => hall r args hr (List.mem_cons_of_mem _ hm)
        rw [h1, one_mul]; exact h2

theorem bool_exList_ne_zero_iff {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database BoolSemiring Voc) {φ : FOFormula arity C} (hsafe : φ.IsSafe) :
    ∀ (ys : List Var) (_hnd : ys.Nodup) (_hsub : ∀ y ∈ ys, y ∈ φ.freeVars) (ν : Var → ℕ+),
      (FOFormula.exList ys φ).eval db ν ≠ 0 ↔
        ∃ ν' : Var → ℕ+, (∀ z, z ∉ ys → ν' z = ν z) ∧ φ.eval db ν' ≠ 0
  | [], _, _, ν =>
    ⟨fun h => ⟨ν, fun _ _ => rfl, h⟩, fun ⟨ν', hEq, h⟩ => by
      have : ν' = ν := funext fun z => hEq z (List.not_mem_nil); rwa [← this]⟩
  | y :: rest, hnd, hsub, ν => by
    have hnd_r := (List.nodup_cons.mp hnd).2
    have ih := bool_exList_ne_zero_iff db hsafe rest hnd_r
      (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    rw [eval_exList_eq_sum db (y :: rest) hsafe hnd hsub ν]
    simp only [bool_sum_ne_zero_iff]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ih (Function.update ν y (succPNat d.val))).mp hd with ⟨ν', hEq, hφ⟩
      refine ⟨ν', fun z hz => ?_, hφ⟩
      have hzy : z ≠ y := fun h => hz (h ▸ List.mem_cons_self)
      have hzr : z ∉ rest := fun h => hz (List.mem_cons_of_mem _ h)
      rw [hEq z hzr, Function.update_of_ne hzy]
    · rintro ⟨ν', hEq, hφ⟩
      have hle : ν' y ≤ db.maxVal := by
        by_contra hgt; push Not at hgt
        exact hφ (FOFormula.eval_eq_zero_of_gt_maxVal db hsafe (hsub y List.mem_cons_self) hgt)
      have hlt : (ν' y).val - 1 < (db.maxVal : ℕ) := by
        have hp := (ν' y).pos; have hle' : ((ν' y) : ℕ) ≤ db.maxVal := hle; omega
      refine ⟨⟨(ν' y).val - 1, hlt⟩, (ih _).mpr ⟨ν', fun z hzr => ?_, hφ⟩⟩
      by_cases hzy : z = y
      · subst hzy
        rw [Function.update_self]; apply PNat.eq
        change (ν' z).val = (ν' z).val - 1 + 1; have := (ν' z).pos; omega
      · rw [Function.update_of_ne hzy]; exact hEq z (by simp [hzy, hzr])

theorem mem_foldr_vars_of_mem {R C : Type*} {arity : R → ℕ}
    {as : List (CQAtom arity C)} {a : CQAtom arity C} {x : Var}
    (ha : a ∈ as) (hx : x ∈ a.vars) : x ∈ as.foldr (fun b s => b.vars ∪ s) ∅ := by
  induction as with
  | nil => exact absurd ha List.not_mem_nil
  | cons b rest ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact Or.inl hx
    · exact Or.inr (ih hrest)

/-- Characterization of `Q.ansEnum db` over `BoolSemiring` for any inequality-free CQ `Q`. -/
theorem cq_ansEnum_iff_exists_val {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (db : Database BoolSemiring Voc)
    (d : Fin (arity Q.head) → ℕ+) (v : BoolSemiring) :
    (d, v) ∈ Q.ansEnum db ↔
      v = 1 ∧ ∃ ν : Var → ℕ+,
        (∀ i : Fin (arity Q.head), ν (Q.headVars i) = d i) ∧
        (∀ r (args : Fin (arity r) → Var) (hr : r ∈ Voc.rels),
          CQAtom.rel r args ∈ Q.atoms → db.relVal r hr (fun j => ν (args j)) = 1) := by
  have hsafe := (CQ.atomsFormula_isConj Q.atoms).isSafe
  have hmem_iff : (d, v) ∈ Q.ansEnum db ↔
      v = 1 ∧ TupleMatchesVars d Q.headVars ∧
        Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) ≠ 0 := by
    change Q.toFOQuery.evalHead db d = v ∧ v ≠ 0 ↔ _
    rw [FOQuery.evalHead_apply Q.toFOQuery db d]
    constructor
    · rintro ⟨heq, hne⟩
      have hv1 : v = 1 := (BoolSemiring.eq_zero_or_eq_one v).resolve_left hne
      split_ifs at heq with htm
      · exact ⟨hv1, htm, by
          change Q.toFOQuery.body.eval db (valuationOfTuple Q.toFOQuery.headVars d) ≠ 0
          rw [heq]; exact hne⟩
      · exact absurd heq.symm hne
    · rintro ⟨rfl, htm, hne⟩
      split_ifs with htm'
      · exact ⟨(BoolSemiring.eq_zero_or_eq_one _).resolve_left hne, one_ne_zero⟩
      · exact absurd htm htm'
  rw [hmem_iff]
  have hbd_eq : Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) ≠ 0 ↔
      ∃ ν' : Var → ℕ+,
        (∀ z, z ∉ Q.boundVars → ν' z = valuationOfTuple Q.headVars d z) ∧
        ∀ r (args : Fin (arity r) → Var) (hr : r ∈ Voc.rels),
          CQAtom.rel r args ∈ Q.atoms → db.relVal r hr (fun j => ν' (args j)) = 1 := by
    let act := (Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Q.atoms).freeVars).dedup
    have hact_nd : act.Nodup := List.nodup_dedup _
    have hact_sub : ∀ y ∈ act, y ∈ (CQ.atomsFormula Q.atoms).freeVars := fun y hy => by
      have hm := List.mem_dedup.mp hy
      simpa using (List.mem_filter.mp hm).2
    have hact_eq : (Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Q.atoms).freeVars).toFinset =
        act.toFinset := by
      ext z; simp [act]
    rw [CQ.bodyFormula_eq,
      FOFormula.eval_exList_filter_freeVars db Q.boundVars (CQ.atomsFormula Q.atoms) _,
      FOFormula.eval_exList_congr_toFinset db hsafe hact_eq,
      bool_exList_ne_zero_iff db hsafe act hact_nd hact_sub]
    constructor
    · rintro ⟨ν', hEq, hφ⟩
      let ν'' : Var → ℕ+ := fun z =>
        if z ∈ (CQ.atomsFormula Q.atoms).freeVars then ν' z else valuationOfTuple Q.headVars d z
      refine ⟨ν'', fun z hzb => ?_, ?_⟩
      · dsimp only [ν'']; split_ifs with hz
        · exact hEq z (fun h => hzb (List.mem_filter.mp (List.mem_dedup.mp h)).1)
        · rfl
      · have hcongr : (CQ.atomsFormula Q.atoms).eval db ν'' =
            (CQ.atomsFormula Q.atoms).eval db ν' :=
          FOFormula.eval_congr db fun z hz => by simp [ν'', hz]
        exact (bool_atomsFormula_ne_zero_iff db Q.atoms Q.atoms_nonempty hno Q.atoms_overVoc ν'').mp
          (hcongr ▸ hφ)
    · rintro ⟨ν', hEq, hall⟩
      let ν'' : Var → ℕ+ := fun z =>
        if z ∈ (CQ.atomsFormula Q.atoms).freeVars then ν' z else valuationOfTuple Q.headVars d z
      refine ⟨ν'', fun z hza => ?_, ?_⟩
      · dsimp only [ν'']; split_ifs with hz
        · exact hEq z (fun hzb =>
            hza (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hzb, by simpa using hz⟩)))
        · rfl
      · have hcongr : (CQ.atomsFormula Q.atoms).eval db ν'' =
            (CQ.atomsFormula Q.atoms).eval db ν' :=
          FOFormula.eval_congr db fun z hz => by simp [ν'', hz]
        rw [hcongr]
        exact (bool_atomsFormula_ne_zero_iff db Q.atoms Q.atoms_nonempty hno Q.atoms_overVoc ν').mpr
          hall
  constructor
  · rintro ⟨hv, htm, hne⟩
    rcases hbd_eq.mp hne with ⟨ν, hEq, hall⟩
    refine ⟨hv, ν, fun i => ?_, hall⟩
    have hi_nb : Q.headVars i ∉ Q.boundVars := fun hb => by
      have hfv : Q.headVars i ∈ Q.freeVars := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [CQ.freeVars_eq, Q.headVars_eq_free, Finset.mem_sdiff] at hfv
      exact hfv.2 (List.mem_toFinset.mpr hb)
    rw [hEq _ hi_nb, valuationOfTuple_apply htm i]
  · rintro ⟨hv, ν, hhead, hall⟩
    have htm : TupleMatchesVars d Q.headVars := fun i j hij => by
      rw [← hhead i, ← hhead j, hij]
    refine ⟨hv, htm, hbd_eq.mpr ?_⟩
    let ν' : Var → ℕ+ := fun z =>
      if z ∈ Q.boundVars then ν z else valuationOfTuple Q.headVars d z
    refine ⟨ν', fun z hz => by simp [ν', hz], fun r args hr hm => ?_⟩
    have hfun : (fun j => ν' (args j)) = (fun j => ν (args j)) := funext fun j => by
      dsimp only [ν']; split_ifs with hzb
      · rfl
      · have hfv : args j ∈ Q.freeVars := by
          rw [CQ.freeVars_eq, Q.headVars_eq_free, Finset.mem_sdiff]
          refine ⟨?_, fun hb => hzb (List.mem_toFinset.mp hb)⟩
          have : args j ∈ (CQAtom.rel (C := C) r args).vars :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          exact mem_foldr_vars_of_mem hm this
        rcases Finset.mem_image.mp hfv with ⟨i, _, hi⟩
        rw [← hi, valuationOfTuple_apply htm i, hhead i]
    rw [hfun]; exact hall r args hr hm

/-- Constructs a Boolean-semiring database from a finite tuple set for each relation symbol. -/
@[expose] noncomputable def mkBoolDb {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C}
    (relSet : ∀ r, r ∈ Voc.rels → Finset (Fin (arity r) → ℕ+)) : Database BoolSemiring Voc where
  constVal _ _ := 1
  constVal_one := rfl
  relVal r hr :=
    Finsupp.onFinset (relSet r hr) (fun d => if d ∈ relSet r hr then (1 : BoolSemiring) else 0)
      (fun _ h => by
        split_ifs at h with hm
        · exact hm
        · exact absurd rfl h)

theorem mkBoolDb_relVal {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C}
    (relSet : ∀ r, r ∈ Voc.rels → Finset (Fin (arity r) → ℕ+))
    {r : R} (hr : r ∈ Voc.rels) (d : Fin (arity r) → ℕ+) :
    (mkBoolDb relSet).relVal r hr d = if d ∈ relSet r hr then 1 else 0 := by
  dsimp only [mkBoolDb]; exact Finsupp.onFinset_apply ..

theorem mkBoolDb_size_le {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C}
    (relSet : ∀ r, r ∈ Voc.rels → Finset (Fin (arity r) → ℕ+)) (B : ℕ)
    (hcard : ∀ r (hr : r ∈ Voc.rels), (relSet r hr).card ≤ B) :
    (mkBoolDb relSet).size ≤
      (∑ s ∈ Voc.rels.attach, (arity s.1 + 1)) * B + Voc.consts.card := by
  rw [Database.size_eq]
  have hsum : ∑ s ∈ Voc.rels.attach, (arity s.1 +
    1) * ((mkBoolDb relSet).relVal s.1 s.2).support.card
      ≤ ∑ s ∈ Voc.rels.attach, (arity s.1 + 1) * B := by
    refine Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ ?_
    have hsub : ((mkBoolDb relSet).relVal s.1 s.2).support ⊆ relSet s.1 s.2 := by
      intro d hd; rw [Finsupp.mem_support_iff, mkBoolDb_relVal] at hd
      split_ifs at hd with hm
      · exact hm
      · exact absurd rfl hd
    exact le_trans (Finset.card_le_card hsub) (hcard s.1 s.2)
  rw [← Finset.sum_mul] at hsum; omega

/-- Returns an argument tuple of a relational atom for `r` in `Q`, if one exists. -/
noncomputable def relAtomOf {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (r : R) : Option (Fin (arity r) → Var) :=
  @dite _ (∃ args : Fin (arity r) → Var, CQAtom.rel r args ∈ Q.atoms)
    (Classical.propDecidable _) (fun h => some (Classical.choose h)) (fun _ => none)

theorem relAtomOf_eq_some_iff {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree)
    (r : R) (args : Fin (arity r) → Var) :
    relAtomOf Q r = some args ↔ CQAtom.rel r args ∈ Q.atoms := by
  classical
  have huniq : ∀ args₁ args₂ : Fin (arity r) → Var,
      CQAtom.rel r args₁ ∈ Q.atoms → CQAtom.rel r args₂ ∈ Q.atoms → args₁ = args₂ := by
    intro a1 a2 h1 h2
    by_contra hne
    rcases List.getElem_of_mem h1 with ⟨i1, hi1, he1⟩
    rcases List.getElem_of_mem h2 with ⟨i2, hi2, he2⟩
    have hi_ne : i1 ≠ i2 := fun h => by
      subst h; rw [he1] at he2; exact hne (by cases he2; rfl)
    have hdup : ∀ (l : List (CQAtom arity C)) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → l[i] = .rel r a1 → l[j] = .rel r a2 →
        ¬ (l.filterMap fun a => match a with | .rel s _ => some s | .le _ _ => none).Nodup := by
      intro l; induction l with
      | nil => intro _ _ hi; simp at hi
      | cons hd tl ih =>
        intro i j hi hj hij hli hlj hnd'
        cases i with
        | zero =>
          cases j with
          | zero => exact hij rfl
          | succ j' =>
            simp only [List.getElem_cons_zero] at hli; subst hli
            simp only [List.getElem_cons_succ] at hlj
            simp only [List.filterMap_cons, List.nodup_cons] at hnd'
            exact hnd'.1 (List.mem_filterMap.mpr ⟨.rel r a2, hlj ▸ List.getElem_mem _, rfl⟩)
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hlj; subst hlj
            simp only [List.getElem_cons_succ] at hli
            simp only [List.filterMap_cons, List.nodup_cons] at hnd'
            exact hnd'.1 (List.mem_filterMap.mpr ⟨.rel r a1, hli ▸ List.getElem_mem _, rfl⟩)
          | succ j' =>
            simp only [List.getElem_cons_succ] at hli hlj
            have htl : (tl.filterMap fun a => match a with
                | .rel s _ => some s | .le _ _ => none).Nodup := by
              cases hd with
              | rel _ _ => exact (List.nodup_cons.mp hnd').2
              | le _ _ => exact hnd'
            exact ih i' j' (by simpa using hi) (by simpa using hj) (by omega) hli hlj htl
    exact hdup Q.atoms i1 i2 hi1 hi2 hi_ne he1 he2 hsjf
  unfold relAtomOf
  split_ifs with hex
  · exact ⟨fun h => by cases h; exact Classical.choose_spec hex,
      fun h => by congr 1; exact huniq _ _ (Classical.choose_spec hex) h⟩
  · exact ⟨fun h => (by cases h), fun h => absurd ⟨args, h⟩ hex⟩

theorem maxAr_bound {R : Type*} (arity : R → ℕ) (l : List R) (init : ℕ) :
    init ≤ l.foldl (fun acc r => max acc (arity r)) init ∧
    ∀ r ∈ l, arity r ≤ l.foldl (fun acc r => max acc (arity r)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons x xs ih =>
    rcases ih (max init (arity x)) with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 r htl

/-- Generic loop runner executing independent per-relation builder statements
`stepOf : Fin L.rels.length → URAMStmt` to produce a shifted sparse encoding of `db`. -/
theorem runRelBuilders {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (shiftR shiftB C_step sz : ℕ)
    (stepOf : Fin L.rels.length → URAMStmt) (db : Database BoolSemiring Voc)
    (hdb_const : ∀ c hc, db.constVal c hc = 1)
    (SrcOk : URAMState BoolSemiring → Prop)
    (ScratchZero : Fin L.rels.length → URAMState BoolSemiring → Prop)
    (hstep_exec : ∀ (ri : Fin L.rels.length) (τ : URAMState BoolSemiring),
      SrcOk τ → ScratchZero ri τ → τ.nMem (2 + shiftB) ri.val = 0 →
      (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
      (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val = 1) →
      ∃ τ₁ t₁, URAMExec opsB (stepOf ri) τ τ₁ t₁ ∧ t₁ ≤ C_step * (sz + 1) ∧
        SrcOk τ₁ ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri → ScratchZero ri' τ → ScratchZero ri' τ₁) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ₁.nMem (b + shiftB) a = 0 ∧ τ₁.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ₁.nMem (1 + shiftB) ci.val = 1) ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri →
          τ₁.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
          τ₁.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
          τ₁.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
        (let r := L.rels[ri]
         let hr := (L.rels_mem r).mp (List.getElem_mem _)
         ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
           (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
           τ₁.nMem (2 + shiftB) ri.val = ts.length ∧
           ∀ t : Fin ts.length,
             τ₁.kMem ((10 + ri.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
             ∀ j : Fin (arity r),
               τ₁.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) = (ts[t] j).val))
    (hreg_n : ∀ ri, (stepOf ri).maxDstNReg ≤ shiftR)
    (hreg_k : ∀ ri, (stepOf ri).maxDstKReg ≤ shiftR)
    (σ₀ : URAMState BoolSemiring)
    (hsrc₀ : SrcOk σ₀) (hscr₀ : ∀ ri, ScratchZero ri σ₀)
    (hcnt₀ : ∀ ri : Fin L.rels.length, σ₀.nMem (2 + shiftB) ri.val = 0)
    (hhi₀ : ∀ b ≥ 10 + L.rels.length, ∀ a,
      σ₀.nMem (b + shiftB) a = 0 ∧ σ₀.kMem (b + shiftB) a = 0)
    (hc₀ : ∀ ci : Fin L.consts.length, σ₀.nMem (1 + shiftB) ci.val = 1)
    (hnr₀ : ∀ r ≥ shiftR, σ₀.nReg r = 0)
    (hkr₀ : ∀ r ≥ shiftR, σ₀.kReg r = 0) :
    ∃ σ' t,
      URAMExec opsB (URAMStmt.seqList ((List.finRange L.rels.length).map stepOf)) σ₀ σ' t ∧
      t ≤ L.rels.length * (C_step * (sz + 1)) ∧
      (Database.sparseEncoding L).Encodes db (σ'.shiftedView shiftR shiftB) := by
  have hloop : ∀ (ris : List (Fin L.rels.length)) (_hnd : ris.Nodup) (τ : URAMState BoolSemiring),
      SrcOk τ → (∀ ri ∈ ris, ScratchZero ri τ) →
      (∀ ri ∈ ris, τ.nMem (2 + shiftB) ri.val = 0) →
      (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
      (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val = 1) →
      ∃ τ' t, URAMExec opsB (URAMStmt.seqList (ris.map stepOf)) τ τ' t ∧
        t ≤ ris.length * (C_step * (sz + 1)) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ'.nMem (b + shiftB) a = 0 ∧ τ'.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ'.nMem (1 + shiftB) ci.val = 1) ∧
        (∀ ri' : Fin L.rels.length, ri' ∉ ris →
          τ'.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
          τ'.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
          τ'.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
        (∀ ri ∈ ris,
          let r := L.rels[ri]
          let hr := (L.rels_mem r).mp (List.getElem_mem _)
          ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
            (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
            τ'.nMem (2 + shiftB) ri.val = ts.length ∧
            ∀ t : Fin ts.length,
              τ'.kMem ((10 + ri.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
              ∀ j : Fin (arity r),
                τ'.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) = (ts[t] j).val) := by
    intro ris
    induction ris with
    | nil =>
      intro _ τ _ _ _ hhi hc
      exact ⟨τ, 0, .skip τ, by simp, hhi, hc, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons ri rest ih =>
      intro hnd τ hsrc hscr hcnt hhi hc
      have hnot : ri ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
      rcases hstep_exec ri τ hsrc (hscr ri List.mem_cons_self) (hcnt ri List.mem_cons_self)
          hhi hc with ⟨τ₁, t₁, hex₁, ht₁, hsrc₁, hscr₁, hhi₁, hc₁, hoth₁, hspec₁⟩
      cases rest with
      | nil =>
        refine ⟨τ₁, t₁, hex₁, by simp only [List.length_singleton, one_mul]; exact ht₁,
          hhi₁, hc₁, fun ri' hnm => hoth₁ ri' (fun h => hnm (h ▸ List.mem_singleton_self _)),
          fun ri' hm => by simp only [List.mem_singleton] at hm; subst hm; exact hspec₁⟩
      | cons ri₂ rs =>
        have hscr₁' : ∀ ri' ∈ ri₂ :: rs, ScratchZero ri' τ₁ := fun ri' hm =>
          hscr₁ ri' (fun h => hnot (h ▸ hm)) (hscr ri' (List.mem_cons_of_mem _ hm))
        have hcnt₁' : ∀ ri' ∈ ri₂ :: rs, τ₁.nMem (2 + shiftB) ri'.val = 0 := fun ri' hm =>
          (hoth₁ ri' (fun h => hnot (h ▸ hm))).1.trans (hcnt ri' (List.mem_cons_of_mem _ hm))
        rcases ih hnd' τ₁ hsrc₁ hscr₁' hcnt₁' hhi₁ hc₁ with
          ⟨τ', t₂, hex₂, ht₂, hhi', hc', hoth', hspec'⟩
        refine ⟨τ', t₁ + t₂, .seq hex₁ hex₂, ?_, hhi', hc', ?_, ?_⟩
        · simp only [List.length_cons] at ht₂ ⊢
          rw [Nat.add_mul, Nat.one_mul]; omega
        · intro ri' hnm
          have hne1 : ri' ≠ ri := fun h => hnm (h ▸ List.mem_cons_self)
          have hnm' : ri' ∉ ri₂ :: rs := fun h => hnm (List.mem_cons_of_mem _ h)
          rcases hoth' ri' hnm' with ⟨ha, hb, hc'⟩
          rcases hoth₁ ri' hne1 with ⟨ha1, hb1, hc1⟩
          exact ⟨ha.trans ha1, hb.trans hb1, hc'.trans hc1⟩
        · intro ri' hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · rcases hoth' ri' hnot with ⟨ha, hb, hc'⟩
            rcases hspec₁ with ⟨ts, hnd_t, hmem_t, hlen_t, htups_t⟩
            exact ⟨ts, hnd_t, hmem_t, ha.trans hlen_t, fun t =>
              ⟨by rw [hc']; exact (htups_t t).1, fun j => by rw [hb]; exact (htups_t t).2 j⟩⟩
          · exact hspec' ri' hrest
  rcases hloop (List.finRange L.rels.length) (List.nodup_finRange _) σ₀ hsrc₀ (fun ri _ => hscr₀ ri)
      (fun ri _ => hcnt₀ ri) hhi₀ hc₀ with ⟨σ', t, hex, ht, hhi', hc', _, hspec'⟩
  rw [List.length_finRange] at ht
  have hmaxN : (URAMStmt.seqList ((List.finRange L.rels.length).map stepOf)).maxDstNReg ≤ shiftR :=
    seqList_maxDstNReg_le _ shiftR fun s hs => by
      rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩; exact hreg_n ri
  have hmaxK : (URAMStmt.seqList ((List.finRange L.rels.length).map stepOf)).maxDstKReg ≤ shiftR :=
    seqList_maxDstKReg_le _ shiftR fun s hs => by
      rcases List.mem_map.mp hs with ⟨ri, _, rfl⟩; exact hreg_k ri
  refine ⟨σ', t, hex, ht, fun r => ?_, fun r => ?_, fun b hb a => ?_, fun ci => ?_, fun ri => ?_⟩
  · change σ'.nReg (r + shiftR) = 0
    rw [hex.nReg_ge_eq (r + shiftR) (by omega), hnr₀ (r + shiftR) (by omega)]
  · change σ'.kReg (r + shiftR) = 0
    rw [hex.kReg_ge_eq (r + shiftR) (by omega), hkr₀ (r + shiftR) (by omega)]
  · exact hhi' b hb a
  · change σ'.nMem (1 + shiftB) ci.val = _
    rw [hc' ci, hdb_const]; rfl
  · exact hspec' ri (List.mem_finRange _)


/-- Copy a single `ℕ`-memory word `srcBank[srcAddr]` into `dstBank[dstAddr]` (regs `0, 1`). -/
def copyNWordProg (srcBank srcAddr dstBank dstAddr : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 0 srcAddr),
    .instr (.nLoad 1 srcBank 0),
    .instr (.nConst 0 dstAddr),
    .instr (.nStore dstBank 0 1)
  ]

theorem copyNWordProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (srcBank srcAddr dstBank dstAddr : ℕ) :
    (copyNWordProg srcBank srcAddr dstBank dstAddr).Valid ops :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem copyNWordProg_maxDstNReg (srcBank srcAddr dstBank dstAddr : ℕ) :
    (copyNWordProg srcBank srcAddr dstBank dstAddr).maxDstNReg ≤ 2 := by
  simp [copyNWordProg, URAMStmt.maxDstNReg, URAMInstr.maxDstNReg]

theorem copyNWordProg_maxDstKReg (srcBank srcAddr dstBank dstAddr : ℕ) :
    (copyNWordProg srcBank srcAddr dstBank dstAddr).maxDstKReg ≤ 0 := by
  simp [copyNWordProg, URAMStmt.maxDstKReg, URAMInstr.maxDstKReg]

theorem copyNWordProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (srcBank srcAddr dstBank dstAddr : ℕ) (σ : URAMState K) :
    ∃ σ', URAMExec ops (copyNWordProg srcBank srcAddr dstBank dstAddr) σ σ' 4 ∧
      σ'.kMem = σ.kMem ∧
      (∀ b ≠ dstBank, σ'.nMem b = σ.nMem b) ∧
      (∀ a ≠ dstAddr, σ'.nMem dstBank a = σ.nMem dstBank a) ∧
      σ'.nMem dstBank dstAddr = σ.nMem srcBank srcAddr := by
  let s1 := URAMInstr.step ops (.nConst 0 srcAddr) σ
  let s2 := URAMInstr.step ops (.nLoad 1 srcBank 0) s1
  let s3 := URAMInstr.step ops (.nConst 0 dstAddr) s2
  let s4 := URAMInstr.step ops (.nStore dstBank 0 1) s3
  have hex : URAMExec ops (copyNWordProg srcBank srcAddr dstBank dstAddr) σ s4 4 := by
    have h1 : URAMExec ops (copyNWordProg srcBank srcAddr dstBank dstAddr) σ s4 (1 + (1 + (1 +
      1))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
    simpa using h1
  have h30 : s3.nReg 0 = dstAddr := by simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq]
  have h10 : s1.nReg 0 = srcAddr := by simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq]
  have h21 : s2.nReg 1 = σ.nMem srcBank srcAddr := by
    simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
  have h31 : s3.nReg 1 = s2.nReg 1 := by simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq]
  refine ⟨s4, hex, rfl, fun b hb => ?_, fun a ha => ?_, ?_⟩
  · change Function.update σ.nMem dstBank _ b = σ.nMem b
    exact Function.update_of_ne hb _ _
  · change Function.update σ.nMem dstBank
      (Function.update (σ.nMem dstBank) (s3.nReg 0) (s3.nReg 1)) dstBank a = σ.nMem dstBank a
    rw [Function.update_self, h30]; exact Function.update_of_ne ha _ _
  · change Function.update σ.nMem dstBank
      (Function.update (σ.nMem dstBank) (s3.nReg 0) (s3.nReg 1)) dstBank dstAddr =
      σ.nMem srcBank srcAddr
    rw [Function.update_self, h30, Function.update_self, h31, h21]


/-- Helper: running `projectBankProg` from an injective pair bank `(srcCnt, srcBank)` into
`(2 + shiftB)[ri]` and `(10 + ri) + shiftB` establishes the `runRelBuilders` postcondition. -/
theorem projectPair_relStep {ar : ℕ} (srcCntBank srcCntAddr srcBank shiftB ri : ℕ)
    (hne_sc : srcBank ≠ 2 + shiftB) (hne_sd : srcBank ≠ (10 + ri) + shiftB)
    (lP : List (ℕ+ × ℕ+)) (hnd : lP.Nodup) (Pset : Finset (ℕ+ × ℕ+))
    (hP_mem : ∀ p, p ∈ lP ↔ p ∈ Pset)
    (f : ℕ+ × ℕ+ → (Fin ar → ℕ+)) (hf_inj : Function.Injective f)
    (slot : Fin ar → Option ℕ)
    (hslot : ∀ (p : ℕ+ × ℕ+) (j : Fin ar),
      (match slot j with | none => 1 | some off => if off = 0 then p.1.val else p.2.val) =
      (f p j).val)
    (hslot_lt : ∀ j off, slot j = some off → off = 0 ∨ off = 1)
    (τ : URAMState BoolSemiring)
    (hcnt : τ.nMem srcCntBank srcCntAddr = lP.length)
    (htups : ∀ t : Fin lP.length, τ.nMem srcBank (t.val * 2) = lP[t].1.val ∧
      τ.nMem srcBank (t.val * 2 + 1) = lP[t].2.val) :
    ∃ τ₁ t₁,
      URAMExec opsB (projectBankProg srcCntBank srcCntAddr srcBank 2
        (2 + shiftB) ri ((10 + ri) + shiftB) ar true slot) τ τ₁ t₁ ∧
      t₁ ≤ (6 * ar + 12) * (Pset.card + 1) + 10 ∧
      (∀ b, b ≠ 2 + shiftB → b ≠ (10 + ri) + shiftB → τ₁.nMem b = τ.nMem b) ∧
      (∀ b ≠ (10 + ri) + shiftB, τ₁.kMem b = τ.kMem b) ∧
      (∀ a ≠ ri, τ₁.nMem (2 + shiftB) a = τ.nMem (2 + shiftB) a) ∧
      ∃ ts : List (Fin ar → ℕ+), ts.Nodup ∧
        (∀ d, d ∈ ts ↔ d ∈ Pset.image f) ∧
        τ₁.nMem (2 + shiftB) ri = ts.length ∧
        ∀ t : Fin ts.length, τ₁.kMem ((10 + ri) + shiftB) t.val = 1 ∧
          ∀ j : Fin ar, τ₁.nMem ((10 + ri) + shiftB) (t.val * ar + j.val) = (ts[t] j).val := by
  have hlP_card : lP.length = Pset.card := by
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext p; rw [List.mem_toFinset]; exact hP_mem p
  rcases projectBankProg_exec srcCntBank srcCntAddr srcBank 2 (2 + shiftB) ri ((10 + ri) + shiftB)
      ar true slot (by omega) hne_sd hne_sc τ with
    ⟨τ₁, t₁, hex₁, ht₁, _, _, hnb₁, hkb₁, _, hco₁, hc₁, hk₁, hdst₁⟩
  rw [hcnt] at ht₁ hc₁ hk₁ hdst₁
  refine ⟨τ₁, t₁, hex₁, by rw [← hlP_card]; exact ht₁, hnb₁, hkb₁, hco₁,
    lP.map f, hnd.map hf_inj, fun d => ?_, by simpa using hc₁, fun t => ?_⟩
  · simp only [List.mem_map, Finset.mem_image, hP_mem]
  · have ht_lt : t.val < lP.length := by simpa using t.isLt
    refine ⟨hk₁ rfl t.val ht_lt, fun j => ?_⟩
    rw [hdst₁ t.val ht_lt j]
    simp only [Fin.getElem_fin, List.getElem_map]
    cases hs : slot j with
    | none => simpa [hs] using hslot (lP[t.val]'ht_lt) j
    | some off =>
      rcases hslot_lt j off hs with rfl | rfl
      · dsimp only; rw [Nat.add_zero, (htups ⟨t.val, ht_lt⟩).1]
        simpa [hs] using hslot (lP[t.val]'ht_lt) j
      · dsimp only; rw [(htups ⟨t.val, ht_lt⟩).2]
        simpa [hs] using hslot (lP[t.val]'ht_lt) j

/-- Helper: running `projectBankProg` from an injective 1-tuple bank `(srcCnt, srcBank)` into
`(2 + shiftB)[ri]` and `(10 + ri) + shiftB`. -/
theorem projectSingle_relStep {ar : ℕ} (srcCntBank srcCntAddr srcBank shiftB ri : ℕ)
    (hne_sc : srcBank ≠ 2 + shiftB) (hne_sd : srcBank ≠ (10 + ri) + shiftB)
    (lV : List (Fin 1 → ℕ+)) (hnd : lV.Nodup) (Vset : Finset ℕ+)
    (hV_mem : ∀ u, (fun _ : Fin 1 => u) ∈ lV ↔ u ∈ Vset)
    (f : ℕ+ → (Fin ar → ℕ+)) (hf_inj : Function.Injective f)
    (slot : Fin ar → Option ℕ)
    (hslot : ∀ (u : ℕ+) (j : Fin ar),
      (match slot j with | none => 1 | some _ => u.val) = (f u j).val)
    (hslot_zero : ∀ j off, slot j = some off → off = 0)
    (τ : URAMState BoolSemiring)
    (hcnt : τ.nMem srcCntBank srcCntAddr = lV.length)
    (htups : ∀ t : Fin lV.length, τ.nMem srcBank (t.val * 1 + 0) = (lV[t] 0).val) :
    ∃ τ₁ t₁,
      URAMExec opsB (projectBankProg srcCntBank srcCntAddr srcBank 1
        (2 + shiftB) ri ((10 + ri) + shiftB) ar true slot) τ τ₁ t₁ ∧
      t₁ ≤ (6 * ar + 12) * (Vset.card + 1) + 10 ∧
      (∀ b, b ≠ 2 + shiftB → b ≠ (10 + ri) + shiftB → τ₁.nMem b = τ.nMem b) ∧
      (∀ b ≠ (10 + ri) + shiftB, τ₁.kMem b = τ.kMem b) ∧
      (∀ a ≠ ri, τ₁.nMem (2 + shiftB) a = τ.nMem (2 + shiftB) a) ∧
      ∃ ts : List (Fin ar → ℕ+), ts.Nodup ∧
        (∀ d, d ∈ ts ↔ d ∈ Vset.image f) ∧
        τ₁.nMem (2 + shiftB) ri = ts.length ∧
        ∀ t : Fin ts.length, τ₁.kMem ((10 + ri) + shiftB) t.val = 1 ∧
          ∀ j : Fin ar, τ₁.nMem ((10 + ri) + shiftB) (t.val * ar + j.val) = (ts[t] j).val := by
  have hlV_card : lV.length = Vset.card := by
    have hinj0 : Function.Injective (fun u : ℕ+ => (fun _ : Fin 1 => u)) :=
      fun _ _ h => congrFun h 0
    have h1 : lV.toFinset = Vset.image (fun u _ => u) := by
      ext x; simp only [List.mem_toFinset, Finset.mem_image]
      constructor
      · intro hx
        have heq : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
        exact ⟨x 0, (hV_mem (x 0)).mp (heq ▸ hx), heq.symm⟩
      · rintro ⟨u, hu, rfl⟩; exact (hV_mem u).mpr hu
    rw [← List.toFinset_card_of_nodup hnd, h1, Finset.card_image_of_injective _ hinj0]
  have hf'_inj : Function.Injective (fun x : Fin 1 → ℕ+ => f (x 0)) := fun x y h => by
    have := hf_inj h; funext i; fin_cases i; exact this
  rcases projectBankProg_exec srcCntBank srcCntAddr srcBank 1 (2 + shiftB) ri ((10 + ri) + shiftB)
      ar true slot (by omega) hne_sd hne_sc τ with
    ⟨τ₁, t₁, hex₁, ht₁, _, _, hnb₁, hkb₁, _, hco₁, hc₁, hk₁, hdst₁⟩
  rw [hcnt] at ht₁ hc₁ hk₁ hdst₁
  refine ⟨τ₁, t₁, hex₁, by rw [← hlV_card]; exact ht₁, hnb₁, hkb₁, hco₁,
    lV.map (fun x => f (x 0)), hnd.map hf'_inj, fun d => ?_, by simpa using hc₁, fun t => ?_⟩
  · simp only [List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have heq : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      exact ⟨x 0, (hV_mem (x 0)).mp (heq ▸ hx), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun _ => u, (hV_mem u).mpr hu, rfl⟩
  · have ht_lt : t.val < lV.length := by simpa using t.isLt
    refine ⟨hk₁ rfl t.val ht_lt, fun j => ?_⟩
    rw [hdst₁ t.val ht_lt j]
    simp only [Fin.getElem_fin, List.getElem_map]
    cases hs : slot j with
    | none => simpa [hs] using hslot ((lV[t.val]'ht_lt) 0) j
    | some off =>
      have hoff := hslot_zero j off hs; subst hoff
      dsimp only; rw [htups ⟨t.val, ht_lt⟩]; simpa [hs] using hslot ((lV[t.val]'ht_lt) 0) j


end

end Papers.arxiv_2310_04118
