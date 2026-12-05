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

public import Papers.arxiv_2310_04118.QHierarchicalPlanEnum
public import Papers.arxiv_2310_04118.FreeConnexMatlangUpper
public import Papers.arxiv_2310_04118.QHierarchicalCQ

import Mathlib.Tactic.Linarith

/-!
# q-Hierarchical CQ and `qh-MATLANG` Dynamic Maintainability Upper Bounds (Section 6.2 & Appendix C)

This module completes the dynamic maintainability upper bounds of Section 6.2 and Appendix C of
`arXiv:2310.04118`:

1. **Covered q-Hierarchical Splitting Lemmas (`cor_query_with_ineq_strict_imp_rel`)**:
   Exports invariance of `IsCoveredQHierarchical` under `CQ.atomSplit` and `CQ.liftSplitHead`.
2. **Dynamic `ProdBox` Combination (`lem_ineq_part_maintainable`, `UpdFwdRule`)**:
   Provides `URAMExec.unshift`, `prodBox_preserves`, pure-inequality dynamic maintainability, and
   the static conditional update-forwarding gadgets (`updFilterCheckProg`, `loadUpdIntoProg`).
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Covered q-Hierarchical Splitting Lemmas (`cor:query-with-ineq-q-hierarhical-if-rel-is`) -/

section QHSplitLemmas

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Strict `Q.IsQHierarchical` implies `Qrel.IsQHierarchical`. -/
public theorem cor_query_with_ineq_strict_imp_rel (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) (hqh : Q.IsQHierarchical) : Qrel.IsQHierarchical :=
  (cor_query_with_ineq_covered_q_hierarchical_iff Q Qrel hrel).mp hqh.toCoveredQHierarchical

/-- `CQ.atomSplit` preserves `IsCoveredQHierarchical` in both directions. -/
public theorem CQ.atomSplit_isCoveredQHierarchical_iff (Q : CQ arity C Voc) :
    Q.atomSplit.IsCoveredQHierarchical ↔ Q.IsCoveredQHierarchical := by
  classical
  have hlen : Q.atomSplit.atoms.length = Q.atoms.length := by simp [CQ.atomSplit_atoms]
  let e : Fin Q.atomSplit.atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  have hrel_iff : ∀ (i : Fin Q.atomSplit.atoms.length) (x : Var),
      ((Q.atomSplit.atoms[i]).isRel = true ∧ x ∈ (Q.atomSplit.atoms[i]).vars) ↔
      ((Q.atoms[e i]).isRel = true ∧ x ∈ (Q.atoms[e i]).vars) := by
    intro i x
    have hlt : i.val < Q.atoms.length := by have := i.isLt; omega
    let idx : Fin Q.atoms.length := ⟨i.val, hlt⟩
    have hget : Q.atomSplit.atoms[i] = Q.atomSplitAtom idx := by
      change Q.atomSplit.atoms[i.val]'i.isLt = Q.atomSplitAtom idx
      simp [CQ.atomSplit_atoms, idx]
    rw [hget]
    change ((Q.atomSplitAtom idx).isRel = true ∧ x ∈ (Q.atomSplitAtom idx).vars) ↔
      ((Q.atoms[idx]).isRel = true ∧ x ∈ (Q.atoms[idx]).vars)
    cases ha : Q.atoms[idx] with
    | le y c =>
      rw [Q.atomSplitAtom_le idx ha]; rfl
    | rel r args =>
      have h1 : (Q.atomSplitAtom idx).isRel = true ∧
          (Q.atomSplitAtom idx).vars = (CQAtom.rel (C := C) r args).vars := by
        refine ⟨by rw [Q.atomSplitAtom_rel idx ha]; rfl, ?_⟩
        rw [Q.atomSplitAtom_vars idx, ha]
      rw [h1.1, h1.2]
      rfl
  have hmap_idx : ∀ x, Q.relAtomIndices x = (Q.atomSplit.relAtomIndices x).image e := by
    intro x; ext j
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨e.symm j, (hrel_iff (e.symm j) x).mpr (by simpa using h), by simp⟩
    · rintro ⟨i, hi, rfl⟩; exact (hrel_iff i x).mp hi
  have hsub_iff : ∀ x y, Q.atomSplit.relAtomIndices x ⊆ Q.atomSplit.relAtomIndices y ↔
      Q.relAtomIndices x ⊆ Q.relAtomIndices y := fun x y => by
    rw [hmap_idx x, hmap_idx y]
    exact (Finset.image_subset_image_iff e.injective).symm
  have hdisj_iff : ∀ x y, Disjoint (Q.atomSplit.relAtomIndices x) (Q.atomSplit.relAtomIndices y) ↔
      Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y) := fun x y => by
    rw [hmap_idx x, hmap_idx y, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨j, hj, hij⟩
      exact h hi (e.injective hij ▸ hj)
    · intro h i hi1 hi2
      exact h (Finset.mem_image_of_mem e hi1) (Finset.mem_image_of_mem e hi2)
  have hssub_iff : ∀ x y, Q.atomSplit.relAtomIndices x ⊂ Q.atomSplit.relAtomIndices y ↔
      Q.relAtomIndices x ⊂ Q.relAtomIndices y := fun x y => by
    simp only [Finset.ssubset_iff_subset_ne, hsub_iff]
    refine and_congr_right fun _ => not_congr ?_
    rw [hmap_idx x, hmap_idx y]
    exact (Finset.image_injective e.injective).eq_iff.symm
  have hne_iff : ∀ x, (Q.atomSplit.relAtomIndices x).Nonempty ↔ (Q.relAtomIndices x).Nonempty :=
    fun x => by rw [hmap_idx x]; exact Finset.image_nonempty.symm
  have hfv : Q.atomSplit.freeVars = Q.freeVars := rfl
  exact ⟨fun h => ⟨fun x y => by simp only [← hsub_iff, ← hdisj_iff]; exact h.1 x y,
    fun x y hx hne hss => by
      simp only [← hfv, ← hne_iff, ← hssub_iff] at hx hne hss ⊢; exact h.2 x y hx hne hss⟩,
    fun h => ⟨fun x y => by simp only [hsub_iff, hdisj_iff]; exact h.1 x y,
    fun x y hx hne hss => by
      simp only [hfv, hne_iff, hssub_iff] at hx hne hss ⊢; exact h.2 x y hx hne hss⟩⟩

/-- `CQ.liftSplitHead` preserves `IsCoveredQHierarchical`. -/
public theorem CQ.liftSplitHead_isCoveredQHierarchical (Q : CQ arity C Voc) (nRel nIneq : ℕ)
    (hqh : Q.IsCoveredQHierarchical) : (Q.liftSplitHead nRel nIneq).IsCoveredQHierarchical := by
  classical
  have hlen : (Q.liftSplitHead nRel nIneq).atoms.length = Q.atoms.length := List.length_map ..
  let e : Fin (Q.liftSplitHead nRel nIneq).atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  have hrel_iff : ∀ (i : Fin (Q.liftSplitHead nRel nIneq).atoms.length) (x : Var),
      (((Q.liftSplitHead nRel nIneq).atoms[i]).isRel = true ∧
        x ∈ ((Q.liftSplitHead nRel nIneq).atoms[i]).vars) ↔
      ((Q.atoms[e i]).isRel = true ∧ x ∈ (Q.atoms[e i]).vars) := by
    intro i x
    have hlt : i.val < Q.atoms.length := by have := i.isLt; omega
    have hget : (Q.liftSplitHead nRel nIneq).atoms[i] =
        (Q.atoms[i.val]'hlt).liftSplitHead nRel nIneq := List.getElem_map ..
    rw [hget]
    change (((Q.atoms[i.val]'hlt).liftSplitHead nRel nIneq).isRel = true ∧
        x ∈ ((Q.atoms[i.val]'hlt).liftSplitHead nRel nIneq).vars) ↔
      ((Q.atoms[i.val]'hlt).isRel = true ∧ x ∈ (Q.atoms[i.val]'hlt).vars)
    cases Q.atoms[i.val]'hlt <;> rfl
  have hmap_idx : ∀ x,
      Q.relAtomIndices x = ((Q.liftSplitHead nRel nIneq).relAtomIndices x).image e :=
    fun x => by
      ext j
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro h; exact ⟨e.symm j, (hrel_iff (e.symm j) x).mpr (by simpa using h), by simp⟩
      · rintro ⟨i, hi, rfl⟩; exact (hrel_iff i x).mp hi
  have hsub_iff : ∀ x y, (Q.liftSplitHead nRel nIneq).relAtomIndices x ⊆
        (Q.liftSplitHead nRel nIneq).relAtomIndices y ↔
      Q.relAtomIndices x ⊆ Q.relAtomIndices y := fun x y => by
    rw [hmap_idx x, hmap_idx y]; exact (Finset.image_subset_image_iff e.injective).symm
  have hdisj_iff : ∀ x y, Disjoint ((Q.liftSplitHead nRel nIneq).relAtomIndices x)
        ((Q.liftSplitHead nRel nIneq).relAtomIndices y) ↔
      Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y) := fun x y => by
    rw [hmap_idx x, hmap_idx y, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨j, hj, hij⟩
      exact h hi (e.injective hij ▸ hj)
    · intro h i hi1 hi2
      exact h (Finset.mem_image_of_mem e hi1) (Finset.mem_image_of_mem e hi2)
  have hssub_iff : ∀ x y, (Q.liftSplitHead nRel nIneq).relAtomIndices x ⊂
        (Q.liftSplitHead nRel nIneq).relAtomIndices y ↔
      Q.relAtomIndices x ⊂ Q.relAtomIndices y := fun x y => by
    simp only [Finset.ssubset_iff_subset_ne, hsub_iff]
    refine and_congr_right fun _ => not_congr ?_
    rw [hmap_idx x, hmap_idx y]; exact (Finset.image_injective e.injective).eq_iff.symm
  have hne_iff : ∀ x, ((Q.liftSplitHead nRel nIneq).relAtomIndices x).Nonempty ↔
      (Q.relAtomIndices x).Nonempty :=
    fun x => by rw [hmap_idx x]; exact Finset.image_nonempty.symm
  have hfv : (Q.liftSplitHead nRel nIneq).freeVars = Q.freeVars := rfl
  exact ⟨fun x y => by simp only [hsub_iff, hdisj_iff]; exact hqh.1 x y,
    fun x y hx hne hss => by
      simp only [hfv, hne_iff, hssub_iff] at hx hne hss ⊢; exact hqh.2 x y hx hne hss⟩

end QHSplitLemmas

/-! ## 2. `URAMExec.unshift`, `ProdBoxLayout` Preservation, & Dynamic `ProdBox` Combinator -/

section DynCombinators

variable {K R C R' : Type*} [CommSemiring K] {arity : R → ℕ} {arity' : R' → ℕ}
  [DecidableEq R] [DecidableEq C] [DecidableEq R']
  {Voc : Vocab arity C} {Voc' : Vocab arity' C}

/-- Unshifting simulation: any execution of `s.shift shiftR shiftB` induces an execution of `s`
on `shiftedView shiftR shiftB` while leaving all registers `< shiftR` and banks `< shiftB`
unchanged. -/
public theorem URAMExec.unshift {ops : URAMOps K} {shiftR shiftB : ℕ}
    {s : URAMStmt} {σ σ' : URAMState K} {t : ℕ}
    (h : URAMExec ops (s.shift shiftR shiftB) σ σ' t) :
    URAMExec ops s (σ.shiftedView shiftR shiftB) (σ'.shiftedView shiftR shiftB) t ∧
    (∀ r < shiftR, σ'.nReg r = σ.nReg r ∧ σ'.kReg r = σ.kReg r) ∧
    (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  generalize hs : s.shift shiftR shiftB = s' at h
  induction h generalizing s with
  | skip τ =>
    cases s with
    | skip => exact ⟨.skip _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | _ => simp  at hs
  | instr ins τ =>
    cases s with
    | instr i =>
      simp only [URAMStmt.shift_instr, URAMStmt.instr.injEq] at hs
      subst hs
      have hstep : ((i.shift shiftR shiftB).step ops τ).shiftedView shiftR shiftB =
          i.step ops (τ.shiftedView shiftR shiftB) := by
        cases i with
        | kExtra idx dst r₁ r₂ =>
          simp only [URAMInstr.shift_eq, URAMInstr.step_eq]
          by_cases hlen : idx < ops.extraBin.length
          · simp only [hlen, ↓reduceDIte]
            ext r <;> simp [URAMState.shiftedView_eq, URAMState.setKReg_eq, Function.update_apply]
          · simp only [hlen, ↓reduceDIte]
        | nStore b rIdx rVal =>
          ext r j <;> simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.shiftedView_eq,
            URAMState.setNMem_eq, Function.update_apply]
        | kStore b rIdx rVal =>
          ext r j <;> simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.shiftedView_eq,
            URAMState.setKMem_eq, Function.update_apply]
        | kIsZero nDst kSrc =>
          ext r
          · simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.shiftedView_eq,
              URAMState.setNReg_eq, Function.update_apply]
          · rfl
          · rfl
          · rfl
        | _ =>
          ext r <;> simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.shiftedView_eq,
            URAMState.setNReg_eq, URAMState.setKReg_eq, Function.update_apply]
      refine ⟨hstep ▸ .instr i (τ.shiftedView shiftR shiftB), fun r hr => ?_, fun b hb => ?_⟩
      · cases i with
        | kExtra idx dst r₁ r₂ =>
          simp only [URAMInstr.shift_eq, URAMInstr.step_eq]
          by_cases hlen : idx < ops.extraBin.length
          · simp [hlen, URAMState.setKReg_eq, show r ≠ dst + shiftR by omega]
          · simp [hlen]
        | nStore _ _ _ | kStore _ _ _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setKMem_eq]
        | nConst dst _ | nCopy dst _ | nBin _ dst _ _ | nLoad dst _ _ | kIsZero dst _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setNReg_eq,
            show r ≠ dst + shiftR by omega]
        | kZero dst | kOne dst | kCopy dst _ | kAdd dst _ _ | kMul dst _ _
        | kNatCast dst _ | kLoad dst _ _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setKReg_eq,
            show r ≠ dst + shiftR by omega]
      · cases i with
        | kExtra idx _ _ _ =>
          simp only [URAMInstr.shift_eq, URAMInstr.step_eq]
          by_cases hlen : idx < ops.extraBin.length <;> simp [hlen, URAMState.setKReg_eq]
        | nStore b0 _ _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setNMem_eq,
            show b ≠ b0 + shiftB by omega]
        | kStore b0 _ _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setKMem_eq,
            show b ≠ b0 + shiftB by omega]
        | _ =>
          simp [URAMInstr.shift_eq, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
    | _ => simp at hs
  | seq _ _ ih1 ih2 =>
    cases s with
    | seq s1 s2 =>
      simp only [URAMStmt.shift_seq, URAMStmt.seq.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      rcases ih1 rfl with ⟨h1, hr1, hb1⟩
      rcases ih2 rfl with ⟨h2, hr2, hb2⟩
      exact ⟨.seq h1 h2,
        fun r hr => ⟨(hr2 r hr).1.trans (hr1 r hr).1, (hr2 r hr).2.trans (hr1 r hr).2⟩,
        fun b hb => ⟨(hb2 b hb).1.trans (hb1 b hb).1, (hb2 b hb).2.trans (hb1 b hb).2⟩⟩
    | _ => simp at hs
  | ifnz_true hcond _ ih =>
    cases s with
    | ifnz reg s1 s2 =>
      simp only [URAMStmt.shift_ifnz, URAMStmt.ifnz.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ih rfl with ⟨h1, hr1, hb1⟩
      exact ⟨.ifnz_true hcond h1, hr1, hb1⟩
    | _ => simp at hs
  | ifnz_false hcond _ ih =>
    cases s with
    | ifnz reg s1 s2 =>
      simp only [URAMStmt.shift_ifnz, URAMStmt.ifnz.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ih rfl with ⟨h1, hr1, hb1⟩
      exact ⟨.ifnz_false hcond h1, hr1, hb1⟩
    | _ => simp at hs
  | while_false hcond =>
    cases s with
    | whileNz reg body =>
      simp only [URAMStmt.shift_whileNz, URAMStmt.whileNz.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact ⟨.while_false hcond, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | _ => simp at hs
  | while_true hcond _ _ ih1 ih2 =>
    cases s with
    | whileNz reg body =>
      simp only [URAMStmt.shift_whileNz, URAMStmt.whileNz.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      rcases ih1 rfl with ⟨h1, hr1, hb1⟩
      rcases ih2 (s := .whileNz reg body) rfl with ⟨h2, hr2, hb2⟩
      exact ⟨.while_true hcond h1 h2,
        fun r hr => ⟨(hr2 r hr).1.trans (hr1 r hr).1, (hr2 r hr).2.trans (hr1 r hr).2⟩,
        fun b hb => ⟨(hb2 b hb).1.trans (hb1 b hb).1, (hb2 b hb).2.trans (hb1 b hb).2⟩⟩
    | _ => simp at hs

/-- Helper: a `URAMStmt` that writes no memory banks and only writes registers `< shiftR` preserves
`shiftedView shiftR shiftB` and all banks `< shiftB`. -/
private def onlyLowRegs (shiftR : ℕ) : URAMStmt → Prop
  | .skip => True
  | .instr i =>
    match i with
    | .nConst dst _ => dst < shiftR
    | .nCopy dst _ => dst < shiftR
    | .nBin _ dst _ _ => dst < shiftR
    | .nLoad dst _ _ => dst < shiftR
    | .nStore _ _ _ => False
    | .kZero dst => dst < shiftR
    | .kOne dst => dst < shiftR
    | .kCopy dst _ => dst < shiftR
    | .kAdd dst _ _ => dst < shiftR
    | .kMul dst _ _ => dst < shiftR
    | .kNatCast dst _ => dst < shiftR
    | .kIsZero dst _ => dst < shiftR
    | .kLoad dst _ _ => dst < shiftR
    | .kStore _ _ _ => False
    | .kExtra _ dst _ _ => dst < shiftR
  | .seq s1 s2 => onlyLowRegs shiftR s1 ∧ onlyLowRegs shiftR s2
  | .ifnz _ s1 s2 => onlyLowRegs shiftR s1 ∧ onlyLowRegs shiftR s2
  | .whileNz _ b => onlyLowRegs shiftR b

private theorem onlyLowRegs_exec {ops : URAMOps K} {shiftR shiftB : ℕ}
    {s : URAMStmt} (hlow : onlyLowRegs shiftR s) {σ σ' : URAMState K} {t : ℕ}
    (hex : URAMExec ops s σ σ' t) :
    σ'.shiftedView shiftR shiftB = σ.shiftedView shiftR shiftB ∧
    σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem := by
  induction hex with
  | skip => exact ⟨rfl, rfl, rfl⟩
  | instr i τ =>
    cases i with
    | nStore _ _ _ => exact False.elim hlow
    | kStore _ _ _ => exact False.elim hlow
    | kExtra idx dst r₁ r₂ =>
      simp only [onlyLowRegs] at hlow
      simp only [URAMInstr.step_eq]
      by_cases hlen : idx < ops.extraBin.length
      · simp only [hlen, ↓reduceDIte]
        refine ⟨by ext r <;> simp [URAMState.shiftedView_eq, URAMState.setKReg_eq,
          Function.update_apply,
          show r + shiftR ≠ dst by omega], rfl, rfl⟩
      · simp [hlen]
    | nConst dst _ | nCopy dst _ | nBin _ dst _ _ | nLoad dst _ _ | kIsZero dst _ =>
      simp only [onlyLowRegs] at hlow
      refine ⟨by ext r <;> simp [URAMInstr.step_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
        Function.update_apply, show r + shiftR ≠ dst by omega], rfl, rfl⟩
    | kZero dst | kOne dst | kCopy dst _ | kAdd dst _ _ | kMul dst _ _
    | kNatCast dst _ | kLoad dst _ _ =>
      simp only [onlyLowRegs] at hlow
      refine ⟨by ext r <;> simp [URAMInstr.step_eq, URAMState.shiftedView_eq, URAMState.setKReg_eq,
        Function.update_apply, show r + shiftR ≠ dst by omega], rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    rcases ih1 hlow.1 with ⟨h1, hn1, hk1⟩
    rcases ih2 hlow.2 with ⟨h2, hn2, hk2⟩
    exact ⟨h2.trans h1, hn2.trans hn1, hk2.trans hk1⟩
  | ifnz_true _ _ ih => exact ih hlow.1
  | ifnz_false _ _ ih => exact ih hlow.2
  | while_false _ => exact ⟨rfl, rfl, rfl⟩
  | while_true _ _ _ ih1 ih2 =>
    rcases ih1 hlow with ⟨h1, hn1, hk1⟩
    rcases ih2 hlow with ⟨h2, hn2, hk2⟩
    exact ⟨h2.trans h1, hn2.trans hn1, hk2.trans hk1⟩

private theorem onlyLowRegs_seqList {shiftR : ℕ} {ls : List URAMStmt}
    (h : ∀ s ∈ ls, onlyLowRegs shiftR s) : onlyLowRegs shiftR (URAMStmt.seqList ls) := by
  induction ls with
  | nil => trivial
  | cons s rest ih =>
    cases rest with
    | nil => exact h s List.mem_cons_self
    | cons s' rs =>
      exact ⟨h s List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem boxInitProg_onlyLowRegs {p : ℕ} (boxReg : Fin p → ℕ) (hasBoxReg shiftR : ℕ)
    (hb : ∀ j, boxReg j < shiftR) (hh : hasBoxReg < shiftR) :
    onlyLowRegs shiftR (boxInitProg boxReg hasBoxReg) :=
  ⟨onlyLowRegs_seqList fun s hs => by
      rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; exact hb j,
    hh⟩

private theorem boxAdvanceFrom_onlyLowRegs {p : ℕ} (B_box : ℕ) (boxReg : Fin p → ℕ)
    (hasBoxReg s0 shiftR idx : ℕ)
    (hb : ∀ j, boxReg j < shiftR) (hh : hasBoxReg < shiftR) (hs : s0 + 1 < shiftR) :
    onlyLowRegs shiftR (boxAdvanceFrom B_box boxReg hasBoxReg s0 idx) := by
  induction idx with
  | zero =>
    change onlyLowRegs shiftR (if h : 0 < p then _ else _); split_ifs with h
    · refine onlyLowRegs_seqList fun s hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact by dsimp [onlyLowRegs]; omega
      · exact hb ⟨0, h⟩
      · exact by dsimp [onlyLowRegs]; omega
      · exact by dsimp [onlyLowRegs]; omega
      · exact by dsimp [onlyLowRegs]; omega
      · exact ⟨trivial, hh⟩
    · exact hh
  | succ k ih =>
    change onlyLowRegs shiftR (if h : k + 1 < p then _ else _); split_ifs with h
    · refine onlyLowRegs_seqList fun s hs' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact by dsimp [onlyLowRegs]; omega
      · exact hb ⟨k + 1, h⟩
      · exact by dsimp [onlyLowRegs]; omega
      · exact by dsimp [onlyLowRegs]; omega
      · exact by dsimp [onlyLowRegs]; omega
      · exact ⟨trivial, ⟨hb ⟨k + 1, h⟩, ih⟩⟩
    · exact ih

private theorem boxAdvanceProg_onlyLowRegs {p : ℕ} (B_box : ℕ) (boxReg : Fin p → ℕ)
    (hasBoxReg s0 shiftR : ℕ)
    (hb : ∀ j, boxReg j < shiftR) (hh : hasBoxReg < shiftR) (hs : s0 + 1 < shiftR) :
    onlyLowRegs shiftR (boxAdvanceProg B_box boxReg hasBoxReg s0) := by
  change onlyLowRegs shiftR (if p = 0 then _ else _); split_ifs
  · exact hh
  · exact boxAdvanceFrom_onlyLowRegs B_box boxReg hasBoxReg s0 shiftR (p - 1) hb hh hs

/-- General preservation lemma for `ProdBoxLayout.pullNextItem`, `initProg`, and `nextProg`:
any predicate on `(σ.shiftedView L.shiftR shiftB)` preserved by `a1Next` (together with all banks
`< shiftB`) is preserved by `initProg` and `nextProg`. -/
public theorem prodBox_preserves {a₁ p outAr : ℕ} (L : ProdBoxLayout a₁ p outAr)
    {ops : URAMOps K} {a1Next : URAMStmt} {a1DoneReg : ℕ} {a1OutRegs : Fin a₁ → ℕ}
    {a1OutKReg shiftB : ℕ} {P_inner : URAMState K → Prop}
    (hpres : ∀ τ τ' t, P_inner τ → URAMExec ops a1Next τ τ' t → P_inner τ') :
    (∀ σ σ' t, P_inner (σ.shiftedView L.shiftR shiftB) →
      URAMExec ops (L.initProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB) σ σ' t →
      P_inner (σ'.shiftedView L.shiftR shiftB) ∧
        ∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
    (∀ σ σ' t, P_inner (σ.shiftedView L.shiftR shiftB) →
      URAMExec ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB) σ σ' t →
      P_inner (σ'.shiftedView L.shiftR shiftB) ∧
        ∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  have hpull : ∀ σ σ' t, P_inner (σ.shiftedView L.shiftR shiftB) →
      URAMExec ops (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB) σ σ' t →
      P_inner (σ'.shiftedView L.shiftR shiftB) ∧
        ∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b := by
    intro σ σ' t hP hex
    cases hex with
    | seq hex1 hex2 =>
      rcases hex1.unshift with ⟨hu, _, hb1⟩
      have hP1 := hpres _ _ _ hP hu
      have hlow2 : onlyLowRegs L.shiftR (.ifnz (a1DoneReg + L.shiftR)
          (.instr (.nConst L.hasItemReg 0))
          (URAMStmt.seqList [
            .instr (.nConst L.hasItemReg 1),
            URAMStmt.seqList ((List.finRange a₁).map fun i =>
              .instr (.nCopy (L.cur1Reg i) (a1OutRegs i + L.shiftR))),
            .instr (.kCopy L.cur1KReg (a1OutKReg + L.shiftR)),
            boxInitProg L.boxReg L.hasBoxReg
          ])) := by
        refine ⟨by dsimp [onlyLowRegs]
                   rw [ProdBoxLayout.hasItemReg_eq, ProdBoxLayout.shiftR_eq]; omega, ?_⟩
        refine onlyLowRegs_seqList fun s hs => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · dsimp [onlyLowRegs]; rw [ProdBoxLayout.hasItemReg_eq, ProdBoxLayout.shiftR_eq]; omega
        · exact onlyLowRegs_seqList fun u hu => by
            rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
            dsimp [onlyLowRegs]; rw [ProdBoxLayout.cur1Reg_eq, ProdBoxLayout.shiftR_eq]; omega
        · dsimp [onlyLowRegs]; rw [ProdBoxLayout.cur1KReg_eq, ProdBoxLayout.shiftR_eq]; omega
        · exact boxInitProg_onlyLowRegs L.boxReg L.hasBoxReg L.shiftR
            (fun j => by rw [ProdBoxLayout.boxReg_eq, ProdBoxLayout.shiftR_eq]; omega)
            (by rw [ProdBoxLayout.hasBoxReg_eq, ProdBoxLayout.shiftR_eq]; omega)
      rcases onlyLowRegs_exec hlow2 hex2 with ⟨hsv2, hn2, hk2⟩
      exact ⟨hsv2.symm ▸ hP1, fun b hb =>
        ⟨(congrFun hn2 b).trans (hb1 b hb).1, (congrFun hk2 b).trans (hb1 b hb).2⟩⟩
  constructor
  · intro σ σ' t hP hex
    cases hex with
    | seq h1 h234 =>
      cases h234 with
      | seq h2 h34 =>
        cases h34 with
        | seq h3 h4 =>
          have hlow1 : onlyLowRegs L.shiftR (.instr (.nConst L.s0 0)) := by
            dsimp [onlyLowRegs]; rw [ProdBoxLayout.s0_eq, ProdBoxLayout.shiftR_eq]; omega
          have hlow2 : onlyLowRegs L.shiftR (.instr (.kLoad L.boxWReg L.B_box L.s0)) := by
            dsimp [onlyLowRegs]; rw [ProdBoxLayout.boxWReg_eq, ProdBoxLayout.shiftR_eq]; omega
          have hlow3 : onlyLowRegs L.shiftR (.instr (.kIsZero L.s0 L.boxWReg)) := by
            dsimp [onlyLowRegs]; rw [ProdBoxLayout.s0_eq, ProdBoxLayout.shiftR_eq]; omega
          rcases onlyLowRegs_exec hlow1 h1 with ⟨hsv1, hn1, hk1⟩
          rcases onlyLowRegs_exec hlow2 h2 with ⟨hsv2, hn2, hk2⟩
          rcases onlyLowRegs_exec hlow3 h3 with ⟨hsv3, hn3, hk3⟩
          have hP3 : P_inner (_ : URAMState K) := (hsv3.trans (hsv2.trans hsv1)).symm ▸ hP
          have hmem3 : ∀ b < shiftB, _ := fun b _ =>
            And.intro ((congrFun hn3 b).trans ((congrFun hn2 b).trans (congrFun hn1 b)))
              ((congrFun hk3 b).trans ((congrFun hk2 b).trans (congrFun hk1 b)))
          cases h4 with
          | ifnz_true _ h4t =>
            have hlow4 : onlyLowRegs L.shiftR (.instr (.nConst L.hasItemReg 0)) := by
              dsimp [onlyLowRegs]; rw [ProdBoxLayout.hasItemReg_eq, ProdBoxLayout.shiftR_eq]; omega
            rcases onlyLowRegs_exec hlow4 h4t with ⟨hsv4, hn4, hk4⟩
            exact ⟨hsv4.symm ▸ hP3, fun b hb =>
              ⟨(congrFun hn4 b).trans (hmem3 b hb).1, (congrFun hk4 b).trans (hmem3 b hb).2⟩⟩
          | ifnz_false _ h4f =>
            rcases hpull _ _ _ hP3 h4f with ⟨hP4, hb4⟩
            exact ⟨hP4, fun b hb =>
              ⟨(hb4 b hb).1.trans (hmem3 b hb).1, (hb4 b hb).2.trans (hmem3 b hb).2⟩⟩
  · intro σ σ' t hP hex
    cases hex with
    | ifnz_false _ hf =>
      have hlow : onlyLowRegs L.shiftR (.instr (.nConst L.doneReg 1)) := by
        dsimp [onlyLowRegs]; rw [ProdBoxLayout.doneReg_eq, ProdBoxLayout.shiftR_eq]; omega
      rcases onlyLowRegs_exec hlow hf with ⟨hsv, hn, hk⟩
      exact ⟨hsv.symm ▸ hP, fun b _ => ⟨congrFun hn b, congrFun hk b⟩⟩
    | ifnz_true _ ht =>
      simp only [URAMStmt.seqList_cons_cons, URAMStmt.seqList_singleton] at ht
      cases ht with
      | seq h1 h2345 =>
        cases h2345 with
        | seq h2 h345 =>
          cases h345 with
          | seq h3 h45 =>
            cases h45 with
            | seq h4 h5 =>
              have hlow1 : onlyLowRegs L.shiftR (.instr (.nConst L.doneReg 0)) := by
                simp only [onlyLowRegs, ProdBoxLayout.doneReg_eq, ProdBoxLayout.shiftR_eq]; omega
              have hlow2 : onlyLowRegs L.shiftR (URAMStmt.seqList ((List.finRange outAr).map
                  fun j => match L.mergePos j with
                    | .inl i => .instr (.nCopy (L.outReg j) (L.cur1Reg i))
                    | .inr i => .instr (.nCopy (L.outReg j) (L.boxReg i)))) :=
                onlyLowRegs_seqList fun s hs => by
                  rcases List.mem_map.mp hs with ⟨j, _, rfl⟩
                  cases L.mergePos j <;>
                    (simp only [onlyLowRegs, ProdBoxLayout.outReg_eq,
                      ProdBoxLayout.shiftR_eq]; omega)
              have hlow3 : onlyLowRegs L.shiftR
                  (.instr (.kMul L.outKReg L.cur1KReg L.boxWReg)) := by
                simp only [onlyLowRegs, ProdBoxLayout.outKReg_eq, ProdBoxLayout.shiftR_eq]; omega
              have hlow4 : onlyLowRegs L.shiftR
                  (boxAdvanceProg L.B_box L.boxReg L.hasBoxReg L.s0) :=
                boxAdvanceProg_onlyLowRegs L.B_box L.boxReg L.hasBoxReg L.s0 L.shiftR
                  (fun j => by simp [ProdBoxLayout.boxReg_eq, ProdBoxLayout.shiftR_eq]; omega)
                  (by simp only [ProdBoxLayout.hasBoxReg_eq, ProdBoxLayout.shiftR_eq]; omega)
                  (by simp [ProdBoxLayout.s0_eq, ProdBoxLayout.shiftR_eq])
              rcases onlyLowRegs_exec hlow1 h1 with ⟨hsv1, hn1, hk1⟩
              rcases onlyLowRegs_exec hlow2 h2 with ⟨hsv2, hn2, hk2⟩
              rcases onlyLowRegs_exec hlow3 h3 with ⟨hsv3, hn3, hk3⟩
              rcases onlyLowRegs_exec hlow4 h4 with ⟨hsv4, hn4, hk4⟩
              have hP4 : P_inner (_ : URAMState K) :=
                (hsv4.trans (hsv3.trans (hsv2.trans hsv1))).symm ▸ hP
              have hmem4 : ∀ b < shiftB, _ := fun b _ =>
                And.intro ((congrFun hn4 b).trans ((congrFun hn3 b).trans
                    ((congrFun hn2 b).trans (congrFun hn1 b))))
                  ((congrFun hk4 b).trans ((congrFun hk3 b).trans
                    ((congrFun hk2 b).trans (congrFun hk1 b))))
              cases h5 with
              | ifnz_true _ h5t =>
                cases h5t; exact ⟨hP4, hmem4⟩
              | ifnz_false _ h5f =>
                rcases hpull _ _ _ hP4 h5f with ⟨hP5, hb5⟩
                exact ⟨hP5, fun b hb =>
                  ⟨(hb5 b hb).1.trans (hmem4 b hb).1, (hb5 b hb).2.trans (hmem4 b hb).2⟩⟩

public theorem lem_ineq_part_maintainable_aux (ops : URAMOps K) (L : VocLayout Voc)
    {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq)
    (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false → ∀ db : Database K Voc, Q.ineqWeight db = 1) :
    CQMaintainable ops L maxRelAr hmax Q := by
  classical
  let outAr := arity Q.head
  let fvs : List Var := ((List.finRange outAr).map Q.headVars).dedup
  let p := fvs.length
  have hfvs_mem : ∀ x, x ∈ fvs ↔ x ∈ Q.freeVars := fun x => by
    simp only [fvs, List.mem_dedup, List.mem_map, List.mem_finRange, true_and, CQ.freeVars_eq,
      Finset.mem_image, Finset.mem_univ]
  let posOf : Fin outAr → Fin p := fun j =>
    ⟨fvs.idxOf (Q.headVars j), List.idxOf_lt_length_of_mem
      (List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))⟩
  have hpos_spec : ∀ j : Fin outAr, fvs[posOf j] = Q.headVars j := fun j => List.getElem_idxOf _
  let B_box := 10 + L.rels.length
  let shiftB := B_box + 1
  let PL : ProdBoxLayout 0 p outAr := { B_box := B_box, mergePos := fun j => .inr (posOf j) }
  let fillBounds : URAMStmt := URAMStmt.seqList ((List.finRange p).map fun i =>
    URAMStmt.seqList [
      computeConstMinProg L 0 1 2 (Q.ineqConstsOf fvs[i]),
      .instr (.nConst 3 i.val),
      .instr (.nStore B_box 3 0)
    ])
  let fillWeight : URAMStmt :=
    .seq (computeIneqWeightProg L Q useNatCast 0 1 0 1 2)
      (.seq (.instr (.nConst 0 0)) (.instr (.kStore B_box 0 0)))
  let A : URAMDynAlg ops outAr maxRelAr :=
    { preproc := .seq fillBounds fillWeight
      update := .skip
      enumInit := .seq (.instr (.nConst (0 + PL.shiftR) 0))
        (PL.initProg unitEnumNext 1 Fin.elim0 0 shiftB)
      enumNext := PL.nextProg unitEnumNext 1 Fin.elim0 0 shiftB
      preproc_valid :=
        ⟨URAMStmt.seqList_valid ops fun s hs => by
            rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
            exact ⟨computeConstMinProg_valid ops L _ _ _ _, trivial, trivial⟩,
          ⟨computeIneqWeightProg_valid ops L Q useNatCast hnc _ _ _ _ _, trivial, trivial⟩⟩
      update_valid := trivial
      enumInit_valid := ⟨trivial, PL.initProg_valid ops (unitEnumNext_valid ops) 1 Fin.elim0 0 _⟩
      enumNext_valid := PL.nextProg_valid ops (unitEnumNext_valid ops) 1 Fin.elim0 0 _
      updKindReg := 0
      updRelReg := 1
      updArgRegs := fun j => 2 + j.val
      updKReg := 0
      doneReg := PL.doneReg
      outRegs := PL.outReg
      outKReg := PL.outKReg }
  let C_p := p * (6 * Q.atoms.length + 5) + Q.activeBoundVars.length * (6 * Q.atoms.length + 5) + 10
  let C_d := 5 + outAr + 0 + 10 * p + 12
  let Inv : Database K Voc → URAMState K → Prop := fun db σ =>
    (∀ i : Fin p, σ.nMem B_box i.val = (Q.ineqVarMin db fvs[i]).val) ∧
    σ.kMem B_box 0 = Q.ineqWeight db
  refine ⟨A, C_p, 1, C_d, Inv, ?_, ?_, ?_, ?_⟩
  · intro db σ_in _ hEnc
    rcases fillBox_exec ops L Q fvs B_box (by omega) useNatCast hnc (fun h => hbool h db)
        hEnc.2.2.2.1 with ⟨σ₀, t_p, hex_p, ht_p, _, hB, hW, _, _⟩
    exact ⟨σ₀, t_p, hex_p, le_trans ht_p (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)), hB, hW⟩
  · intro db σ u _ _ ⟨hB, hW⟩
    have hconst_eq : ∀ c hc, (db.applyUpdate u).constVal c hc = db.constVal c hc := by
      cases u <;> intros <;> rfl
    have hmin_eq : ∀ x, Q.ineqVarMin (db.applyUpdate u) x = Q.ineqVarMin db x := fun x => by
      simp only [CQ.ineqVarMin_eq]; congr 1
      refine List.map_congr_left fun c _ => ?_; split_ifs with hc <;> [exact hconst_eq c hc; rfl]
    have hwt_eq : Q.ineqWeight (db.applyUpdate u) = Q.ineqWeight db := by
      simp only [CQ.ineqWeight_eq]; congr 1; exact List.map_congr_left fun y _ => by rw [hmin_eq y]
    have hmem_load : ∀ b,
        (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ).nMem b =
          σ.nMem b ∧
        (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ).kMem b =
          σ.kMem b := fun _ => by cases u <;> exact ⟨rfl, rfl⟩
    refine ⟨_, 0, .skip _, by omega, fun i => ?_, ?_⟩
    · rw [(hmem_load B_box).1, hmin_eq]; exact hB i
    · rw [(hmem_load B_box).2, hwt_eq]; exact hW
  · intro db σ _ ⟨hB, hW⟩
    let b : Fin p → ℕ+ := fun i => Q.ineqVarMin db fvs[i]
    let σ₁ := (URAMInstr.nConst (0 + PL.shiftR) 0).step ops σ
    let τ₀ : URAMState K := σ₁.shiftedView PL.shiftR shiftB
    have hσ₁_eq : σ₁ = σ.spliceShift PL.shiftR shiftB τ₀ := by
      ext r
      · simp only [URAMState.spliceShift_eq, τ₀, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq]
        split_ifs with hr; · rw [Function.update_of_ne (by omega)]
        · congr 1; omega
      · simp only [URAMState.spliceShift_eq, τ₀, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq]; split_ifs <;> first | rfl | (congr 1; omega)
      · simp only [URAMState.spliceShift_eq, τ₀, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq]; split_ifs <;> first | rfl | (congr 1; omega)
      · simp only [URAMState.spliceShift_eq, τ₀, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.shiftedView_eq]; split_ifs <;> first | rfl | (congr 1; omega)
    have hτ₀_0 : τ₀.nReg 0 = 0 := by
      simp [τ₀, σ₁, URAMState.shiftedView_eq, URAMInstr.step_eq, URAMState.setNReg_eq]
    rcases PL.prodBox_spec ops (show PL.B_box < shiftB by dsimp [PL, shiftB]; omega)
        (unitEnumTrace ops hτ₀_0) hB hW with ⟨σ_e, t_i, hex_i, ht_i, htr⟩
    let outs : List ((Fin outAr → ℕ+) × K) :=
      if Q.ineqWeight db = 0 then []
      else [(Fin.elim0, (1 : K))].flatMap fun p₁ =>
        (boxList b).map fun t₂ => (PL.mergeTuple p₁.1 t₂, p₁.2 * Q.ineqWeight db)
    refine ⟨σ_e, 1 + t_i, outs,
      .seq (.instr _ _) (by rw [show URAMInstr.step ops _ σ = σ₁ from rfl, hσ₁_eq]; exact hex_i),
      by dsimp only [C_d] at ht_i ⊢; omega,
      htr.mono (by dsimp only [C_d]; omega), ?_, ?_⟩
    · dsimp only [outs]; split_ifs with hw0
      · exact List.nodup_nil
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.Nodup.map (fun t₁ t₂ heq => ?_) (boxList_nodup b)
        have h1 := congrArg Prod.fst heq
        funext i
        rcases Finset.mem_image.mp ((hfvs_mem _).mp (List.getElem_mem i.isLt)) with ⟨j, _, hj⟩
        have hget : fvs[posOf j] = fvs[i] := by rw [hpos_spec j, hj]; rfl
        have hpos_j : posOf j = i :=
          Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp hget)
        simpa [ProdBoxLayout.mergeTuple_apply, PL, hpos_j] using congrFun h1 j
    · rintro ⟨d, v⟩
      change (d, v) ∈ outs ↔ Q.toFOQuery.evalHead db d = v ∧ v ≠ 0
      rw [Q.toFOQuery.evalHead_apply db d]
      change (d, v) ∈ outs ↔
        (if TupleMatchesVars d Q.headVars then
          Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) else 0) = v ∧ v ≠ 0
      rw [Q.eval_hasOnlyIneq honly db]
      by_cases hw0 : Q.ineqWeight db = 0
      · simp only [outs, hw0, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
        intro hev hv; split_ifs at hev <;> exact hv hev.symm
      · simp only [outs, hw0, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_map, Prod.mk.injEq, one_mul]
        constructor
        · rintro ⟨t₂, ht₂, rfl, rfl⟩
          refine ⟨?_, hw0⟩
          have hm : TupleMatchesVars (PL.mergeTuple Fin.elim0 t₂) Q.headVars := fun j₁ j₂ hjeq => by
            simp only [ProdBoxLayout.mergeTuple_apply, PL, posOf, hjeq]
          have hle : ∀ x ∈ Q.freeVars,
              valuationOfTuple Q.headVars (PL.mergeTuple Fin.elim0 t₂) x ≤ Q.ineqVarMin db x := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            rw [valuationOfTuple_apply hm j]
            have h0 := (mem_boxList_iff b t₂).mp ht₂ (posOf j)
            dsimp only [b] at h0; rw [hpos_spec j] at h0
            simpa [ProdBoxLayout.mergeTuple_apply, PL] using h0
          rw [ite_eq_left hm, ite_eq_left hle]
        · rintro ⟨hev, hv⟩
          split_ifs at hev with hm hle
          · subst hev
            refine ⟨fun i => valuationOfTuple Q.headVars d fvs[i],
              (mem_boxList_iff b _).mpr fun i => hle fvs[i] ((hfvs_mem _).mp (List.getElem_mem _)),
              funext fun j => by
                simp only [ProdBoxLayout.mergeTuple_apply, PL, hpos_spec j]
                exact valuationOfTuple_apply hm j, rfl⟩
          · exact absurd hev.symm hv
          · exact absurd hev.symm hv
  · intro db σ σ' t _ ⟨hB, hW⟩ hex
    have hpres := prodBox_preserves (ops := ops) PL (a1Next := unitEnumNext) (a1DoneReg := 1)
      (a1OutRegs := Fin.elim0) (a1OutKReg := 0) (shiftB := shiftB) (P_inner := fun _ => True)
      (fun _ _ _ _ _ => trivial)
    rcases hex with hex_i | hex_n
    · cases hex_i with
      | seq h1 h2 =>
        cases h1 with
        | instr =>
          have hb := (hpres.1 _ _ _ trivial h2).2 B_box (by dsimp [shiftB]; omega)
          exact ⟨fun i => (congrFun hb.1 i.val).trans (hB i), (congrFun hb.2 0).trans hW⟩
    · have hb := (hpres.2 _ _ _ trivial hex_n).2 B_box (by dsimp [shiftB]; omega)
      exact ⟨fun i => (congrFun hb.1 i.val).trans (hB i), (congrFun hb.2 0).trans hW⟩

/-- Every pure-inequality CQ is `CQMaintainable` over any commutative semiring with
`ops.allowNatCast = true`. -/
public theorem lem_ineq_part_maintainable (ops : URAMOps K) (hnc : ops.allowNatCast = true)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq) : CQMaintainable ops L maxRelAr hmax Q :=
  lem_ineq_part_maintainable_aux ops L hmax Q honly true (fun _ => hnc) (fun h => nomatch h)

/-- Over `BoolSemiring`, every pure-inequality CQ is `CQMaintainable` under ANY `URAMOps`. -/
public theorem lem_ineq_part_maintainable_bool (ops : URAMOps BoolSemiring)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq) : CQMaintainable ops L maxRelAr hmax Q :=
  lem_ineq_part_maintainable_aux ops L hmax Q honly false (fun h => nomatch h)
    (fun _ db => Q.ineqWeight_bool db)

public theorem URAMInstr.shift_shift (ins : URAMInstr) (r1 b1 r2 b2 : ℕ) :
    (ins.shift r1 b1).shift r2 b2 = ins.shift (r1 + r2) (b1 + b2) := by
  cases ins <;> simp [URAMInstr.shift_eq, Nat.add_assoc]

public theorem URAMStmt.shift_shift (s : URAMStmt) (r1 b1 r2 b2 : ℕ) :
    (s.shift r1 b1).shift r2 b2 = s.shift (r1 + r2) (b1 + b2) := by
  induction s with
  | skip => rfl
  | instr ins => simp [URAMInstr.shift_shift]
  | seq _ _ ih1 ih2 => simp [ih1, ih2]
  | ifnz _ _ _ ih1 ih2 => simp [ih1, ih2, Nat.add_assoc]
  | whileNz _ _ ih => simp [ih, Nat.add_assoc]

omit [CommSemiring K] in
public theorem URAMState.shiftedView_shiftedView (σ : URAMState K) (r1 b1 r2 b2 : ℕ) :
    (σ.shiftedView r2 b2).shiftedView r1 b1 = σ.shiftedView (r1 + r2) (b1 + b2) := by
  ext r <;> simp [URAMState.shiftedView_eq, Nat.add_assoc]

end DynCombinators

/-- Static conditional update-forwarding rule from a source relation in `Voc` to a target relation
in `Voc'` (used uniformly for both `atomSplitReduce` and self-join-free `atomicReduce`). -/
public structure UpdFwdRule {R C R' : Type*} {arity : R → ℕ} {arity' : R' → ℕ}
    [DecidableEq R] [DecidableEq C] [DecidableEq R']
    (Voc : Vocab arity C) (Voc' : Vocab arity' C) where
  /-- Source relation symbol in `Voc`. -/
  srcRel : R
  srcMem : srcRel ∈ Voc.rels
  /-- Destination relation symbol in `Voc'`. -/
  dstRel : R'
  dstMem : dstRel ∈ Voc'.rels
  arityEq : arity srcRel = arity' dstRel
  /-- Guard polarity (`true` for conjunctive equality/inequality match, `false` for complement). -/
  mode : Bool
  /-- Coordinate index pairs tested for equality on the source tuple. -/
  eqPairs : List (Fin (arity srcRel) × Fin (arity srcRel))
  /-- Coordinate-constant upper-bound checks on the source tuple. -/
  ineqChecks : List (Fin (arity srcRel) × ConstSym C)
  ineqConstsMem : ∀ p ∈ ineqChecks, p.2 ∈ Voc.consts

section DynCombinators

variable {K R C R' : Type*} [CommSemiring K] {arity : R → ℕ} {arity' : R' → ℕ}
  [DecidableEq R] [DecidableEq C] [DecidableEq R']
  {Voc : Vocab arity C} {Voc' : Vocab arity' C}

/-- Evaluate the tuple filter predicate of a forwarding rule against `db`'s constants. -/
@[expose] public noncomputable def UpdFwdRule.evalPred
    (rule : UpdFwdRule Voc Voc') (db : Database K Voc) (d : Fin (arity rule.srcRel) → ℕ+) : Bool :=
  let eqOk := @decide (∀ p ∈ rule.eqPairs, d p.1 = d p.2) (Classical.propDecidable _)
  let ineqOk := @decide (∀ p ∈ rule.ineqChecks, ∀ hc : p.2 ∈ Voc.consts, d p.1 ≤ db.constVal p.2 hc)
    (Classical.propDecidable _)
  if rule.mode then eqOk && ineqOk else (!eqOk) || ineqOk

/-- Apply one forwarding rule to a target database `db'` given an outer update `u` on `db`. -/
@[expose] public noncomputable def UpdFwdRule.applyTo
    (rule : UpdFwdRule Voc Voc') (db : Database K Voc) (db' : Database K Voc')
    (u : Database.Update K Voc) : Database K Voc' :=
  match u with
  | .insert r _ t k =>
    if h : r = rule.srcRel then
      let t_src : Fin (arity rule.srcRel) → ℕ+ := finCast (congrArg arity h.symm) t
      if rule.evalPred db t_src = true then
        db'.applyUpdate (.insert rule.dstRel rule.dstMem (finCast rule.arityEq.symm t_src) k)
      else db'
    else db'
  | .delete r _ t =>
    if h : r = rule.srcRel then
      let t_src : Fin (arity rule.srcRel) → ℕ+ := finCast (congrArg arity h.symm) t
      if rule.evalPred db t_src = true then
        db'.applyUpdate (.delete rule.dstRel rule.dstMem (finCast rule.arityEq.symm t_src))
      else db'
    else db'

public theorem UpdFwdRule.evalPred_eq (rule : UpdFwdRule Voc Voc') (db : Database K Voc)
    (d : Fin (arity rule.srcRel) → ℕ+) :
    rule.evalPred db d =
      let eqOk := @decide (∀ p ∈ rule.eqPairs, d p.1 = d p.2) (Classical.propDecidable _)
      let ineqOk := @decide
        (∀ p ∈ rule.ineqChecks, ∀ hc : p.2 ∈ Voc.consts, d p.1 ≤ db.constVal p.2 hc)
        (Classical.propDecidable _)
      if rule.mode then eqOk && ineqOk else (!eqOk) || ineqOk := rfl
public theorem UpdFwdRule.applyTo_insert (rule : UpdFwdRule Voc Voc') (db : Database K Voc)
    (db' : Database K Voc') {r : R} (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) (k : K) :
    rule.applyTo db db' (.insert r hr t k) =
      if h : r = rule.srcRel then
        let t_src : Fin (arity rule.srcRel) → ℕ+ := finCast (congrArg arity h.symm) t
        if rule.evalPred db t_src = true then
          db'.applyUpdate (.insert rule.dstRel rule.dstMem (finCast rule.arityEq.symm t_src) k)
        else db'
      else db' := rfl
public theorem UpdFwdRule.applyTo_delete (rule : UpdFwdRule Voc Voc') (db : Database K Voc)
    (db' : Database K Voc') {r : R} (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) :
    rule.applyTo db db' (.delete r hr t) =
      if h : r = rule.srcRel then
        let t_src : Fin (arity rule.srcRel) → ℕ+ := finCast (congrArg arity h.symm) t
        if rule.evalPred db t_src = true then
          db'.applyUpdate (.delete rule.dstRel rule.dstMem (finCast rule.arityEq.symm t_src))
        else db'
      else db' := rfl

/-- Check `rule.evalPred` on tuple coordinates in `nReg (2 + j)` against bank `1` constants,
writing `1` (true) or `0` (false) into `res`, using scratch registers `s0, s1, s2`. -/
@[expose] public noncomputable def updFilterCheckProg (L : VocLayout Voc)
    (rule : UpdFwdRule Voc Voc') (s0 s1 s2 res : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst s0 1),
    URAMStmt.seqList (rule.eqPairs.map fun p =>
      .seq (.instr (.nBin .eq s2 (2 + p.1.val) (2 + p.2.val)))
        (.instr (.nBin .mul s0 s0 s2))),
    .instr (.nConst s1 1),
    URAMStmt.seqList (rule.ineqChecks.map fun p =>
      URAMStmt.seqList [
        .instr (.nConst s2 (L.consts.idxOf p.2)),
        .instr (.nLoad s2 1 s2),
        .instr (.nBin .le s2 (2 + p.1.val) s2),
        .instr (.nBin .mul s1 s1 s2)
      ]),
    if rule.mode then .instr (.nBin .mul res s0 s1)
    else .ifnz s0 (.instr (.nCopy res s1)) (.instr (.nConst res 1))
  ]

public theorem updFilterCheckProg_valid (ops : URAMOps K) (L : VocLayout Voc)
    (rule : UpdFwdRule Voc Voc') (s0 s1 s2 res : ℕ) :
    (updFilterCheckProg L rule s0 s1 s2 res).Valid ops := by
  refine ⟨trivial,
    URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact ⟨trivial, trivial⟩,
    trivial,
    URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact ⟨trivial, trivial, trivial, trivial⟩,
    ?_⟩
  cases rule.mode <;> trivial

public theorem updFilterCheckProg_exec (ops : URAMOps K) (L : VocLayout Voc)
    (rule : UpdFwdRule Voc Voc') {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    {s0 s1 s2 res : ℕ}
    (hs0 : 2 + maxRelAr ≤ s0) (hs1 : s0 < s1) (hs2 : s1 < s2) (_hres : s2 < res)
    (db : Database K Voc) (d : Fin (arity rule.srcRel) → ℕ+) (σ : URAMState K)
    (hargs : ∀ j : Fin (arity rule.srcRel), σ.nReg (2 + j.val) = (d j).val)
    (hconsts : ∀ ci : Fin L.consts.length,
      σ.nMem 1 ci.val =
        (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) :
    ∃ σ' t,
      URAMExec ops (updFilterCheckProg L rule s0 s1 s2 res) σ σ' t ∧
      t ≤ 2 * rule.eqPairs.length + 4 * rule.ineqChecks.length + 5 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r ≠ s0 → r ≠ s1 → r ≠ s2 → r ≠ res → σ'.nReg r = σ.nReg r) ∧
      (σ'.nReg res ≠ 0 ↔ rule.evalPred db d = true) := by
  classical
  have har_le : arity rule.srcRel ≤ maxRelAr := hmax rule.srcRel rule.srcMem
  have h1_c : ∀ c (hc : c ∈ Voc.consts), σ.nMem 1 (L.consts.idxOf c) = (db.constVal c hc).val := by
    intro c hc
    have hlt : L.consts.idxOf c < L.consts.length :=
      List.idxOf_lt_length_of_mem ((L.consts_mem c).mpr hc)
    have hg : L.consts[L.consts.idxOf c]'hlt = c := List.getElem_idxOf hlt
    simpa [hg] using hconsts ⟨L.consts.idxOf c, hlt⟩
  have heq_loop : ∀ (ps : List (Fin (arity rule.srcRel) × Fin (arity rule.srcRel)))
      (τ : URAMState K) (acc : Bool),
      (∀ j : Fin (arity rule.srcRel), τ.nReg (2 + j.val) = (d j).val) →
      τ.nReg s0 = (if acc then 1 else 0) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (ps.map fun p =>
          .seq (.instr (.nBin .eq s2 (2 + p.1.val) (2 + p.2.val)))
            (.instr (.nBin .mul s0 s0 s2)))) τ τ' t ∧
        t ≤ 2 * ps.length ∧
        τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ r, r ≠ s0 → r ≠ s2 → τ'.nReg r = τ.nReg r) ∧
        τ'.nReg s0 = if (acc && decide (∀ p ∈ ps, d p.1 = d p.2)) then 1 else 0 := by
    intro ps; induction ps with
    | nil =>
      intro τ acc _ hs0v
      exact ⟨τ, 0, .skip τ, by simp, rfl, rfl, rfl, fun _ _ _ => rfl, by simpa using hs0v⟩
    | cons p rest ih =>
      intro τ acc ha hs0v
      let τ₁ := (URAMInstr.nBin .eq s2 (2 + p.1.val) (2 + p.2.val)).step ops τ
      let τ₂ := (URAMInstr.nBin .mul s0 s0 s2).step ops τ₁
      have hex12 : URAMExec ops (.seq (.instr (.nBin .eq s2 (2 + p.1.val) (2 + p.2.val)))
          (.instr (.nBin .mul s0 s0 s2))) τ τ₂ (1 + 1) := .seq (.instr _ _) (.instr _ _)
      have hne1 : ∀ j : Fin (arity rule.srcRel), 2 + j.val ≠ s0 ∧ 2 + j.val ≠ s2 := fun j => by
        have := j.isLt; omega
      have ha2 : ∀ j : Fin (arity rule.srcRel), τ₂.nReg (2 + j.val) = (d j).val := fun j => by
        simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne (hne1 j).1,
          Function.update_of_ne (hne1 j).2, ha j]
      have hs0_2 : τ₂.nReg s0 = if (acc && decide (d p.1 = d p.2)) then 1 else 0 := by
        simp only [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          Function.update_of_ne (show s0 ≠ s2 by omega), NBinOp.eval_eq, hs0v, ha p.1, ha p.2]
        by_cases hp : d p.1 = d p.2
        · cases acc <;> simp [hp]
        · have hp' : (d p.1).val ≠ (d p.2).val := fun h => hp (PNat.eq h)
          cases acc <;> simp [hp, hp']
      have hfr2 : ∀ r, r ≠ s0 → r ≠ s2 → τ₂.nReg r = τ.nReg r := fun r h1 h2 => by
        simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h1,
          Function.update_of_ne h2]
      cases rest with
      | nil =>
        refine ⟨τ₂, 1 + 1, hex12, by simp, rfl, rfl, rfl, hfr2, by simpa using hs0_2⟩
      | cons q rs =>
        rcases ih τ₂ (acc && decide (d p.1 = d p.2)) ha2 hs0_2 with
          ⟨τ', t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hfr', hs0'⟩
        refine ⟨τ', (1 + 1) + t₂,
          .seq hex12 hex₂, by simp only [List.length_cons] at ht₂ ⊢; omega,
          hnm₂, hkm₂, hkr₂, fun r h1 h2 => (hfr' r h1 h2).trans (hfr2 r h1 h2), ?_⟩
        rw [hs0']; congr 1
        by_cases hp : d p.1 = d p.2 <;> by_cases hr : ∀ x ∈ q :: rs, d x.1 = d x.2 <;>
          cases acc <;> simp [hp, hr]
  have hineq_loop : ∀ (cs : List (Fin (arity rule.srcRel) × ConstSym C)),
      (∀ p ∈ cs, p.2 ∈ Voc.consts) →
      ∀ (τ : URAMState K) (acc : Bool),
      τ.nMem = σ.nMem →
      (∀ j : Fin (arity rule.srcRel), τ.nReg (2 + j.val) = (d j).val) →
      τ.nReg s1 = (if acc then 1 else 0) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (cs.map fun p =>
          URAMStmt.seqList [
            .instr (.nConst s2 (L.consts.idxOf p.2)),
            .instr (.nLoad s2 1 s2),
            .instr (.nBin .le s2 (2 + p.1.val) s2),
            .instr (.nBin .mul s1 s1 s2)
          ])) τ τ' t ∧
        t ≤ 4 * cs.length ∧
        τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ r, r ≠ s1 → r ≠ s2 → τ'.nReg r = τ.nReg r) ∧
        τ'.nReg s1 = if (acc && decide (∀ p ∈ cs, ∀ hc : p.2 ∈ Voc.consts,
          d p.1 ≤ db.constVal p.2 hc)) then 1 else 0 := by
    intro cs; induction cs with
    | nil =>
      intro _ τ acc _ _ hs1v
      exact ⟨τ, 0, .skip τ, by simp, rfl, rfl, rfl, fun _ _ _ => rfl, by simpa using hs1v⟩
    | cons p rest ih =>
      intro hmem τ acc hnm ha hs1v
      have hpc : p.2 ∈ Voc.consts := hmem p List.mem_cons_self
      let τ₁ := (URAMInstr.nConst s2 (L.consts.idxOf p.2)).step ops τ
      let τ₂ := (URAMInstr.nLoad s2 1 s2).step ops τ₁
      let τ₃ := (URAMInstr.nBin .le s2 (2 + p.1.val) s2).step ops τ₂
      let τ₄ := (URAMInstr.nBin .mul s1 s1 s2).step ops τ₃
      have hex14 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst s2 (L.consts.idxOf p.2)),
          .instr (.nLoad s2 1 s2),
          .instr (.nBin .le s2 (2 + p.1.val) s2),
          .instr (.nBin .mul s1 s1 s2)
        ]) τ τ₄ (1 + (1 + (1 + 1))) :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
      have hne : ∀ j : Fin (arity rule.srcRel), 2 + j.val ≠ s1 ∧ 2 + j.val ≠ s2 := fun j => by
        have := j.isLt; omega
      have hfr4 : ∀ r, r ≠ s1 → r ≠ s2 → τ₄.nReg r = τ.nReg r := fun r h1 h2 => by
        simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h1,
          Function.update_of_ne h2]
      have ha4 : ∀ j : Fin (arity rule.srcRel), τ₄.nReg (2 + j.val) = (d j).val := fun j =>
        (hfr4 _ (hne j).1 (hne j).2).trans (ha j)
      have hs1_4 : τ₄.nReg s1 = if (acc && decide (d p.1 ≤ db.constVal p.2 hpc)) then 1 else 0 := by
        have hτ₂_s2 : τ₂.nReg s2 = (db.constVal p.2 hpc).val := by
          simp only [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hnm]
          exact h1_c p.2 hpc
        have hτ₂_arg : τ₂.nReg (2 + p.1.val) = (d p.1).val := by
          simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (hne p.1).2, ha p.1]
        have hτ₃_s1 : τ₃.nReg s1 = if acc then 1 else 0 := by
          simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show s1 ≠ s2 by omega), hs1v]
        simp only [τ₄, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hτ₃_s1]
        simp only [τ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
          NBinOp.eval_eq,
          hτ₂_arg, hτ₂_s2]
        by_cases hle : d p.1 ≤ db.constVal p.2 hpc
        · have hle' : (d p.1).val ≤ (db.constVal p.2 hpc).val := hle
          cases acc <;> simp [hle, hle']
        · have hle' : ¬ ((d p.1).val ≤ (db.constVal p.2 hpc).val) := hle
          cases acc <;> simp [hle, hle']
      cases rest with
      | nil =>
        refine ⟨τ₄, 1 + (1 + (1 + 1)), hex14, by simp, rfl, rfl, rfl, hfr4, ?_⟩
        rw [hs1_4]; congr 1
        by_cases hle : d p.1 ≤ db.constVal p.2 hpc <;> cases acc <;> simp [hle, hpc]
      | cons q rs =>
        rcases ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) τ₄
            (acc && decide (d p.1 ≤ db.constVal p.2 hpc)) hnm ha4 hs1_4 with
          ⟨τ', t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hfr', hs1'⟩
        refine ⟨τ', (1 + (1 + (1 + 1))) + t₂, .seq hex14 hex₂,
          by simp only [List.length_cons] at ht₂ ⊢; omega, hnm₂, hkm₂, hkr₂,
          fun r h1 h2 => (hfr' r h1 h2).trans (hfr4 r h1 h2), ?_⟩
        rw [hs1']; congr 1
        by_cases hle : d p.1 ≤ db.constVal p.2 hpc <;>
          by_cases hr : ∀ x ∈ q :: rs, ∀ hc : x.2 ∈ Voc.consts, d x.1 ≤ db.constVal x.2 hc <;>
          cases acc <;> simp [hle, hr, hpc]
  let σ₁ := (URAMInstr.nConst s0 1).step ops σ
  have harg1 : ∀ j : Fin (arity rule.srcRel), σ₁.nReg (2 + j.val) = (d j).val := fun j => by
    have := j.isLt
    simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show 2 + j.val ≠ s0 by omega), hargs j]
  rcases heq_loop rule.eqPairs σ₁ true harg1
      (by simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]) with
    ⟨σ₂, t₁, hex₁, ht₁, hnm₂, hkm₂, hkr₂, hfr₂, hs0_2⟩
  let σ₃ := (URAMInstr.nConst s1 1).step ops σ₂
  have harg3 : ∀ j : Fin (arity rule.srcRel), σ₃.nReg (2 + j.val) = (d j).val := fun j => by
    have := j.isLt
    simp only [σ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show 2 + j.val ≠ s1 by omega)]
    rw [hfr₂ _ (by omega) (by omega)]; exact harg1 j
  rcases hineq_loop rule.ineqChecks rule.ineqConstsMem σ₃ true hnm₂ harg3
      (by simp [σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]) with
    ⟨σ₄, t₂, hex₂, ht₂, hnm₄, hkm₄, hkr₄, hfr₄, hs1_4⟩
  have hs0_4 : σ₄.nReg s0 = if decide (∀ p ∈ rule.eqPairs, d p.1 = d p.2) then 1 else 0 := by
    rw [hfr₄ s0 (by omega) (by omega)]
    simp only [σ₃, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show s0 ≠ s1 by omega), hs0_2, Bool.true_and]
  have hs1_4' : σ₄.nReg s1 =
      if decide (∀ p ∈ rule.ineqChecks, ∀ hc : p.2 ∈ Voc.consts, d p.1 ≤ db.constVal p.2 hc)
      then 1 else 0 := by simpa using hs1_4
  have hfr_4 : ∀ r, r ≠ s0 → r ≠ s1 → r ≠ s2 → σ₄.nReg r = σ.nReg r := fun r h0 h1 h2 => by
    rw [hfr₄ r h1 h2]
    simp only [σ₃, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h1]
    rw [hfr₂ r h0 h2]
    simp only [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h0]
  cases hm : rule.mode with
  | true =>
    let σ₅ := (URAMInstr.nBin .mul res s0 s1).step ops σ₄
    refine ⟨σ₅, 1 + (t₁ + (1 + (t₂ + 1))),
      .seq (.instr _ _) (.seq hex₁ (.seq (.instr _ _) (.seq hex₂ (by
        simp only [hm, ↓reduceIte]; exact .instr _ _)))),
      by omega, hnm₄.trans hnm₂, hkm₄.trans hkm₂, hkr₄.trans hkr₂,
      fun r h0 h1 h2 hr => by
        simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hr]
        exact hfr_4 r h0 h1 h2, ?_⟩
    simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, NBinOp.eval_eq,
      hs0_4, hs1_4', UpdFwdRule.evalPred, hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hA : ∀ p ∈ rule.eqPairs, d p.1 = d p.2
    · rw [ite_eq_left hA]
      by_cases hB : ∀ p ∈ rule.ineqChecks, ∀ hc : p.2 ∈ Voc.consts, d p.1 ≤ db.constVal p.2 hc
      · rw [ite_eq_left hB]; exact ⟨fun _ => ⟨hA, hB⟩, fun _ => Nat.one_ne_zero⟩
      · rw [ite_eq_right hB]; exact ⟨fun h => absurd rfl h, fun h => absurd h.2 hB⟩
    · rw [ite_eq_right hA]; exact ⟨fun h => by simp at h, fun h => absurd h.1 hA⟩
  | false =>
    by_cases hA : ∀ p ∈ rule.eqPairs, d p.1 = d p.2
    · have hs0_nz : σ₄.nReg s0 ≠ 0 := by rw [hs0_4, ite_eq_left (decide_eq_true hA)]; omega
      let σ₅ := (URAMInstr.nCopy res s1).step ops σ₄
      refine ⟨σ₅, 1 + (t₁ + (1 + (t₂ + (1 + 1)))),
        .seq (.instr _ _) (.seq hex₁ (.seq (.instr _ _) (.seq hex₂ (by
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact .ifnz_true hs0_nz (.instr _ _))))),
        by omega, hnm₄.trans hnm₂, hkm₄.trans hkm₂, hkr₄.trans hkr₂,
        fun r h0 h1 h2 hr => by
          simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hr]
          exact hfr_4 r h0 h1 h2, ?_⟩
      simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hs1_4',
        UpdFwdRule.evalPred, hm, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hB : ∀ p ∈ rule.ineqChecks, ∀ hc : p.2 ∈ Voc.consts, d p.1 ≤ db.constVal p.2 hc
      · rw [ite_eq_left hB]; exact ⟨fun _ => Or.inr hB, fun _ => Nat.one_ne_zero⟩
      · rw [ite_eq_right hB]
        exact ⟨fun h => absurd rfl h, fun h => h.elim (absurd hA) (fun hb => absurd hb hB)⟩
    · have hs0_z : σ₄.nReg s0 = 0 := by
        rw [hs0_4, ite_eq_right (fun h => hA (of_decide_eq_true h))]
      let σ₅ := (URAMInstr.nConst res 1).step ops σ₄
      refine ⟨σ₅, 1 + (t₁ + (1 + (t₂ + (1 + 1)))),
        .seq (.instr _ _) (.seq hex₁ (.seq (.instr _ _) (.seq hex₂ (by
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact .ifnz_false hs0_z (.instr _ _))))),
        by omega, hnm₄.trans hnm₂, hkm₄.trans hkm₂, hkr₄.trans hkr₂,
        fun r h0 h1 h2 hr => by
          simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hr]
          exact hfr_4 r h0 h1 h2, ?_⟩
      simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self,
        UpdFwdRule.evalPred, hm, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨fun _ => Or.inl hA, fun _ => Nat.one_ne_zero⟩

/-- Copy outer update inputs (`nReg 0` = kind, `nReg (2 + j)` = tuple args, `kReg 0` = weight)
into shifted inner update registers `(ik + sh, ir + sh, iargs j + sh, ikreg + sh)` so that
`shiftedView sh shiftB` equals `loadDbUpdate` for `dstRel`. -/
@[expose] public noncomputable def loadUpdIntoProg (L' : VocLayout Voc') {maxRelAr' : ℕ}
    (hmax' : ∀ r ∈ Voc'.rels, arity' r ≤ maxRelAr')
    (r' : R') (hr' : r' ∈ Voc'.rels)
    (ik ir : ℕ) (iargs : Fin maxRelAr' → ℕ) (ikreg sh : ℕ) : URAMStmt :=
  let argRegs : List ℕ :=
    ((List.finRange (arity' r')).map fun j =>
      iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩).dedup
  let writeArgs : URAMStmt := URAMStmt.seqList (argRegs.map fun reg =>
    if h : ∃ j : Fin (arity' r'), iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
      .instr (.nCopy (reg + sh) (2 + (Classical.choose h).val))
    else .skip)
  URAMStmt.seqList [
    writeArgs,
    .instr (.nCopy (ik + sh) 0),
    .instr (.nConst (ir + sh) (L'.rels.idxOf r')),
    .instr (.kCopy (ikreg + sh) 0)
  ]

public theorem loadUpdIntoProg_valid (ops : URAMOps K) (L' : VocLayout Voc') {maxRelAr' : ℕ}
    (hmax' : ∀ r ∈ Voc'.rels, arity' r ≤ maxRelAr') (r' : R') (hr' : r' ∈ Voc'.rels)
    (ik ir : ℕ) (iargs : Fin maxRelAr' → ℕ) (ikreg sh : ℕ) :
    (loadUpdIntoProg L' hmax' r' hr' ik ir iargs ikreg sh).Valid ops :=
  ⟨URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨reg, _, rfl⟩
      split_ifs <;> trivial,
    trivial, trivial, trivial⟩

public theorem loadUpdIntoProg_exec (ops : URAMOps K) (L' : VocLayout Voc') {maxRelAr' : ℕ}
    (hmax' : ∀ r ∈ Voc'.rels, arity' r ≤ maxRelAr') (r' : R') (hr' : r' ∈ Voc'.rels)
    (ik ir : ℕ) (iargs : Fin maxRelAr' → ℕ) (ikreg pad sh shiftB : ℕ)
    (hik : pad ≤ ik) (hir : pad ≤ ir) (hiargs : ∀ j, pad ≤ iargs j) (hikreg : pad ≤ ikreg)
    (har_pad : 2 + arity' r' ≤ pad)
    (u' : Database.Update K Voc') (σ : URAMState K)
    (hu' : match u' with
      | .insert s _ t k => s = r' ∧ σ.nReg 0 = 1 ∧ σ.kReg 0 = k ∧
          ∀ j : Fin (arity' s), σ.nReg (2 + j.val) = (t j).val
      | .delete s _ t => s = r' ∧ σ.nReg 0 = 0 ∧ σ.kReg 0 = 0 ∧
          ∀ j : Fin (arity' s), σ.nReg (2 + j.val) = (t j).val) :
    ∃ σ' t,
      URAMExec ops (loadUpdIntoProg L' hmax' r' hr' ik ir iargs ikreg sh) σ σ' t ∧
      t ≤ arity' r' + 4 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      (∀ r < pad + sh, σ'.nReg r = σ.nReg r ∧ σ'.kReg r = σ.kReg r) ∧
      σ'.shiftedView sh shiftB =
        loadDbUpdate L' hmax' ik ir iargs ikreg u' (σ.shiftedView sh shiftB) := by
  classical
  let argRegs : List ℕ :=
    ((List.finRange (arity' r')).map fun j =>
      iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩).dedup
  have harg_ge : ∀ reg ∈ argRegs, pad ≤ reg := by
    intro reg hreg
    rcases List.mem_map.mp (List.mem_dedup.mp hreg) with ⟨j, _, rfl⟩
    exact hiargs _
  have hloop : ∀ (rs : List ℕ), rs.Nodup → (∀ reg ∈ rs, pad ≤ reg) →
      ∀ (t_vec : Fin (arity' r') → ℕ+) (τ : URAMState K),
      (∀ j : Fin (arity' r'), τ.nReg (2 + j.val) = (t_vec j).val) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (rs.map fun reg =>
          if h : ∃ j : Fin (arity' r'),
              iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
            .instr (.nCopy (reg + sh) (2 + (Classical.choose h).val))
          else .skip)) τ τ' t ∧
        t ≤ rs.length ∧ τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ r, (∀ reg ∈ rs, r ≠ reg + sh) → τ'.nReg r = τ.nReg r) ∧
        (∀ reg ∈ rs, ∀ h : ∃ j : Fin (arity' r'),
            iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg,
          τ'.nReg (reg + sh) = (t_vec (Classical.choose h)).val) := by
    intro rs; induction rs with
    | nil =>
      intro _ _ _ τ _
      exact ⟨τ, 0, .skip τ, by simp, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
    | cons reg rest ih =>
      intro hnd hge t_vec τ hta
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      have hreg_ge : pad ≤ reg := hge reg List.mem_cons_self
      have hstep : ∃ τ₁ t₁,
          URAMExec ops (if h : ∃ j : Fin (arity' r'),
              iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
            .instr (.nCopy (reg + sh) (2 + (Classical.choose h).val)) else .skip) τ τ₁ t₁ ∧
          t₁ ≤ 1 ∧ τ₁.nMem = τ.nMem ∧ τ₁.kMem = τ.kMem ∧ τ₁.kReg = τ.kReg ∧
          (∀ r, r ≠ reg + sh → τ₁.nReg r = τ.nReg r) ∧
          (∀ h : ∃ j : Fin (arity' r'),
              iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg,
            τ₁.nReg (reg + sh) = (t_vec (Classical.choose h)).val) := by
        by_cases h : ∃ j : Fin (arity' r'),
            iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg
        · let τ₁ := (URAMInstr.nCopy (reg + sh) (2 + (Classical.choose h).val)).step ops τ
          refine ⟨τ₁, 1, by simp only [h, ↓reduceDIte]; exact .instr _ _, le_rfl, rfl, rfl, rfl,
            fun r hr => by simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne hr],
            fun h' => by
              simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hta (Classical.choose h)]⟩
        · refine ⟨τ, 0, by simp only [h, ↓reduceDIte]; exact .skip τ, Nat.zero_le 1, rfl, rfl, rfl,
            fun _ _ => rfl, fun h' => absurd h' h⟩
      rcases hstep with ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hfr₁, hreg₁⟩
      have hta₁ : ∀ j : Fin (arity' r'), τ₁.nReg (2 + j.val) = (t_vec j).val := fun j => by
        rw [hfr₁ _ (by have := j.isLt; omega)]; exact hta j
      cases rest with
      | nil =>
        refine ⟨τ₁, t₁, hex₁, by simpa using ht₁, hnm₁, hkm₁, hkr₁,
          fun r hr => hfr₁ r (hr reg List.mem_cons_self),
          fun reg' hmem => by
            simp only [List.mem_singleton] at hmem; subst hmem; exact hreg₁⟩
      | cons reg₂ rs' =>
        rcases ih hnd' (fun x hx => hge x (List.mem_cons_of_mem _ hx)) t_vec τ₁ hta₁ with
          ⟨τ', t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hfr₂, hreg₂⟩
        refine ⟨τ', t₁ + t₂, .seq hex₁ hex₂, by simp only [List.length_cons] at ht₂ ⊢; omega,
          hnm₂.trans hnm₁, hkm₂.trans hkm₁, hkr₂.trans hkr₁,
          fun r hr => (hfr₂ r fun x hx => hr x (List.mem_cons_of_mem _ hx)).trans
            (hfr₁ r (hr reg List.mem_cons_self)),
          fun reg' hmem h => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [hfr₂ _ fun x hx heq => hnot (by
            have : reg' = x := by omega
            rwa [this])]
          exact hreg₁ h
        · exact hreg₂ reg' hrest h
  have hlen_argRegs : argRegs.length ≤ arity' r' :=
    le_trans (List.Sublist.length_le (List.dedup_sublist _)) (by simp)
  have finish : ∀ (t_vec : Fin (arity' r') → ℕ+) (kindVal : ℕ) (kVal : K),
      σ.nReg 0 = kindVal → σ.kReg 0 = kVal →
      (∀ j : Fin (arity' r'), σ.nReg (2 + j.val) = (t_vec j).val) →
      ∃ σ' t,
        URAMExec ops (loadUpdIntoProg L' hmax' r' hr' ik ir iargs ikreg sh) σ σ' t ∧
        t ≤ arity' r' + 4 ∧ σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
        (∀ r < pad + sh, σ'.nReg r = σ.nReg r ∧ σ'.kReg r = σ.kReg r) ∧
        σ'.shiftedView sh shiftB =
          ((({ σ.shiftedView sh shiftB with
            nReg := fun reg =>
              if h : ∃ j : Fin (arity' r'),
                  iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
                (t_vec (Classical.choose h)).val
              else (σ.shiftedView sh shiftB).nReg reg }).setNReg ik kindVal).setNReg ir
            (L'.rels.idxOf r')).setKReg ikreg kVal := by
    intro t_vec kindVal kVal hk0 hkv0 hta
    rcases hloop argRegs (List.nodup_dedup _) harg_ge t_vec σ hta with
      ⟨σ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hfr₁, hreg₁⟩
    let σ₂ := (URAMInstr.nCopy (ik + sh) 0).step ops σ₁
    let σ₃ := (URAMInstr.nConst (ir + sh) (L'.rels.idxOf r')).step ops σ₂
    let σ₄ := (URAMInstr.kCopy (ikreg + sh) 0).step ops σ₃
    have h0_eq : σ₁.nReg 0 = kindVal := by
      rw [hfr₁ 0 fun reg hreg => by have := harg_ge reg hreg; omega]; exact hk0
    refine ⟨σ₄, t₁ + (1 + (1 + 1)),
      .seq hex₁ (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))),
      by omega, hnm₁, hkm₁, fun r hr => ⟨?_, ?_⟩, ?_⟩
    · simp only [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (show r ≠ ir + sh by omega),
        Function.update_of_ne (show r ≠ ik + sh by omega)]
      exact hfr₁ r fun reg hreg => by have := harg_ge reg hreg; omega
    · simp only [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (show r ≠ ikreg + sh by omega), hkr₁]
    · ext reg
      · simp only [URAMState.shiftedView_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, Function.update_apply, h0_eq]
        by_cases h1 : reg = ir
        · subst h1; simp
        · have h1' : reg + sh ≠ ir + sh := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases h2 : reg = ik
          · subst h2; simp
          · have h2' : reg + sh ≠ ik + sh := by omega
            simp only [h2, h2', ↓reduceIte]
            by_cases h3 : ∃ j : Fin (arity' r'),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg
            · simp only [h3, ↓reduceDIte]
              have hmem : reg ∈ argRegs := by
                rcases h3 with ⟨j, rfl⟩
                exact List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              exact hreg₁ reg hmem h3
            · simp only [h3, ↓reduceDIte]
              exact hfr₁ (reg + sh) fun reg' hreg' heq => h3 (by
                have hreq : reg = reg' := by omega
                rw [hreq]
                rcases List.mem_map.mp (List.mem_dedup.mp hreg') with ⟨j, _, hj⟩
                exact ⟨j, hj⟩)
      · simp only [URAMState.shiftedView_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, Function.update_apply, hkr₁]
        by_cases h1 : reg = ikreg <;> simp [h1, hkv0]
      · simp [URAMState.shiftedView_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, hnm₁]
      · simp [URAMState.shiftedView_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setKReg_eq, hkm₁]
  cases u' with
  | insert s hs t_vec k =>
    rcases hu' with ⟨rfl, hk0, hkv0, hta⟩
    exact finish t_vec 1 k hk0 hkv0 hta
  | delete s hs t_vec =>
    rcases hu' with ⟨rfl, hk0, hkv0, hta⟩
    exact finish t_vec 0 0 hk0 hkv0 hta

end DynCombinators

end

end Papers.arxiv_2310_04118
