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

public import Papers.arxiv_2310_04118.QHierarchicalLowerReduce
public import Papers.arxiv_2310_04118.QHierarchicalCombine
public import Papers.arxiv_2310_04118.FreeConnexLowerBase

import Mathlib.Tactic.Linarith

/-!
# OMv Reduction Infrastructure for Non-q-Hierarchical CQs

Provides the reusable shifted update loader (`loadUpdIntoProg_exec_uncond`), combinatorial witness
extraction for non-q-hierarchical CQs (`extract_non_qh_witness`), and the OMv database encoding
with Boolean answer characterizations for both Case 1 (non-hierarchical) and Case 2 (hierarchical
non-q-hierarchical). The `URAM` preprocessing and update gadgets live in
`QHierarchicalLowerOMvProg.lean`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Unconditional Shifted Update Loader -/

/-- Execute `loadUpdIntoProg` with arbitrary inner register indices `(ik, ir, iargs, ikreg)`
provided the shift `sh` lies strictly above the outer update registers (`2 + arity' r' ≤ sh`). -/
public theorem loadUpdIntoProg_exec_uncond {K R' C' : Type*} [CommSemiring K] {arity' : R' → ℕ}
    [DecidableEq R'] [DecidableEq C'] {Voc' : Vocab arity' C'}
    (ops : URAMOps K) (L' : VocLayout Voc') {maxRelAr' : ℕ}
    (hmax' : ∀ r ∈ Voc'.rels, arity' r ≤ maxRelAr') (r' : R') (hr' : r' ∈ Voc'.rels)
    (ik ir : ℕ) (iargs : Fin maxRelAr' → ℕ) (ikreg sh shiftB : ℕ)
    (har_sh : 2 + arity' r' ≤ sh) (hk_sh : 0 < sh)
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
      (∀ r < sh, σ'.nReg r = σ.nReg r ∧ σ'.kReg r = σ.kReg r) ∧
      σ'.shiftedView sh shiftB =
        loadDbUpdate L' hmax' ik ir iargs ikreg u' (σ.shiftedView sh shiftB) := by
  classical
  let argRegs : List ℕ :=
    ((List.finRange (arity' r')).map fun j =>
      iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩).dedup
  have hloop : ∀ (rs : List ℕ), rs.Nodup →
      ∀ (t_vec : Fin (arity' r') → ℕ+) (τ : URAMState K),
      (∀ j : Fin (arity' r'), τ.nReg (2 + j.val) = (t_vec j).val) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (rs.map fun reg =>
          if h : ∃ j : Fin (arity' r'),
              iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
            .instr (.nCopy (reg + sh) (2 + (Classical.choose h).val))
          else .skip)) τ τ' t ∧
        t ≤ rs.length + 1 ∧
        τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧ τ'.kReg = τ.kReg ∧
        (∀ r < sh, τ'.nReg r = τ.nReg r) ∧
        (∀ reg, τ'.nReg (reg + sh) =
          if reg ∈ rs then
            if h : ∃ j : Fin (arity' r'),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg then
              (t_vec (Classical.choose h)).val
            else τ.nReg (reg + sh)
          else τ.nReg (reg + sh)) := by
    intro rs
    induction rs with
    | nil =>
      intro _ _ τ _
      exact ⟨τ, 0, .skip τ, by omega, rfl, rfl, rfl, fun _ _ => rfl, fun _ => by simp⟩
    | cons a rest ih =>
      intro hnd t_vec τ hτ
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_r⟩
      have hstep : ∃ τ₁ t₁,
          URAMExec ops (if h : ∃ j : Fin (arity' r'),
              iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = a then
            .instr (.nCopy (a + sh) (2 + (Classical.choose h).val)) else .skip) τ τ₁ t₁ ∧
          t₁ ≤ 1 ∧ τ₁.nMem = τ.nMem ∧ τ₁.kMem = τ.kMem ∧ τ₁.kReg = τ.kReg ∧
          (∀ r < sh, τ₁.nReg r = τ.nReg r) ∧
          (∀ reg, τ₁.nReg (reg + sh) =
            if reg = a then
              if h : ∃ j : Fin (arity' r'),
                  iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = a then
                (t_vec (Classical.choose h)).val
              else τ.nReg (reg + sh)
            else τ.nReg (reg + sh)) := by
        by_cases ha : ∃ j : Fin (arity' r'),
            iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = a
        · simp only [ha, ↓reduceDIte]
          let τ₁ := (URAMInstr.nCopy (a + sh) (2 + (Classical.choose ha).val)).step ops τ
          refine ⟨τ₁, 1, .instr _ _, le_rfl, rfl, rfl, rfl, fun r hr => ?_, fun reg => ?_⟩
          · simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : r ≠ a + sh)]
          · by_cases hreg : reg = a
            · subst hreg
              simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hτ (Classical.choose ha)]
            · simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hreg]
        · simp only [ha, ↓reduceDIte]
          exact ⟨τ, 0, .skip τ, Nat.zero_le 1, rfl, rfl, rfl, fun _ _ => rfl,
            fun reg => by split_ifs <;> rfl⟩
      rcases hstep with ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hlo₁, hhi₁⟩
      have hτ₁ : ∀ j : Fin (arity' r'), τ₁.nReg (2 + j.val) = (t_vec j).val := fun j =>
        (hlo₁ (2 + j.val) (by have := j.isLt; omega)).trans (hτ j)
      rcases ih hnd_r t_vec τ₁ hτ₁ with ⟨τ₂, t₂, hex₂, ht₂, hnm₂, hkm₂, hkr₂, hlo₂, hhi₂⟩
      have hseq : URAMExec ops (URAMStmt.seqList ((a :: rest).map fun reg =>
          if h : ∃ j : Fin (arity' r'), iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' r' hr')⟩ = reg
          then .instr (.nCopy (reg + sh) (2 + (Classical.choose h).val)) else .skip))
          τ τ₂ (t₁ + t₂) := by
        cases rest with
        | nil =>
          simp only [List.map_nil, URAMStmt.seqList_nil] at hex₂
          cases hex₂
          simpa using hex₁
        | cons b bs =>
          simpa  using URAMExec.seq hex₁ hex₂
      refine ⟨τ₂, t₁ + t₂, hseq, by simp; omega, hnm₂.trans hnm₁, hkm₂.trans hkm₁,
        hkr₂.trans hkr₁, fun r hr => (hlo₂ r hr).trans (hlo₁ r hr), fun reg => ?_⟩
      rw [hhi₂ reg]
      by_cases hmem : reg ∈ rest
      · have hne : reg ≠ a := fun h => hnotmem (h ▸ hmem)
        simp only [hmem, List.mem_cons_of_mem a hmem, ↓reduceIte]
        split_ifs
        · rfl
        · rw [hhi₁ reg, ite_eq_right hne]
      · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
        rw [hhi₁ reg]
        by_cases hre : reg = a
        · subst hre; simp
        · simp [hre]
  have hlen : argRegs.length ≤ arity' r' :=
    (List.Sublist.length_le (List.dedup_sublist _)).trans (by simp)
  cases u' with
  | insert s hs t_vec k =>
    rcases hu' with ⟨rfl, h0, hk0, hargs⟩
    rcases hloop argRegs (List.nodup_dedup _) t_vec σ hargs with
      ⟨σ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hlo₁, hhi₁⟩
    let σ₂ := (URAMInstr.nCopy (ik + sh) 0).step ops σ₁
    let σ₃ := (URAMInstr.nConst (ir + sh) (L'.rels.idxOf s)).step ops σ₂
    let σ₄ := (URAMInstr.kCopy (ikreg + sh) 0).step ops σ₃
    have hfull : URAMExec ops (loadUpdIntoProg L' hmax' s hr' ik ir iargs ikreg sh) σ σ₄
        (t₁ + (1 + (1 + 1))) :=
      .seq hex₁ (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
    refine ⟨σ₄, _, hfull, by omega, hnm₁, hkm₁, fun r hr => ⟨?_, ?_⟩, ?_⟩
    · simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (by omega : r ≠ ir + sh),
        Function.update_of_ne (by omega : r ≠ ik + sh), hlo₁ r hr]
    · simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (by omega : r ≠ ikreg + sh), hkr₁]
    · ext reg
      · simp only [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, Function.update_apply]
        by_cases h1 : reg = ir
        · subst h1; simp
        · have h1' : reg + sh ≠ ir + sh := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases h2 : reg = ik
          · subst h2; simp [hlo₁ 0 hk_sh, h0]
          · have h2' : reg + sh ≠ ik + sh := by omega
            simp only [h2, h2', ↓reduceIte]
            rw [hhi₁ reg]
            by_cases hex : ∃ j : Fin (arity' s),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hr')⟩ = reg
            · rcases hex with ⟨j, hj⟩
              have hmem : reg ∈ argRegs :=
                List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange _, hj⟩)
              simp [hmem, show ∃ j : Fin (arity' s),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hr')⟩ = reg from ⟨j, hj⟩]
            · simp [hex]
      · simp only [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, Function.update_apply, hkr₁]
        by_cases h1 : reg = ikreg
        · subst h1; simp [hk0]
        · simp [h1]
      · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, hnm₁]
      · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, hkm₁]
  | delete s hs t_vec =>
    rcases hu' with ⟨rfl, h0, hk0, hargs⟩
    rcases hloop argRegs (List.nodup_dedup _) t_vec σ hargs with
      ⟨σ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hlo₁, hhi₁⟩
    let σ₂ := (URAMInstr.nCopy (ik + sh) 0).step ops σ₁
    let σ₃ := (URAMInstr.nConst (ir + sh) (L'.rels.idxOf s)).step ops σ₂
    let σ₄ := (URAMInstr.kCopy (ikreg + sh) 0).step ops σ₃
    have hfull : URAMExec ops (loadUpdIntoProg L' hmax' s hr' ik ir iargs ikreg sh) σ σ₄
        (t₁ + (1 + (1 + 1))) :=
      .seq hex₁ (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
    refine ⟨σ₄, _, hfull, by omega, hnm₁, hkm₁, fun r hr => ⟨?_, ?_⟩, ?_⟩
    · simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (by omega : r ≠ ir + sh),
        Function.update_of_ne (by omega : r ≠ ik + sh), hlo₁ r hr]
    · simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        Function.update_of_ne (by omega : r ≠ ikreg + sh), hkr₁]
    · ext reg
      · simp only [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, Function.update_apply]
        by_cases h1 : reg = ir
        · subst h1; simp
        · have h1' : reg + sh ≠ ir + sh := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases h2 : reg = ik
          · subst h2; simp [hlo₁ 0 hk_sh, h0]
          · have h2' : reg + sh ≠ ik + sh := by omega
            simp only [h2, h2', ↓reduceIte]
            rw [hhi₁ reg]
            by_cases hex : ∃ j : Fin (arity' s),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hr')⟩ = reg
            · rcases hex with ⟨j, hj⟩
              have hmem : reg ∈ argRegs :=
                List.mem_dedup.mpr (List.mem_map.mpr ⟨j, List.mem_finRange _, hj⟩)
              simp [hmem, show ∃ j : Fin (arity' s),
                iargs ⟨j.val, lt_of_lt_of_le j.isLt (hmax' s hr')⟩ = reg from ⟨j, hj⟩]
            · simp [hex]
      · simp only [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, Function.update_apply, hkr₁]
        by_cases h1 : reg = ikreg
        · subst h1; simp [hk0]
        · simp [h1]
      · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, hnm₁]
      · simp [URAMState.shiftedView_eq, loadDbUpdate_eq, σ₄, σ₃, σ₂, URAMInstr.step_eq,
          URAMState.setNReg_eq, URAMState.setKReg_eq, hkm₁]

/-! ## 2. Combinatorial Witness Extraction for Non-q-Hierarchical CQs -/

private lemma sjf_unique_rel {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc} (hsjf : Q.IsSelfJoinFree)
    {i j : Fin Q.atoms.length} {r : R} {a₁ a₂ : Fin (arity r) → Var}
    (h1 : Q.atoms[i] = .rel r a₁) (h2 : Q.atoms[j] = .rel r a₂) : i = j := by
  by_contra hne
  have haux : ∀ (l : List (CQAtom arity C)),
      (l.filterMap fun a => match a with | .rel s _ => some s | .le _ _ => none).Nodup →
      ∀ (i j : Fin l.length), i ≠ j →
        ∀ (a₁ a₂ : Fin (arity r) → Var), l[i] = .rel r a₁ → l[j] = .rel r a₂ → False := by
    intro l
    induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons hd tl ih =>
      intro hnd i j hij a₁ a₂ hi hj
      cases hd with
      | le _ _ =>
        simp only [List.filterMap_cons] at hnd
        cases i using Fin.cases with
        | zero => simp at hi
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hj
          | succ j' => exact ih hnd i' j' (fun h => hij (congrArg Fin.succ h)) a₁ a₂ hi hj
      | rel s sargs =>
        simp only [List.filterMap_cons, List.nodup_cons] at hnd
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact hij rfl
          | succ j' =>
            change CQAtom.rel s sargs = CQAtom.rel r a₁ at hi; cases hi
            change tl[j'] = CQAtom.rel r a₂ at hj
            exact hnd.1 (List.mem_filterMap.mpr ⟨tl[j'], List.getElem_mem j'.isLt, by rw [hj]⟩)
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            change CQAtom.rel s sargs = CQAtom.rel r a₂ at hj; cases hj
            change tl[i'] = CQAtom.rel r a₁ at hi
            exact hnd.1 (List.mem_filterMap.mpr ⟨tl[i'], List.getElem_mem i'.isLt, by rw [hi]⟩)
          | succ j' => exact ih hnd.2 i' j' (fun h => hij (congrArg Fin.succ h)) a₁ a₂ hi hj
  exact haux Q.atoms hsjf i j hne a₁ a₂ h1 h2

private lemma rel_mem_atom {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc} (hno : Q.HasNoIneq) (i : Fin Q.atoms.length) :
    ∃ (r : R) (_ : r ∈ Voc.rels) (args : Fin (arity r) → Var), Q.atoms[i] = .rel r args := by
  have hmem : Q.atoms[i] ∈ Q.atoms := List.getElem_mem i.isLt
  have hrel := hno _ hmem
  cases h : Q.atoms[i] with
  | le _ _ => rw [h] at hrel; simp [CQAtom.isRel_eq] at hrel
  | rel r args =>
    have hr : r ∈ Voc.rels := by have := Q.atoms_overVoc _ hmem; rwa [h] at this
    exact ⟨r, hr, args, rfl⟩

/-- Every non-q-hierarchical, self-join-free, inequality-free CQ has either:
- **Case 1 (Non-hierarchical)**: variables `x ≠ y` and three distinct relation symbols
  `r_xy, r_x, r_y` containing `{x, y}`, `{x} \ {y}`, and `{y} \ {x}`; or
- **Case 2 (Hierarchical non-q-hierarchical)**: variables `x ≠ y` with `x ∈ freeVars` (at head
  position `k_x`), `y ∉ freeVars`, `relAtomIndices x ⊂ relAtomIndices y`, and two distinct
  relation symbols `r_xy, r_y` containing `{x, y}` and `{y} \ {x}` (and no atom contains `x`
  without `y`). -/
public theorem extract_non_qh_witness {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc}
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree) (hnqh : ¬ Q.IsQHierarchical) :
    (∃ (x y : Var) (r_xy r_x r_y : R)
      (_ : r_xy ∈ Voc.rels) (_ : r_x ∈ Voc.rels) (_ : r_y ∈ Voc.rels)
      (a_xy : Fin (arity r_xy) → Var) (a_x : Fin (arity r_x) → Var) (a_y : Fin (arity r_y) → Var),
      x ≠ y ∧ r_xy ≠ r_x ∧ r_xy ≠ r_y ∧ r_x ≠ r_y ∧
      CQAtom.rel r_xy a_xy ∈ Q.atoms ∧ CQAtom.rel r_x a_x ∈ Q.atoms ∧
      CQAtom.rel r_y a_y ∈ Q.atoms ∧
      (∃ j, a_xy j = x) ∧ (∃ j, a_xy j = y) ∧
      (∃ j, a_x j = x) ∧ (∀ j, a_x j ≠ y) ∧
      (∀ j, a_y j ≠ x) ∧ (∃ j, a_y j = y)) ∨
    (∃ (x y : Var) (k_x : Fin (arity Q.head)) (r_xy r_y : R)
      (_ : r_xy ∈ Voc.rels) (_ : r_y ∈ Voc.rels)
      (a_xy : Fin (arity r_xy) → Var) (a_y : Fin (arity r_y) → Var),
      x ≠ y ∧ Q.headVars k_x = x ∧ y ∉ Q.freeVars ∧ r_xy ≠ r_y ∧
      CQAtom.rel r_xy a_xy ∈ Q.atoms ∧ CQAtom.rel r_y a_y ∈ Q.atoms ∧
      (∃ j, a_xy j = x) ∧ (∃ j, a_xy j = y) ∧
      (∀ j, a_y j ≠ x) ∧ (∃ j, a_y j = y) ∧
      (∀ (r : R) (args : Fin (arity r) → Var),
        CQAtom.rel r args ∈ Q.atoms → (∃ j, args j = x) → ∃ j, args j = y)) := by
  have hmem_var : ∀ (i : Fin Q.atoms.length) (r : R) (args : Fin (arity r) → Var) (v : Var),
      Q.atoms[i] = .rel r args → (i ∈ Q.relAtomIndices v ↔ ∃ j, args j = v) := by
    intro i r args v hg
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hg]
    simp [CQAtom.isRel_eq, CQAtom.vars_eq]
  by_cases hhier : ∀ x y : Var, Q.relAtomIndices x ⊆ Q.relAtomIndices y ∨
      Q.relAtomIndices y ⊆ Q.relAtomIndices x ∨
      Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y)
  · right
    have hnot2 : ¬ ∀ x y : Var, x ∈ Q.freeVars →
        Q.relAtomIndices x ⊂ Q.relAtomIndices y → y ∈ Q.freeVars :=
      fun h2 => hnqh ⟨hhier, h2⟩
    push Not at hnot2
    rcases hnot2 with ⟨x, y, hxfv, hssub, hynfv⟩
    have hxy : x ≠ y := fun h => hynfv (h ▸ hxfv)
    rcases Finset.mem_image.mp hxfv with ⟨k_x, _, hkx⟩
    have hx_ne : (Q.relAtomIndices x).Nonempty := by
      have hxfv' : x ∈ Finset.image Q.headVars Finset.univ := hxfv
      rw [Q.headVars_eq_free] at hxfv'
      have hx_body : x ∈ atomsVars Q.atoms := (Finset.mem_sdiff.mp hxfv').1
      rcases mem_atomsVars_iff.mp hx_body with ⟨a, ha, hxa⟩
      rcases List.getElem_of_mem ha with ⟨idx, hlt, hget⟩
      have hget' : Q.atoms[(⟨idx, hlt⟩ : Fin Q.atoms.length)] = a := hget
      exact ⟨⟨idx, hlt⟩, by
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hget']
        exact ⟨hno a ha, hxa⟩⟩
    rcases hx_ne with ⟨i_xy, hi_xy⟩
    rcases Finset.exists_of_ssubset hssub with ⟨i_y, hi_y, hi_ynx⟩
    rcases rel_mem_atom hno i_xy with ⟨r_xy, hr_xy, a_xy, hget_xy⟩
    rcases rel_mem_atom hno i_y with ⟨r_y, hr_y, a_y, hget_y⟩
    have hne_r : r_xy ≠ r_y := fun h => by
      subst h; exact hi_ynx ((sjf_unique_rel hsjf hget_xy hget_y) ▸ hi_xy)
    refine ⟨x, y, k_x, r_xy, r_y, hr_xy, hr_y, a_xy, a_y, hxy, hkx, hynfv, hne_r,
      hget_xy ▸ List.getElem_mem i_xy.isLt, hget_y ▸ List.getElem_mem i_y.isLt,
      (hmem_var _ _ _ x hget_xy).mp hi_xy, (hmem_var _ _ _ y hget_xy).mp (hssub.1 hi_xy),
      fun j hj => hi_ynx ((hmem_var _ _ _ x hget_y).mpr ⟨j, hj⟩),
      (hmem_var _ _ _ y hget_y).mp hi_y, fun r args ha hax => ?_⟩
    rcases List.getElem_of_mem ha with ⟨idx, hlt, hget⟩
    exact (hmem_var ⟨idx, hlt⟩ r args y hget).mp
      (hssub.1 ((hmem_var ⟨idx, hlt⟩ r args x hget).mpr hax))
  · left
    push Not at hhier
    rcases hhier with ⟨x, y, hnsub1, hnsub2, hndisj⟩
    have hxy : x ≠ y := fun h => hnsub1 (h ▸ Finset.Subset.rfl)
    rcases Finset.not_subset.mp hnsub1 with ⟨i_x, hi_x, hi_xny⟩
    rcases Finset.not_subset.mp hnsub2 with ⟨i_y, hi_y, hi_ynx⟩
    rw [Finset.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨i_xy, hi_xy_x, hi_xy_y⟩
    rcases rel_mem_atom hno i_xy with ⟨r_xy, hr_xy, a_xy, hget_xy⟩
    rcases rel_mem_atom hno i_x with ⟨r_x, hr_x, a_x, hget_x⟩
    rcases rel_mem_atom hno i_y with ⟨r_y, hr_y, a_y, hget_y⟩
    have hne1 : r_xy ≠ r_x := fun h => by
      subst h; exact hi_xny ((sjf_unique_rel hsjf hget_xy hget_x) ▸ hi_xy_y)
    have hne2 : r_xy ≠ r_y := fun h => by
      subst h; exact hi_ynx ((sjf_unique_rel hsjf hget_xy hget_y) ▸ hi_xy_x)
    have hne3 : r_x ≠ r_y := fun h => by
      subst h; exact hi_ynx ((sjf_unique_rel hsjf hget_x hget_y) ▸ hi_x)
    exact ⟨x, y, r_xy, r_x, r_y, hr_xy, hr_x, hr_y, a_xy, a_x, a_y,
      hxy, hne1, hne2, hne3,
      hget_xy ▸ List.getElem_mem i_xy.isLt, hget_x ▸ List.getElem_mem i_x.isLt,
      hget_y ▸ List.getElem_mem i_y.isLt,
      (hmem_var _ _ _ x hget_xy).mp hi_xy_x, (hmem_var _ _ _ y hget_xy).mp hi_xy_y,
      (hmem_var _ _ _ x hget_x).mp hi_x,
      fun j hj => hi_xny ((hmem_var _ _ _ y hget_x).mpr ⟨j, hj⟩),
      fun j hj => hi_ynx ((hmem_var _ _ _ x hget_y).mpr ⟨j, hj⟩),
      (hmem_var _ _ _ y hget_y).mp hi_y⟩

/-! ## 3. OMv Database Encoding and Boolean Answer Characterizations -/

section OMvCore

variable {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Valuation assigning `a` to `x`, `b` to `y`, and `1` to every other variable. -/
@[expose] public def valPair (x y : Var) (a b : ℕ+) : Var → ℕ+ :=
  fun v => if v = x then a else if v = y then b else 1

/-- Tuple induced by `valPair x y a b` on atom argument vector `args`. -/
@[expose] public def mkPairTup {k : ℕ} (x y : Var) (args : Fin k → Var) (a b : ℕ+) : Fin k → ℕ+ :=
  valPair x y a b ∘ args

/-- Find the unique argument vector of relation `r` in a self-join-free CQ `Q`. -/
@[expose] public def findRelArgs (Q : CQ arity C Voc) (r : R) : Option (Fin (arity r) → Var) :=
  Q.atoms.findSome? fun a => match a with
    | .rel s args => if h : s = r then some (finCast (congrArg arity h.symm) args) else none
    | .le _ _ => none

public lemma findRelArgs_eq_some {Q : CQ arity C Voc} (hsjf : Q.IsSelfJoinFree)
    {r : R} {args : Fin (arity r) → Var} (ha : CQAtom.rel r args ∈ Q.atoms) :
    findRelArgs Q r = some args := by
  have hex : ∃ args', findRelArgs Q r = some args' := by
    by_contra hnone
    have hnil : findRelArgs Q r = none := by
      cases h : findRelArgs Q r with
      | none => rfl
      | some a => exact absurd ⟨a, h⟩ hnone
    have h0 := (List.findSome?_eq_none_iff.mp hnil) (.rel r args) ha
    simp at h0
  rcases hex with ⟨args', hsome⟩
  have ha' : CQAtom.rel r args' ∈ Q.atoms := by
    rcases List.exists_of_findSome?_eq_some hsome with ⟨a, haQ, heq⟩
    cases a with
    | le _ _ => simp at heq
    | rel s sargs =>
      by_cases hsr : s = r
      · subst hsr; simp only [↓reduceDIte, Option.some.injEq] at heq
        have : sargs = args' := by funext j; simpa [finCast_apply] using congrFun heq j
        rwa [← this]
      · simp [hsr] at heq
  rcases List.getElem_of_mem ha with ⟨i, hi, hgi⟩
  rcases List.getElem_of_mem ha' with ⟨j, hj, hgj⟩
  have hgi' : Q.atoms[(⟨i, hi⟩ : Fin Q.atoms.length)] = .rel r args := hgi
  have hgj' : Q.atoms[(⟨j, hj⟩ : Fin Q.atoms.length)] = .rel r args' := hgj
  have hij := sjf_unique_rel hsjf hgi' hgj'
  have hrel : (CQAtom.rel (C := C) r args) = CQAtom.rel r args' :=
    hgi'.symm.trans ((congrArg (fun k : Fin Q.atoms.length => Q.atoms[k]) hij).trans hgj')
  cases hrel
  exact hsome

/-- Indicator `Finsupp` over `BoolSemiring` for a list of tuples `ts`. -/
@[expose] public noncomputable def listToRel {k : ℕ} (ts : List (Fin k → ℕ+)) :
    (Fin k → ℕ+) →₀ BoolSemiring := by
  classical
  exact Finsupp.onFinset ts.toFinset (fun d => if d ∈ ts then 1 else 0) (fun d hd => by
    by_contra h
    have hnd : d ∉ ts := fun hm => h (List.mem_toFinset.mpr hm)
    simp [hnd] at hd)

public lemma listToRel_apply {k : ℕ} (ts : List (Fin k → ℕ+)) (d : Fin k → ℕ+) :
    listToRel ts d = if d ∈ ts then 1 else 0 := by
  classical
  simp [listToRel]

private lemma listToRel_support_card_le {k : ℕ} (ts : List (Fin k → ℕ+)) :
    (listToRel ts).support.card ≤ ts.length := by
  classical
  have hsub : (listToRel ts).support ⊆ ts.toFinset := by
    intro d hd
    simp only [Finsupp.mem_support_iff, listToRel_apply] at hd
    by_contra h
    have hnd : d ∉ ts := fun hm => h (List.mem_toFinset.mpr hm)
    simp [hnd] at hd
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le ts)

/-- List of tuples encoded into relation `r` during OMv preprocessing. -/
@[expose] public def omvRelTuples (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) (r : R) : List (Fin (arity r) → ℕ+) :=
  if r ∈ skipRels then []
  else match findRelArgs Q r with
    | none => []
    | some args =>
      let hasX := (List.finRange (arity r)).any fun j => decide (args j = x)
      let hasY := (List.finRange (arity r)).any fun j => decide (args j = y)
      if hasX ∧ hasY then
        (List.finRange n).flatMap fun i =>
          ((List.finRange n).filter fun j => M i j).map fun j =>
            mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
      else if hasX then
        (List.finRange n).map fun i => mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1
      else if hasY then
        (List.finRange n).map fun j => mkPairTup x y args 1 ⟨j.val + 1, Nat.succ_pos _⟩
      else
        [mkPairTup x y args 1 1]

public lemma omvRelTuples_nodup (Q : CQ arity C Voc) (x y : Var) (hxy : x ≠ y)
    (skipRels : List R) {n : ℕ} (M : Fin n → Fin n → Bool) (r : R) :
    (omvRelTuples Q x y skipRels M r).Nodup := by
  dsimp only [omvRelTuples]
  split_ifs with hsk
  · exact List.nodup_nil
  · cases hfind : findRelArgs Q r with
    | none => exact List.nodup_nil
    | some args =>
      dsimp only
      split_ifs with h1 h2 h3
      · rcases List.any_eq_true.mp h1.1 with ⟨jx, _, hjx⟩
        rcases List.any_eq_true.mp h1.2 with ⟨jy, _, hjy⟩
        have hjx' : args jx = x := of_decide_eq_true hjx
        have hjy' : args jy = y := of_decide_eq_true hjy
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => ?_, ?_⟩
        · refine ((List.nodup_finRange n).filter _).map fun j₁ j₂ heq => ?_
          have h := congrFun heq jy
          simp only [mkPairTup, Function.comp_apply, valPair, hjy', Ne.symm hxy, ↓reduceIte] at h
          exact Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega)
        · refine (List.nodup_finRange n).imp fun {i₁ i₂} hne d hd₁ hd₂ => ?_
          rcases List.mem_map.mp hd₁ with ⟨j₁, _, rfl⟩
          rcases List.mem_map.mp hd₂ with ⟨j₂, _, heq⟩
          have h := congrFun heq jx
          simp only [mkPairTup, Function.comp_apply, valPair, hjx', ↓reduceIte] at h
          exact hne (Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega))
      · rcases List.any_eq_true.mp h2 with ⟨jx, _, hjx⟩
        have hjx' : args jx = x := of_decide_eq_true hjx
        refine (List.nodup_finRange n).map fun i₁ i₂ heq => ?_
        have h := congrFun heq jx
        simp only [mkPairTup, Function.comp_apply, valPair, hjx', ↓reduceIte] at h
        exact Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega)
      · rcases List.any_eq_true.mp h3 with ⟨jy, _, hjy⟩
        have hjy' : args jy = y := of_decide_eq_true hjy
        refine (List.nodup_finRange n).map fun j₁ j₂ heq => ?_
        have h := congrFun heq jy
        simp only [mkPairTup, Function.comp_apply, valPair, hjy', Ne.symm hxy, ↓reduceIte] at h
        exact Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega)
      · exact List.nodup_singleton _

public lemma omvRelTuples_length_le (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) (r : R) :
    (omvRelTuples Q x y skipRels M r).length ≤ n * n + 1 := by
  have hn_sq : n ≤ n * n + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      have h1 : k + 1 ≤ (k + 1) * (k + 1) := by simp
      omega
  dsimp only [omvRelTuples]
  split_ifs with hsk
  · simp
  · cases findRelArgs Q r with
    | none => simp
    | some args =>
      dsimp only
      split_ifs
      · rw [List.length_flatMap]
        let f : Fin n → List (Fin (arity r) → ℕ+) := fun i =>
          ((List.finRange n).filter fun j => M i j).map fun j =>
            mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
        have hsum : ∀ l : List (Fin n), (l.map fun i => (f i).length).sum ≤ l.length * n := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 : (f a).length ≤ n := by
              simp only [f, List.length_map]
              exact (List.length_filter_le _ _).trans (by simp)
            have : (rest.length + 1) * n = rest.length * n + n := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
        have := hsum (List.finRange n)
        simp only [List.length_finRange] at this
        exact le_trans this (Nat.le_succ _)
      · simp only [List.length_map, List.length_finRange]; exact hn_sq
      · simp only [List.length_map, List.length_finRange]; exact hn_sq
      · simp

/-- Initial OMv database `db_base` over `BoolSemiring`. -/
@[expose] public noncomputable def omvDb (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) : Database BoolSemiring Voc :=
  { relVal := fun r _ => listToRel (omvRelTuples Q x y skipRels M r)
    constVal := fun _ _ => 1
    constVal_one := rfl }

public lemma omvDb_bounded (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → Bool) :
    Database.ActiveDomainBounded ⟨n, hn⟩ (omvDb Q x y skipRels M) := by
  have hvp : ∀ (a b : ℕ+) (v : Var), a ≤ ⟨n, hn⟩ → b ≤ ⟨n, hn⟩ →
      valPair x y a b v ≤ ⟨n, hn⟩ := by
    intro a b v ha hb
    unfold valPair
    split_ifs
    · exact ha
    · exact hb
    · exact hn
  intro r hr d hd j
  simp only [omvDb, listToRel_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not] at hd
  dsimp only [omvRelTuples] at hd
  split_ifs at hd with hsk
  · cases hd
  · cases hfind : findRelArgs Q r with
    | none => rw [hfind] at hd; cases hd
    | some args =>
      rw [hfind] at hd; dsimp only at hd
      split_ifs at hd
      · rcases List.mem_flatMap.mp hd with ⟨i, _, hj⟩
        rcases List.mem_map.mp hj with ⟨j', _, rfl⟩
        exact hvp _ _ _ (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j'.isLt)
      · rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
        exact hvp _ _ _ (Nat.succ_le_of_lt i.isLt) hn
      · rcases List.mem_map.mp hd with ⟨j', _, rfl⟩
        exact hvp _ _ _ hn (Nat.succ_le_of_lt j'.isLt)
      · simp only [List.mem_singleton] at hd; subst hd
        exact hvp _ _ _ hn hn

public lemma omvDb_size_le (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) :
    (omvDb Q x y skipRels M).size ≤
      (Voc.rels.card * (maxRelAr + 1) + Voc.consts.card) * (n * n + 1) := by
  rw [Database.size_eq]
  have h1 : (Voc.rels.attach.sum fun r =>
      (arity r.1 + 1) * ((omvDb Q x y skipRels M).relVal r.1 r.2).support.card) ≤
      Voc.rels.card * ((maxRelAr + 1) * (n * n + 1)) := by
    calc _ ≤ Voc.rels.attach.sum fun _ => (maxRelAr + 1) * (n * n + 1) := by
            refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul ?_ ?_
            · exact Nat.add_le_add_right (hmax r.1 r.2) 1
            · exact (listToRel_support_card_le _).trans
                (omvRelTuples_length_le Q x y skipRels M r.1)
      _ = Voc.rels.card * ((maxRelAr + 1) * (n * n + 1)) := by simp
  have h2 : Voc.consts.card ≤ Voc.consts.card * (n * n + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : (Voc.rels.card * (maxRelAr + 1) + Voc.consts.card) * (n * n + 1) =
      Voc.rels.card * ((maxRelAr + 1) * (n * n + 1)) + Voc.consts.card * (n * n + 1) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Apply a list of updates in order to a database. -/
@[expose] public noncomputable def applyUpdates (db : Database BoolSemiring Voc)
    (us : List (Database.Update BoolSemiring Voc)) : Database BoolSemiring Voc :=
  us.foldl Database.applyUpdate db

/-- Updates for vector `v : Fin n → Bool` into relation `r_y` (`isIns = true` inserts,
`false` deletes). -/
@[expose] public def vecUpdates {n : ℕ} (r_y : R) (hr_y : r_y ∈ Voc.rels) (y : Var)
    (args_y : Fin (arity r_y) → Var) (v : Fin n → Bool) (isIns : Bool) :
    List (Database.Update BoolSemiring Voc) :=
  ((List.finRange n).filter fun j => v j).map fun j =>
    let tup : Fin (arity r_y) → ℕ+ := fun k =>
      if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1
    if isIns then .insert r_y hr_y tup 1 else .delete r_y hr_y tup

public lemma applyUpdates_vec_ins {n : ℕ} (db : Database BoolSemiring Voc)
    (r_y : R) (hr_y : r_y ∈ Voc.rels) (y : Var) (args_y : Fin (arity r_y) → Var)
    (hempty : db.relVal r_y hr_y = 0) (v : Fin n → Bool) :
    (applyUpdates db (vecUpdates r_y hr_y y args_y v true)).constVal = db.constVal ∧
    (∀ s hs, s ≠ r_y →
      (applyUpdates db (vecUpdates r_y hr_y y args_y v true)).relVal s hs = db.relVal s hs) ∧
    (∀ d, (applyUpdates db (vecUpdates r_y hr_y y args_y v true)).relVal r_y hr_y d =
      if ∃ j : Fin n, v j = true ∧
          d = (fun k => if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1)
      then 1 else 0) := by
  let mkT : Fin n → (Fin (arity r_y) → ℕ+) := fun j k =>
    if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1
  have hfold : ∀ (js : List (Fin n)) (db₀ : Database BoolSemiring Voc),
      let db' := js.foldl (fun acc j => acc.applyUpdate (.insert r_y hr_y (mkT j) 1)) db₀
      db'.constVal = db₀.constVal ∧
      (∀ s hs, s ≠ r_y → db'.relVal s hs = db₀.relVal s hs) ∧
      (∀ d, db'.relVal r_y hr_y d =
        if d ∈ js.map mkT then 1 else db₀.relVal r_y hr_y d) := by
    intro js
    induction js with
    | nil => intro db₀; exact ⟨rfl, fun _ _ _ => rfl, fun _ => by simp⟩
    | cons a rest ih =>
      intro db₀
      rcases ih (db₀.applyUpdate (.insert r_y hr_y (mkT a) 1)) with ⟨hc, hne, hrel⟩
      refine ⟨hc, fun s hs hsr => (hne s hs hsr).trans (by simp [Database.applyUpdate_eq, hsr]),
        fun d => ?_⟩
      rw [List.foldl_cons, hrel d]
      simp only [List.map_cons, List.mem_cons]
      by_cases hmem : d ∈ rest.map mkT
      · simp [hmem]
      · simp only [hmem, or_false, ↓reduceIte, Database.applyUpdate_eq, ↓reduceDIte,
          Finsupp.add_apply, Finsupp.single_apply]
        by_cases hda : mkT a = d
        · rw [ite_eq_left hda.symm, ite_eq_left hda]
          rcases BoolSemiring.eq_zero_or_eq_one (db₀.relVal r_y hr_y d) with h | h
          · rw [h]; exact zero_add 1
          · rw [h]; rfl
        · rw [ite_eq_right (Ne.symm hda), ite_eq_right hda, add_zero]
  have h1 := hfold ((List.finRange n).filter fun j => v j) db
  simp only [applyUpdates, vecUpdates, ↓reduceIte, List.foldl_map]
  refine ⟨h1.1, h1.2.1, fun d => ?_⟩
  rw [h1.2.2 d, hempty]; simp only [Finsupp.zero_apply]
  congr 1; apply propext
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨j, hv, hmk⟩ => ⟨j, hv, hmk.symm⟩, fun ⟨j, hv, hmk⟩ => ⟨j, hv, hmk.symm⟩⟩

public lemma applyUpdates_vec_del_restores {n : ℕ} (db : Database BoolSemiring Voc)
    (r_y : R) (hr_y : r_y ∈ Voc.rels) (y : Var) (args_y : Fin (arity r_y) → Var)
    (hempty : db.relVal r_y hr_y = 0) (v : Fin n → Bool) :
    applyUpdates (applyUpdates db (vecUpdates r_y hr_y y args_y v true))
      (vecUpdates r_y hr_y y args_y v false) = db := by
  let mkT : Fin n → (Fin (arity r_y) → ℕ+) := fun j k =>
    if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1
  have hdel : ∀ (js : List (Fin n)) (db₀ : Database BoolSemiring Voc),
      let db' := js.foldl (fun acc j => acc.applyUpdate (.delete r_y hr_y (mkT j))) db₀
      db'.constVal = db₀.constVal ∧
      (∀ s hs, s ≠ r_y → db'.relVal s hs = db₀.relVal s hs) ∧
      (∀ d, db'.relVal r_y hr_y d =
        if d ∈ js.map mkT then 0 else db₀.relVal r_y hr_y d) := by
    intro js
    induction js with
    | nil => intro db₀; exact ⟨rfl, fun _ _ _ => rfl, fun _ => by simp⟩
    | cons a rest ih =>
      intro db₀
      rcases ih (db₀.applyUpdate (.delete r_y hr_y (mkT a))) with ⟨hc, hne, hrel⟩
      refine ⟨hc, fun s hs hsr => (hne s hs hsr).trans (by simp [Database.applyUpdate_eq, hsr]),
        fun d => ?_⟩
      rw [List.foldl_cons, hrel d]
      simp only [List.map_cons, List.mem_cons]
      by_cases hmem : d ∈ rest.map mkT
      · simp [hmem]
      · simp only [hmem, or_false, ↓reduceIte, Database.applyUpdate_eq, ↓reduceDIte,
          Finsupp.erase_apply]
  have hins := applyUpdates_vec_ins db r_y hr_y y args_y hempty v
  let js := (List.finRange n).filter fun j => v j
  have hd := hdel js (applyUpdates db (vecUpdates r_y hr_y y args_y v true))
  have hrew : applyUpdates (applyUpdates db (vecUpdates r_y hr_y y args_y v true))
      (vecUpdates r_y hr_y y args_y v false) =
      js.foldl (fun acc j => acc.applyUpdate (.delete r_y hr_y (mkT j)))
        (applyUpdates db (vecUpdates r_y hr_y y args_y v true)) := by
    simp [applyUpdates, vecUpdates, js, mkT, List.foldl_map]
  rw [hrew]
  apply Database.ext
  · exact hd.1.trans hins.1
  · funext s hs
    by_cases hsr : s = r_y
    · subst hsr; ext d
      rw [hd.2.2 d]
      by_cases hmem : d ∈ js.map mkT
      · rw [ite_eq_left hmem, hempty]; rfl
      · rw [ite_eq_right hmem, hins.2.2 d, hempty]; simp only [Finsupp.zero_apply]
        have hno : ¬ ∃ j : Fin n, v j = true ∧ d = mkT j := fun ⟨j, hv, hmk⟩ =>
          hmem (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hv⟩, hmk.symm⟩)
        rw [ite_eq_right hno]
    · exact (hd.2.1 s hs hsr).trans (hins.2.1 s hs hsr)

public lemma applyUpdate_del_restores_empty (db : Database BoolSemiring Voc)
    (r : R) (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) (hempty : db.relVal r hr = 0) :
    (db.applyUpdate (.insert r hr t 1)).applyUpdate (.delete r hr t) = db := by
  apply Database.ext
  · rfl
  · funext s hs
    by_cases hsr : s = r
    · subst hsr; ext d
      simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.erase_apply,
        Finsupp.single_apply, hempty, Finsupp.zero_apply, zero_add]
      by_cases hdt : d = t
      · rw [ite_eq_left hdt]
      · rw [ite_eq_right hdt, ite_eq_right (Ne.symm hdt)]
    · simp [Database.applyUpdate_eq, hsr]

/-- Helper: active-domain bound is preserved by any bounded update. -/
public lemma activeDomainBounded_applyUpdate (M : ℕ+) {db : Database BoolSemiring Voc}
    (hB : Database.ActiveDomainBounded M db) {u : Database.Update BoolSemiring Voc}
    (hBu : u.Bounded M) : Database.ActiveDomainBounded M (db.applyUpdate u) := by
  cases u with
  | insert r₀ hr₀ t₀ k =>
    intro r hr d hd j
    simp only [Database.applyUpdate_eq] at hd
    by_cases hrr : r = r₀
    · subst hrr
      simp only [↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply] at hd
      by_cases htd : t₀ = d
      · subst htd; exact hBu j
      · rw [ite_eq_right htd, add_zero] at hd; exact hB r hr d hd j
    · simp only [hrr, ↓reduceDIte] at hd; exact hB r hr d hd j
  | delete r₀ hr₀ t₀ =>
    intro r hr d hd j
    simp only [Database.applyUpdate_eq] at hd
    by_cases hrr : r = r₀
    · subst hrr
      simp only [↓reduceDIte, Finsupp.erase_apply] at hd
      split_ifs at hd with hdt
      · exact absurd rfl hd
      · exact hB r hr d hd j
    · simp only [hrr, ↓reduceDIte] at hd; exact hB r hr d hd j

/-- Case 1 (non-hierarchical) answer nonemptiness characterization: inserting `i₀` into `r_x` and
`v` into `r_y` makes `Q.ansEnum` nonempty iff `(M v)_{i₀} = true`. -/
public theorem omv_case1_ansEnum_nonempty_iff {n : ℕ} (M : Fin n → Fin n → Bool)
    (v : Fin n → Bool) (i₀ : Fin n)
    (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (x y : Var) (hxy : x ≠ y)
    (r_xy r_x r_y : R) (hr_xy : r_xy ∈ Voc.rels) (hr_x : r_x ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels)
    (h12 : r_xy ≠ r_x) (h13 : r_xy ≠ r_y) (h23 : r_x ≠ r_y)
    (a_xy : Fin (arity r_xy) → Var) (a_x : Fin (arity r_x) → Var) (a_y : Fin (arity r_y) → Var)
    (ha_xy : CQAtom.rel r_xy a_xy ∈ Q.atoms) (ha_x : CQAtom.rel r_x a_x ∈ Q.atoms)
    (ha_y : CQAtom.rel r_y a_y ∈ Q.atoms)
    (hxy_x : ∃ j, a_xy j = x) (hxy_y : ∃ j, a_xy j = y)
    (hx_x : ∃ j, a_x j = x) (hx_ny : ∀ j, a_x j ≠ y)
    (hy_nx : ∀ j, a_y j ≠ x) (hy_y : ∃ j, a_y j = y) :
    let db0 := omvDb Q x y [r_x, r_y] M
    let dbY := applyUpdates db0 (vecUpdates r_y hr_y y a_y v true)
    let tx : Fin (arity r_x) → ℕ+ := fun k =>
      if a_x k = x then ⟨i₀.val + 1, Nat.succ_pos _⟩ else 1
    let dbXY := dbY.applyUpdate (.insert r_x hr_x tx 1)
    (∃ p, p ∈ Q.ansEnum dbXY) ↔ ∃ j : Fin n, M i₀ j = true ∧ v j = true := by
  intro db0 dbY tx dbXY
  have hempty_y : db0.relVal r_y hr_y = 0 := by
    ext d; simp [db0, omvDb, omvRelTuples, listToRel_apply]
  have hempty_x : db0.relVal r_x hr_x = 0 := by
    ext d; simp [db0, omvDb, omvRelTuples, listToRel_apply]
  have hY := applyUpdates_vec_ins db0 r_y hr_y y a_y hempty_y v
  constructor
  · rintro ⟨⟨d, w⟩, hmem⟩
    rcases (cq_ansEnum_iff_exists_val Q hno dbXY d w).mp hmem with ⟨_, ν, _, hall⟩
    -- From `r_x`: `ν x = i₀ + 1`
    have hrx1 := hall r_x a_x hr_x ha_x
    simp only [dbXY, Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply,
      Finsupp.single_apply] at hrx1
    rw [hY.2.1 r_x hr_x h23, hempty_x] at hrx1
    simp only [Finsupp.zero_apply, zero_add] at hrx1
    have htx_eq : tx = (fun k => ν (a_x k)) := by
      by_contra hne; rw [ite_eq_right hne] at hrx1; exact zero_ne_one hrx1
    rcases hx_x with ⟨kx, hkx⟩
    have hνx : ν x = ⟨i₀.val + 1, Nat.succ_pos _⟩ := by
      have := congrFun htx_eq.symm kx; simpa [tx, hkx] using this
    -- From `r_y`: `∃ j, v j = true ∧ ν y = j + 1`
    have hry1 := hall r_y a_y hr_y ha_y
    simp only [dbXY, Database.applyUpdate_eq, Ne.symm h23, ↓reduceDIte] at hry1
    rw [hY.2.2] at hry1
    have hexY : ∃ j : Fin n, v j = true ∧
        (fun k => ν (a_y k)) = (fun k => if a_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1) := by
      by_contra hnoY; rw [ite_eq_right hnoY] at hry1; exact zero_ne_one hry1
    rcases hexY with ⟨j, hvj, hty_eq⟩
    rcases hy_y with ⟨ky, hky⟩
    have hνy : ν y = ⟨j.val + 1, Nat.succ_pos _⟩ := by
      have := congrFun hty_eq ky; simpa [hky] using this
    -- From `r_xy`: `M i₀ j = true`
    have hrxy1 := hall r_xy a_xy hr_xy ha_xy
    simp only [dbXY, Database.applyUpdate_eq, h12, ↓reduceDIte] at hrxy1
    rw [hY.2.1 r_xy hr_xy h13] at hrxy1
    simp only [db0, omvDb, listToRel_apply] at hrxy1
    have hmem_xy : (fun k => ν (a_xy k)) ∈ omvRelTuples Q x y [r_x, r_y] M r_xy := by
      by_contra hnm; rw [ite_eq_right hnm] at hrxy1; exact zero_ne_one hrxy1
    dsimp only [omvRelTuples] at hmem_xy
    have hnsk : r_xy ∉ [r_x, r_y] := by simp [h12, h13]
    rw [ite_eq_right hnsk, findRelArgs_eq_some hsjf ha_xy] at hmem_xy
    dsimp only at hmem_xy
    have hhasX : ((List.finRange (arity r_xy)).any fun k => decide (a_xy k = x)) = true :=
      List.any_eq_true.mpr (let ⟨k, hk⟩ := hxy_x; ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
    have hhasY : ((List.finRange (arity r_xy)).any fun k => decide (a_xy k = y)) = true :=
      List.any_eq_true.mpr (let ⟨k, hk⟩ := hxy_y; ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
    rw [ite_eq_left ⟨hhasX, hhasY⟩] at hmem_xy
    rcases List.mem_flatMap.mp hmem_xy with ⟨i', _, hmem'⟩
    rcases List.mem_map.mp hmem' with ⟨j', hj'f, heq_tup⟩
    have hMij : M i' j' = true := (List.mem_filter.mp hj'f).2
    rcases hxy_x with ⟨k1, hk1⟩
    rcases hxy_y with ⟨k2, hk2⟩
    have hi_eq : i' = i₀ := by
      have h1 := congrFun heq_tup k1
      simp only [mkPairTup, Function.comp_apply, valPair, hk1, ↓reduceIte, hνx] at h1
      exact Fin.ext (by have := congrArg PNat.val h1; dsimp at this; omega)
    have hj_eq : j' = j := by
      have h2 := congrFun heq_tup k2
      simp only [mkPairTup, Function.comp_apply, valPair, hk2, Ne.symm hxy, ↓reduceIte, hνy] at h2
      exact Fin.ext (by have := congrArg PNat.val h2; dsimp at this; omega)
    exact ⟨j, hi_eq ▸ hj_eq ▸ hMij, hvj⟩
  · rintro ⟨j, hMij, hvj⟩
    let ν := valPair x y ⟨i₀.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
    refine ⟨(fun k => ν (Q.headVars k), 1),
      (cq_ansEnum_iff_exists_val Q hno dbXY _ 1).mpr ⟨rfl, ν, fun _ => rfl, fun r args hr ha => ?_⟩⟩
    by_cases hrx : r = r_x
    · subst hrx
      have hargs : args = a_x := by
        have h1 := findRelArgs_eq_some hsjf ha
        rw [findRelArgs_eq_some hsjf ha_x] at h1; exact Option.some.inj h1.symm
      subst hargs
      simp only [dbXY, Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply,
        Finsupp.single_apply]
      rw [hY.2.1 r hr h23, hempty_x]
      simp only [Finsupp.zero_apply, zero_add]
      have heq : tx = (fun k => ν (args k)) := funext fun k => by
        simp only [tx, ν, valPair]
        by_cases hk : args k = x
        · simp only [hk, ↓reduceIte]
          rfl
        · simp [hk, hx_ny k]
      rw [ite_eq_left heq]
    · by_cases hry : r = r_y
      · subst hry
        have hargs : args = a_y := by
          have h1 := findRelArgs_eq_some hsjf ha
          rw [findRelArgs_eq_some hsjf ha_y] at h1; exact Option.some.inj h1.symm
        subst hargs
        simp only [dbXY, Database.applyUpdate_eq, hrx, ↓reduceDIte]
        rw [hY.2.2]
        refine ite_eq_left ⟨j, hvj, funext fun k => ?_⟩
        simp only [ν, valPair, hy_nx k, ↓reduceIte]
      · simp only [dbXY, Database.applyUpdate_eq, hrx, ↓reduceDIte]
        rw [hY.2.1 r hr hry]
        simp only [db0, omvDb, listToRel_apply]
        refine ite_eq_left ?_
        dsimp only [omvRelTuples]
        have hnsk : r ∉ [r_x, r_y] := by simp [hrx, hry]
        rw [ite_eq_right hnsk, findRelArgs_eq_some hsjf ha]
        dsimp only
        split_ifs with h1 h2 h3
        · exact List.mem_flatMap.mpr ⟨i₀, List.mem_finRange _,
            List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hMij⟩, rfl⟩⟩
        · have hny : ∀ k, args k ≠ y := fun k hk =>
            h1 ⟨h2, List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩⟩
          exact List.mem_map.mpr ⟨i₀, List.mem_finRange _, funext fun k => by
            simp only [mkPairTup, Function.comp_apply, ν, valPair, hny k, ↓reduceIte]⟩
        · have hnx : ∀ k, args k ≠ x := fun k hk =>
            h2 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          exact List.mem_map.mpr ⟨j, List.mem_finRange _, funext fun k => by
            simp only [mkPairTup, Function.comp_apply, ν, valPair, hnx k, ↓reduceIte]⟩
        · have hnx : ∀ k, args k ≠ x := fun k hk =>
            h2 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          have hny : ∀ k, args k ≠ y := fun k hk =>
            h3 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          exact List.mem_singleton.mpr (funext fun k => by
            simp only [mkPairTup, Function.comp_apply, ν, valPair, hnx k, hny k, ↓reduceIte])

/-- Case 2 (hierarchical non-q-hierarchical) exact answer characterization: every answer in
`Q.ansEnum dbY` has weight `1` and tuple `k ↦ if Q.headVars k = x then i + 1 else 1` for a unique
`i : Fin n` with `(M v)_i = true`! -/
public theorem omv_case2_ansEnum_iff {n : ℕ} (M : Fin n → Fin n → Bool)
    (v : Fin n → Bool)
    (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (x y : Var) (hxy : x ≠ y) (k_x : Fin (arity Q.head)) (_hkx : Q.headVars k_x = x)
    (hynfv : y ∉ Q.freeVars)
    (r_xy r_y : R) (hr_xy : r_xy ∈ Voc.rels) (hr_y : r_y ∈ Voc.rels) (hne_r : r_xy ≠ r_y)
    (a_xy : Fin (arity r_xy) → Var) (a_y : Fin (arity r_y) → Var)
    (ha_xy : CQAtom.rel r_xy a_xy ∈ Q.atoms) (ha_y : CQAtom.rel r_y a_y ∈ Q.atoms)
    (hxy_x : ∃ j, a_xy j = x) (hxy_y : ∃ j, a_xy j = y)
    (hy_nx : ∀ j, a_y j ≠ x) (hy_y : ∃ j, a_y j = y)
    (hx_imp_y : ∀ (r : R) (args : Fin (arity r) → Var),
      CQAtom.rel r args ∈ Q.atoms → (∃ j, args j = x) → ∃ j, args j = y) :
    let db0 := omvDb Q x y [r_y] M
    let dbY := applyUpdates db0 (vecUpdates r_y hr_y y a_y v true)
    ∀ p : (Fin (arity Q.head) → ℕ+) × BoolSemiring,
      p ∈ Q.ansEnum dbY ↔
        p.2 = 1 ∧ ∃ i : Fin n,
          (∃ j : Fin n, M i j = true ∧ v j = true) ∧
          p.1 = (fun k => if Q.headVars k = x then ⟨i.val + 1, Nat.succ_pos _⟩ else 1) := by
  intro db0 dbY ⟨d, w⟩
  have hempty_y : db0.relVal r_y hr_y = 0 := by
    ext t; simp [db0, omvDb, omvRelTuples, listToRel_apply]
  have hY := applyUpdates_vec_ins db0 r_y hr_y y a_y hempty_y v
  rw [cq_ansEnum_iff_exists_val Q hno dbY d w]
  constructor
  · rintro ⟨rfl, ν, hνd, hall⟩
    -- From `r_y`: `∃ j, v j = true ∧ ν y = j + 1`
    have hry1 := hall r_y a_y hr_y ha_y
    rw [hY.2.2] at hry1
    have hexY : ∃ j : Fin n, v j = true ∧
        (fun k => ν (a_y k)) = (fun k => if a_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1) := by
      by_contra hnoY; rw [ite_eq_right hnoY] at hry1; exact zero_ne_one hry1
    rcases hexY with ⟨j, hvj, hty_eq⟩
    rcases hy_y with ⟨ky, hky⟩
    have hνy : ν y = ⟨j.val + 1, Nat.succ_pos _⟩ := by
      have := congrFun hty_eq ky; simpa [hky] using this
    -- From `r_xy`: `∃ i, M i j = true ∧ ν x = i + 1`
    have hrxy1 := hall r_xy a_xy hr_xy ha_xy
    rw [hY.2.1 r_xy hr_xy hne_r] at hrxy1
    simp only [db0, omvDb, listToRel_apply] at hrxy1
    have hmem_xy : (fun k => ν (a_xy k)) ∈ omvRelTuples Q x y [r_y] M r_xy := by
      by_contra hnm; rw [ite_eq_right hnm] at hrxy1; exact zero_ne_one hrxy1
    dsimp only [omvRelTuples] at hmem_xy
    have hnsk : r_xy ∉ [r_y] := by simp [hne_r]
    rw [ite_eq_right hnsk, findRelArgs_eq_some hsjf ha_xy] at hmem_xy
    dsimp only at hmem_xy
    have hhasX : ((List.finRange (arity r_xy)).any fun k => decide (a_xy k = x)) = true :=
      List.any_eq_true.mpr (let ⟨k, hk⟩ := hxy_x; ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
    have hhasY : ((List.finRange (arity r_xy)).any fun k => decide (a_xy k = y)) = true :=
      List.any_eq_true.mpr (let ⟨k, hk⟩ := hxy_y; ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
    rw [ite_eq_left ⟨hhasX, hhasY⟩] at hmem_xy
    rcases List.mem_flatMap.mp hmem_xy with ⟨i, _, hmem'⟩
    rcases List.mem_map.mp hmem' with ⟨j', hj'f, heq_tup⟩
    have hMij' : M i j' = true := (List.mem_filter.mp hj'f).2
    rcases hxy_x with ⟨k1, hk1⟩
    rcases hxy_y with ⟨k2, hk2⟩
    have hνx : ν x = ⟨i.val + 1, Nat.succ_pos _⟩ := by
      have h1 := congrFun heq_tup k1
      simpa [mkPairTup, Function.comp_apply, valPair, hk1] using h1.symm
    have hj_eq : j' = j := by
      have h2 := congrFun heq_tup k2
      simp only [mkPairTup, Function.comp_apply, valPair, hk2, Ne.symm hxy, ↓reduceIte, hνy] at h2
      exact Fin.ext (by have := congrArg PNat.val h2; dsimp at this; omega)
    -- Every other free variable `z ∉ {x, y}` is forced to `1` by some relational atom!
    have hother : ∀ z ∈ Q.freeVars, z ≠ x → ν z = 1 := by
      intro z hzf hzx
      have hzy : z ≠ y := fun h => hynfv (h ▸ hzf)
      have hzf' : z ∈ Finset.image Q.headVars Finset.univ := hzf
      rw [Q.headVars_eq_free] at hzf'
      have hz_body : z ∈ atomsVars Q.atoms := (Finset.mem_sdiff.mp hzf').1
      rcases mem_atomsVars_iff.mp hz_body with ⟨a, haQ, hza⟩
      have hrel := hno a haQ
      cases a with
      | le _ _ => simp [CQAtom.isRel_eq] at hrel
      | rel r args =>
        rcases Finset.mem_image.mp hza with ⟨kz, _, hkz⟩
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ haQ
        have hval1 := hall r args hr haQ
        by_cases hry : r = r_y
        · subst hry
          have hargs : args = a_y := by
            have h1 := findRelArgs_eq_some hsjf haQ
            rw [findRelArgs_eq_some hsjf ha_y] at h1; exact Option.some.inj h1.symm
          subst hargs
          have := congrFun hty_eq kz; simpa [hkz, hzy] using this
        · rw [hY.2.1 r hr hry] at hval1
          simp only [db0, omvDb, listToRel_apply] at hval1
          have hmr : (fun k => ν (args k)) ∈ omvRelTuples Q x y [r_y] M r := by
            by_contra hnm; rw [ite_eq_right hnm] at hval1; exact zero_ne_one hval1
          dsimp only [omvRelTuples] at hmr
          rw [ite_eq_right (by simp [hry]), findRelArgs_eq_some hsjf haQ] at hmr
          dsimp only at hmr
          split_ifs at hmr
          · rcases List.mem_flatMap.mp hmr with ⟨a', _, hm'⟩
            rcases List.mem_map.mp hm' with ⟨b', _, heq'⟩
            have := congrFun heq' kz
            simpa [mkPairTup, Function.comp_apply, valPair, hkz, hzx, hzy] using this.symm
          · rcases List.mem_map.mp hmr with ⟨a', _, heq'⟩
            have := congrFun heq' kz
            simpa [mkPairTup, Function.comp_apply, valPair, hkz, hzx, hzy] using this.symm
          · rcases List.mem_map.mp hmr with ⟨b', _, heq'⟩
            have := congrFun heq' kz
            simpa [mkPairTup, Function.comp_apply, valPair, hkz, hzx, hzy] using this.symm
          · simp only [List.mem_singleton] at hmr
            have := congrFun hmr kz
            simpa [mkPairTup, Function.comp_apply, valPair, hkz, hzx, hzy] using this
    refine ⟨rfl, i, ⟨j, hj_eq ▸ hMij', hvj⟩, funext fun k => ?_⟩
    dsimp only
    rw [← hνd k]
    by_cases hk : Q.headVars k = x
    · simp only [hk, ↓reduceIte, hνx]
      rfl
    · simp only [hk, ↓reduceIte]
      exact hother (Q.headVars k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hk
  · rintro ⟨rfl, i, ⟨j, hMij, hvj⟩, rfl⟩
    let ν := valPair x y ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
    refine ⟨rfl, ν, fun k => ?_, fun r args hr ha => ?_⟩
    · have hne_y : Q.headVars k ≠ y := fun h =>
        hynfv (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      simp only [ν, valPair, hne_y, ↓reduceIte]
    · by_cases hry : r = r_y
      · subst hry
        have hargs : args = a_y := by
          have h1 := findRelArgs_eq_some hsjf ha
          rw [findRelArgs_eq_some hsjf ha_y] at h1; exact Option.some.inj h1.symm
        subst hargs
        rw [hY.2.2]
        refine ite_eq_left ⟨j, hvj, funext fun k => ?_⟩
        simp only [ν, valPair, hy_nx k, ↓reduceIte]
      · rw [hY.2.1 r hr hry]
        simp only [db0, omvDb, listToRel_apply]
        refine ite_eq_left ?_
        dsimp only [omvRelTuples]
        rw [ite_eq_right (by simp [hry]), findRelArgs_eq_some hsjf ha]
        dsimp only
        split_ifs with h1 h2 h3
        · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
            List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hMij⟩, rfl⟩⟩
        · exfalso
          rcases List.any_eq_true.mp h2 with ⟨kx, _, hkx'⟩
          rcases hx_imp_y r args ha ⟨kx, of_decide_eq_true hkx'⟩ with ⟨ky, hky'⟩
          exact h1 ⟨h2, List.any_eq_true.mpr ⟨ky, List.mem_finRange _, decide_eq_true hky'⟩⟩
        · have hnx : ∀ k, args k ≠ x := fun k hk =>
            h2 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          exact List.mem_map.mpr ⟨j, List.mem_finRange _, funext fun k => by
            simp only [mkPairTup, Function.comp_apply, ν, valPair, hnx k, ↓reduceIte]⟩
        · have hnx : ∀ k, args k ≠ x := fun k hk =>
            h2 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          have hny : ∀ k, args k ≠ y := fun k hk =>
            h3 (List.any_eq_true.mpr ⟨k, List.mem_finRange _, decide_eq_true hk⟩)
          exact List.mem_singleton.mpr (funext fun k => by
            simp only [mkPairTup, Function.comp_apply, ν, valPair, hnx k, hny k, ↓reduceIte])

public theorem valPair_eq (x y : Var) (a b : ℕ+) (v : Var) :
    valPair x y a b v = if v = x then a else if v = y then b else 1 := rfl
public theorem mkPairTup_eq {k : ℕ} (x y : Var) (args : Fin k → Var) (a b : ℕ+)
    (j : Fin k) : mkPairTup x y args a b j = valPair x y a b (args j) := rfl
public theorem omvRelTuples_eq (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) (r : R) :
    omvRelTuples Q x y skipRels M r =
      if r ∈ skipRels then []
      else match findRelArgs Q r with
        | none => []
        | some args =>
          let hasX := (List.finRange (arity r)).any fun j => decide (args j = x)
          let hasY := (List.finRange (arity r)).any fun j => decide (args j = y)
          if hasX ∧ hasY then
            (List.finRange n).flatMap fun i =>
              ((List.finRange n).filter fun j => M i j).map fun j =>
                mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩
          else if hasX then
            (List.finRange n).map fun i => mkPairTup x y args ⟨i.val + 1, Nat.succ_pos _⟩ 1
          else if hasY then
            (List.finRange n).map fun j => mkPairTup x y args 1 ⟨j.val + 1, Nat.succ_pos _⟩
          else [mkPairTup x y args 1 1] := rfl
public theorem omvDb_relVal (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) (r : R) (hr : r ∈ Voc.rels) :
    (omvDb Q x y skipRels M).relVal r hr = listToRel (omvRelTuples Q x y skipRels M r) := rfl
public theorem omvDb_constVal (Q : CQ arity C Voc) (x y : Var) (skipRels : List R)
    {n : ℕ} (M : Fin n → Fin n → Bool) (c : ConstSym C) (hc : c ∈ Voc.consts) :
    (omvDb Q x y skipRels M).constVal c hc = 1 := rfl
public theorem applyUpdates_eq (db : Database BoolSemiring Voc)
    (us : List (Database.Update BoolSemiring Voc)) :
    applyUpdates db us = us.foldl Database.applyUpdate db := rfl
public theorem vecUpdates_eq {n : ℕ} (r_y : R) (hr_y : r_y ∈ Voc.rels) (y : Var)
    (args_y : Fin (arity r_y) → Var) (v : Fin n → Bool) (isIns : Bool) :
    vecUpdates r_y hr_y y args_y v isIns =
      ((List.finRange n).filter fun j => v j).map fun j =>
        let tup : Fin (arity r_y) → ℕ+ := fun k =>
          if args_y k = y then ⟨j.val + 1, Nat.succ_pos _⟩ else 1
        if isIns then .insert r_y hr_y tup 1 else .delete r_y hr_y tup := rfl

end OMvCore

end

end Papers.arxiv_2310_04118
